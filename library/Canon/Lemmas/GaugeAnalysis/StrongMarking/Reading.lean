/-
The quaternions over an automorphism of a marked bifold connection, read in the charts.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.GaugeAnalysis.Irreducible.Stabiliser

/-!
# Quaternions over an automorphism

An automorphism `τ` of a marked connection has quaternions over it on the pieces of the marking,
which commute with those of the marking.  Turned into the frame of any chart they are a continuous
function over the marked region, and the changes of frames turn them into each other, without
choices of signs.  Along a path they differ from any continuous family of quaternions over `τ` by
one sign.

## Main definitions

* `GaugeAnalysis.StrongMarking.turn`: a rotation acting on a quaternion.
* `GaugeAnalysis.StrongMarking.reading`: the quaternion over an automorphism, read in any chart.

## Main results

* `GaugeAnalysis.StrongMarking.reading_change`: the changes of frames.
* `GaugeAnalysis.StrongMarking.exists_sign_reading`: the sign along a path.
-/

noncomputable section

namespace GaugeAnalysis.StrongMarking

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame

/-! ### Rotations acting on quaternions -/

/-- The rotation `T` acting on the imaginary part of a quaternion. -/
def turn (T : End3) (v : ℍ[ℝ]) : ℍ[ℝ] := (v.re : ℍ[ℝ]) + imQuaternion (T (vecPart v))

/-- The real part stays. -/
theorem re_turn (T : End3) (v : ℍ[ℝ]) : (turn T v).re = v.re := by
  simp [turn, im_re]

/-- The imaginary part is turned. -/
theorem vecPart_turn (T : End3) (v : ℍ[ℝ]) : vecPart (turn T v) = T (vecPart v) :=
  coord_ext fun k => by
    fin_cases k <;> simp [turn, vecPart, im_imI, im_imJ, im_imK]

/-- Two endomorphisms act one after the other. -/
theorem turn_turn (T T' : End3) (v : ℍ[ℝ]) : turn T (turn T' v) = turn (T * T') v := by
  rw [turn, re_turn, vecPart_turn]
  rfl

/-- The action is odd. -/
theorem turn_neg (T : End3) (v : ℍ[ℝ]) : turn T (-v) = -turn T v := by
  have h : vecPart (-v) = -vecPart v := coord_ext fun k => by fin_cases k <;> simp [vecPart]
  rw [turn, turn, h, map_neg]
  ext <;> simp [im_re, im_imI, im_imJ, im_imK]

/-- A quaternion over the rotation acts by conjugation. -/
theorem turn_eq {q : ℍ[ℝ]} {T : End3} (hq : LiftsRotation q T) (v : ℍ[ℝ]) :
    turn T v = q * v * star q :=
  re_add_imQuaternion_turn hq v

/-- The action is continuous in the rotation and the quaternion. -/
theorem continuousAt_turn {X : Type*} [TopologicalSpace X] {T : X → End3} {v : X → ℍ[ℝ]} {x : X}
    (hT : ContinuousAt T x) (hv : ContinuousAt v x) : ContinuousAt (fun r => turn (T r) (v r)) x :=
  (Quaternion.continuous_coe.continuousAt.comp
      (Quaternion.continuous_re.continuousAt.comp hv)).add
    (imQuaternionCLM.continuous.continuousAt.comp
      (hT.clm_apply (vecPartCLM.continuous.continuousAt.comp hv)))

/-! ### The reading of an automorphism -/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {c : MarkedConnection A U w}
  {τ : FrameZeroForm A} {u : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]}

/-- The system `u` of quaternions on the pieces of the marking lies over the automorphism `τ`,
commutes with the marking and is continuous. -/
def IsSystem (c : MarkedConnection A U w) (τ : FrameZeroForm A)
    (u : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]) : Prop :=
  (∀ p ∈ c.spin.pieces, ∀ x ∈ p.2, LiftsRotation (u p x) (τ p.1 x)) ∧
    (∀ p ∈ c.spin.pieces, ∀ q ∈ c.spin.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → u q y = turn (c.bundle.transition p.1 q.1 x y) (u p x)) ∧
    ∀ p ∈ c.spin.pieces, ContinuousOn (u p) p.2

/-- An automorphism has such a system. -/
theorem exists_isSystem (hτ : c.spin.IsCompatible c.spin (U \ (S ∪ w)) τ) :
    ∃ u, IsSystem c τ u := by
  obtain ⟨u, hu1, hu2, hu3⟩ := hτ
  have hT : ∀ p ∈ c.spin.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ U \ (S ∪ w) :=
    fun p hp x hx => ((c.spin.isOpen_piece p hp).2 x hx).2
  refine ⟨fun p x => u p p x x, fun p hp x hx => ?_, fun p hp q hq x hx y hy he => ?_,
    fun p hp => ?_⟩
  · have h := hu1 p hp p hp x hx x hx rfl (hT p hp x hx)
    rwa [c.bundle.transition_self _ _ ((c.spin.isOpen_piece p hp).2 x hx).1, one_mul] at h
  · have hl := c.spin.liftsRotation p hp q hq x hx y hy he
    have h := hu2 p hp q hq p hp q hq x hx y hy x hx y hy he rfl he (hT p hp x hx)
    rw [turn_eq hl, ← h, mul_assoc, (unit_mul_star hl.1).1, mul_one]
  · obtain ⟨hpo, hpm⟩ := c.spin.isOpen_piece p hp
    exact (hu3 p hp p hp p.2 id ⟨hpo, fun y hy => (hpm y hy).1.1, fun y hy => (hpm y hy).1.1,
      contDiffOn_id, fun _ _ => rfl⟩).mono fun x hx => ⟨⟨hx, hx⟩, hx, hT p hp x hx⟩

open scoped Classical in
/-- The quaternion over an automorphism at a point of the chart `i` over the marked region, from a
system `u`: the frames of the pieces are turned into that of the chart. -/
def reading (c : MarkedConnection A U w) (u : A.Index × Set (Coord n) → Coord n → ℍ[ℝ])
    (i : A.Index) (x : Coord n) : ℍ[ℝ] :=
  if h : ∃ p ∈ c.spin.pieces, ∃ y ∈ p.2, A.chart p.1 y = A.chart i x then
    turn (c.bundle.transition h.choose.1 i h.choose_spec.2.choose x)
      (u h.choose h.choose_spec.2.choose)
  else 1

/-- The quaternion does not depend on the piece through which it is read. -/
theorem reading_eq (hu : IsSystem c τ u) {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    {p : A.Index × Set (Coord n)} (hp : p ∈ c.spin.pieces) {y : Coord n} (hy : y ∈ p.2)
    (he : A.chart p.1 y = A.chart i x) :
    reading c u i x = turn (c.bundle.transition p.1 i y x) (u p y) := by
  have h : ∃ p ∈ c.spin.pieces, ∃ y ∈ p.2, A.chart p.1 y = A.chart i x := ⟨p, hp, y, hy, he⟩
  rw [reading, dif_pos h]
  obtain ⟨hp', hy'⟩ := h.choose_spec.2.choose_spec
  have hpm := h.choose_spec.1
  generalize h.choose = p', h.choose_spec.2.choose = y' at *
  have hreg := ((c.spin.isOpen_piece p hp).2 y hy).1
  have hreg' := ((c.spin.isOpen_piece p' hpm).2 y' hp').1
  rw [hu.2.1 p hp p' hpm y hy y' hp' (he.trans hy'.symm), turn_turn,
    c.bundle.transition_comp _ _ _ _ _ _ hreg hreg' hx (he.trans hy'.symm) hy']

/-- Over the marked region the quaternion lies over the automorphism. -/
theorem liftsRotation_reading (hτ : c.bundle.IsBundleIso c.bundle τ) (hu : IsSystem c τ u)
    {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) (hR : A.chart i x ∈ U \ (S ∪ w)) :
    LiftsRotation (reading c u i x) (τ i x) := by
  obtain ⟨p, hp, y, hy, he⟩ := c.spin.exists_piece (A.chart i x) hR
  have hreg := ((c.spin.isOpen_piece p hp).2 y hy).1
  obtain ⟨q, hq⟩ := exists_lifts (c.bundle.isRotation p.1 i y x hreg hx he)
  rw [reading_eq hu hx hp hy he, turn_eq hq]
  have h := lifts_mul (lifts_mul hq (hu.1 p hp y hy)) (lifts_star hq).1
  rwa [hτ.2.2 p.1 i y x hreg hx he, mul_assoc (τ i x), (lifts_star hq).2, mul_one] at h

/-- The quaternions in two charts are turned into each other by the change of frames. -/
theorem reading_change (hu : IsSystem c τ u) {i j : A.Index} {x y : Coord n}
    (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y) (hR : A.chart i x ∈ U \ (S ∪ w))
    (he : A.chart i x = A.chart j y) :
    reading c u j y = turn (c.bundle.transition i j x y) (reading c u i x) := by
  obtain ⟨p, hp, z, hz, hez⟩ := c.spin.exists_piece (A.chart i x) hR
  have hreg := ((c.spin.isOpen_piece p hp).2 z hz).1
  rw [reading_eq hu hy hp hz (hez.trans he), reading_eq hu hx hp hz hez, turn_turn,
    c.bundle.transition_comp _ _ _ _ _ _ hreg hx hy hez he]

/-- The change of frames back is the adjoint. -/
theorem transition_symm (P : BifoldBundle A) {i j : A.Index} {x y : Coord n}
    (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y) (he : A.chart i x = A.chart j y) :
    P.transition j i y x = star (P.transition i j x y) := by
  obtain ⟨q, hq⟩ := exists_lifts (P.isRotation i j x y hx hy he)
  have h := P.transition_comp i j i x y x hx hy hx he he.symm
  rw [P.transition_self i x hx] at h
  calc P.transition j i y x = P.transition j i y x *
        (P.transition i j x y * star (P.transition i j x y)) := by rw [(lifts_star hq).2, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

/-- The quaternion is continuous over the marked region. -/
theorem continuousAt_reading (hu : IsSystem c τ u) {i : A.Index} {x : Coord n}
    (hx : A.IsRegularPoint i x) (hR : A.chart i x ∈ U \ (S ∪ w)) :
    ContinuousAt (reading c u i) x := by
  obtain ⟨p, hp, y, hy, he⟩ := c.spin.exists_piece (A.chart i x) hR
  obtain ⟨hpo, hpm⟩ := c.spin.isOpen_piece p hp
  obtain ⟨V, ψ, hV, hxV, hVi, hψx, hψj, hψ, hch⟩ :=
    A.exists_lift i p.1 x hx.1 y (hpm y hy).1.1 he.symm
  obtain ⟨h, hhd, hhe⟩ := c.bundle.exists_extension i p.1 V ψ ⟨hV, hVi, hψj, hψ, hch⟩
  have hψc : ContinuousAt ψ x := hψ.continuousOn.continuousAt (hV.mem_nhds hxV)
  have hnear : ∀ᶠ r in 𝓝 x, reading c u i r = turn (star (h r)) (u p (ψ r)) := by
    filter_upwards [hV.mem_nhds hxV, (isOpen_setOf_isFree (A.axes i)).mem_nhds hx.2,
      hψc.preimage_mem_nhds (hpo.mem_nhds (hψx.symm ▸ hy))] with r hr hfree hrp
    rw [reading_eq hu ⟨hVi hr, hfree⟩ hp hrp (hch r hr), hhe r hr hfree,
      transition_symm _ ⟨hVi hr, hfree⟩ (hpm (ψ r) hrp).1 (hch r hr).symm]
  refine ContinuousAt.congr ?_ (hnear.mono fun r hr => hr.symm)
  exact continuousAt_turn
    ((starL' ℝ : End3 ≃L[ℝ] End3).continuous.continuousAt.comp
      (hhd.continuousOn.continuousAt (hV.mem_nhds hxV)))
    (ContinuousAt.comp (g := u p)
      ((hu.2.2 p hp).continuousAt (hpo.mem_nhds (hψx.symm ▸ hy))) hψc)

/-- Along a path over the marked region the quaternion differs from a continuous family of
quaternions over the automorphism by one sign. -/
theorem exists_sign_reading (hτ : c.bundle.IsBundleIso c.bundle τ) (hu : IsSystem c τ u)
    {i : A.Index} {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K)
    {γ : X → Coord n} (hγ : ContinuousOn γ K) (hreg : ∀ t ∈ K, A.IsRegularPoint i (γ t))
    (hR : ∀ t ∈ K, A.chart i (γ t) ∈ U \ (S ∪ w)) {ν : X → ℍ[ℝ]} (hν : ContinuousOn ν K)
    (hlift : ∀ t ∈ K, LiftsRotation (ν t) (τ i (γ t))) :
    (∀ t ∈ K, reading c u i (γ t) = ν t) ∨ ∀ t ∈ K, reading c u i (γ t) = -ν t := by
  have hcases : ∀ t ∈ K, reading c u i (γ t) = ν t ∨ reading c u i (γ t) = -ν t := fun t ht =>
    have h := liftsRotation_reading hτ hu (hreg t ht) (hR t ht)
    eq_or_neg_of_conj_eq h.1 (hlift t ht).1 fun v => (h.2 v).symm.trans ((hlift t ht).2 v)
  set f : X → ℝ := fun t => (reading c u i (γ t) * star (ν t)).re
  have hr : ContinuousOn (fun t => reading c u i (γ t)) K := fun t ht =>
    (continuousAt_reading hu (hreg t ht) (hR t ht)).comp_continuousWithinAt (hγ t ht)
  have hf : ContinuousOn f K := Quaternion.continuous_re.comp_continuousOn
    (hr.mul (continuous_star.comp_continuousOn hν))
  have h1 : ∀ t ∈ K, (ν t * star (ν t)).re = 1 := fun t ht => by
    rw [(unit_mul_star (hlift t ht).1).1]; rfl
  have hval : ∀ t ∈ K, (reading c u i (γ t) = ν t → f t = 1) ∧
      (reading c u i (γ t) = -ν t → f t = -1) := fun t ht =>
    ⟨fun h => by simp only [f, h, h1 t ht], fun h => by
      simp only [f, h, neg_mul, Quaternion.re_neg, h1 t ht]⟩
  have hsq : EqOn (f ^ 2) 1 K := fun t ht => by
    rcases hcases t ht with h | h
    · simp [(hval t ht).1 h]
    · simp [(hval t ht).2 h]
  rcases hK.eq_one_or_eq_neg_one_of_sq_eq hf hsq with h | h
  · refine Or.inl fun t ht => (hcases t ht).resolve_right fun h' => ?_
    have := ((hval t ht).2 h').symm.trans (h ht)
    norm_num at this
  · refine Or.inr fun t ht => (hcases t ht).resolve_left fun h' => ?_
    have := ((hval t ht).1 h').symm.trans (h ht)
    norm_num at this

end GaugeAnalysis.StrongMarking

end
