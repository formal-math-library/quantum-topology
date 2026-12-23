/-
Unit sections of bifold bundles from unit quaternions in some charts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GaugeIso

/-!
# Extension of unit sections

The gauge transformations of a bifold bundle are unit quaternions in the charts which the changes of
frames carry to each other.  Such quaternions in some charts which are one off a closed set covered
by these charts extend by one to all charts.

## Main results

* `FurtherProofs.Orbifold.Official.quaternionTurn_apply_one`: changes of frames keep the unit.
* `FurtherProofs.Orbifold.Official.exists_isUnitSection_eq`: the extension.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (exists_lifts unit_mul_star)
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn quaternionTurn
  quaternionTurn_mul_apply quaternionTurn_of_lifts)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- Changes of frames keep the unit. -/
theorem quaternionTurn_apply_one {h : End3} (hh : IsRotation h) : quaternionTurn h 1 = 1 := by
  obtain ⟨p, hp⟩ := exists_lifts hh
  rw [quaternionTurn_of_lifts hh hp, mul_one, (unit_mul_star hp.1).1]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {ι : Type*} {k : ι → A.Index} {f : ι → Coord n → ℍ[ℝ]} {j : A.Index} {a b : ι}
  {U V : Set (Coord n)} {ψ φ : Coord n → Coord n} {s t : Coord n → End3} {z : Coord n}

variable (hf : ∀ a, ContDiffOn ℝ ∞ (f a) (A.domain (k a)))
include hf

private theorem IsFrameChange.contDiffOn_turn (h : IsFrameChange P j (k a) U ψ t) :
    ContDiffOn ℝ ∞ (fun z => quaternionTurn (star (t z)) (f a (ψ z))) U := by
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  refine ((hΛ.comp_contDiffOn (contDiff_star.comp_contDiffOn h.contDiffOn)).clm_apply
    ((hf a).comp h.isLift.2.2.2.1 h.isLift.2.2.1)).congr fun z hz => ?_
  exact (hΛ' _ (isRotation_star (h.isRotation hz)) _).symm

variable (hl : ∀ {a b x y}, A.IsRegularPoint (k a) x → A.IsRegularPoint (k b) y →
  A.chart (k a) x = A.chart (k b) y → quaternionTurn (P.transition (k a) (k b) x y) (f a x) = f b y)
include hl

/-- Quaternions in some charts have one reading in each other chart. -/
private theorem IsFrameChange.turn_eq (h : IsFrameChange P j (k a) U ψ t)
    (h' : IsFrameChange P j (k b) V φ s) (hz : z ∈ U) (hz' : z ∈ V) :
    quaternionTurn (star (t z)) (f a (ψ z)) = quaternionTurn (star (s z)) (f b (φ z)) := by
  refine eqOn_of_isFree (T := A.axes j) (h.isLift.1.inter h'.isLift.1)
    ((h.contDiffOn_turn hf).continuousOn.mono inter_subset_left)
    ((h'.contDiffOn_turn hf).continuousOn.mono inter_subset_right) (fun r hr hfree => ?_) ⟨hz, hz'⟩
  have h1 : A.IsRegularPoint (k a) (ψ r) :=
    ⟨h.isLift.2.2.1 hr.1, (isFree_iff_of_isLift h.isLift hr.1).2 hfree⟩
  have h2 : A.IsRegularPoint (k b) (φ r) :=
    ⟨h'.isLift.2.2.1 hr.2, (isFree_iff_of_isLift h'.isLift hr.2).2 hfree⟩
  have e1 := h.isLift.2.2.2.2 r hr.1
  have e2 := h'.isLift.2.2.2.2 r hr.2
  have h3 := P.transition_comp _ _ _ r _ _ ⟨h.isLift.2.1 hr.1, hfree⟩ h1 h2 e1.symm
    (e1.trans e2.symm)
  have h4 := P.isRotation _ _ _ _ h1 h2 (e1.trans e2.symm)
  rw [← h.apply_eq hr.1 hfree, ← h'.apply_eq hr.2 hfree] at h3
  rw [← hl h1 h2 (e1.trans e2.symm), ← quaternionTurn_mul_apply
    (isRotation_star (h'.isRotation hr.2)) h4, ← h3, star_mul, mul_assoc, h4.1, mul_one]

variable (hn : ∀ a, ∀ x ∈ A.domain (k a), ‖f a x‖ = 1)
include hn

/-- **Unit quaternions in some charts** which are one off a closed set extend to a unit section. -/
theorem exists_isUnitSection_eq {C : Set M} (hC : IsClosed C)
    (h1 : ∀ a, ∀ x ∈ A.domain (k a), A.chart (k a) x ∉ C → f a x = 1)
    (h2 : C ⊆ ⋃ a, A.chart (k a) '' A.domain (k a)) :
    ∃ q, IsUnitSection P q ∧ ∀ a, ∀ x ∈ A.domain (k a), q (k a) x = f a x := by
  classical
  let R (j : A.Index) (z : Coord n) (v : ℍ[ℝ]) : Prop := ∃ a U ψ t, IsFrameChange P j (k a) U ψ t ∧
    z ∈ U ∧ v = quaternionTurn (star (t z)) (f a (ψ z))
  let q (j : A.Index) (z : Coord n) : ℍ[ℝ] := if h : ∃ v, R j z v then h.choose else 1
  have hq {j a U ψ t} (h : IsFrameChange P j (k a) U ψ t) {z} (hz : z ∈ U) :
      q j z = quaternionTurn (star (t z)) (f a (ψ z)) := by
    have h3 : ∃ v, R j z v := ⟨_, a, U, ψ, t, h, hz, rfl⟩
    obtain ⟨b, V, φ, s, h', hz', e⟩ := h3.choose_spec
    rw [show q j z = h3.choose from dif_pos h3, e]
    exact h'.turn_eq hf hl h hz' hz
  have hq1 {j z} (h : z ∈ A.domain j) (hz : A.chart j z ∉ C) : q j z = 1 := by
    by_cases h3 : ∃ v, R j z v
    · obtain ⟨v, a, U, ψ, t, h, hz', -⟩ := h3
      rw [hq h hz', h1 a _ (h.isLift.2.2.1 hz') (h.isLift.2.2.2.2 z hz' ▸ hz),
        quaternionTurn_apply_one (isRotation_star (h.isRotation hz'))]
    · exact dif_neg h3
  have hq2 {i x j y} (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
      (e : A.chart i x = A.chart j y) (h : ∃ v, R i x v) :
      quaternionTurn (P.transition i j x y) (q i x) = q j y := by
    obtain ⟨v, a, U, ψ, t, h, hz, -⟩ := h
    have h3 := h.isLift.2.2.1 hz
    have e1 := h.isLift.2.2.2.2 x hz
    obtain ⟨V, φ, s, h', hz', hφ⟩ := exists_isFrameChange_point P hy.1 h3 (e.symm.trans e1.symm)
    have h4 := P.transition_comp i j (k a) x y (ψ x) hx hy
      ⟨h3, (isFree_iff_of_isLift h.isLift hz).2 hx.2⟩ e (e.symm.trans e1.symm)
    have h5 := P.isRotation i j x y hx hy e
    rw [← h.apply_eq hz hx.2, ← hφ, ← h'.apply_eq hz' hy.2] at h4
    rw [hq h hz, hq h' hz', hφ, ← quaternionTurn_mul_apply h5 (isRotation_star (h.isRotation hz)),
      ← h4, star_mul, ← mul_assoc, mul_star_of_isRotation h5, one_mul]
  have hs (j) : ContDiffOn ℝ ∞ (q j) (A.domain j) := fun z hz => by
    by_cases h : A.chart j z ∈ C
    · obtain ⟨a, x, hx, e⟩ := mem_iUnion.1 (h2 h)
      obtain ⟨U, ψ, t, h', hz', -⟩ := exists_isFrameChange_point P hz hx e.symm
      exact ((((h'.contDiffOn_turn hf).contDiffAt (h'.isLift.1.mem_nhds hz')).congr_of_eventuallyEq
        (eventually_of_mem (h'.isLift.1.mem_nhds hz') fun y hy => hq h' hy))).contDiffWithinAt
    · refine (contDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      have h3 := (A.isOpen_domain j).mem_nhds hz
      filter_upwards [h3, ((A.continuousOn_chart j).continuousAt h3).eventually
        (hC.isOpen_compl.mem_nhds h)] with y hy hy' using hq1 hy hy'
  refine ⟨q, ⟨hs, fun {j z} hz => ?_, fun {i j x y} hx hy e => ?_⟩, fun a x hx => ?_⟩
  · by_cases h : A.chart j z ∈ C
    · obtain ⟨a, x, hx, e⟩ := mem_iUnion.1 (h2 h)
      obtain ⟨U, ψ, t, h', hz', -⟩ := exists_isFrameChange_point P hz hx e.symm
      rw [hq h' hz', LinearIsometryEquiv.norm_map]
      exact hn a _ (h'.isLift.2.2.1 hz')
    · rw [hq1 hz h, norm_one]
  · by_cases h : ∃ v, R i x v
    · exact hq2 hx hy e h
    · have h3 : ¬ ∃ v, R j y v := fun ⟨v, a, U, ψ, t, h', hz, _⟩ => by
        obtain ⟨V, φ, s, h'', hz', -⟩ := exists_isFrameChange_point P hx.1 (h'.isLift.2.2.1 hz)
          (e.trans (h'.isLift.2.2.2.2 y hz).symm)
        exact h ⟨_, a, V, φ, s, h'', hz', rfl⟩
      rw [show q i x = 1 from dif_neg h, show q j y = 1 from dif_neg h3,
        quaternionTurn_apply_one (P.isRotation i j x y hx hy e)]
  · refine eqOn_of_isFree (T := A.axes (k a)) (A.isOpen_domain _) (hs _).continuousOn
      (hf a).continuousOn (fun r hr hfree => ?_) hx
    obtain ⟨U, ψ, t, h, hr', e⟩ := exists_isFrameChange_point P hr hr rfl
    have h3 := hl (a := a) (b := a) ⟨hr, hfree⟩ ⟨hr, hfree⟩ rfl
    rw [P.transition_self _ _ ⟨hr, hfree⟩] at h3
    rw [hq h hr', h.apply_eq hr' hfree, e, P.transition_self _ _ ⟨hr, hfree⟩, star_one, h3]

end FurtherProofs.Orbifold.Official
