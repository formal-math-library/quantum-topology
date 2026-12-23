/-
A flat connection with an odd marking has trivial stabiliser.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.CurveComplement
import Canon.Lemmas.GaugeAnalysis.Irreducible.Parity

/-!
# The stabiliser of an irreducible marked connection

An automorphism `τ` of a marked flat connection is parallel and has a quaternion over it off the
curve, which commutes with the quaternions of the marking.  In a flat gauge that quaternion is
constant up to a sign which is locally constant off the curve, and so extends across it, as small
punctured neighbourhoods of the points of the curve are connected.  Its imaginary part is then a
parallel section, which vanishes when the curve is odd: the automorphism is the identity.

## Main definitions

* `GaugeAnalysis.skewOf`: the skew map of a quaternion.
* `GaugeAnalysis.autoQuat`: the quaternion over an automorphism, read in any chart.

## Main results

* `GaugeAnalysis.exists_autoQuat_gauge`: in a flat gauge it is one constant quaternion.
* `GaugeAnalysis.isIso_self_eq_one`: with an odd curve automorphisms are trivial.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible
open FarTopology.Excision.ParallelFrame

/-! ### Skew maps and quaternions -/

/-- The conjugate of a real multiple of a quaternion is that multiple of the conjugate. -/
local instance starModule_quaternion' : StarModule ℝ ℍ[ℝ] :=
  ⟨fun r q => by simp [Quaternion.star_smul]⟩

/-- The imaginary part of a quaternion as a vector, as a linear map. -/
def vecPartCLM : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := vecPart
      map_add' := fun p q => coord_ext fun k => by fin_cases k <;> simp [vecPart]
      map_smul' := fun c q => coord_ext fun k => by fin_cases k <;> simp [vecPart] }

/-- The skew map of a quaternion: the commutator with its imaginary part. -/
def skewOf : ℍ[ℝ] →L[ℝ] End3 :=
  ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) ℍ[ℝ] (EuclideanSpace ℝ (Fin 3))
      vecPartCLM).comp
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) ℍ[ℝ] ℍ[ℝ]).flip
      imQuaternionCLM)).comp
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip))

/-- The opposite of a sum with a commutator, with the factors negated and reversed. -/
theorem neg_add_commutator {R : Type*} [Ring R] (p q r : R) :
    -p + (-r * -q - -q * -r) = -(p + (q * r - r * q)) := by
  noncomm_ring

/-- A commutator is imaginary. -/
theorem re_commutator (a b : ℍ[ℝ]) : (a * b - b * a).re = 0 := by
  simp [Quaternion.re_mul]
  ring

/-- The values of the skew map. -/
theorem imQuaternion_skewOf (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    imQuaternion (skewOf q v) = q * imQuaternion v - imQuaternion v * q :=
  imQuaternion_vecPart (re_commutator _ _)

/-- The skew map is skew. -/
theorem star_skewOf (q : ℍ[ℝ]) : star (skewOf q) = -skewOf q := by
  have key : ∀ v w, inner ℝ (skewOf q v) w = -inner ℝ v (skewOf q w) := fun v w => by
    have hv : ∀ k, skewOf q v k = vecPart (q * imQuaternion v - imQuaternion v * q) k := fun k => rfl
    have hw : ∀ k, skewOf q w k = vecPart (q * imQuaternion w - imQuaternion w * q) k := fun k => rfl
    simp [PiLp.inner_apply, Fin.sum_univ_three, hv, hw, vecPart, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, im_re, im_imI, im_imJ, im_imK]
    ring
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
    key, _root_.neg_apply, inner_neg_left, real_inner_comm]

/-- The spin value of a skew map of a quaternion is its imaginary part. -/
theorem spinValue_skewOf (q : ℍ[ℝ]) : spinValue (skewOf q) = imQuaternion (vecPart q) := by
  have h : ∀ v k, skewOf q v k = vecPart (q * imQuaternion v - imQuaternion v * q) k :=
    fun v k => rfl
  ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK, h, vecPart, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, im_re, im_imI, im_imJ, im_imK]

/-- Turning the quaternion turns its skew map. -/
theorem skewOf_conj {q n : ℍ[ℝ]} {h : End3} (hq : LiftsRotation q h) :
    skewOf (q * n * star q) * h = h * skewOf n := by
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  show imQuaternion (skewOf (q * n * star q) (h v)) = imQuaternion (h (skewOf n v))
  rw [imQuaternion_skewOf, hq.2, hq.2, imQuaternion_skewOf]
  have hs := (unit_mul_star hq.1).2
  have hc : ∀ a b : ℍ[ℝ], q * a * star q * (q * b * star q) = q * (a * b) * star q := fun a b => by
    simp only [mul_assoc]
    rw [← mul_assoc (star q) q, hs, one_mul]
  rw [hc, hc, mul_sub, sub_mul]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {w : Set M} {c : MarkedConnection A univ w}
  {τ : FrameZeroForm A}

/-- The identity is a change of charts over the domain. -/
theorem isLift_id {i : A.Index} {U : Set (Coord 3)} (hU : IsOpen U) (hUd : U ⊆ A.domain i) :
    A.IsLift i i U id :=
  ⟨hU, hUd, fun _ hx => hUd hx, contDiffOn_id, fun _ _ => rfl⟩

/-- An automorphism is parallel. -/
theorem covDeriv_auto (hτ : c.IsIso c τ) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (μ : Fin 3) : covDeriv c.form τ i x μ = 0 := by
  have h := hτ.2.1 i x hx μ
  rw [covDeriv, eq_comm, h]
  abel

/-- The part of a chart off the curve. -/
def offCurveDomain (A : BifoldAtlas 3 I M (∅ : Set M)) (w : Set M) (i : A.Index) :
    Set (Coord 3) :=
  A.domain i \ A.chart i ⁻¹' w

variable (c) in
include c in
/-- It is open. -/
theorem isOpen_offCurveDomain (i : A.Index) : IsOpen (offCurveDomain A w i) :=
  (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) (isOpen_compl_curve c)

open scoped Classical in
/-- A quaternion over an automorphism at a point off the curve, read in the chart `i`, from a
system `u` of quaternions of the pieces: the frames of the pieces are turned into that of `i`. -/
def autoQuat (c : MarkedConnection A univ w)
    (u : A.Index × Set (Coord 3) → A.Index × Set (Coord 3) → Coord 3 → Coord 3 → ℍ[ℝ])
    (i : A.Index) (x : Coord 3) : ℍ[ℝ] :=
  if h : ∃ p ∈ c.spin.pieces, ∃ y ∈ p.2, A.chart p.1 y = A.chart i x then
    ((u h.choose h.choose h.choose_spec.2.choose h.choose_spec.2.choose).re : ℍ[ℝ]) +
      imQuaternion (c.bundle.transition h.choose.1 i h.choose_spec.2.choose x
        (vecPart (u h.choose h.choose h.choose_spec.2.choose h.choose_spec.2.choose)))
  else 1

/-- The system `u` of quaternions lies over the automorphism `τ`, obeys the cocycle of the marking
and is continuous. -/
def IsAutoLift (c : MarkedConnection A univ w) (τ : FrameZeroForm A)
    (u : A.Index × Set (Coord 3) → A.Index × Set (Coord 3) → Coord 3 → Coord 3 → ℍ[ℝ]) : Prop :=
  (∀ p ∈ c.spin.pieces, ∀ x ∈ p.2, LiftsRotation (u p p x x) (τ p.1 x)) ∧
    (∀ p ∈ c.spin.pieces, ∀ p' ∈ c.spin.pieces, ∀ x ∈ p.2, ∀ x' ∈ p'.2,
      A.chart p.1 x = A.chart p'.1 x' →
        u p' p' x' x' * c.spin.lift p p' x x' = c.spin.lift p p' x x' * u p p x x) ∧
    ∀ p ∈ c.spin.pieces, ContinuousOn (fun x => u p p x x) p.2

/-- An automorphism has such a system. -/
theorem exists_isAutoLift (hτ : c.IsIso c τ) : ∃ u, IsAutoLift c τ u := by
  obtain ⟨u, hu1, hu2, hu3⟩ := hτ.2.2
  have hT : ∀ p ∈ c.spin.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ univ \ (∅ ∪ w) :=
    fun p hp x hx => ((c.spin.isOpen_piece p hp).2 x hx).2
  refine ⟨u, fun p hp x hx => ?_, fun p hp p' hp' x hx x' hx' he => ?_, fun p hp => ?_⟩
  · have h := hu1 p hp p hp x hx x hx rfl (hT p hp x hx)
    rwa [c.bundle.transition_self _ _ ((c.spin.isOpen_piece p hp).2 x hx).1, one_mul] at h
  · exact hu2 p hp p' hp' p hp p' hp' x hx x' hx' x hx x' hx' he rfl he (hT p hp x hx)
  · obtain ⟨hpo, hpm⟩ := c.spin.isOpen_piece p hp
    exact (hu3 p hp p hp p.2 id (isLift_id hpo fun y hy => (hpm y hy).1.1)).mono
      fun x hx => ⟨⟨hx, hx⟩, hx, hT p hp x hx⟩

variable {u : A.Index × Set (Coord 3) → A.Index × Set (Coord 3) → Coord 3 → Coord 3 → ℍ[ℝ]}

/-- A quaternion over a rotation turns a quaternion as the rotation turns its imaginary part. -/
theorem re_add_imQuaternion_turn {q : ℍ[ℝ]} {T : End3} (hq : LiftsRotation q T) (v : ℍ[ℝ]) :
    ((v.re : ℍ[ℝ]) + imQuaternion (T (vecPart v))) = q * v * star q := by
  have hv : v = (v.re : ℍ[ℝ]) + imQuaternion (vecPart v) := by
    ext <;> simp [im_re, im_imI, im_imJ, im_imK, vecPart]
  rw [hq.2]
  conv_rhs => rw [hv, mul_add, add_mul, ← (Quaternion.coe_commute v.re q).eq, mul_assoc,
    (unit_mul_star hq.1).1, mul_one]

/-- The quaternion does not depend on the piece through which it is read. -/
theorem autoQuat_eq (hu : IsAutoLift c τ u) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    {p : A.Index × Set (Coord 3)} (hp : p ∈ c.spin.pieces) {y : Coord 3} (hy : y ∈ p.2)
    (he : A.chart p.1 y = A.chart i x) {q : ℍ[ℝ]}
    (hq : LiftsRotation q (c.bundle.transition p.1 i y x)) :
    autoQuat c u i x = q * u p p y y * star q := by
  have h : ∃ p ∈ c.spin.pieces, ∃ y ∈ p.2, A.chart p.1 y = A.chart i x := ⟨p, hp, y, hy, he⟩
  rw [autoQuat, dif_pos h]
  obtain ⟨hp', hy'⟩ := h.choose_spec.2.choose_spec
  have hpm := h.choose_spec.1
  generalize h.choose = p', h.choose_spec.2.choose = y' at *
  have hreg := ((c.spin.isOpen_piece p hp).2 y hy).1
  have hreg' := ((c.spin.isOpen_piece p' hpm).2 y' hp').1
  have hL := c.spin.liftsRotation p' hpm p hp y' hp' y hy (hy'.trans he.symm)
  have hqL := lifts_mul hq hL
  rw [c.bundle.transition_comp p'.1 p.1 i y' y x hreg' hreg (isRegularPoint_of_mem hx)
    (hy'.trans he.symm) he] at hqL
  rw [re_add_imQuaternion_turn hqL]
  have hcyc := hu.2.1 p' hpm p hp y' hp' y hy (hy'.trans he.symm)
  have hs := unit_mul_star hL.1
  have hup : u p p y y = c.spin.lift p' p y' y * u p' p' y' y' * star (c.spin.lift p' p y' y) := by
    rw [← hcyc, mul_assoc, hs.1, mul_one]
  rw [hup, star_mul]
  simp only [mul_assoc]

/-- Off the curve the quaternion lies over the automorphism. -/
theorem liftsRotation_autoQuat (hτ : c.IsIso c τ) (hu : IsAutoLift c τ u) {i : A.Index}
    {x : Coord 3} (hx : x ∈ offCurveDomain A w i) : LiftsRotation (autoQuat c u i x) (τ i x) := by
  obtain ⟨p, hp, y, hy, he⟩ := c.spin.exists_piece (A.chart i x) ⟨trivial, by simpa using hx.2⟩
  have hreg := ((c.spin.isOpen_piece p hp).2 y hy).1
  obtain ⟨q, hq⟩ := exists_lifts
    (c.bundle.isRotation p.1 i y x hreg (isRegularPoint_of_mem hx.1) he)
  rw [autoQuat_eq hu hx.1 hp hy he hq]
  have hiso := hτ.1.2.2 p.1 i y x hreg (isRegularPoint_of_mem hx.1) he
  have h := lifts_mul (lifts_mul hq (hu.1 p hp y hy)) (lifts_star hq).1
  rwa [hiso, mul_assoc (τ i x), (lifts_star hq).2, mul_one] at h

/-- The quaternions in two charts are turned into each other by the change of frames. -/
theorem autoQuat_change (hu : IsAutoLift c τ u) {i j : A.Index} {x y : Coord 3}
    (hx : x ∈ offCurveDomain A w i) (hy : y ∈ A.domain j) (he : A.chart i x = A.chart j y)
    {q : ℍ[ℝ]} (hq : LiftsRotation q (c.bundle.transition i j x y)) :
    autoQuat c u j y = q * autoQuat c u i x * star q := by
  obtain ⟨p, hp, z, hz, hez⟩ := c.spin.exists_piece (A.chart i x) ⟨trivial, by simpa using hx.2⟩
  have hreg := ((c.spin.isOpen_piece p hp).2 z hz).1
  obtain ⟨q₀, hq₀⟩ := exists_lifts
    (c.bundle.isRotation p.1 i z x hreg (isRegularPoint_of_mem hx.1) hez)
  have hqq := lifts_mul hq hq₀
  rw [c.bundle.transition_comp p.1 i j z x y hreg (isRegularPoint_of_mem hx.1)
    (isRegularPoint_of_mem hy) hez he] at hqq
  rw [autoQuat_eq hu hy hp hz (hez.trans he) hqq, autoQuat_eq hu hx.1 hp hz hez hq₀, star_mul]
  simp only [mul_assoc]

/-- The quaternion is continuous off the curve. -/
theorem continuousOn_autoQuat (hu : IsAutoLift c τ u) (i : A.Index) :
    ContinuousOn (autoQuat c u i) (offCurveDomain A w i) := by
  intro x hx
  obtain ⟨p, hp, y, hy, he⟩ := c.spin.exists_piece (A.chart i x) ⟨trivial, by simpa using hx.2⟩
  obtain ⟨hpo, hpm⟩ := c.spin.isOpen_piece p hp
  obtain ⟨U, ψ, hU, hxU, hUi, hψx, hψj, hψ, hch⟩ :=
    A.exists_lift i p.1 x hx.1 y (hpm y hy).1.1 he.symm
  have hl : A.IsLift i p.1 U ψ := ⟨hU, hUi, hψj, hψ, hch⟩
  obtain ⟨h, hhd, hhe⟩ := c.bundle.exists_extension i p.1 U ψ hl
  have hψc : ContinuousAt ψ x := hψ.continuousOn.continuousAt (hU.mem_nhds hxU)
  have hnear : ∀ᶠ r in 𝓝 x, autoQuat c u i r = ((u p p (ψ r) (ψ r)).re : ℍ[ℝ]) +
      imQuaternion (star (h r) (vecPart (u p p (ψ r) (ψ r)))) := by
    filter_upwards [hU.mem_nhds hxU,
      hψc.preimage_mem_nhds (hpo.mem_nhds (hψx.symm ▸ hy))] with r hr hrp
    have hreg := (hpm (ψ r) hrp).1
    have hregi := isRegularPoint_of_mem (hUi hr)
    obtain ⟨q, hq⟩ := exists_lifts (c.bundle.isRotation p.1 i (ψ r) r hreg hregi (hch r hr))
    have hinv : c.bundle.transition p.1 i (ψ r) r = star (h r) := by
      rw [hhe r hr hregi.2]
      obtain ⟨q', hq'⟩ := exists_lifts (c.bundle.isRotation i p.1 r (ψ r) hregi hreg (hch r hr).symm)
      have hc := c.bundle.transition_comp i p.1 i r (ψ r) r hregi hreg hregi (hch r hr).symm
        (hch r hr)
      rw [c.bundle.transition_self i r hregi] at hc
      calc c.bundle.transition p.1 i (ψ r) r = c.bundle.transition p.1 i (ψ r) r *
            (c.bundle.transition i p.1 r (ψ r) * star (c.bundle.transition i p.1 r (ψ r))) := by
            rw [(lifts_star hq').2, mul_one]
        _ = _ := by rw [← mul_assoc, hc, one_mul]
    rw [autoQuat_eq hu (hUi hr) hp hrp (hch r hr) hq, ← hinv, re_add_imQuaternion_turn hq]
  refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ (hnear.mono fun r hr => hr.symm))
  have hu' : ContinuousAt (fun r => u p p (ψ r) (ψ r)) x :=
    ContinuousAt.comp (g := fun y => u p p y y)
      ((hu.2.2 p hp).continuousAt (hpo.mem_nhds (hψx.symm ▸ hy))) hψc
  have hh : ContinuousAt (fun r => star (h r)) x :=
    (starL' ℝ : End3 ≃L[ℝ] End3).continuous.continuousAt.comp
      (hhd.continuousOn.continuousAt (hU.mem_nhds hxU))
  exact (Quaternion.continuous_coe.continuousAt.comp
      (Quaternion.continuous_re.continuousAt.comp hu')).add
    (imQuaternionCLM.continuous.continuousAt.comp
      (hh.clm_apply (vecPartCLM.continuous.continuousAt.comp hu')))

/-! ### Extension across the curve -/

variable [IsManifold I ∞ M] [T2Space M] {θ : M → ℂ}

/-- In a flat gauge the quaternion is near each point, and off the curve, one constant. -/
theorem exists_autoQuat_gauge (hw : IsTransverseCurve I θ w)
    (hflat : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0) (hτ : c.IsIso c τ)
    (hu : IsAutoLift c τ u) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    ∃ B ∈ 𝓝 x, ∃ (g : Coord 3 → ℍ[ℝ]) (K : ℍ[ℝ]), IsOpen B ∧ B ⊆ A.domain i ∧
      IsFlatGauge c.form i B g ∧ ContDiff ℝ ∞ g ∧ B ⊆ closure (B ∩ offCurveDomain A w i) ∧
      (∀ y ∈ B ∩ offCurveDomain A w i, autoQuat c u i y = star (g y) * K * g y) ∧
      ∀ y ∈ B, LiftsRotation (star (g y) * K * g y) (τ i y) := by
  obtain ⟨r, hr, g, hsub, hg, hgc⟩ :=
    exists_flatGauge c.isConnection (hflat i) (univ_mem (f := 𝓝 x)) hx
  obtain ⟨B, hBo, hxB, hBW, hBpre, hBcl⟩ :
      ∃ B : Set (Coord 3), IsOpen B ∧ x ∈ B ∧ B ⊆ ball x r ∩ A.domain i ∧
        IsPreconnected (B \ A.chart i ⁻¹' w) ∧ B ⊆ closure (B \ A.chart i ⁻¹' w) := by
    by_cases hxw : A.chart i x ∈ w
    · exact exists_preconnected_diff hw hx hxw (ball_mem_nhds x hr)
    · obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds x hr)
        ((isOpen_offCurveDomain c i).mem_nhds ⟨hx, hxw⟩))
      have he : ball x ρ \ A.chart i ⁻¹' w = ball x ρ :=
        sdiff_eq_left.2 (Set.disjoint_left.2 fun y hy => (hρsub hy).2.2)
      exact ⟨ball x ρ, isOpen_ball, mem_ball_self hρ, fun y hy => ⟨(hρsub hy).1, (hρsub hy).2.1⟩,
        by rw [he]; exact (convex_ball x ρ).isPreconnected, by rw [he]; exact subset_closure⟩
  have hd : ∀ y ∈ ball x r, y ∈ A.domain i := fun y hy => (hsub hy).1
  have hrot : ∀ y ∈ A.domain i, IsRotation (τ i y) := hτ.1.2.1 i
  have hq : ∀ y ∈ ball x r, LiftsRotation (Classical.epsilon fun q => LiftsRotation q (τ i y))
      (τ i y) := fun y hy => Classical.epsilon_spec (exists_lifts (hrot y (hd y hy)))
  set q : Coord 3 → ℍ[ℝ] := fun y => Classical.epsilon fun q => LiftsRotation q (τ i y)
  have hconst := fun y (hy : y ∈ ball x r) (v : EuclideanSpace ℝ (Fin 3)) =>
    conj_transport_const c.isConnection (ψ := id) (h := τ i) hg hg isOpen_ball
      (convex_ball x r).isPreconnected
      (fun t ht => ⟨ht, ht, differentiableAt_id,
        ((hτ.1.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds (hd t ht))).differentiableAt (by simp)⟩)
      (fun t ht μ => by
        have h := covDeriv_auto hτ (hd t ht) μ
        rw [covDeriv, pderiv, add_eq_zero_iff_eq_neg, neg_sub] at h
        rw [h]
        congr 2
        have hj : ∀ ν, jacobian (id : Coord 3 → Coord 3) t ν μ = if ν = μ then 1 else 0 :=
          fun ν => by simp [jacobian]
        rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [hj, if_neg hν]; exact zero_smul ℝ (c.form i t ν))
          (fun h => absurd (Finset.mem_univ μ) h), hj, if_pos rfl]
        exact (one_smul ℝ (c.form i t μ)).symm)
      hq hy (mem_ball_self hr) v
  set K₀ := g x * q x * star (g x)
  have hsign : ∀ y ∈ ball x r, ∀ z, LiftsRotation z (τ i y) →
      g y * z * star (g y) = K₀ ∨ g y * z * star (g y) = -K₀ := by
    intro y hy z hz
    have hnz : ∀ {y z}, y ∈ ball x r → LiftsRotation z (τ i y) → ‖g y * z * star (g y)‖ = 1 :=
      fun hy hz => by rw [norm_mul, norm_mul, norm_star, (hg _ hy).1, hz.1, one_mul, one_mul]
    refine eq_or_neg_of_conj_eq (hnz hy hz) (hnz (mem_ball_self hr) (hq x (mem_ball_self hr)))
      fun v => ?_
    refine Eq.trans ?_ (hconst y hy v)
    rcases eq_or_neg_of_conj_eq hz.1 (hq y hy).1
      (fun v => (hz.2 v).symm.trans ((hq y hy).2 v)) with e | e <;> rw [e]
    · rfl
    · simp only [id_eq, neg_mul, mul_neg, star_neg, neg_neg]
  set Q : Coord 3 → ℍ[ℝ] := fun y => g y * autoQuat c u i y * star (g y)
  set D := B \ A.chart i ⁻¹' w
  have hDoff : ∀ y ∈ D, y ∈ offCurveDomain A w i := fun y hy => ⟨(hBW hy.1).2, hy.2⟩
  have hQc : ContinuousOn Q D :=
    ((hgc.continuous.continuousOn).mul ((continuousOn_autoQuat hu i).mono hDoff)).mul
      (continuous_star.comp hgc.continuous).continuousOn
  have hmaps : MapsTo Q D {K₀, -K₀} := fun y hy =>
    hsign y (hBW hy.1).1 _ (liftsRotation_autoQuat hτ hu (hDoff y hy))
  obtain ⟨y₀, hy₀⟩ : D.Nonempty := closure_nonempty_iff.1 ⟨x, hBcl hxB⟩
  have hQeq : ∀ y ∈ D, Q y = Q y₀ := fun y hy => hBpre.constant_of_mapsTo
    (T := ({K₀, -K₀} : Set ℍ[ℝ])) (Set.toFinite _).isDiscrete hQc hmaps hy hy₀
  refine ⟨B, hBo.mem_nhds hxB, g, Q y₀, hBo, fun y hy => (hBW hy).2,
    fun y hy => hg y (hBW hy).1, hgc, hBcl.trans (closure_mono
      (subset_inter sdiff_subset hDoff)), fun y hy => ?_, fun y hy => ?_⟩
  · have hgy := unit_mul_star (hg y (hBW hy.1).1).1
    rw [← hQeq y ⟨hy.1, hy.2.2⟩]
    simp only [Q, mul_assoc, hgy.2, mul_one]
    rw [← mul_assoc, hgy.2, one_mul]
  · have hqy := hq y (hBW hy).1
    have hgy := unit_mul_star (hg y (hBW hy).1).1
    have hback : star (g y) * (g y * q y * star (g y)) * g y = q y := by
      simp only [mul_assoc, hgy.2, mul_one]
      rw [← mul_assoc, hgy.2, one_mul]
    have hneg : LiftsRotation (-q y) (τ i y) :=
      ⟨by rw [norm_neg]; exact hqy.1, fun v => by
        rw [hqy.2, star_neg, mul_neg, neg_mul, neg_mul, neg_neg]⟩
    rcases hmaps hy₀ with e | e <;> rcases hsign y (hBW hy).1 _ hqy with e' | e'
    · rw [e, ← e', hback]; exact hqy
    · rw [e, ← neg_neg K₀, ← e', mul_neg, neg_mul, hback]; exact hneg
    · rw [show Q y₀ = -K₀ from e, ← e', mul_neg, neg_mul, hback]; exact hneg
    · rw [show Q y₀ = -K₀ from e, ← e', hback]; exact hqy

/-- **Automorphisms are trivial.**  On a connected compact manifold a flat connection marked by a
curve that crosses a regular fibre of a map to the circle an odd number of times has no
automorphism but the identity. -/
theorem isIso_self_eq_one [CompactSpace M] [PreconnectedSpace M] (hA : A.IsOriented)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ m, ‖θ m‖ = 1)
    (hreg : ∀ m, θ m = 1 → Manifold.angularForm I θ m ≠ 0) (hw : IsTransverseCurve I θ w)
    (hodd : Odd (w ∩ {m | θ m = 1}).ncard)
    (hflat : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0) (hτ : c.IsIso c τ)
    (i : A.Index) (x : Coord 3) (hx : x ∈ A.domain i) : τ i x = 1 := by
  classical
  obtain ⟨u, hu⟩ := exists_isAutoLift hτ
  set N : A.Index → Coord 3 → ℍ[ℝ] := fun i =>
    extendFrom (offCurveDomain A w i) (autoQuat c u i) with hN
  have hNloc : ∀ i, ∀ x ∈ A.domain i, ∃ B ∈ 𝓝 x, ∃ (g : Coord 3 → ℍ[ℝ]) (K : ℍ[ℝ]),
      IsOpen B ∧ B ⊆ A.domain i ∧ IsFlatGauge c.form i B g ∧ ContDiff ℝ ∞ g ∧
      B ⊆ closure (B ∩ offCurveDomain A w i) ∧
      ∀ y ∈ B, N i y = star (g y) * K * g y ∧ LiftsRotation (N i y) (τ i y) := by
    intro i x hx
    obtain ⟨B, hB, g, K, hBo, hBd, hg, hgc, hcl, hval, hlift⟩ :=
      exists_autoQuat_gauge hw hflat hτ hu hx
    refine ⟨B, hB, g, K, hBo, hBd, hg, hgc, hcl, fun y hy => ?_⟩
    have he : N i y = star (g y) * K * g y := by
      refine extendFrom_eq (closure_mono inter_subset_right (hcl hy)) ?_
      have hc : Continuous fun z => star (g z) * K * g z :=
        ((continuous_star.comp hgc.continuous).mul continuous_const).mul hgc.continuous
      refine ((hc.tendsto y).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hBo.mem_nhds hy), self_mem_nhdsWithin] with z hzB hzD
      exact (hval z ⟨hzB, hzD⟩).symm
    exact ⟨he, he ▸ hlift y hy⟩
  set a : FrameZeroForm A := fun i x => if x ∈ A.domain i then skewOf (N i x) else 0 with ha
  have haB : ∀ {i} {B : Set (Coord 3)}, IsOpen B → B ⊆ A.domain i → ∀ y ∈ B,
      a i =ᶠ[𝓝 y] fun z => skewOf (N i z) := fun {i B} hBo hBd y hy =>
    Filter.eventually_of_mem (hBo.mem_nhds hy) fun z hz => if_pos (hBd hz)
  have hsm : ∀ i, ContDiffOn ℝ ∞ (a i) (A.domain i) := fun i y hy => by
    obtain ⟨B, hB, g, K, hBo, hBd, -, hgc, -, hBv⟩ := hNloc i y hy
    have hd : ContDiff ℝ ∞ fun z => skewOf (star (g z) * K * g z) :=
      skewOf.contDiff.comp ((((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp hgc).mul
        contDiff_const).mul hgc)
    refine (hd.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hB] with z hz
    rw [ha]
    simp only [if_pos (hBd hz), (hBv z hz).1]
  have hNoff : ∀ i, ∀ y ∈ offCurveDomain A w i, N i y = autoQuat c u i y := fun i y hy =>
    extendFrom_eq (subset_closure hy) (continuousOn_autoQuat hu i y hy)
  have hzero : c.bundle.IsZeroForm a := by
    refine ⟨hsm, fun i y hy => if_neg hy, fun i y => ?_, fun i j U ψ hl r hr hfree => ?_⟩
    · by_cases hy : y ∈ A.domain i
      · simp only [ha, if_pos hy]; exact star_skewOf _
      · simp only [ha, if_neg hy]
        exact (star_zero End3).trans neg_zero.symm
    · obtain ⟨h, hhd, hhe⟩ := c.bundle.exists_extension i j U ψ hl
      have hψc : ContinuousOn ψ U := hl.2.2.2.1.continuousOn
      have hL : ContinuousOn (fun t => a j (ψ t) * h t) U :=
        ((hsm j).continuousOn.comp hψc hl.2.2.1).mul hhd.continuousOn
      have hR : ContinuousOn (fun t => h t * a i t) U :=
        hhd.continuousOn.mul ((hsm i).continuousOn.mono hl.2.1)
      have hagree : EqOn (fun t => a j (ψ t) * h t) (fun t => h t * a i t)
          (U ∩ offCurveDomain A w i) := by
        rintro t ⟨htU, htD⟩
        have hty : ψ t ∈ A.domain j := hl.2.2.1 htU
        have hte : A.chart i t = A.chart j (ψ t) := (hl.2.2.2.2 t htU).symm
        have htf := (isRegularPoint_of_mem (hl.2.1 htU)).2
        have htD' : ψ t ∈ offCurveDomain A w j := ⟨hty, fun h' => htD.2 (show A.chart i t ∈ w from hte.symm ▸ (show A.chart j (ψ t) ∈ w from h'))⟩
        obtain ⟨q, hq⟩ := exists_lifts (c.bundle.isRotation i j t (ψ t)
          (isRegularPoint_of_mem (hl.2.1 htU)) (isRegularPoint_of_mem hty) hte)
        simp only [ha, if_pos hty, if_pos (hl.2.1 htU), hNoff j _ htD', hNoff i _ htD,
          autoQuat_change hu htD hty hte hq, hhe t htU htf]
        exact skewOf_conj hq
      have hdense : U ⊆ closure (U ∩ offCurveDomain A w i) := by
        have h1 : U ⊆ closure (offCurveDomain A w i) := fun t ht => by
          obtain ⟨B, hB, -, -, -, -, -, -, hcl, -⟩ := hNloc i t (hl.2.1 ht)
          exact closure_mono inter_subset_right (hcl (mem_of_mem_nhds hB))
        exact fun t ht => hl.1.inter_closure ⟨ht, h1 ht⟩
      have he := (hagree.of_subset_closure hL hR inter_subset_left hdense) hr
      simp only [← hhe r hr hfree]
      exact he
  have hpar : ∀ i, ∀ y ∈ A.domain i, ∀ μ, covDeriv c.form a i y μ = 0 := by
    intro i y hy μ
    obtain ⟨B, hB, g, K, hBo, hBd, hg, hgc, -, hBv⟩ := hNloc i y hy
    have hyB := mem_of_mem_nhds hB
    set z := star (g y) * K * g y
    set b := spinValue (c.form i y μ)
    have hd : HasFDerivAt (fun t => spinCLM (a i t))
        ((imQuaternionCLM.comp vecPartCLM).comp (fderiv ℝ (fun t => star (g t) * K * g t) y)) y := by
      have hc : ContDiff ℝ ∞ fun t => star (g t) * K * g t :=
        (((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp hgc).mul contDiff_const).mul hgc
      have h1 := (imQuaternionCLM.comp vecPartCLM).hasFDerivAt.comp y
        (hc.differentiable (by simp) y).hasFDerivAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hB, haB hBo hBd y hyB] with t ht hta
      rw [hta, spinCLM_apply, (hBv t ht).1, spinValue_skewOf]
      rfl
    have hzd := ((hg y hyB).2.star.mul_const' K).mul' (hg y hyB).2
    have hz : fderiv ℝ (fun t => star (g t) * K * g t) y (EuclideanSpace.single μ 1) =
        -(b * z - z * b) := by
      rw [HasFDerivAt.fderiv (f := fun t => star (g t) * K * g t) hzd]
      have hb : spinForm c.form i y (EuclideanSpace.single μ 1) = b := by
        simp [spinForm_apply, b]
      have hsb : star b = -b := hb ▸ star_spinForm c.form i y _
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe, starL'_apply, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, star_mul, hb, hsb, z]
      noncomm_ring
    have hpd : spinValue (pderiv μ (a i) y) = -(b * z - z * b) := by
      have had : DifferentiableAt ℝ (a i) y :=
        ((hsm i).contDiffAt ((A.isOpen_domain i).mem_nhds hy)).differentiableAt (by simp)
      have h2 := (spinCLM.hasFDerivAt.comp y had.hasFDerivAt).unique hd
      have h3 := ContinuousLinearMap.ext_iff.1 h2 (EuclideanSpace.single μ 1)
      rw [pderiv, ← spinCLM_apply]
      refine h3.trans ?_
      show imQuaternion (vecPart (fderiv ℝ (fun t => star (g t) * K * g t) y _)) = _
      rw [hz, imQuaternion_vecPart (by
        rw [Quaternion.re_neg, re_commutator, neg_zero])]
    have hsa : spinValue (a i y) = imQuaternion (vecPart z) := by
      simp only [ha, if_pos hy, (hBv y hyB).1, spinValue_skewOf, z]
    have hska : star (a i y) = -a i y := hzero.2.2.1 i y
    have hskB := c.isConnection.2.2.1 i y μ
    refine spinValue_eq_zero ?_ ?_
    · have hp : star (pderiv μ (a i) y) = -pderiv μ (a i) y := by
        have had : DifferentiableAt ℝ (a i) y :=
          ((hsm i).contDiffAt ((A.isOpen_domain i).mem_nhds hy)).differentiableAt (by simp)
        have h1 := (starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt.comp y had.hasFDerivAt
        have h2 : HasFDerivAt (fun t => (starL' ℝ : End3 ≃L[ℝ] End3) (a i t))
            (-fderiv ℝ (a i) y) y :=
          had.hasFDerivAt.fun_neg.congr_of_eventuallyEq
            (Eventually.of_forall fun t => hzero.2.2.1 i t)
        exact ContinuousLinearMap.ext_iff.1 (h1.unique h2) (EuclideanSpace.single μ 1)
      have hcomb : ∀ P Q R : End3, star P = -P → star Q = -Q → star R = -R →
          star (P + (Q * R - R * Q)) = -(P + (Q * R - R * Q)) := fun P Q R hP hQ hR => by
        refine ((star_add P (Q * R - R * Q)).trans (congrArg (star P + ·)
          ((star_sub (Q * R) (R * Q)).trans
            (congrArg₂ (· - ·) (star_mul Q R) (star_mul R Q))))).trans ?_
        simp only [hP, hQ, hR]
        exact neg_add_commutator P Q R
      exact hcomb _ _ _ hp hskB hska
    · have hzc : b * imQuaternion (vecPart z) - imQuaternion (vecPart z) * b = b * z - z * b := by
        have e : z = (z.re : ℍ[ℝ]) + imQuaternion (vecPart z) := by
          ext <;> simp [im_re, im_imI, im_imJ, im_imK, vecPart]
        conv_rhs => rw [e, mul_add, add_mul, ← (Quaternion.coe_commute z.re b).eq]
        abel
      rw [covDeriv, ← spinCLM_apply, map_add, spinCLM_apply, spinCLM_apply, hpd,
        spin_bracket hskB hska, hsa, hzc, neg_add_cancel]
  have h0 : a = 0 := FlatSection.eq_zero_of_odd (⟨a, hzero, hpar, hflat⟩ : FlatSection c)
    hA hθ hθ1 hreg hw hodd
  obtain ⟨B, hB, g, K, hBo, hBd, -, -, -, hBv⟩ := hNloc i x hx
  obtain ⟨-, hlift⟩ := hBv x (mem_of_mem_nhds hB)
  have hsk : skewOf (N i x) = 0 := by
    have e : a i x = 0 := by rw [h0]; rfl
    simpa only [ha, if_pos hx] using e
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  have hcomm : N i x * imQuaternion v - imQuaternion v * N i x = 0 := by
    rw [← imQuaternion_skewOf, hsk]
    ext <;> simp [im_re, im_imI, im_imJ, im_imK]
  rw [hlift.2, sub_eq_zero.1 hcomm, mul_assoc, (unit_mul_star hlift.1).1, mul_one]
  rfl

end GaugeAnalysis
