/-
Connections of glued bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Defect
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Isomorphism.Basic

/-!
# Connections of glued bundles

Let a bundle over a four-orbifold be glued from two copies of another bundle by a section of norm
one.  Its connections are the pairs of connections over the two open sets which this section
transforms to each other.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_eq`: connections are carried back by
  a map of bundles over an open set.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.add_shift_eq`: two maps of bundles which
  differ by the conjugation with a section.
* `FurtherProofs.Orbifold.QuaternionBundle.IsGlued.exists_isConnection`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsGlued.exists_pair`: **connections of the glued
  bundle**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsGlued.shift_eq_zero`: they are those of the given
  bundle where both bundles are the same.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {O O' : Set M} {v : M → ℍ[ℝ]} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b b' : M → FormSpace} {x : M}

omit [I.Boundaryless] in
/-- Covariant derivatives of conjugated sections. -/
private theorem deriv_conj (hv : F.IsSmoothAt v x) (h0 : v x ≠ 0) {φ : M → ℍ[ℝ]}
    (hφ : F.IsDiffAt φ x) (A : M → FormSpace) (i : Fin 4) :
    v x * F.deriv i (fun y => (v y)⁻¹ * φ y * v y) x * (v x)⁻¹ =
      F.deriv i φ x + ⁅A x i - v x * F.gaugeTransform v A x i * (v x)⁻¹, φ x⁆ := by
  have h1 := (isSmoothAt_inv hv h0).isDiffAt
  rw [deriv_mul (isDiffAt_mul h1 hφ) hv.isDiffAt, deriv_mul h1 hφ, deriv_inv hv h0,
    gaugeTransform_apply, Ring.lie_def]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_inv_cancel_left₀ h0,
    mul_inv_cancel₀ h0, mul_one, mul_neg, neg_mul]
  abel

variable {A A' : M → FormSpace}

section Map

variable {hO : IsOpen O} (h : F'.IsBundleMap F (.ofSet O hO) U (fun _ => 1) b)
include h

/-- The curvature of a connection which is carried to another bundle. -/
theorem IsBundleMap.curvature_eq_apply (hx : x ∈ O) (hA : F.forms.IsDiffAt A x) (i j : Fin 4) :
    F'.curvature (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A y) + b y) i j x =
      (U x).symm (F.curvature A i j x) :=
  (h.curvature_eq (fun _ _ => one_mem _) hx hA i j).trans
    (congrArg (U x).symm (by simp [Matrix.one_apply]))

/-- **Connections are carried back** by maps of bundles over an open set. -/
theorem IsBundleMap.exists_eq {B : M → FormSpace} (hB : F'.IsConnection B) : ∃ A : M → FormSpace,
    (∀ x, B x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) ∧
      (∀ x ∈ O, F.forms.IsSmoothAt A x ∧ ∀ i, (A x i).re = 0) ∧
      ∀ x ∈ O, ∀ i j, F'.curvature B i j x = (U x).symm (F.curvature A i j x) := by
  have h1 : B = fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (B x - b x)) + b x := funext fun x => PiLp.ext fun i => by
    rw [PiLp.add_apply, formMap_one_apply, formMap_one_apply]
    simp
  have h2 (x : M) (hx : x ∈ O) : F.forms.IsSmoothAt
      (fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (B x - b x)) x := by
    have h3 := h.symm h.isPositive
    have h4 := (h3.isSmoothAt_form hx (hB.1.isSmoothAt x)).add (h3.isSmoothAt_shift hx)
    simp only [inv_one] at h4
    exact h4.congr_of_eventuallyEq (.of_forall fun y => (map_sub _ _ _).trans (sub_eq_add_neg _ _))
  refine ⟨_, fun x => congrFun h1 x, fun x hx => ⟨h2 x hx, fun i => ?_⟩, fun x hx i j => ?_⟩
  · rw [formMap_one_apply, InstantonKnot.re_apply_of_map_mul (h.map_mul x), PiLp.sub_apply,
      Quaternion.re_sub, hB.2, h.re_eq_zero, sub_zero]
  · conv_lhs => rw [h1]
    exact h.curvature_eq_apply hx (h2 x hx).isDiffAt i j

end Map

variable [T2Space M]

section Maps

variable {hO : IsOpen O} {hO' : IsOpen O'}
  (h : F'.IsBundleMap F (.ofSet O hO) (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1) b)
  (h' : F'.IsBundleMap F (.ofSet O' hO') U (fun _ => 1) b')
  (hv : ∀ y ∈ O ∩ O', F.IsSmoothAt v y ∧ ‖v y‖ = 1)
  (hU : ∀ y ∈ O ∩ O', ∀ q, U y q = (v y)⁻¹ * q * v y) (hx : x ∈ O ∩ O')
include h h' hv hU hx

/-- The zero form and its transform at the regular points. -/
private theorem shift_eq_of_regular (hr : lift x ∈ (regular : Set (Cover I M))) :
    b x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.gaugeTransform v 0 x) + b' x := by
  have h0 {y : M} (hy : y ∈ O ∩ O') : v y ≠ 0 := norm_ne_zero_iff.1 (by simp [(hv y hy).2])
  have hU' {y : M} (hy : y ∈ O ∩ O') (q : ℍ[ℝ]) : (U y).symm q = v y * q * (v y)⁻¹ :=
    (U y).symm_apply_eq.2 (by simp [hU y hy, mul_assoc, h0 hy])
  refine PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun p => ?_)
  · have h1 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
      (U x).injective (by simp [h'.map_mul])
    have h2 := isConnection_zero.isSmoothAt_gaugeTransform
      (eventually_of_mem ((hO.inter hO').mem_nhds hx) hv)
    rw [Quaternion.re_sub, PiLp.add_apply, Quaternion.re_add, formMap_one_apply,
      InstantonKnot.re_apply_of_map_mul h1, h2.2, h.re_eq_zero, h'.re_eq_zero, add_zero, sub_zero]
  obtain ⟨φ, hφ, h3⟩ := F.exists_read_eventuallyEq hr (T.cover.mem_source_index _)
    (F.cover.turn (T.cover.index (lift x)) (lift x) p)
  have h4 : φ x = p := by
    have h5 := (F.cover.turn _ _).injective h3.self_of_nhds
    rwa [Function.comp_apply, proj_lift] at h5
  have h5 := (hφ.isSmoothAt x).isDiffAt
  have h6 := h.deriv_comp i hx.1 h5
  have h7 := h'.deriv_comp i hx.2 (φ := fun y => (v y)⁻¹ * φ y * v y)
    (isDiffAt_mul (isDiffAt_mul (isSmoothAt_inv (hv x hx).1 (h0 hx)).isDiffAt h5)
      (hv x hx).1.isDiffAt)
  have h8 : (fun y => (U y).symm ((v y)⁻¹ * φ y * v y)) =ᶠ[𝓝 x] φ := by
    filter_upwards [(hO.inter hO').mem_nhds hx] with y hy
    rw [hU' hy]
    simp [mul_assoc, h0 hy]
  have h9 (a : Fin 4 → ℍ[ℝ]) : ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) i l • a l = a i := by
    simp [Matrix.one_apply]
  have h10 : F.deriv i φ x - ⁅b x i, p⁆ =
      F.deriv i φ x + ⁅(0 : M → FormSpace) x i - (U x).symm (F.gaugeTransform v 0 x i), p⁆ -
        ⁅b' x i, p⁆ := by
    rw [hU' hx, ← h4, ← deriv_conj (hv x hx).1 (h0 hx) h5, ← hU' hx]
    refine (Eq.trans ?_ h6.symm).trans
      ((MetricBundle.deriv_congr_of_eventuallyEq h8 i).symm.trans (h7.trans ?_))
    · rw [h9]
      rfl
    · rw [h9]
      exact congrArg (fun q => _ - ⁅b' x i, q⁆) h8.self_of_nhds
  rw [PiLp.add_apply, formMap_one_apply]
  simp only [Ring.lie_def, sub_mul, mul_sub, add_mul, mul_add, Pi.zero_apply, PiLp.zero_apply,
    zero_mul, mul_zero] at h10 ⊢
  linear_combination (norm := abel) -h10

/-- **A connection and its transform** are carried to the same connection by two maps of bundles
which differ by the conjugation. -/
theorem IsBundleMap.add_shift_eq (A : M → FormSpace) :
    A x + b x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.gaugeTransform v A x) + b' x := by
  let q (x : M) : FormSpace :=
    formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.gaugeTransform v 0 x) + b' x
  have hq : F'.forms.IsSmoothAt q x := (h'.isSmoothAt_form hx.2
    (isConnection_zero.isSmoothAt_gaugeTransform
      (eventually_of_mem ((hO.inter hO').mem_nhds hx) hv)).1).add (h'.isSmoothAt_shift hx.2)
  have h1 : b x = q x := by
    have h3 := eq_of_eventually_regular (h.isSmoothAt_shift hx.1).continuousAt hq.continuousAt ?_
    · have h4 := (F'.forms.cover.turn _ _).injective h3
      rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h4
    · filter_upwards [((hO.inter hO').preimage continuous_proj).mem_nhds
        (show proj (lift x) ∈ O ∩ O' by rwa [proj_lift])] with y hy hr
      have h5 : b (proj y) = q (proj y) :=
        shift_eq_of_regular h h' hv hU hy (lift_mem_regular_iff.2 hr)
      exact congrArg (F'.forms.cover.turn _ y) h5
  have h2 (p : ℍ[ℝ]) : (U x).symm ((v x)⁻¹ * p * v x) = p :=
    (U x).symm_apply_eq.2 (hU x hx p).symm
  ext i : 1
  rw [h1]
  show A x i + (formMap 1 _ (F.gaugeTransform v 0 x) i + b' x i) =
    formMap 1 _ (F.gaugeTransform v A x) i + b' x i
  rw [formMap_one_apply, formMap_one_apply, gaugeTransform_apply, gaugeTransform_apply, map_add,
    map_add, h2, h2, Pi.zero_apply, PiLp.zero_apply, zero_add, add_assoc]

end Maps

variable (h : F'.IsGlued F O O' v U b b')
include h

/-- **Connections over the two parts** which correspond to each other. -/
theorem IsGlued.exists_isConnection (hv : ∀ x ∈ O ∩ O', F.IsSmoothAt v x ∧ ‖v x‖ = 1)
    (hA : ∀ x ∈ O, F.forms.IsSmoothAt A x ∧ ∀ i, (A x i).re = 0)
    (hA' : ∀ x ∈ O', F.forms.IsSmoothAt A' x ∧ ∀ i, (A' x i).re = 0)
    (hAA' : ∀ x ∈ O ∩ O', A' x = F.gaugeTransform v A x) :
    ∃ B, F'.IsConnection B ∧ (∀ x ∈ O, B x = A x + b x) ∧
      (∀ x ∈ O, ∀ i j, F'.curvature B i j x = F.curvature A i j x) ∧
      ∀ x ∈ O', ∀ i j, F'.curvature B i j x = (U x).symm (F.curvature A' i j x) := by
  classical
  let p (x : M) : FormSpace := A x + b x
  let q (x : M) : FormSpace := formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A' x) + b' x
  have h0 : p = fun x => formMap 1 ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (A x) + b x := funext fun x => congrArg (· + b x)
    (PiLp.ext fun i => (formMap_one_apply (.refl ℝ ℍ[ℝ]) (A x) i).symm)
  have hp {x : M} (hx : x ∈ O) : F'.forms.IsSmoothAt p x := h0 ▸
    (h.isBundleMap.isSmoothAt_form hx (hA x hx).1).add (h.isBundleMap.isSmoothAt_shift hx)
  have hq {x : M} (hx : x ∈ O') : F'.forms.IsSmoothAt q x :=
    (h.isBundleMap'.isSmoothAt_form hx (hA' x hx).1).add (h.isBundleMap'.isSmoothAt_shift hx)
  have hpq {x : M} (hx : x ∈ O ∩ O') : p x = q x :=
    (h.isBundleMap.add_shift_eq h.isBundleMap' hv (fun y hy q => h.apply_eq q hy.1 hy.2) hx A).trans
      (by rw [← hAA' x hx])
  let B (x : M) : FormSpace := if x ∈ O then p x else q x
  have hB {x : M} (hx : x ∈ O) : B =ᶠ[𝓝 x] p :=
    eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy => if_pos hy
  have hB' {x : M} (hx : x ∈ O') : B =ᶠ[𝓝 x] q :=
    eventually_of_mem (h.isOpen'.mem_nhds hx) fun y hy => by
      by_cases hyO : y ∈ O
      · exact (if_pos hyO).trans (hpq ⟨hyO, hy⟩)
      · exact if_neg hyO
  have hx (x : M) : x ∈ O ∨ x ∈ O' := h.union_eq.ge (mem_univ x)
  refine ⟨B, ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩,
    fun x hx => (hB hx).self_of_nhds, fun x hx i j => ?_, fun x hx i j => ?_⟩
  · exact (hx x).elim (fun hx => (hp hx).congr_of_eventuallyEq (hB hx))
      fun hx => (hq hx).congr_of_eventuallyEq (hB' hx)
  · obtain hx | hx := hx x
    · rw [(hB hx).self_of_nhds]
      exact (congrArg₂ (· + ·) ((hA x hx).2 i) (h.isBundleMap.re_eq_zero x i)).trans (add_zero 0)
    · have h3 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
        (U x).injective (by simp [h.isBundleMap'.map_mul])
      rw [(hB' hx).self_of_nhds, PiLp.add_apply, Quaternion.re_add, formMap_one_apply,
        InstantonKnot.re_apply_of_map_mul h3, (hA' x hx).2, h.isBundleMap'.re_eq_zero, add_zero]
  · rw [curvature_congr (hB hx), h0]
    exact h.isBundleMap.curvature_eq_apply hx (hA x hx).1.isDiffAt i j
  · rw [curvature_congr (hB' hx)]
    exact h.isBundleMap'.curvature_eq_apply hx (hA' x hx).1.isDiffAt i j

/-- **Connections of the glued bundle** are pairs of connections over the two parts. -/
theorem IsGlued.exists_pair (hv : ∀ x ∈ O ∩ O', F.IsSmoothAt v x ∧ ‖v x‖ = 1) {B : M → FormSpace}
    (hB : F'.IsConnection B) : ∃ A A' : M → FormSpace,
      (∀ x ∈ O, F.forms.IsSmoothAt A x ∧ ∀ i, (A x i).re = 0) ∧
      (∀ x ∈ O', F.forms.IsSmoothAt A' x ∧ ∀ i, (A' x i).re = 0) ∧
      (∀ x ∈ O ∩ O', A' x = F.gaugeTransform v A x) ∧ (∀ x, B x = A x + b x) ∧
      (∀ x ∈ O, ∀ i j, F'.curvature B i j x = F.curvature A i j x) ∧
      ∀ x ∈ O', ∀ i j, F'.curvature B i j x = (U x).symm (F.curvature A' i j x) := by
  obtain ⟨A, h1, h2, h3⟩ := h.isBundleMap.exists_eq hB
  obtain ⟨A', h4, h5, h6⟩ := h.isBundleMap'.exists_eq hB
  have h7 (x : M) : B x = A x + b x := (h1 x).trans (congrArg (· + b x)
    (PiLp.ext fun i => formMap_one_apply (.refl ℝ ℍ[ℝ]) (A x) i))
  refine ⟨A, A', h2, h5, fun x hx => PiLp.ext fun i => (U x).symm.injective ?_, h7, h3, h6⟩
  have h8 := (h4 x).symm.trans ((h7 x).trans (h.isBundleMap.add_shift_eq h.isBundleMap' hv
    (fun y hy q => h.apply_eq q hy.1 hy.2) hx A))
  rw [← formMap_one_apply, ← formMap_one_apply, add_right_cancel h8]

/-- Where the two bundles are identified, the connections over `O` are those of both. -/
theorem IsGlued.shift_eq_zero {C : Set M} (hF : F'.IsRelative F C) (hx : x ∈ O ∩ C) : b x = 0 := by
  obtain ⟨K, hK, -, hKC, hF⟩ := hF.exists_isIdentification
  have h1 := h.isBundleMap.add_shift_eq (isBundleMap_of_isIdentification hF) (v := 1)
    (fun y _ => ⟨isSmooth_one.isSmoothAt y, norm_one⟩) (fun y _ q => by simp)
    ⟨hx.1, fun h => disjoint_left.1 hKC h hx.2⟩ 0
  rw [gaugeTransform_one] at h1
  simpa using h1

end FurtherProofs.Orbifold.QuaternionBundle
