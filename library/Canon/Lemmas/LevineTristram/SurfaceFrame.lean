/-
Forms on the tangent planes of an oriented surface in `ℝ³ × ℝ`.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.LevineTristram.NormalRotation
import Canon.Lemmas.LevineTristram.SpaceTime
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Forms on an oriented surface in `ℝ³ × ℝ`

An orientation of a surface embedded in `ℝ³ × ℝ` gives two linear forms at each point, whose
exterior product has one sign along every connected parametrized piece of the surface.

## Main results

* `Knot.wedge_surfaceFrame_pos_or_neg`: the exterior product along a connected piece.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology Module
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- A reference orientation of the model plane. -/
def modelPlaneOrientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ
    (EuclideanSpace ℝ (Fin 2)))) :=
  (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation

/-- The exterior product after a linear change of the two vectors. -/
theorem wedge_linear_change (ab : (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ)) (u w : SpaceTime)
    (p q r s : ℝ) :
    wedge ab (p • u + q • w) (r • u + s • w) = (p * s - q * r) * wedge ab u w := by
  simp only [wedge, map_add, map_smul, smul_eq_mul]
  ring

variable {F : Set SpaceTime} [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The images of the two coordinate vectors of the chart at a point of a surface in `ℝ³ × ℝ`. -/
def surfaceTangent (x : F) (i : Fin 2) : SpaceTime :=
  (mfderiv (𝓡∂ 2) 𝓘(ℝ, SpaceTime) (Subtype.val : F → SpaceTime) x : (EuclideanSpace ℝ
      (Fin 2)) →L[ℝ] SpaceTime) (EuclideanSpace.single i (1 : ℝ))

/-- The forms of the tangent plane at a point of an oriented surface, with a sign. -/
def surfaceFrame (o : Manifold.Orientation (𝓡∂ 2) F) (c : ℝ) (x : F) :
    (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ) :=
  ((c * o.sign modelPlaneOrientation x) • sqForm (surfaceTangent x 0),
    sqForm (surfaceTangent x 1))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of the inclusion on a vector of the model plane. -/
theorem mfderiv_val_eq (x : F) (u : (EuclideanSpace ℝ (Fin 2))) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, SpaceTime) (Subtype.val : F → SpaceTime) x : (EuclideanSpace ℝ
        (Fin 2)) →L[ℝ] SpaceTime) u =
      u 0 • surfaceTangent x 0 + u 1 • surfaceTangent x 1 := by
  have hu : u = u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  let D : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] SpaceTime := mfderiv (𝓡∂ 2) 𝓘(ℝ, SpaceTime)
      (Subtype.val : F → SpaceTime) x
  show D u = u 0 • D (EuclideanSpace.single 0 1) + u 1 • D (EuclideanSpace.single 1 1)
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul]

/-- **The frame along a connected piece**: along a connected parametrized piece of an oriented
surface the exterior product of the frame has one sign. -/
theorem wedge_surfaceFrame_pos_or_neg
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → SpaceTime))
    (hinj : ∀ x : F, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, SpaceTime)
        (Subtype.val : F → SpaceTime) x))
    (o : Manifold.Orientation (𝓡∂ 2) F) {c : ℝ} (hc : c ≠ 0) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hconn : IsPreconnected V) {ψ : ℝ × ℝ → SpaceTime} (hψ : ContDiffOn ℝ ∞ ψ V)
    (hmem : ∀ v ∈ V, ψ v ∈ F) (hd : ∀ v ∈ V, Function.Injective (fderiv ℝ ψ v)) :
    (∀ v (hv : v ∈ V), 0 < wedge (surfaceFrame o c ⟨ψ v, hmem v hv⟩)
      (fderiv ℝ ψ v (1, 0)) (fderiv ℝ ψ v (0, 1))) ∨
    ∀ v (hv : v ∈ V), wedge (surfaceFrame o c ⟨ψ v, hmem v hv⟩)
      (fderiv ℝ ψ v (1, 0)) (fderiv ℝ ψ v (0, 1)) < 0 := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₁, hv₁⟩
  · exact Or.inl fun v hv => absurd hv (notMem_empty v)
  let L : (EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ := (EuclideanSpace.equiv (Fin 2) ℝ).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hL : ∀ u : (EuclideanSpace ℝ (Fin 2)), L u = (u 0, u 1) := fun u => rfl
  let f : (EuclideanSpace ℝ (Fin 2)) → F := fun u => if h : L u ∈ V then ⟨ψ (L u), hmem _ h⟩ else
      ⟨ψ v₁, hmem v₁ hv₁⟩
  set W : Set (EuclideanSpace ℝ (Fin 2)) := L ⁻¹' V with hW
  have hWo : IsOpen W := hV.preimage L.continuous
  have hWc : IsPreconnected W :=
    (L.toHomeomorph.isPreconnected_preimage).2 hconn
  have hval : ∀ u ∈ W, (Subtype.val ∘ f) =ᶠ[𝓝 u] ψ ∘ L := fun u hu =>
    eventually_of_mem (hWo.mem_nhds hu) fun w hw => by simp [f, show L w ∈ V from hw]
  have hsm : ∀ u ∈ W, ContDiffAt ℝ ∞ (ψ ∘ L) u := fun u hu =>
    (hψ.contDiffAt (hV.mem_nhds hu)).comp u L.contDiff.contDiffAt
  have hf : ∀ u ∈ W, ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ f u := fun u hu =>
    hsd.lift (𝓡 2) f u ((hsm u hu).contMDiffAt.congr_of_eventuallyEq (hval u hu))
  let M : (EuclideanSpace ℝ (Fin 2)) → ((EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ
      (Fin 2))) := fun u => mfderiv (𝓡 2) (𝓡∂ 2) f u
  -- the partial derivatives through the chart
  have hcomp : ∀ u ∈ W, ∀ w : (EuclideanSpace ℝ (Fin 2)), fderiv ℝ ψ (L u) (L w) =
      M u w 0 • surfaceTangent (f u) 0 + M u w 1 • surfaceTangent (f u) 1 := by
    intro u hu w
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, SpaceTime) (Subtype.val ∘ f) u = fderiv ℝ (ψ ∘ L) u := by
      rw [(hval u hu).mfderiv_eq]
      exact mfderiv_eq_fderiv
    have h2 : fderiv ℝ (ψ ∘ L) u = (fderiv ℝ ψ (L u)).comp (L : (EuclideanSpace ℝ
        (Fin 2)) →L[ℝ] ℝ × ℝ) :=
      L.comp_right_fderiv
    rw [mfderiv_comp u ((hsd.contMDiff (f u)).mdifferentiableAt (by simp))
      ((hf u hu).mdifferentiableAt (by simp)), h2] at h1
    have h3 := DFunLike.congr_fun h1 w
    refine h3.symm.trans ?_
    exact mfderiv_val_eq (f u) (M u w)
  have hbij : ∀ u ∈ W, Function.Bijective (M u) := by
    intro u hu
    have hi : Function.Injective (M u) := fun a b h => by
      apply L.injective
      apply hd (L u) hu
      rw [hcomp u hu a, hcomp u hu b, h]
    exact ⟨hi, LinearMap.injective_iff_surjective.1
      (show Function.Injective (M u : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ
          (Fin 2))) from hi)⟩
  let w₀ := Manifold.Orientation.ofModel (𝓡 2) modelPlaneOrientation
  -- the value of the exterior product
  have hdet : ∀ u, LinearMap.det (M u : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ
      (Fin 2))) =
      M u (EuclideanSpace.single 0 1) 0 * M u (EuclideanSpace.single 1 1) 1 -
        M u (EuclideanSpace.single 1 1) 0 * M u (EuclideanSpace.single 0 1) 1 := fun u => by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have hvalue : ∀ u (hu : u ∈ W), wedge (surfaceFrame o c ⟨ψ (L u), hmem _ hu⟩)
      (fderiv ℝ ψ (L u) (1, 0)) (fderiv ℝ ψ (L u) (0, 1)) =
      c * (o.sign modelPlaneOrientation (f u) * LinearMap.det (M u : (EuclideanSpace ℝ
          (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)))) *
        areaSq (surfaceTangent (f u) 0) (surfaceTangent (f u) 1) := by
    intro u hu
    have hx : (⟨ψ (L u), hmem _ hu⟩ : F) = f u := by simp [f, show L u ∈ V from hu]
    have e0 : ((1 : ℝ), (0 : ℝ)) = L (EuclideanSpace.single 0 1) := by simp [hL]
    have e1 : ((0 : ℝ), (1 : ℝ)) = L (EuclideanSpace.single 1 1) := by simp [hL]
    rw [hx, e0, e1, hcomp u hu, hcomp u hu, wedge_linear_change, surfaceFrame, hdet]
    simp only [wedge, smul_apply, smul_eq_mul, areaSq_eq, sqForm_comm (surfaceTangent (f u) 1)
      (surfaceTangent (f u) 0)]
    ring
  have harea : ∀ x : F, 0 < areaSq (surfaceTangent x 0) (surfaceTangent x 1) := fun x =>
    areaSq_pos fun a b h => by
      have h' : (mfderiv (𝓡∂ 2) 𝓘(ℝ, SpaceTime) (Subtype.val : F → SpaceTime) x : (EuclideanSpace ℝ
          (Fin 2)) →L[ℝ] SpaceTime) !₂[a, b] = 0 := by
        rw [mfderiv_val_eq]
        show (!₂[a, b] : (EuclideanSpace ℝ (Fin 2))) 0 • surfaceTangent x 0 + (!₂[a, b] :
            (EuclideanSpace ℝ (Fin 2))) 1 • surfaceTangent x 1 = (0 : SpaceTime)
        simpa using h
      have h0 : (!₂[a, b] : (EuclideanSpace ℝ (Fin 2))) = 0 := hinj x (h'.trans (map_zero _).symm)
      exact ⟨by simpa using congrArg (fun z : (EuclideanSpace ℝ (Fin 2)) => z 0) h0,
        by simpa using congrArg (fun z : (EuclideanSpace ℝ (Fin 2)) => z 1) h0⟩
  have hsign : ∀ u ∈ W,
      (w₀.PreservesAt o f u → 0 < o.sign modelPlaneOrientation (f u) *
        LinearMap.det (M u : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)))) ∧
      (¬ w₀.PreservesAt o f u → o.sign modelPlaneOrientation (f u) *
        LinearMap.det (M u : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) < 0) := by
    intro u hu
    have hne : LinearMap.det (M u : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ
        (Fin 2))) ≠ 0 := fun h0 =>
      (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
        (LinearMap.ker_eq_bot.2 (show Function.Injective (M u : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin 2))) from (hbij u hu).1))
    have hiff : w₀.PreservesAt o f u ↔
        (if @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ
            (Fin 2))))) (o.toFun (f u)) modelPlaneOrientation
          then (1 : SignType) else -1) =
          SignType.sign (LinearMap.det (M u : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ
              (Fin 2)))) := by
      refine Manifold.Orientation.preservesAt_iff_carriesOrientation.trans
        ((Manifold.carriesOrientation_iff_sign_det modelPlaneOrientation modelPlaneOrientation
          (o.toFun (f u)) (M u)).trans ?_)
      rw [if_pos rfl, one_mul]
    rw [hiff, Manifold.Orientation.sign]
    rcases lt_or_gt_of_ne hne with hn | hp
    · rw [sign_neg hn]
      split_ifs <;> simp [hn]
    · rw [sign_pos hp]
      split_ifs <;> simp [hp]
  set G₁ : Set (EuclideanSpace ℝ (Fin 2)) := {u | u ∈ W ∧ w₀.PreservesAt o f u}
  set G₂ : Set (EuclideanSpace ℝ (Fin 2)) := {u | u ∈ W ∧ w₀.PreservesAt (-o) f u}
  have hopen : ∀ o' : Manifold.Orientation (𝓡∂ 2) F,
      IsOpen {u | u ∈ W ∧ w₀.PreservesAt o' f u} := fun o' =>
    isOpen_iff_mem_nhds.2 fun u hu => Filter.inter_mem (hWo.mem_nhds hu.1)
      (hu.2.eventually ((hf u hu.1).of_le (by simp)))
  have hdisj : Disjoint G₁ G₂ := disjoint_left.2 fun u h h' => h.2.not_neg h'.2
  have hcover : W ⊆ G₁ ∪ G₂ := fun u hu =>
    (Manifold.Orientation.preservesAt_or_neg w₀ o (hbij u hu)).imp (fun h => ⟨hu, h⟩)
      fun h => ⟨hu, h⟩
  have hall : (∀ u ∈ W, w₀.PreservesAt o f u) ∨ ∀ u ∈ W, ¬ w₀.PreservesAt o f u := by
    rcases (IsPreconnected.subset_or_subset (hopen o) (hopen (-o)) hdisj hcover hWc) with h | h
    · exact Or.inl fun u hu => (h hu).2
    · exact Or.inr fun u hu h' => h'.not_neg (h hu).2
  have key : ∀ v (hv : v ∈ V), ∃ u, ∃ hu : u ∈ W, L u = v := fun v hv =>
    ⟨L.symm v, by simp [hW, hv], L.apply_symm_apply v⟩
  rcases lt_or_gt_of_ne hc with hneg | hpos <;> rcases hall with h | h
  · refine Or.inr fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := key v hv
    rw [hvalue u hu]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg ((hsign u hu).1 (h u hu))) (harea _)
  · refine Or.inl fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := key v hv
    rw [hvalue u hu]
    exact mul_pos (mul_pos_of_neg_of_neg hneg ((hsign u hu).2 (h u hu))) (harea _)
  · refine Or.inl fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := key v hv
    rw [hvalue u hu]
    exact mul_pos (mul_pos hpos ((hsign u hu).1 (h u hu))) (harea _)
  · refine Or.inr fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := key v hv
    rw [hvalue u hu]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos ((hsign u hu).2 (h u hu))) (harea _)

end Knot
