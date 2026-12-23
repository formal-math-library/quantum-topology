import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# The inversion of punctured tubes

Two punctured tubes `K × (F ∖ 0)` are glued by the inversion `x ↦ x / ‖x‖²` of their fibres. It is a
local diffeomorphism and reverses the product orientation. For the gluing of open pieces there is
also a retraction of a manifold onto an open subset, smooth on that subset.
-/

open EuclideanGeometry Manifold Module
open scoped Manifold ContDiff

namespace Published2.Links.PuncturedTube

section Inversion

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem inversion_ne_zero {x : F} (hx : x ≠ 0) : inversion (0 : F) 1 x ≠ 0 := by
  simpa [inversion_eq_center'] using hx

/-- The inversion in the unit sphere is a local diffeomorphism away from the centre. -/
theorem isLocalDiffeomorphAt_inversion {x : F} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (inversion (0 : F) 1) x :=
  have hsm : ContDiffOn ℝ ∞ (inversion (0 : F) 1) {0}ᶜ := fun _ hy =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy).contDiffWithinAt
  ⟨{ toFun := inversion 0 1
     invFun := inversion 0 1
     source := {0}ᶜ
     target := {0}ᶜ
     map_source' := fun _ h => inversion_ne_zero h
     map_target' := fun _ h => inversion_ne_zero h
     left_inv' := fun y _ => inversion_inversion 0 one_ne_zero y
     right_inv' := fun y _ => inversion_inversion 0 one_ne_zero y
     open_source := isOpen_compl_singleton
     open_target := isOpen_compl_singleton
     contMDiffOn_toFun := hsm.contMDiffOn
     contMDiffOn_invFun := hsm.contMDiffOn }, hx, fun _ _ => rfl⟩

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace K] [ChartedSpace H K]
  [IsManifold J 1 K]

/-- The inversion of the fibres of `K × F` reverses the product orientation. -/
theorem preservesAt_neg_prodMap_inversion [FiniteDimensional ℝ F] (oK : Manifold.Orientation J K)
    (oF : _root_.Orientation ℝ F (Fin (finrank ℝ F))) {p : K × F} (hp : p.2 ≠ 0) :
    (oK.prod (Orientation.ofModel 𝓘(ℝ, F) oF)).PreservesAt
      (-(oK.prod (Orientation.ofModel 𝓘(ℝ, F) oF))) (Prod.map id (inversion 0 1)) p := by
  obtain ⟨A, hA, hAo⟩ := Orientation.preservesAt_id oK p.1
  obtain ⟨B, hB, hBo⟩ := Orientation.preservesAt_neg_inversion oF hp
  refine ⟨(show E ≃ₗ[ℝ] E from A).prodCongr (show F ≃ₗ[ℝ] F from B), fun v => ?_, ?_⟩
  · rw [mfderiv_prodMap mdifferentiableAt_id (mdifferentiableAt_inversion hp)]
    exact Prod.ext (hA v.1) (hB v.2)
  · rw [← Orientation.prod_neg]
    have key := _root_.Orientation.congr_prodCongr_prod (R := ℝ) (show E ≃ₗ[ℝ] E from A)
      (show F ≃ₗ[ℝ] F from B)
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from oK.toFun p.1) oF
    exact key.trans (congrArg₂ (_root_.Orientation.prod (R := ℝ) (E := E) (F := F)) hAo hBo)

end Inversion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A retraction of an oriented manifold onto an open subset `U`. It is a local diffeomorphism and
keeps the orientation at the points of `U`. -/
theorem exists_retraction (o : Manifold.Orientation I M) (U : TopologicalSpace.Opens M)
    [Nonempty U] : ∃ r : M → U, (∀ x : U, r x = x) ∧ IsLocalDiffeomorphOn I I ∞ r U ∧
      ∀ x ∈ U, o.PreservesAt (o.restrictOpens U) r x := by
  have hval : IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) := isLocalDiffeomorph_subtype_val _
  have hr : ∀ x : U, Function.invFun Subtype.val x.1 = x :=
    Function.leftInverse_invFun Subtype.val_injective
  have hd : ∀ x : U, IsLocalDiffeomorphAt I I ∞ (Function.invFun (Subtype.val : U → M)) x :=
    fun x => isLocalDiffeomorphAt_of_eventually_comp_eq (hval x)
      ((Diffeomorph.refl I U ∞).isLocalDiffeomorph x) (Filter.Eventually.of_forall hr)
  exact ⟨Function.invFun Subtype.val, hr, fun x => hd x, fun x hx =>
    Orientation.PreservesAt.of_comp_right (w := (⟨x, hx⟩ : U))
      (Orientation.restrictOpens_preserves o U ⟨x, hx⟩)
      ((Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => (hr y).symm))
      ((hd ⟨x, hx⟩).mdifferentiableAt (by simp)) ((hval ⟨x, hx⟩).mdifferentiableAt (by simp))⟩

end Published2.Links.PuncturedTube
