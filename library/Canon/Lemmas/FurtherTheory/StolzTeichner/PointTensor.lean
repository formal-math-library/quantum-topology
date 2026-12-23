import Canon.Lemmas.Analysis.ProjectiveTensor.Completion
import Canon.Lemmas.FurtherTheory.StolzTeichner.Summand
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Tensor products of families over a point

Where every open set is empty or everything and the functions are constant, the maps of families are
the continuous linear maps of global sections that respect the gradings, and the same holds for
bilinear maps.  So the tensor product is the completed projective tensor product of the spaces of
global sections.

## Main results

* `FurtherTheory.ModuleSheaf.exists_bilinear_of_constant`: the bilinear maps.
* `FurtherTheory.ModuleSheaf.exists_isTensor_of_constant`: the tensor product.
-/

open TopologicalSpace Set
open scoped Topology

noncomputable section

/-- A real locally convex topology on a complex vector space is given by complex seminorms. -/
theorem LocallyConvexSpace.polynormableSpace (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] :
    PolynormableSpace ℂ E := by
  open scoped ComplexOrder in
  have := IsScalarTower.continuousSMul (M := ℝ) (N := ℂ) (α := E)
  have : LocallyConvexSpace ℂ E :=
    ⟨fun x => (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x).congr
      (fun s => and_congr_right fun _ => ⟨convex_of_nonneg_surjective_algebraMap _
        fun _ h => (RCLike.nonneg_iff_exists_ofReal (K := ℂ)).1 h, fun h => h.lift ℝ⟩)
          fun _ _ => rfl⟩
  exact LocallyConvexSpace.toPolynormableSpace

namespace FurtherTheory.ModuleSheaf

variable {S : CSManifold.{0}} {V V' W : ModuleSheaf S}

/-- A bilinear map of global sections gives one of families. -/
theorem exists_bilinear_of_constant (h₀ : ∀ U : Opens S.space, U = ⊤ ∨ ∀ x, x ∉ U)
    (h₁ : ∀ a : S.functions ⊤, ∃ c, a = algebraMap ℂ _ c)
    {F : V.sections ⊤ →ₗ[ℂ] V'.sections ⊤ →ₗ[ℂ] W.sections ⊤}
    (hF : Continuous fun p : V.sections ⊤ × V'.sections ⊤ => F p.1 p.2)
    (hp : ∀ x y, W.parity ⊤ (F x y) = F (V.parity ⊤ x) (V'.parity ⊤ y)) :
    ∃ m : Bilinear V V' W, m.app ⊤ = F := by
  classical
  let app (U : Opens S.space) : V.sections U →ₗ[ℂ] V'.sections U →ₗ[ℂ] W.sections U :=
    if h : ⊤ ≤ U then
      (F.compl₁₂ (V.restrict h) (V'.restrict h)).compr₂ (W.restrict le_top) else 0
  have happ : app ⊤ = F := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [app, dif_pos le_rfl]
    exact (W.restrict_refl ⊤ _).trans
      (congrArg₂ (fun a b => F a b) (V.restrict_refl ⊤ x) (V'.restrict_refl ⊤ y))
  refine ⟨{
    app := app
    continuous := fun U => ?_
    natural := fun {U U'} h x y => ?_
    app_smul_left := fun U a x y => ?_
    app_smul_right_even := fun U a x y _ => ?_
    app_smul_right_odd := fun U a x y ha => ?_
    app_parity := fun U x y => ?_ }, happ⟩
  · rcases h₀ U with rfl | hU
    · rw [happ]; exact hF
    · exact continuous_const.congr fun x => W.eq_of_isEmpty hU 0 _
  · rcases h₀ U with rfl | hU
    · obtain rfl := top_unique h
      exact (congrArg₂ (fun a b => app ⊤ a b) (V.restrict_refl ⊤ x) (V'.restrict_refl ⊤ y)).trans
        (W.restrict_refl ⊤ _).symm
    · exact W.eq_of_isEmpty hU _ _
  · rcases h₀ U with rfl | hU
    · obtain ⟨c, rfl⟩ := h₁ a
      rw [algebraMap_smul, algebraMap_smul, LinearMap.map_smul₂]
    · exact W.eq_of_isEmpty hU _ _
  · rcases h₀ U with rfl | hU
    · obtain ⟨c, rfl⟩ := h₁ a
      rw [algebraMap_smul, algebraMap_smul, map_smul]
    · exact W.eq_of_isEmpty hU _ _
  · rcases h₀ U with rfl | hU
    · obtain ⟨c, rfl⟩ := h₁ a
      have := IsAddTorsionFree.of_isTorsionFree ℂ (S.functions ⊤)
      have h : algebraMap ℂ (S.functions ⊤) c = 0 :=
        self_eq_neg.1 (((S.functions ⊤).parity_algebraMap c).symm.trans ha)
      rw [h, zero_smul, zero_smul, map_zero]
    · exact W.eq_of_isEmpty hU _ _
  · rcases h₀ U with rfl | hU
    · rw [happ]; exact hp x y
    · exact W.eq_of_isEmpty hU _ _

/-- A linear map of global sections gives one of families. -/
theorem exists_hom_of_constant (h₀ : ∀ U : Opens S.space, U = ⊤ ∨ ∀ x, x ∉ U)
    (h₁ : ∀ a : S.functions ⊤, ∃ c, a = algebraMap ℂ _ c) {F : V.sections ⊤ →L[ℂ] W.sections ⊤}
    (hp : ∀ x, F (V.parity ⊤ x) = W.parity ⊤ (F x)) :
    ∃ L : Hom (.id S) V W, ∀ x, L.app ⊤ x = F x := by
  classical
  let app (U : Opens S.space) : V.sections U →ₗ[ℂ] W.sections U :=
    if h : ⊤ ≤ U then W.restrict le_top ∘ₗ F.toLinearMap ∘ₗ V.restrict h else 0
  have happ (x) : app ⊤ x = F x := by
    simp only [app, dif_pos le_rfl]
    exact (W.restrict_refl ⊤ _).trans (congrArg F (V.restrict_refl ⊤ x))
  refine ⟨{
    app := fun U => (app U).toAddMonoidHom
    continuous := fun U => ?_
    natural := fun {U U'} h x => ?_
    app_smul := fun U a x => ?_
    app_parity := fun U x => ?_ }, happ⟩
  · rcases h₀ U with rfl | hU
    · exact F.continuous.congr fun x => (happ x).symm
    · exact continuous_const.congr fun x => W.eq_of_isEmpty hU 0 _
  · rcases h₀ U with rfl | hU
    · obtain rfl := top_unique h
      exact (congrArg (app ⊤) (V.restrict_refl ⊤ x)).trans (W.restrict_refl ⊤ _).symm
    · exact W.eq_of_isEmpty hU _ _
  · rcases h₀ U with rfl | hU
    · obtain ⟨c, rfl⟩ := h₁ a
      have key (x : V.sections ⊤) : app ⊤ (algebraMap ℂ (S.functions ⊤) c • x) =
          algebraMap ℂ (S.functions ⊤) c • app ⊤ x := by
        rw [algebraMap_smul, algebraMap_smul, map_smul]
      exact key x
    · exact W.eq_of_isEmpty hU _ _
  · rcases h₀ U with rfl | hU
    · exact (happ _).trans ((hp x).trans (congrArg _ (happ x).symm))
    · exact W.eq_of_isEmpty hU _ _

/-- The tensor product is the completed projective tensor product of the spaces of global
sections. -/
theorem exists_isTensor_of_constant (h₀ : ∀ U : Opens S.space, U = ⊤ ∨ ∀ x, x ∉ U)
    (h₁ : ∀ a : S.functions ⊤, ∃ c, a = algebraMap ℂ _ c)
    (e : W.sections ⊤ ≃L[ℂ] CompletedProjectiveTensorProduct ℂ (V.sections ⊤) (V'.sections ⊤))
    (he : ∀ x y, W.parity ⊤ (e.symm (.tmul x y)) =
      e.symm (.tmul (V.parity ⊤ x) (V'.parity ⊤ y))) :
    ∃ m : Bilinear V V' W, m.IsTensor ∧ ∀ x y, e (m.app ⊤ x y) = .tmul x y := by
  have hP (V : ModuleSheaf S) : PolynormableSpace ℂ (V.sections ⊤) :=
    LocallyConvexSpace.polynormableSpace _
  let F : V.sections ⊤ →ₗ[ℂ] V'.sections ⊤ →ₗ[ℂ] W.sections ⊤ :=
    LinearMap.mk₂ ℂ (fun x y => e.symm (.tmul x y))
      (fun x x' y => by rw [CompletedProjectiveTensorProduct.add_tmul, map_add])
      (fun c x y => by rw [CompletedProjectiveTensorProduct.smul_tmul, map_smul])
      (fun x y y' => by rw [CompletedProjectiveTensorProduct.tmul_add, map_add])
      fun c x y => by rw [CompletedProjectiveTensorProduct.tmul_smul, map_smul]
  obtain ⟨m, hm⟩ := exists_bilinear_of_constant (F := F) h₀ h₁
    (e.symm.continuous.comp ((UniformSpace.Completion.continuous_coe _).comp
      ProjectiveTensorProduct.continuous_tmul)) he
  have hm' (x y) : e (m.app ⊤ x y) = .tmul x y := by
    rw [hm]
    exact e.apply_symm_apply _
  refine ⟨m, fun W' b => ?_, hm'⟩
  obtain ⟨T, hT, -⟩ :=
    CompletedProjectiveTensorProduct.existsUnique_lift (b.app ⊤) (b.continuous ⊤)
  let P : W.sections ⊤ →L[ℂ] W.sections ⊤ := ⟨W.parity ⊤, W.continuous_parity ⊤⟩
  let P' : W'.sections ⊤ →L[ℂ] W'.sections ⊤ := ⟨W'.parity ⊤, W'.continuous_parity ⊤⟩
  have hTP : (T ∘L e.toContinuousLinearMap) ∘L (P ∘L e.symm.toContinuousLinearMap) = P' ∘L T :=
    CompletedProjectiveTensorProduct.ext_tmul fun x y => by
      change T (e (W.parity ⊤ (e.symm (.tmul x y)))) = W'.parity ⊤ (T (.tmul x y))
      rw [he, e.apply_symm_apply, hT, hT, b.app_parity]
  obtain ⟨L, hL⟩ := exists_hom_of_constant (F := T ∘L e.toContinuousLinearMap) h₀ h₁ fun z => by
    have h := DFunLike.congr_fun hTP (e z)
    change T (e (W.parity ⊤ (e.symm (e z)))) = _ at h
    rw [e.symm_apply_apply] at h
    exact h
  have hLb (U : Opens S.space) (x y) : L.app U (m.app U x y) = b.app U x y := by
    rcases h₀ U with rfl | hU
    · exact (hL _).trans ((congrArg T (hm' x y)).trans (hT x y))
    · exact W'.eq_of_isEmpty hU _ _
  refine ⟨L, hLb, fun L' hL' => Hom.ext_app fun U z => ?_⟩
  rcases h₀ U with rfl | hU
  · let A (L : Hom (.id S) W W') :
        CompletedProjectiveTensorProduct ℂ (V.sections ⊤) (V'.sections ⊤) →ₜ+ W'.sections ⊤ :=
      ⟨(L.app ⊤).comp e.symm.toLinearMap.toAddMonoidHom, (L.continuous ⊤).comp e.symm.continuous⟩
    have hA : A L' = A L := CompletedProjectiveTensorProduct.ext_tmul fun x y => by
      have h := congrArg e.symm (hm' x y)
      rw [e.symm_apply_apply] at h
      change L'.app ⊤ (e.symm (.tmul x y)) = L.app ⊤ (e.symm (.tmul x y))
      rw [← h]
      exact (hL' ⊤ x y).trans (hLb ⊤ x y).symm
    have h := DFunLike.congr_fun hA (e z)
    change L'.app ⊤ (e.symm (e z)) = L.app ⊤ (e.symm (e z)) at h
    rwa [e.symm_apply_apply] at h
  · exact W'.eq_of_isEmpty hU _ _

end FurtherTheory.ModuleSheaf

end
