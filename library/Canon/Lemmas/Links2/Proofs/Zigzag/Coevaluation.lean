import Canon.Lemmas.Links2.Proofs.Zigzag.Elements
import Canon.Lemmas.Zigzag.Splittings
import Canon.Published2.Zigzag.Coevaluation

/-!
# The coevaluation over the zigzag algebra

For the inverse of the twist of a vertex the proofs use the functor `M ↦ P_i ⊗ₖ e_i M` with the
degrees lowered by two and a natural map from `M` to it, written with the arrows between all pairs
of vertices.  These are the official functor and the official coevaluation.

## Main results

* `Published2.Links.Zigzag.coevalTensor_eq`
* `Published2.Links.Zigzag.coevaluationFun_eq`
* `Published2.Links.Zigzag.coevaluation_eq`
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory ZigzagAlgebra TensorProduct

noncomputable section

namespace Published2.Links.Zigzag

/-- Functors to a full subcategory agree if they agree as functors to the category. -/
private theorem eq_of_comp_ι {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {P : ObjectProperty D} {F G : C ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G :=
  CategoryTheory.Functor.ext
    (fun X => ObjectProperty.FullSubcategory.ext (Functor.congr_obj h X))
    fun _ _ f => P.ι.map_injective (by simpa [eqToHom_map] using Functor.congr_hom h f)

variable {k : Type u} [Field k] {m : ℕ} (i : Fin m)

/-- **The functor.**  For every vertex the two functors `M ↦ P_i ⊗ₖ e_i M` with degrees lowered by
two are equal. -/
theorem coevalTensor_eq : coevalTensor (k := k) i = Published2.Zigzag.shiftedTensor i := by
  let T := projectiveTensor (k := k) i ⋙ (finiteModules k m).ι
  -- the shift of the graded modules as a category with shifts
  have h : GradedModuleCatB.shiftFunctor (grading k m) (-2) =
    shiftFunctor (GradedModuleCatB (grading k m)) (-2 : ℤ) := rfl
  have h₁ : coevalTensor (k := k) i ⋙ (finiteModules k m).ι =
    T ⋙ GradedModuleCatB.shiftFunctor (grading k m) (-2) := rfl
  have h₂ : Published2.Zigzag.shiftedTensor (k := k) i ⋙ (finiteModules k m).ι =
    T ⋙ shiftFunctor (GradedModuleCatB (grading k m)) (-2 : ℤ) := rfl
  exact eq_of_comp_ι (h₁.trans ((congrArg (T ⋙ ·) h).trans h₂.symm))

attribute [local instance] scalarModule

/-- **The map.**  For every vertex and every graded module the two coevaluations have the same
values. -/
theorem coevaluationFun_eq (M : GradedModuleCatB (grading k m)) (x : M) :
    coevaluationFun i M x = Published2.Zigzag.coevaluationMap i M x := by
  refine congrArg₂ (· + ·) rfl ?_
  rw [← Fintype.sum_subtype_add_sum_subtype fun l : Fin m => (l : ℕ) + 1 = i ∨ (i : ℕ) + 1 = l]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_)
    (Finset.sum_eq_zero fun l _ => ?_)).trans (add_zero _)
  · refine congrArg₂ (· ⊗ₜ[k] ·) (Subtype.ext ?_) (Subtype.ext (congrArg (· • x) ?_))
    · exact (arrowVec_eq l.1 i).trans (dif_pos l.2)
    · exact (arrowVec_eq i l.1).trans (dif_pos l.2.symm)
  · exact (tmulP_congr (arrowVec_eq_zero l.2) _ _).trans (tmulP_zero_left _ (zero_mul _))

/-- A map followed by the identification of its target with an equal module has the same values. -/
private theorem comp_eqToHom_apply {M N N' : ZigzagAlgebra.ModuleCat k m} (f : M ⟶ N) (h : N = N')
    (x : M.obj) : HEq ((f ≫ eqToHom h).hom.1 x) (f.hom.1 x) := by
  subst h
  simp

/-- **The transformation.**  For every vertex the two natural transformations agree, their targets
being equal functors. -/
theorem coevaluation_eq : coevaluation (k := k) i ≫ eqToHom (coevalTensor_eq i) =
    Published2.Zigzag.coevaluation i := by
  ext M : 2
  refine ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x => eq_of_heq ?_)
  have h₁ : HEq (((coevaluation i).app M).hom.1 x) (coevaluationFun i M.obj x) := HEq.rfl
  have h₂ : HEq (((Published2.Zigzag.coevaluation i).app M).hom.1 x)
    (Published2.Zigzag.coevaluationMap i M.obj x) := HEq.rfl
  rw [NatTrans.comp_app, eqToHom_app]
  exact (comp_eqToHom_apply _ _ x).trans
    (h₁.trans ((heq_of_eq (coevaluationFun_eq i M.obj x)).trans h₂.symm))

end Published2.Links.Zigzag
