import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.ExistsUnique
import Canon.Lemmas.InfinityCat.LinearFunctors.TensoredMap
import Canon.Lemmas.InfinityCat.LinearFunctors.TensoredObject

/-!
# The underlying functor of a linear functor over the operad of left modules

A linear functor `F : M^⊗ ⟶ N^⊗` over `LM^⊗` gives a functor `M ⟶ N` of the infinity-categories of
modules, its value at the object `m` of `LM^⊗` (Lurie, *Higher algebra*, Remark 4.6.2.8).  It is the
underlying functor of the functor `F^⊛ : M^⊛ ⟶ N^⊛` of tensored infinity-categories over `N(Δᵒᵖ)`.

## Main definitions and results

* `InfinityCat.IsOperadicLinearFunctor.onModules`: the functor `M ⟶ N`.
* `InfinityCat.IsOperadicLinearFunctor.exists_underlying_comp`: it is the functor underlying `F^⊛`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open FurtherTheory.AssociativeCut (simplexIso)

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat

open LinearFunctors coCartesianArrowsOver

variable {A M N : SSet.{u}} {q : M ⟶ lmNerve.{u}} {q' : N ⟶ lmNerve.{u}}

/-- The functor `M ⟶ N` of the infinity-categories of modules given by a linear functor over
`LM^⊗`.

See more: lurie-ha p.623 -/
def IsOperadicLinearFunctor.onModules {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} {F : M ⟶ N}
    (hF : IsOperadicLinearFunctor q q' φ F) : lmModuleFiber q ⟶ lmModuleFiber q' :=
  pullback.map _ _ _ _ F (𝟙 _) (𝟙 _) (by rw [hF.1, Category.comp_id]) rfl

/-- The morphism over `[0]` that forgets the module starts at the module alone. -/
theorem LinearFunctors.gammaArrows_start : (gammaArrows.{u} ≫ arrowEnd _ 0).app _
    ((inv (asSmallDown.{u} ≫ simplexIso.inv)).app _ (NDelta.pt fun _ => ⦋0⦌)) =
      lmNerveIso.hom.app _ (lmVertex (LM.ofColor .m)) := by
  have h : (inv (asSmallDown.{u} ≫ simplexIso.inv)).app _ (NDelta.pt fun _ => ⦋0⦌) =
      ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋0⦌)) := inv_app_eq _ (ComposableArrows.ext₀ rfl)
  have hm : LM.tuple 0 = LM.ofColor .m :=
    congrArg (LM.mk 1) (funext fun i => if_pos (Subsingleton.elim (α := Fin 1) i _))
  rw [h, gammaArrows, curry_arrowEnd, ← hm]
  exact ComposableArrows.ext₀ rfl

/-- The part of `M^⊛` over `[0]` is equivalent to the infinity-category of modules: an inert edge
there is determined by its start. -/
theorem LinearFunctors.exists_isEquivalence_start (hq : IsCoCartesianFibration q)
    {f : (lmNaturalInert q : SSet.{u}) ⟶ NDelta.{u} 1}
    (h : f = operadicTensored q ≫ operadicMonoidal q) :
    ∃ a : (fibre f (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ lmModuleFiber q,
      a ≫ pullback.fst _ _ = (fibre f _).ι ≫ inertArrow q ≫ arrowEnd M 0 ∧ IsEquivalence a := by
  subst h
  obtain ⟨Ψ, hΨ⟩ := exists_fibre_iso_of_isPullback (t := 𝟙 M) (p' := q) (p := q ≫ lmNerveIso.hom)
    (.of_horiz_isIso ⟨Category.id_comp _⟩) gammaArrows_start.symm
  refine ⟨_, ?_, (isEquivalence_startFibre (f := gammaArrows)
    (isCoCartesianFibration_comp_lmNerveIso hq) _).iso_comp_iso
      (fibreIsoOfIsPullback (isPullback_arrowsIso_inv q) (NDelta.pt fun _ => ⦋0⦌))
      (Ψ.symm ≪≫ ComplementaryLemmas.TensorFunctor.fibreIso q _)⟩
  rw [Category.comp_id] at hΨ
  rw [Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc,
    ComplementaryLemmas.TensorFunctor.fibreIso_hom_fst, Iso.symm_hom, ← hΨ, Iso.inv_hom_id_assoc,
    fibreMapOver, Subcomplex.lift_ι, ← Category.assoc, fibreIsoOfIsPullback_hom_ι, Category.assoc,
    start, ← Category.assoc (arrowsIso q).inv, ← arrowsIso_inertArrow, Iso.inv_hom_id_assoc]

/-- **The underlying functor.**  The functor underlying `F^⊛` is the functor `M ⟶ N` that `F` gives,
up to the equivalences that take the starts of inert edges. -/
theorem IsOperadicLinearFunctor.exists_underlying_comp (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration q') {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} {F : M ⟶ N}
    (hF : IsOperadicLinearFunctor q q' φ F) {p : A ⟶ NDelta.{u} 1}
    {r : (lmNaturalInert q : SSet.{u}) ⟶ A} {r' : (lmNaturalInert q' : SSet.{u}) ⟶ A}
    (hr : r ≫ p = operadicTensored q ≫ operadicMonoidal q)
    (hr' : r' ≫ p = operadicTensored q' ≫ operadicMonoidal q')
    (h : IsLinearFunctor p r r' hF.tensored) :
    ∃ (a : (tensoredUnderlying p r : SSet.{u}) ⟶ lmModuleFiber q)
      (b : (tensoredUnderlying p r' : SSet.{u}) ⟶ lmModuleFiber q'),
      IsEquivalence a ∧ IsEquivalence b ∧ h.underlying ≫ b = a ≫ hF.onModules := by
  obtain ⟨a, ha, ha'⟩ := exists_isEquivalence_start hq hr
  obtain ⟨b, hb, hb'⟩ := exists_isEquivalence_start hq' hr'
  refine ⟨a, b, ha', hb', pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  rw [Category.assoc, Category.assoc, hb, onModules, pullback.lift_fst, reassoc_of% ha,
    IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι_assoc, Category.assoc,
    reassoc_of% hF.tensored_inertArrow, map_arrowEnd]

end InfinityCat
