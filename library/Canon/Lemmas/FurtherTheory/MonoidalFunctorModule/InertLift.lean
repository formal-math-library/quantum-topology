import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LMInert
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.SSet.NerveCocartesianCancel

/-!
# Lifts of inert morphisms of `LM^⊗`

A fibration of infinity-operads `r : O ⟶ LM^⊗` has coCartesian lifts of the inert morphisms of
`LM^⊗`, and an edge of a base change of `r` over an inert morphism is coCartesian exactly when its
image in `O` is.

## Main results

* `FurtherTheory.WeakEnrichment.exists_lift_of_inert`: inert morphisms lift.
* `FurtherTheory.WeakEnrichment.isCoCartesianEdge_app_of_lift`: a coCartesian edge of a base change
  has coCartesian image as soon as the image has a coCartesian lift.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open InfinityCat
open FoundationalLemmas.LocalizationFibre (isCocartesianEdge_iff)

namespace FurtherTheory.WeakEnrichment

/-- Two inert morphisms of `LM^⊗` out of the same object with the same image in `Fin∗` differ by an
isomorphism. -/
theorem exists_iso_of_inert {a b b₀ : LM} (f : a ⟶ b) (f₀ : a ⟶ b₀)
    (hf : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f))
    (hf₀ : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f₀))
    (h : ComposableArrows.mk₁ ((LM.toAss ⋙ Ass.toFinPointed).map f₀) =
      ComposableArrows.mk₁ ((LM.toAss ⋙ Ass.toFinPointed).map f)) :
    ∃ u : b₀ ⟶ b, IsIso u ∧ f₀ ≫ u = f := by
  obtain ⟨h₁, h₂, hw⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  obtain ⟨u, ⟨hu, huf⟩, -⟩ := LM.isCoCartesian_of_inert f₀ hf₀ f (eqToHom h₂) (by rw [hw]; simp)
  obtain ⟨v, ⟨hv, hvf⟩, -⟩ := LM.isCoCartesian_of_inert f hf f₀ (eqToHom h₂.symm) (by rw [hw]; simp)
  refine ⟨u, ⟨v, ?_, ?_⟩, huf⟩
  · refine (LM.isCoCartesian_of_inert f₀ hf₀ f₀ (𝟙 _) (Category.comp_id _)).unique ⟨?_, ?_⟩
      ⟨CategoryTheory.Functor.map_id _ _, Category.comp_id _⟩
    · rw [Functor.map_comp, hu, hv, eqToHom_trans, eqToHom_refl]
    · rw [← Category.assoc, huf, hvf]
  · refine (LM.isCoCartesian_of_inert f hf f (𝟙 _) (Category.comp_id _)).unique ⟨?_, ?_⟩
      ⟨CategoryTheory.Functor.map_id _ _, Category.comp_id _⟩
    · rw [Functor.map_comp, hu, hv, eqToHom_trans, eqToHom_refl]
    · rw [← Category.assoc, hvf, huf]

section

attribute [local instance] uliftCategory

/-- An inert morphism of `LM^⊗` lifts to a coCartesian edge of a fibration of infinity-operads. -/
theorem exists_lift_of_inert {O : SSet.{u}} {r : O ⟶ lmNerve.{u}}
    (hr : IsFibrationOfOperads lmProj r) {a b : LM} (f : a ⟶ b)
    (hf : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f)) (x : O _⦋0⦌)
    (hx : r.app _ x = lmVertex a) :
    ∃ e : O _⦋1⦌, O.δ 1 e = x ∧ r.app _ e = lmEdge f ∧ IsCoCartesianEdge r e := by
  obtain ⟨hiso, hO, hin, _⟩ := hr
  have hir : InnerFibration r := ⟨hiso.1⟩
  obtain ⟨e₀, he₀, hre₀, hce₀⟩ := hO.2.1 x (lmProj.app _ (lmEdge f)) hf (by
    rw [← δ_naturality_apply, NatTrans.comp_app_apply, hx]
    exact congrArg (lmProj.app (op ⦋0⦌)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))
  have hi := hin e₀ ⟨by rw [hre₀]; exact hf, hce₀⟩
  obtain ⟨a₀, b₀, f₀, hf₀⟩ := ComposableArrows.mk₁_surjective (r.app _ e₀).down
  have hf₀' : r.app _ e₀ = lmEdge f₀ := ULift.ext _ _ hf₀
  obtain rfl : a₀ = a := by
    have h := δ_naturality_apply r 1 e₀
    rw [he₀, hx, hf₀'] at h
    exact congrArg (fun y : (lmNerve.{u}) _⦋0⦌ => y.down.obj 0) h.symm
  rw [hf₀'] at hi
  obtain ⟨u, hu, huf⟩ := exists_iso_of_inert f f₀ hf hi.1 (by
    have h : lmProj.app _ (r.app _ e₀) = lmProj.app _ (lmEdge f) := hre₀
    rw [hf₀'] at h
    have key : ∀ {c d : LM} (g : c ⟶ d), (lmProj.{u}.app (op ⦋1⦌) (lmEdge g)).down =
        ComposableArrows.mk₁ ((LM.toAss ⋙ Ass.toFinPointed).map g) := fun g =>
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [← key, ← key, h])
  obtain ⟨e₁, he₁, hre₁, hie₁⟩ := hiso.2 (O.δ 0 e₀) (lmEdge u) (by
    rw [δ_naturality_apply, hf₀']
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)) (by
    obtain ⟨I⟩ := isInvertibleEdge_nerve_mk₁ ((ULift.upFunctor : LM ⥤ ULift.{u} LM).map u)
    exact ⟨(I.map (nerveULiftHom.{u} LM)).ofEq (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))⟩)
  obtain ⟨T, hT, hrT⟩ := exists_simplex_of_innerFibration (m := 0) r 1 (by decide) (by decide)
    ![e₁, e₁, e₀] (fun a b hab ha hb => by
      match a, b with
      | 0, 0 => exact absurd rfl hb
      | 0, 1 => exact he₁.symm
      | 1, 0 => exact absurd hab (by decide)
      | 1, 1 => exact absurd rfl ha)
    (ULift.up (ComposableArrows.mk₂ f₀ u)) (fun j hj => by
      match j with
      | 0 => exact Eq.trans (ULift.ext _ _ (nerve.δ₀_mk₂_eq f₀ u)) hre₁.symm
      | 1 => exact absurd rfl hj
      | 2 => exact Eq.trans (ULift.ext _ _ (nerve.δ₂_mk₂_eq f₀ u)) hf₀'.symm)
  have hT₂ : O.δ 2 T = e₀ := hT 2 (by decide)
  have hT₀ : O.δ 0 T = e₁ := hT 0 (by decide)
  refine ⟨O.δ 1 T, ?_, ?_, IsCoCartesianEdge.long_of_triangle hir T ?_ ?_⟩
  · rw [← he₀, ← hT₂]
    exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T).symm
  · rw [δ_naturality_apply, hrT, ← huf]
    exact ULift.ext _ _ (nerve.δ₁_mk₂_eq f₀ u)
  · rw [hT₂]
    exact (isCocartesianEdge_iff _ _).1 (isCocartesianEdge_of_comp_uliftFunctor_nerveMap r
      (LM.toAss ⋙ Ass.toFinPointed) f₀ (LM.isCoCartesian_of_inert _ hi.1) hf₀' hce₀)
  · rw [hT₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hir (Edge.mk' e₁) hie₁

end

/-- A coCartesian edge of a base change has coCartesian image if some coCartesian edge has the same
source and lies over the same edge as the image. -/
theorem isCoCartesianEdge_app_of_lift {X X' S S' : SSet.{u}} {p : X ⟶ S} (hp : InnerFibration p)
    {t : X' ⟶ X} {p' : X' ⟶ S'} {g : S' ⟶ S} (sq : IsPullback t p' p g) {a : X' _⦋1⦌}
    (ha : IsCoCartesianEdge p' a) {e' : X _⦋1⦌} (he' : IsCoCartesianEdge p e')
    (h₁ : X.δ 1 e' = X.δ 1 (t.app _ a)) (h₂ : p.app _ e' = g.app _ (p'.app _ a)) :
    IsCoCartesianEdge p (t.app _ a) := by
  let f := SSet.yonedaEquiv.symm (p'.app _ a)
  let sq₁ := IsPullback.of_hasPullback p' f
  obtain ⟨a₁, ha₁t, ha₁p⟩ := exists_app_of_isPullback sq₁ a
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply])
  have sq₂ : IsPullback (pullback.fst p' f ≫ t) (pullback.snd p' f) p
      (SSet.yonedaEquiv.symm (g.app _ (p'.app _ a))) := by
    rw [← SSet.yonedaEquiv_symm_comp]
    exact sq₁.paste_horiz sq
  have h := Straightening.isCoCartesianEdge_of_edge_pullback hp sq₂ ha₁p
    (IsCoCartesianEdge.of_isPullback sq₁ (ha₁t.symm ▸ ha)) he' h₂ (by
      rw [h₁]
      exact congrArg (fun z => X.δ 1 (t.app _ z)) ha₁t.symm)
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, ha₁t] using h

end FurtherTheory.WeakEnrichment
