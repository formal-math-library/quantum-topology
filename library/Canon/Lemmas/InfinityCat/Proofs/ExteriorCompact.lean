import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Proofs.TensorGenerated
import Canon.Lemmas.InfinityCat.RowCells
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Exterior products with compact objects

Let `P₀ : U × D ⟶ T₀` and `P : C × D ⟶ T` be tensor products of presentable stable
infinity-categories and let `F : U ⟶ C` have a right adjoint preserving small colimits.  Then
`F × D` extends to a functor `T₀ ⟶ T` with such a right adjoint, so `F s ⊠ x` is compact when
`s ⊠ x` is.  With `U` spectra and `s` the sphere this is compactness of exterior products.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.4.2 (b).

## Main results

* `InfinityCat.IsStableTensorProduct.isCardinalCompact_app_of_adjunction`: the statement.
* `InfinityCat.IsStableTensorProduct.isCardinalCompact_app_of_point`: exterior products of compact
  objects, from a point.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

namespace IsStableTensorProduct

open TwoCells (timesQCat timesMap)

/-- Left adjoints with cocontinuous right adjoints keep exterior products compact. -/
theorem isCardinalCompact_app_of_adjunction {U C D T₀ T : SSet.QCat.{u}}
    {P₀ : timesQCat U D ⟶ T₀} {P : timesQCat C D ⟶ T}
    (hP₀ : IsStableTensorProduct.{w} (C := U.obj) (D := D.obj) P₀.hom)
    (hP : IsStableTensorProduct.{w} (C := C.obj) (D := D.obj) P.hom) {F : U ⟶ C} {G : C ⟶ U}
    (adj : InfinityCat.Adjunction F G) (hF : SSet.PreservesSmallColimits.{w} F.hom)
    (hG : SSet.PreservesSmallColimits.{w} G.hom) {s : U.obj _⦋0⦌} {x : D.obj _⦋0⦌}
    (h : SSet.IsCardinalCompact.{w} ℵ₀ (P₀.hom.app _ (s, x))) :
    SSet.IsCardinalCompact.{w} ℵ₀ (P.hom.app _ (F.hom.app _ s, x)) := by
  obtain ⟨adj₀, -⟩ := TwoCells.exists_timesAdjunction_row adj D
  obtain ⟨f, g, adj', α, -, -, hg, -⟩ := exists_adjunction hP₀ hP adj₀ hF hG
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory f g).2 ⟨adj'⟩
  obtain ⟨e, he⟩ := TwoCells.exists_invertible_edge_app α (s, x)
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  exact isCardinalCompact_of_retract
    (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm.retract
    (a.isCardinalCompact_app (fun K hK p c _ hc => hg K hK p c hc) h)

/-- An exterior product of compact objects is compact, if one of them is the value at `S` of a
left adjoint with cocontinuous right adjoint and tensoring with `S` is the identity. -/
theorem isCardinalCompact_app_of_point {U C D T : SSet.QCat.{u}} {a : timesQCat U D ⟶ D}
    {P : timesQCat C D ⟶ T}
    (ha : IsStableTensorProduct.{w} (C := U.obj) (D := D.obj) a.hom)
    (hP : IsStableTensorProduct.{w} (C := C.obj) (D := D.obj) P.hom) {S : U.obj _⦋0⦌}
    (hS : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 D.obj) ≫ a.hom) (𝟙 D.obj)) {F : U ⟶ C}
    {G : C ⟶ U} (adj : InfinityCat.Adjunction F G) (hF : SSet.PreservesSmallColimits.{w} F.hom)
    (hG : SSet.PreservesSmallColimits.{w} G.hom) {c : C.obj _⦋0⦌}
    (e : Edge (F.hom.app _ S) c) (he : IsInvertibleEdge e) {x : D.obj _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) :
    SSet.IsCardinalCompact.{w} ℵ₀ (P.hom.app _ (c, x)) := by
  obtain ⟨η, h₀, h₁, hη⟩ := hS
  let u := MapEdge.component η h₀ h₁ x
  have hu : IsInvertibleEdge u :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := u) rfl (hη x)
  have := (isInvertibleEdge_iff_isIso_class u).1 hu
  have hSx : SSet.IsCardinalCompact.{w} ℵ₀ (a.hom.app _ (S, x)) := by
    have h := isCardinalCompact_of_retract
      (asIso (Truncated.HomotopyCategory.homMk u.toTruncated)).retract hx
    have e' : (lift (SSet.const S) (𝟙 D.obj) ≫ a.hom).app _ x = a.hom.app _ (S, x) :=
      congrArg (fun t => a.hom.app (op ⦋0⦌) (t, x)) (SSet.const_app_vertex S x)
    exact e' ▸ h
  let ψ := lift (𝟙 C.obj) (SSet.const x) ≫ P.hom
  have hψ : ∀ d, ψ.app _ d = P.hom.app _ (d, x) := fun d =>
    congrArg (fun t => P.hom.app (op ⦋0⦌) (d, t)) (SSet.const_app_vertex x d)
  have h := isCardinalCompact_app_of_adjunction ha hP adj hF hG hSx
  rw [← hψ] at h ⊢
  have := (isInvertibleEdge_iff_isIso_class (e.map ψ)).1 (he.map ψ)
  exact isCardinalCompact_of_retract
    (asIso (Truncated.HomotopyCategory.homMk (e.map ψ).toTruncated)).symm.retract h

end IsStableTensorProduct

end InfinityCat
