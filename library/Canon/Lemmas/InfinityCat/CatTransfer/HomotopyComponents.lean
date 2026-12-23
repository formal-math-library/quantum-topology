import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Maps
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare

/-!
# Components of homotopies of diagrams of infinity-categories

The components of a homotopy of diagrams of infinity-categories are functors that form squares with
the functors in the diagrams.

## Main results

* `InfinityCat.CatInfty.areNaturallyEquivalent_square`: the squares commute up to equivalence.
* `InfinityCat.CatInfty.isEquivalence_of_arrowOfEdge`: invertible components are equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet CoherentNerve

namespace InfinityCat

open Straightening (arrowOfEdge)

/-- **The functors under a homotopy form squares that commute up to equivalence.** -/
theorem CatInfty.areNaturallyEquivalent_square {K : SSet.{u + 1}} (H : K ⊗ Δ[1] ⟶ CatInfty.{u})
    {k l : K _⦋0⦌} (a : Edge k l) {A B C D : CatObj.{u}} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C}
    {g' : C ⟶ D} (hf : arrowOfEdge (C := CatObj.{u}) ((ι₀ ≫ H).app _ a.edge) = Arrow.mk f)
    (hg' : arrowOfEdge (C := CatObj.{u}) ((ι₁ ≫ H).app _ a.edge) = Arrow.mk g')
    (hf' : arrowOfEdge (C := CatObj.{u}) (MapEdge.component H rfl rfl k).edge = Arrow.mk f')
    (hg : arrowOfEdge (C := CatObj.{u}) (MapEdge.component H rfl rfl l).edge = Arrow.mk g) :
    AreNaturallyEquivalent (X := A.carrier) (Y := D.carrier) (f ≫ g) (f' ≫ g') := by
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_of_homotopy H rfl rfl a
  have e₁ := (CatTransfer.arrowOfEdge_edge (a.map (ι₀ ≫ H))).symm.trans hf
  have e₂ := (CatTransfer.arrowOfEdge_edge (a.map (ι₁ ≫ H))).symm.trans hg'
  have e₃ := (CatTransfer.arrowOfEdge_edge (MapEdge.component H rfl rfl k)).symm.trans hf'
  have e₄ := (CatTransfer.arrowOfEdge_edge (MapEdge.component H rfl rfl l)).symm.trans hg
  obtain rfl : _ = A := congrArg Comma.left e₁
  obtain rfl : _ = B := congrArg Comma.right e₁
  obtain rfl : _ = C := congrArg Comma.left e₂
  obtain rfl : _ = D := congrArg Comma.right e₂
  obtain rfl := Arrow.mk_injective _ _ e₁
  obtain rfl := Arrow.mk_injective _ _ e₂
  obtain rfl := Arrow.mk_injective _ _ e₃
  obtain rfl := Arrow.mk_injective _ _ e₄
  have : Quasicategory (CatInfty.obj ((ι₀ ≫ H).app _ k)).obj := (CatInfty.obj _).property
  have : Quasicategory (CatInfty.obj ((ι₁ ≫ H).app _ l)).obj := (CatInfty.obj _).property
  exact (CatTransfer.areNaturallyEquivalent_functor_compStruct s).symm.trans
    (CatTransfer.areNaturallyEquivalent_functor_compStruct t)

/-- The functor under an invertible edge is an equivalence. -/
theorem CatInfty.isEquivalence_of_arrowOfEdge {x y : CatInfty.{u} _⦋0⦌} {e : Edge x y}
    (he : IsInvertibleEdge e) {A B : CatObj.{u}} {f : A ⟶ B}
    (h : arrowOfEdge (C := CatObj.{u}) e.edge = Arrow.mk f) :
    IsEquivalence (X := A.carrier) (Y := B.carrier) f := by
  have e₁ := (CatTransfer.arrowOfEdge_edge e).symm.trans h
  obtain rfl : _ = A := congrArg Comma.left e₁
  obtain rfl : _ = B := congrArg Comma.right e₁
  obtain rfl := Arrow.mk_injective _ _ e₁
  exact CatTransfer.isEquivalence_functor he

/-- The values of the component of a homotopy of diagrams of strong maps. -/
theorem strongMaps.component_family {A B N K T : SSet.{u}} {d : A ⟶ B} [Mono d] {p : B ⟶ N}
    (h : T ⊗ Δ[1] ⟶ (strongMaps d p K : SSet.{u})) (v : K _⦋0⦌) (x : T _⦋0⦌) :
    SSet.yonedaEquiv (lift (const (v, x)) (𝟙 Δ[1]) ≫ (α_ K T Δ[1]).hom ≫ strongMaps.family h) =
      (strongMaps.eval d p v ≫ d).app _ (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h)) := by
  refine Eq.trans ?_ (congrArg (fun φ : T ⊗ Δ[1] ⟶ B => SSet.yonedaEquiv
    (lift (const x) (𝟙 Δ[1]) ≫ φ)) (strongMaps.const_family h v))
  rfl

end InfinityCat
