import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.UniformLifts
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedTorsors
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.TransformationClasses

/-!
# Classes of paths to torsors with reductions

Let a map of prestacks be joined on the torsors of a smaller group to the formation of induced
torsors.  A diagram of torsors mapped over the identity of algebras to the torsors induced from a
diagram of the smaller group then has a class of paths from the image of the point of the smaller
diagram to its own point, natural in the diagrams and in the index.

## Main definitions

* `LanglandsSpectral.inductionClass`

## Main results

* `LanglandsSpectral.inductionClass_natural`, `LanglandsSpectral.map_inductionClass`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open DerivedGeometry DerivedGeometry.TorsorValues DerivedGeometry.ClassicalPrestack InfinityCat
open HigherCat (hoMap hoVertex edgeHom)
open HopfAlgebra RightComodule

noncomputable section

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.Smooth k H] [Algebra.FiniteType k H] {π : H →ₐc[k] H'}
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {Z BG : Prestack k} {φ : Z.obj ⟶ BG.obj}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z.obj}
  {K₁ : (ClassicalPrestack.torsors k H').animatedPoints.left ⊗ Δ[1] ⟶ BG.obj.left}
  (hK₀ : SSet.ι₀ ≫ K₁ = (ψ' ≫ φ).left)
  (hK₁ : SSet.ι₁ ≫ K₁ =
    (ClassicalPrestack.animatedPointsMap (inducedTorsors π hμ) ≫ ψ).left)
  (hK : K₁ ≫ BG.obj.hom = fst _ _ ≫ (ClassicalPrestack.torsors k H').animatedPoints.hom)
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] {D : C ⥤ CommAlgCat.{u} k}

/-- The points of induced torsors are the points of the smaller torsors for the composite map. -/
theorem point_inducedTorsors (G : C ⥤ LocallyTrivialTorsor k H')
    (h : G ⋙ LocallyTrivialTorsor.forget k H' = D)
    (hI : (G ⋙ inducedFunctor π hμ) ⋙ LocallyTrivialTorsor.forget k H = D) :
    point (ClassicalPrestack.animatedPointsMap (inducedTorsors π hμ) ≫ ψ) G h =
      point ψ (G ⋙ inducedFunctor π hμ) hI :=
  Subtype.ext rfl

variable (G : C ⥤ LocallyTrivialTorsor k H) {h : G ⋙ LocallyTrivialTorsor.forget k H = D}
  (G' : C ⥤ LocallyTrivialTorsor k H') {h' : G' ⋙ LocallyTrivialTorsor.forget k H' = D}
  {hI : (G' ⋙ inducedFunctor π hμ) ⋙ LocallyTrivialTorsor.forget k H = D}

/-- **The class of paths from the image of the point of a reduction to the point.** -/
def inductionClass {τ : G ⟶ G' ⋙ inducedFunctor π hμ} (hτ : IsOverId h hI τ) :
    hoVertex (point (ψ' ≫ φ) G' h') ⟶ hoVertex (point ψ G h) :=
  haveI : SSet.KanComplex (mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom) :=
    BG.property.kanComplex_mapOver _
  haveI := isIso_hom (arrowClassOf ψ hτ)
  changeClass hK₀ hK₁ hK G' h' ≫ eqToHom (congrArg hoVertex (point_inducedTorsors hμ G' h' hI)) ≫
    inv (arrowClassOf ψ hτ)

/-- It is characterised by its composite with the class of the transformation. -/
theorem inductionClass_comp {τ : G ⟶ G' ⋙ inducedFunctor π hμ} (hτ : IsOverId h hI τ) :
    inductionClass hμ hK₀ hK₁ hK G G' (h' := h') hτ ≫ arrowClassOf ψ hτ =
      changeClass hK₀ hK₁ hK G' h' ≫
        eqToHom (congrArg hoVertex (point_inducedTorsors hμ G' h' hI)) := by
  simp [inductionClass]

variable {G G'} {G₁ : C ⥤ LocallyTrivialTorsor k H}
  {h₁ : G₁ ⋙ LocallyTrivialTorsor.forget k H = D} {G₁' : C ⥤ LocallyTrivialTorsor k H'}
  {h₁' : G₁' ⋙ LocallyTrivialTorsor.forget k H' = D}
  {hI₁ : (G₁' ⋙ inducedFunctor π hμ) ⋙ LocallyTrivialTorsor.forget k H = D}

/-- **It is natural in compatible transformations of the diagrams.** -/
theorem inductionClass_natural {τ : G ⟶ G' ⋙ inducedFunctor π hμ} (hτ : IsOverId h hI τ)
    {τ₁ : G₁ ⟶ G₁' ⋙ inducedFunctor π hμ} (hτ₁ : IsOverId h₁ hI₁ τ₁) {η : G ⟶ G₁}
    (hη : IsOverId h h₁ η) {η' : G' ⟶ G₁'} (hη' : IsOverId h' h₁' η')
    (w : ∀ z, η.app z ≫ τ₁.app z = τ.app z ≫ (inducedFunctor π hμ).map (η'.app z)) :
    arrowClassOf (ψ' ≫ φ) hη' ≫ inductionClass hμ hK₀ hK₁ hK G₁ G₁' hτ₁ =
      inductionClass hμ hK₀ hK₁ hK G G' hτ ≫ arrowClassOf ψ hη := by
  have : SSet.KanComplex
      (mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom) :=
    BG.property.kanComplex_mapOver _
  have := isIso_hom (arrowClassOf ψ hτ₁)
  have hIη : IsOverId hI hI₁ (Functor.whiskerRight η' (inducedFunctor π hμ)) := fun z =>
    hη' z
  have hw : η ≫ τ₁ = τ ≫ Functor.whiskerRight η' (inducedFunctor π hμ) :=
    NatTrans.ext (funext fun z => w z)
  have he : arrowClassOf ψ hη ≫ arrowClassOf ψ hτ₁ =
      arrowClassOf ψ hτ ≫ arrowClassOf ψ hIη := by
    rw [arrowClassOf_comp, arrowClassOf_comp]
    exact congrArg edgeHom (arrow_congr ψ hw _ _)
  have hm : arrowClassOf (ClassicalPrestack.animatedPointsMap (inducedTorsors π hμ) ≫ ψ) hη' ≫
      eqToHom (congrArg hoVertex (point_inducedTorsors hμ G₁' h₁' hI₁)) =
        eqToHom (congrArg hoVertex (point_inducedTorsors hμ G' h' hI)) ≫
          arrowClassOf ψ hIη :=
    eq_of_heq ((CategoryTheory.comp_eqToHom_heq _ _).trans ((arrowClassOf_comp_based
      ψ (inducedTorsors π hμ)
      (inducedFunctor π hμ) rfl hη' hIη).trans (CategoryTheory.eqToHom_comp_heq _ _).symm))
  rw [← cancel_mono (arrowClassOf ψ hτ₁), Category.assoc, Category.assoc, inductionClass_comp, he,
    ← Category.assoc (inductionClass hμ hK₀ hK₁ hK G G' hτ), inductionClass_comp,
    ← Category.assoc, changeClass_natural hK₀ hK₁ hK hη', Category.assoc, hm, Category.assoc]

variable (ι : C' ⥤ C) {D' : C' ⥤ CommAlgCat.{u} k} (hD : ι ⋙ D = D')
  {G₂ : C' ⥤ LocallyTrivialTorsor k H} {h₂ : G₂ ⋙ LocallyTrivialTorsor.forget k H = D'}
  {G₂' : C' ⥤ LocallyTrivialTorsor k H'} {h₂' : G₂' ⋙ LocallyTrivialTorsor.forget k H' = D'}
  {hI₂ : (G₂' ⋙ inducedFunctor π hμ) ⋙ LocallyTrivialTorsor.forget k H = D'}

/-- **Restriction of the index restricts it.** -/
theorem map_inductionClass {τ : G ⟶ G' ⋙ inducedFunctor π hμ} (hτ : IsOverId h hI τ)
    {τ₂ : G₂ ⟶ G₂' ⋙ inducedFunctor π hμ} (hτ₂ : IsOverId h₂ hI₂ τ₂) (e : ι ⋙ G = G₂)
    (e' : ι ⋙ G' = G₂') (w : ∀ z, HEq (τ.app (ι.obj z)) (τ₂.app z)) :
    HEq ((hoMap (InfinityCat.mapOver.precomp (nerveMap ι) (nerveMap_index_comp ι hD)
        BG.obj.hom)).map (inductionClass hμ hK₀ hK₁ hK G G' (h' := h') hτ))
      (inductionClass hμ hK₀ hK₁ hK G₂ G₂' (h' := h₂') hτ₂) := by
  subst e e'
  let P := InfinityCat.mapOver.precomp (nerveMap ι) (nerveMap_index_comp ι hD) BG.obj.hom
  have : SSet.KanComplex
      (mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom) :=
    BG.property.kanComplex_mapOver _
  have : SSet.KanComplex
      (mapOver (nerveMap D' ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom) :=
    BG.property.kanComplex_mapOver _
  have := isIso_hom (arrowClassOf ψ hτ)
  have := isIso_hom (arrowClassOf ψ hτ₂)
  have hG : hoVertex (point ψ (ι ⋙ G) h₂) = (hoMap P).obj (hoVertex (point ψ G h)) :=
    congrArg hoVertex (Subtype.ext rfl)
  have hG' : hoVertex (point (ψ' ≫ φ) (ι ⋙ G') h₂') =
      (hoMap P).obj (hoVertex (point (ψ' ≫ φ) G' h')) := congrArg hoVertex (Subtype.ext rfl)
  have hGI : hoVertex (point ψ ((ι ⋙ G') ⋙ inducedFunctor π hμ) hI₂) =
      (hoMap P).obj (hoVertex (point ψ (G' ⋙ inducedFunctor π hμ) hI)) :=
    congrArg hoVertex (Subtype.ext rfl)
  have ha : HEq ((hoMap P).map (arrowClassOf ψ hτ)) (arrowClassOf ψ hτ₂) :=
    (map_arrowClassOf ψ ι hD hτ h₂ hI₂).trans
      (arrowClassOf_heq ψ (hτ.whiskerLeft ι h₂ hI₂) hτ₂ rfl rfl w)
  have hc : HEq ((hoMap P).map (changeClass hK₀ hK₁ hK G' h' ≫
      eqToHom (congrArg hoVertex (point_inducedTorsors (ψ := ψ) hμ G' h' hI))))
      (changeClass hK₀ hK₁ hK (ι ⋙ G') h₂' ≫
        eqToHom (congrArg hoVertex (point_inducedTorsors (ψ := ψ) hμ (ι ⋙ G') h₂' hI₂))) := by
    rw [Functor.map_comp, eqToHom_map]
    exact (CategoryTheory.comp_eqToHom_heq _ _).trans
      ((map_changeClass hK₀ hK₁ hK ι hD G' h' h₂').trans
      (CategoryTheory.comp_eqToHom_heq _ _).symm)
  simp only [inductionClass, Functor.map_comp, Functor.map_inv, ← Category.assoc]
  rw [← Functor.map_comp]
  exact heq_comp_inv hG'.symm hG.symm hGI.symm hc ha

end LanglandsSpectral

end
