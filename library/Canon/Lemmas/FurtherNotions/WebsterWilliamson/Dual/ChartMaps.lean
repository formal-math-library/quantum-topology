import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Systems
import Canon.StatementNotions.WebsterWilliamson.Adic.ChartImage

/-!
# The map of a chart to the quotient stack

A point of a quotient stack with values in an algebra `A` is a map from the spectrum of `A` to the
quotient stack. So the inverse images on charts are inverse images for maps of quotient stacks.

## Main definitions

* `WebsterWilliamson.QuotientStack.ofPoint x`: the map of quotient stacks that belongs to a
  point `x`.
* `WebsterWilliamson.QuotientStack.identityPoint k A`: the universal point of the spectrum of `A`.
* `WebsterWilliamson.Weil.ofPointIso`: the inverse image on a chart.
-/

open CategoryTheory FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

namespace QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {A : Type} [CommRing A] [Algebra k A]

/-- The map from the spectrum of an algebra to a quotient stack that belongs to a point. -/
def ofPoint (x : S.Points A) : Map (affineStack k A) S where
  onGroup _ := 1
  onPoints (f : A →ₐ[k] _) := mapPoint f x
  onGroup_mapGroup _ _ := (map_one _).symm
  onPoints_mapPoint _ _ := mapPoint_comp _ _ x
  onPoints_smul _ _ := (one_smul _ _).symm

theorem isSmooth_ofPoint {x : S.Points A} (hx : IsSmooth x) : (ofPoint x).IsSmooth := by
  intro C _ _ (u : A →ₐ[k] C) hu D _ _ J hJ y f g h
  obtain ⟨f₀, g', h₁, h₂, h₃⟩ := hx D J hJ y (f.comp u) g (by rwa [mapPoint_comp])
  obtain ⟨f₁, _, h₄, _, (h₅ : f₁.comp u = f₀)⟩ := hu D J hJ f₀ f ⟨⟩ h₁.symm
  refine ⟨f₁, g', h₄, h₂, (congrArg (g' • ·) ?_).trans h₃⟩
  rw [← h₅]
  exact (mapPoint_comp _ _ x).symm

variable (k A) in
/-- The universal point of the spectrum of an algebra. -/
def identityPoint : (affineStack k A).Points A := AlgHom.id k A

theorem isSmooth_identityPoint : IsSmooth (identityPoint k A) :=
  fun _ _ _ _ _ y _ _ h ↦ ⟨y, 1, h.symm, rfl, rfl⟩

end QuotientStack

open QuotientStack LisseEtale

namespace Weil

variable {k : Type} [Field k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x) (R : Type) [CommRing R]

/-- The inverse image of sheaves on a chart, as an inverse image for a map of quotient stacks. -/
def sheafOfPointIso : sheafChartImage F hx R ≅ sheafInverseImage F (isSmooth_ofPoint hx) R ⋙
    sheafChartImage F isSmooth_identityPoint R :=
  NatIso.ofComponents fun K ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents fun p ↦ Iso.refl _)

/-- The inverse image of Weil systems on a chart, as an inverse image for a map of quotient
stacks. -/
def ofPointIso [Fintype k] [Algebra.IsAlgebraic k F] : chartImage F hx R ≅
    inverseImage F (isSmooth_ofPoint hx) R ⋙ chartImage F isSmooth_identityPoint R :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (Functor.isoWhiskerLeft V.obj.a (sheafOfPointIso F hx R)) (NatTrans.ext (funext fun _ ↦
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext
        (LinearMap.ext fun _ ↦ rfl))))))) fun f ↦ ObjectProperty.hom_ext _
          (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun n ↦
            (sheafOfPointIso F hx R).hom.naturality (f.hom.f.app n))))

end Weil

end WebsterWilliamson
