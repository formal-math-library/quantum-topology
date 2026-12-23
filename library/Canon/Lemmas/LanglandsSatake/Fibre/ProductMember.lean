/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ConvolutionMembers
import Canon.Lemmas.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.LanglandsSatake.Fibre.ConvolutionWindows

/-!
# The fibre at the origin of the family of a pair is a member of the product

At the origin the family of a pair is the lift of the first object on graphs times the second.
Its lowest direct image to pairs is the twisted product of the members, so where the classes of
the product are universal the direct image of that to the windows is the member of the product.

## Main results

* `LanglandsSatake.nonempty_member_iso_of_pairFibre`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry MonoidalCategory
  DerivedCategory ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

section Values

variable {A A' B C D D' D'' : Type*} [Category A] [Category A'] [Category B] [Category C]
  [Category D] [Category D'] [Category D'']

/-- The value of a composite of three functors, read off the equation. -/
theorem obj_eq_of_eq_comp (F : A ⥤ B) (G : B ⥤ C) (G' : C ⥤ D) {K : A ⥤ D}
    (hK : K = F ⋙ G ⋙ G') (M : A) : K.obj M = G'.obj (G.obj (F.obj M)) := by
  subst hK
  rfl

/-- The value of a functor of two variables followed by a functor, read off the equation. -/
theorem obj_obj_eq_of_eq_comp (F : A ⥤ A') (E : A' ⥤ B ⥤ D) (G : D ⥤ D') {K : A ⥤ B ⥤ D'}
    (hK : K = F ⋙ E ⋙ (Functor.whiskeringRight _ _ _).obj G) (M : A) (N : B) :
    (K.obj M).obj N = G.obj ((E.obj (F.obj M)).obj N) := by
  subst hK
  rfl

/-- The value of a functor of two variables followed by two functors, read off the equation. -/
theorem obj_obj_eq_of_eq_comp₂ (T : A ⥤ B ⥤ D) (G : D ⥤ D') (G' : D' ⥤ D'') {K : A ⥤ B ⥤ D''}
    (hK : K = T ⋙ (Functor.whiskeringRight _ _ _).obj (G ⋙ G')) (M : A) (N : B) :
    (K.obj M).obj N = G'.obj (G.obj ((T.obj M).obj N)) := by
  subst hK
  rfl

end Values

/-- The cohomology of a direct image, pushed again. -/
theorem obj_holPush_pushHomology {k : Type u} [Field k] [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {P : HolonomicPreservation.{u + 1} k} {S T T' : SmoothVariety k} (π : S ⟶ T) (p : T ⟶ T')
    (M : Hol.{u + 1} S) (n : ℤ) :
    ((P.holPush p).obj (pushHomology (P := P) π M n)).obj = (directImage p.hom).obj
      ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj ((directImage π.hom).obj M.obj))) :=
  rfl

attribute [local instance] smooth_ambientPair smooth_graph_prod_lattice
  MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (ρ : MatrixRealisation k H)
  (B : HopfAlgebra.BorelTorus k H Λ) [MonoidalCategory (ρ.SatakeCategory B)]
  (ψ : ∀ (A C : ρ.SatakeCategory B) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ C).obj c))) (liftPair ρ B A C a b c) n)

include hG in
/-- **The direct image to the windows of the fibre at the origin is the member of the product.** -/
theorem nonempty_member_iso_of_pairFibre {a b : ℕ} (A C : ρ.SatakeCategory B)
    (huniv : IsUniversalFromZero ψ A C a b) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ (P : HolonomicPreservation.{u + 1} k)
      (E : Hol.{u + 1} (prodVariety (graphVariety ρ a b) (ambientVariety ρ a)))
      (_ : E.obj ≅ (singleFunctor _ 0).obj (((externalProduct (graphAmbient ρ a b)
        (ρ.latticeAmbient a k)).obj (windowObj ρ B A a b)).obj (StableSystem.obj C.obj a)))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
      (_ : ((P.holPush (pairSnd ρ b b)).obj (pushHomology (P := P)
        (ObjectProperty.homMk (graphPair ρ a b) :
          prodVariety (graphVariety ρ a b) (ambientVariety ρ a) ⟶ ambientPair ρ b b) E
        (-(jetsDimension k H (2 * a) : ℤ)))).obj ≅ (singleFunctor _ 0).obj N₀),
      Nonempty (N₀ ≅ StableSystem.obj (A ⊗ C).obj b) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  intro P E eE N₀ eN
  obtain ⟨e, he, -⟩ := exists_maps_of_isUniversalFromZero hG ψ a b
  have := he A C huniv
  let A₀ := StableSystem.obj A.obj b
  let C₀ := StableSystem.obj C.obj a
  let d : ℤ := -(jetsDimension k H (2 * a) : ℤ)
  let π : prodVariety (graphVariety ρ a b) (ambientVariety ρ a) ⟶ ambientPair ρ b b :=
    ObjectProperty.homMk (graphPair ρ a b)
  have := (prodVariety (graphVariety ρ a b) (ambientVariety ρ a)).property.1
  have := (ambientPair ρ b b).property.1
  have h₁ : ((twistedProduct ρ a b).obj A₀).obj C₀ = (pairDescent ρ a b).obj
      (((externalProduct (graphAmbient ρ a b) (ρ.latticeAmbient a k)).obj
        ((graphLift ρ a b).obj A₀)).obj C₀) :=
    obj_obj_eq_of_eq_comp (graphLift ρ a b)
      (externalProduct (graphAmbient ρ a b) (ρ.latticeAmbient a k)) (pairDescent ρ a b)
      (K := twistedProduct ρ a b) rfl A₀ C₀
  have h₂ := fun M => obj_eq_of_eq_comp (singleFunctor _ 0) (directImage π.hom)
    (homologyFunctor _ d) (K := pairDescent ρ a b) rfl M
  have h₃ : ((convolution ρ a b).obj A₀).obj C₀ = (directImage (pairSnd ρ b b).hom).obj
      ((singleFunctor _ 0).obj (((twistedProduct ρ a b).obj A₀).obj C₀)) :=
    obj_obj_eq_of_eq_comp₂ (twistedProduct ρ a b) (singleFunctor _ 0)
      (directImage (pairSnd ρ b b).hom) (K := convolution ρ a b) rfl A₀ C₀
  let c : ((convolution ρ a b).obj A₀).obj C₀ ≅ (singleFunctor _ 0).obj N₀ :=
    eqToIso h₃ ≪≫ (directImage (pairSnd ρ b b).hom).mapIso
      ((singleFunctor _ 0).mapIso (eqToIso (h₁.trans (h₂ _)) ≪≫
        (homologyFunctor _ d).mapIso ((directImage π.hom).mapIso eE.symm))) ≪≫
      eqToIso (obj_holPush_pushHomology (P := P) π (pairSnd ρ b b) E d).symm ≪≫ eN
  exact ⟨((singleFunctorCompHomologyFunctorIso _ 0).app N₀).symm ≪≫
    (homologyFunctor _ 0).mapIso ((asIso (e A C) ≪≫ c).symm) ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app _⟩

end LanglandsSatake

end
