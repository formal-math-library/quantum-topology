import Canon.Lemmas.CategoryTheory.FibreFunctor.Pairs
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Primitive

/-!
# The image in the Lie algebra does not depend on the Tannakian pair

Two identifications of the Satake category with representations, over the fibre functor, differ by
an isomorphism of the two groups.  It carries the image of a primitive class in the one Lie algebra
to its image in the other.

## Main results

* `SatakeTheory.exists_bialgEquiv_isLieAlgebraImage_iff`: the isomorphism.
-/

universe w v u t s

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt
  HasDerivedCategory.standard

section

open FibreFunctor HopfAlgebra

variable {k : Type s} [Field k] {C : Type u} [Category.{t} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{s} k) [F.Monoidal] {A : Type v} [CommRing A] [HopfAlgebra k A] {A' : Type w}
  [CommRing A'] [HopfAlgebra k A'] {S : FDComod k A ⥤ C} [S.Monoidal] [S.IsEquivalence]
  (β : S ⋙ F ≅ FDComod.forgetModule) [β.hom.IsMonoidal] {S' : FDComod k A' ⥤ C} [S'.Monoidal]
  [S'.IsEquivalence] (β' : S' ⋙ F ≅ FDComod.forgetModule) [β'.hom.IsMonoidal]

/-- Two identifications over one fibre functor differ by an isomorphism, for which endomorphisms of
the functor act as corresponding vectors. -/
theorem exists_bialgEquiv_differential_iff : ∃ φ : A ≃ₐc[k] A', ∀ (N : F ⟶ F)
    (ξ : PointDerivation k A'), (∀ V, N.app (S.obj V) ≫ β.hom.app V = β.hom.app V ≫
        ModuleCat.ofHom (PointDerivation.differential V
          (PointDerivation.map (φ : A →ₐc[k] A') ξ))) ↔
      ∀ V, N.app (S'.obj V) ≫ β'.hom.app V =
        β'.hom.app V ≫ ModuleCat.ofHom (PointDerivation.differential V ξ) := by
  obtain ⟨φ, hφ⟩ := exists_bialgEquiv_act_iff F β β'
  exact ⟨φ, fun N ξ => hφ N _ (PointDerivation.toForm k A' ξ) fun b => rfl⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} [MonoidalCategory (ρ.SatakeCategory P)]
  [(ρ.cohomology P γ).Monoidal] {A : Type v} [CommRing A] [HopfAlgebra k A] {A' : Type w}
  [CommRing A'] [HopfAlgebra k A'] {S : FDComod k A ⥤ ρ.SatakeCategory P} [S.Monoidal]
  [S.IsEquivalence] (β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule) [β.hom.IsMonoidal]
  {S' : FDComod k A' ⥤ ρ.SatakeCategory P} [S'.Monoidal] [S'.IsEquivalence]
  (β' : S' ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule) [β'.hom.IsMonoidal]

/-- **The image of a primitive class does not depend on the Tannakian pair**, up to an isomorphism
of the two groups. -/
theorem exists_bialgEquiv_isLieAlgebraImage_iff (hG : HopfAlgebra.IsReductive k H)
    (hγ : ∀ n, IsFundamentalClass (γ n)) : ∃ φ : A ≃ₐc[k] A', ∀ (a : ℕ) (x : LevelClasses ρ a)
      (ξ : HopfAlgebra.PointDerivation k A'),
      IsLieAlgebraImage ρ γ P S β x (HopfAlgebra.PointDerivation.map (φ : A →ₐc[k] A') ξ) ↔
        IsLieAlgebraImage ρ γ P S' β' x ξ := by
  obtain ⟨φ, hφ⟩ := exists_bialgEquiv_differential_iff (ρ.cohomology P γ) β β'
  refine ⟨φ, fun a x ξ => ?_⟩
  rw [isLieAlgebraImage_iff hG hγ, isLieAlgebraImage_iff hG hγ]
  exact and_congr (iff_of_true ‹_› ‹_›) (and_congr (iff_of_true ‹_› ‹_›)
    (and_congr_right fun _ => exists_congr fun η => and_congr_right fun _ => hφ η ξ))

end SatakeTheory

end
