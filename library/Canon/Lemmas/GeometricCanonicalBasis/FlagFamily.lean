import Canon.FurtherNotions.GeometricCanonicalBasis.FlagScheme

/-!
# Morphisms to the variety of representations with a stable flag

They are the pairs of a family of representations and a family of flags, one at every vertex, that
it stabilises.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] (out inn : Ω → I) (k : Type u) [Field k] {m : ℕ} (d : I → ℕ)
  (ν : Fin m → I → ℕ)

/-- A morphism from `T` to the variety of representations with a stable flag is the same as a pair
of a family of representations over `T` and a family of flags that it stabilises. -/
noncomputable def flagFamilyRepresentableBy :
    (flagFamilyFunctor out inn k d ν).RepresentableBy (flagScheme out inn k d ν) :=
  (flagSchemeRepresentableBy out inn k d ν).ofIso (stableFlagFunctorIso out inn k d ν)

variable {out inn k d ν}

/-- A morphism to the variety, composed with the projection, is the family of representations of the
pair that the morphism stands for. -/
theorem comp_flagMap {T : Scheme.{u}} (f : T ⟶ flagScheme out inn k d ν) :
    f ≫ flagMap out inn k d ν = ((flagFamilyRepresentableBy out inn k d ν).homEquiv f).1.1 :=
  (congrArg (fun p => p.1.1) ((flagFamilyRepresentableBy out inn k d ν).homEquiv_eq f)).symm

/-- Every family of representations over `T` with a family of stable flags comes from a morphism to
the variety. -/
theorem exists_hom_flagScheme {T : Scheme.{u}} {x : T ⟶ repSpace out inn k d}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T} (h : IsStableFlag x V) :
    ∃ f : T ⟶ flagScheme out inn k d ν, f ≫ flagMap out inn k d ν = x ∧
      ((flagFamilyRepresentableBy out inn k d ν).homEquiv f).1.2 = V := by
  obtain ⟨f, hf⟩ := (flagFamilyRepresentableBy out inn k d ν).homEquiv.surjective ⟨(x, V), h⟩
  exact ⟨f, (comp_flagMap f).trans (congrArg (fun p => p.1.1) hf), congrArg (fun p => p.1.2) hf⟩

end ComparisonTheorems.GeometricCanonicalBasis
