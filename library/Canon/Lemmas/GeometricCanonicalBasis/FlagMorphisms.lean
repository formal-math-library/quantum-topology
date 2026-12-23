import Canon.Lemmas.GeometricCanonicalBasis.FlagFamily

/-!
# Morphisms to the scheme of stable flags

A morphism `f` to the scheme of the representations with a stable flag is the same as the family of
representations `f ≫ flagMap` together with the flag `flagPoint f`. Both are compatible with
composition.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {T T' : Scheme.{u}}

/-- Families of representations are equal if their matrices are. -/
theorem hom_repSpace_ext {x y : T ⟶ repSpace out inn k d}
    (h : x ≫ (repSpace out inn k d ↘ Spec (.of k)) = y ≫ (repSpace out inn k d ↘ Spec (.of k)))
    (h' : ∀ a, pointMatrix x a = pointMatrix y a) : x = y :=
  AffineSpace.hom_ext h fun a => congrFun (congrFun (h' a.1) a.2.1) a.2.2

variable [Finite I]

/-- The flag of graded subbundles that belongs to a morphism to the scheme of stable flags. -/
noncomputable def flagPoint (f : T ⟶ flagScheme out inn k d ν) (i : I) :
    BundleFlag (d i) (fun r => ν r i) T :=
  ((flagFamilyRepresentableBy out inn k d ν).homEquiv f).1.2 i

/-- The flag that belongs to a point of the flag scheme is stable under the representation. -/
theorem isStableFlag_flagPoint (f : T ⟶ flagScheme out inn k d ν) :
    IsStableFlag (f ≫ flagMap out inn k d ν) (flagPoint f) := by
  rw [comp_flagMap]
  exact ((flagFamilyRepresentableBy out inn k d ν).homEquiv f).2

/-- The flag of a composite is the pullback of the flag. -/
theorem flagPoint_comp (g : T' ⟶ T) (f : T ⟶ flagScheme out inn k d ν) (i : I) :
    flagPoint (g ≫ f) i = (flagPoint f i).pullback g :=
  congrArg (fun p => p.1.2 i) ((flagFamilyRepresentableBy out inn k d ν).homEquiv_comp g f)

/-- A morphism to the scheme of stable flags is determined by its representation and its flag. -/
theorem hom_flagScheme_ext {f g : T ⟶ flagScheme out inn k d ν}
    (h : f ≫ flagMap out inn k d ν = g ≫ flagMap out inn k d ν)
    (h' : ∀ i, flagPoint f i = flagPoint g i) : f = g := by
  refine (flagFamilyRepresentableBy out inn k d ν).homEquiv.injective
    (Subtype.ext (Prod.ext ?_ (funext h')))
  rw [← comp_flagMap, ← comp_flagMap, h]

/-- A stable flag is the flag of a morphism to the scheme of stable flags. -/
theorem IsStableFlag.exists_flagPoint_eq {x : T ⟶ repSpace out inn k d}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T} (h : IsStableFlag x V) :
    ∃ f : T ⟶ flagScheme out inn k d ν, f ≫ flagMap out inn k d ν = x ∧ flagPoint f = V :=
  exists_hom_flagScheme h

end ComparisonTheorems.GeometricCanonicalBasis
