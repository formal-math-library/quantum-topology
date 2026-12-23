import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AdicResolution
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AdicUnits
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Sheaf
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Basic
import Canon.Lemmas.StatementNotions.EtaleCohomology.Torsion

/-!
# The Tate modules of a resolution of the units

The Tate modules of a resolution of the functor of units resolve the Tate module of the units.

## Main results

* `exact_tateAugmentation`: the beginning of the resolution.
* `exact_tateComplex`: it is exact in positive degrees on rings over which all étale covers
  split.
-/

universe u

open CategoryTheory StatementNotions StatementNotions.EtaleCohomology
  StatementNotions.EtaleCohomology.FunctorComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {k : Type u} [CommRing k] (ℓ : ℕ) [Fact ℓ.Prime] (J : UnitsResolution.{u, u} k)

/-- The augmentation of a resolution of the units. -/
def unitsAugmentation : unitsFunctor k ⟶ J.X 0 where
  app A := AddCommGrpCat.ofHom (J.ε A)
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦ (J.map_ε f.hom a.toMul).symm)

/-- The augmentation of the Tate modules of a resolution of the units. -/
noncomputable def tateAugmentation :
    unitsFunctor k ⋙ rationalTate ℓ ⟶ (tateComplex ℓ J.toFlasqueComplex).X 0 :=
  Functor.whiskerRight (unitsAugmentation J) (rationalTate ℓ)

variable {ℓ}

/-- The Tate module of the units embeds into that of the first term of a resolution. -/
theorem injective_tateAugmentation (A : CommAlgCat.{u} k) :
    Function.Injective ((tateAugmentation ℓ J).app A) :=
  injective_rationalTate_map fun _ _ h ↦ J.ε_injective A (h.trans (map_zero _).symm)

/-- The image of the Tate module of the units is the kernel of the first differential. -/
theorem exact_tateAugmentation (A : CommAlgCat.{u} k) :
    Function.Exact ((tateAugmentation ℓ J).app A)
      (((tateComplex ℓ J.toFlasqueComplex).differential 0).app A) :=
  exact_rationalTate_map_of_injective (J.ε_injective A) fun x ↦ J.d_eq_zero_iff (R := A) x

/-- The Tate modules of a resolution of the units are exact in positive degrees on rings over which
all étale covers split. -/
theorem exact_tateComplex {A : CommAlgCat.{u} k} [HasEtaleSections A] (hA : IsUnit (ℓ : A))
    (n : ℕ) : Function.Exact (((tateComplex ℓ J.toFlasqueComplex).differential n).app A)
      (((tateComplex ℓ J.toFlasqueComplex).differential (n + 1)).app A) := fun y ↦ by
  have hℓ := (Fact.out : ℓ.Prime).ne_zero
  refine ⟨fun hy ↦ exists_rationalTate_map_eq (f := (J.differential n).app A)
    (g := (J.differential (n + 1)).app A) (fun x ↦ J.exists_nsmul_eq (R := A) hℓ x) ?_
    (fun b hb hb' ↦ ?_) hy, ?_⟩
  · exact congr_arg (fun f ↦ f.app A) (J.differential_comp n)
  · obtain ⟨S, _, _, _, _, _, _, y, hy, hy'⟩ := J.exists_cover_torsion (R := A) hℓ hA hb hb'
    obtain ⟨s⟩ := HasEtaleSections.nonempty_algHom (C := A) S
    refine ⟨J.map n (s.restrictScalars k) y, by rw [← map_nsmul, hy, map_zero], ?_⟩
    refine (J.d_map n (s.restrictScalars k) y).trans ?_
    rw [hy', ← J.map_comp (n + 1)]
    exact (congr_arg (fun f ↦ J.map (n + 1) f b) (AlgHom.ext s.commutes)).trans (J.map_id (n + 1) b)
  · rintro ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (congr_arg (fun f ↦ f.app A)
      ((tateComplex ℓ J.toFlasqueComplex).differential_comp n)) x

end ComparisonTheorems.GeometricCanonicalBasis
