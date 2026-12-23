import Canon.Lemmas.GeometricCanonicalBasis.FlagSchemeBasic

/-!
# Flags without steps

On the graded vector space zero there is exactly one flag without steps.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

instance {n : ℕ} {μ : Fin 0 → ℕ} {T : Scheme.{u}} : Subsingleton (BundleFlag n μ T) where
  allEq V W := by
    ext t r : 3
    obtain rfl : r = 0 := Fin.fin_one_eq_zero r
    rw [V.sub_zero, W.sub_zero]

variable {I Ω : Type u} [Finite I] (out inn : Ω → I) (k : Type u) [Field k]

/-- On the graded vector space zero a flag without steps is no further datum. -/
theorem isIso_flagMap_zero (ν : Fin 0 → I → ℕ) : IsIso (flagMap out inn k 0 ν) := by
  have V (i : I) := (nonempty_bundleFlag (μ := fun r => ν r i) (n := 0) (by simp)
    (repSpace out inn k 0)).some
  obtain ⟨f, hf, -⟩ := exists_hom_flagScheme (x := 𝟙 (repSpace out inn k 0)) (V := V)
    fun t r h v _ => by
      obtain rfl : r = 0 := Fin.fin_one_eq_zero r
      rw [BundleFlag.sub_zero]
      trivial
  refine ⟨f, ?_, hf⟩
  refine (flagFamilyRepresentableBy out inn k 0 ν).homEquiv.injective
    (Subtype.ext (Prod.ext ?_ (Subsingleton.elim _ _)))
  rw [← comp_flagMap, ← comp_flagMap, Category.assoc, hf, Category.comp_id, Category.id_comp]

end ComparisonTheorems.GeometricCanonicalBasis
