import Canon.Lemmas.GeometricCanonicalBasis.FlagBasic
import Canon.Lemmas.GeometricCanonicalBasis.FlagFamily

/-!
# First properties of the variety of representations with a stable flag
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] (out inn : Ω → I) (k : Type u) [Field k] {m : ℕ} (d : I → ℕ)
  (ν : Fin m → I → ℕ)

/-- There are no flags of type `ν` when its members do not add up to the dimension vector. -/
theorem isEmpty_flagScheme {i : I} (h : ∑ r, ν r i ≠ d i) :
    IsEmpty (flagScheme out inn k d ν) := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  exact h (((flagFamilyRepresentableBy out inn k d ν).homEquiv (𝟙 _)).1.2 i).sum_eq

/-- There are flags of type `ν` exactly when its members add up to the dimension vector. -/
theorem nonempty_flagScheme_iff :
    Nonempty (flagScheme out inn k d ν) ↔ ∀ i, ∑ r, ν r i = d i := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · by_contra hi
    exact (isEmpty_flagScheme out inn k d ν hi).false h.some
  · have V (i : I) := (nonempty_bundleFlag (h i) (Spec (.of k))).some
    let x : Spec (.of k) ⟶ repSpace out inn k d := AffineSpace.homOfVector (𝟙 _) 0
    have hx (a : Ω) : pointMatrix x a = 0 := by
      ext p q
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    obtain ⟨f, -, -⟩ := exists_hom_flagScheme (x := x) (V := V) fun t r a v _ => by
      rw [hx, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
      exact zero_mem _
    exact ⟨f (default : PrimeSpectrum k)⟩

omit [Finite I] in
/-- Every flag with a single quotient is stable. -/
theorem isStableFlag_of_fin_one {ν : Fin 1 → I → ℕ} {T : Scheme.{u}} (x : T ⟶ repSpace out inn k d)
    (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T) : IsStableFlag x V := by
  intro t r h v hv
  obtain rfl | rfl : r = 0 ∨ r = Fin.last 1 :=
      (by decide : ∀ r : Fin (1 + 1), r = 0 ∨ r = Fin.last 1) r
  · rw [BundleFlag.sub_zero]
    trivial
  · rw [BundleFlag.sub_last, Submodule.mem_bot] at hv ⊢
    rw [hv, Matrix.mulVec_zero]

/-- A flag with one quotient is no further datum. -/
theorem isIso_flagMap (ν : Fin 1 → I → ℕ) (h : ν 0 = d) : IsIso (flagMap out inn k d ν) := by
  have V (i : I) := (nonempty_bundleFlag (μ := fun r => ν r i) (n := d i) (by simp [h])
    (repSpace out inn k d)).some
  obtain ⟨f, hf, -⟩ := exists_hom_flagScheme (isStableFlag_of_fin_one out inn k d (𝟙 _) V)
  refine ⟨f, ?_, hf⟩
  refine (flagFamilyRepresentableBy out inn k d ν).homEquiv.injective
    (Subtype.ext (Prod.ext ?_ (Subsingleton.elim _ _)))
  rw [← comp_flagMap, ← comp_flagMap, Category.assoc, hf, Category.comp_id, Category.id_comp]

end ComparisonTheorems.GeometricCanonicalBasis
