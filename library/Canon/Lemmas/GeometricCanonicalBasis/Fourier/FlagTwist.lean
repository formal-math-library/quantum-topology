import Canon.Lemmas.GeometricCanonicalBasis.FlagLinearForm
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Iteration

/-!
# The twist of a representation with a stable flag

For a representation with a stable flag we replace the matrices of the arrows in `A` by the matrices
of a representation for which these arrows are turned round. The last coordinate of the twist is the
pairing of the old and the new matrices.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {m : ℕ}
  {ν : Fin m → I → ℕ} {A : Set Ω}

/-- An entry of a matrix of an arrow in `A` is determined by its place among all entries. -/
theorem injective_arrowEntry : Function.Injective fun b : ArrowEntry out inn d A =>
    (⟨b.1, b.2⟩ : Σ a, Fin (d (inn a)) × Fin (d (out a))) := by
  rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨a', ha'⟩, b'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq h
  rfl

variable [Finite I] [∀ a, Decidable (a ∈ A)] [Fintype A]

variable (out inn k d ν A) in
/-- The twist in the coordinates of the arrows in `A` of the zero section over the representations
with a stable flag is given by the pairing. -/
theorem twistPoint_flagMap : twistPoint (fun b : ArrowEntry out inn d A => ⟨b.1, b.2⟩) 1
    ((𝔸(ArrowEntry out inn d A; flagScheme out inn k d ν) ↘ flagScheme out inn k d ν) ≫
      flagMap out inn k d ν ≫ affinePoint (𝟙 (repSpace out inn k d)) 0) (AffineSpace.coord _) =
    affinePoint (AffineSpace.map _ (flagForget out inn k d ν (Subtype.val : {a // a ∉ A} → Ω)))
      (flagPairing out inn k d ν A) ≫
        AffineSpace.map PUnit.{u + 1} (repExtend (flagMap _ _ k d ν)) := by
  let p := 𝔸(ArrowEntry out inn d A; flagScheme out inn k d ν) ↘ flagScheme out inn k d ν
  have hx : (p ≫ flagMap out inn k d ν ≫ affinePoint (𝟙 (repSpace out inn k d)) 0) ≫
      (AffineLine (repSpace out inn k d) ↘ repSpace out inn k d) = p ≫ flagMap out inn k d ν := by
    rw [Category.assoc, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
  rw [affinePoint_map, twistPoint, hx]
  congr 1
  · refine AffineSpace.hom_ext ?_ fun b => ?_
    · rw [AffineSpace.homOfVector_over, repExtend, Category.assoc, Category.assoc,
        AffineSpace.homOfVector_over, AffineSpace.map_over_assoc, flagForget_flagMap_assoc,
        repForget_over]
    · rw [AffineSpace.homOfVector_appTop_coord]
      by_cases hb : b.1 ∈ A
      · refine (injective_arrowEntry.extend_apply _ _ ⟨⟨b.1, hb⟩, b.2⟩).trans ?_
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        refine Eq.trans ?_ (congrArg _ (repExtend_appTop_coord (flagMap _ _ k d ν)
          ⟨⟨b.1, hb⟩, b.2⟩).symm)
        exact (AffineSpace.map_appTop_coord _ _).symm
      · rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hb (hq ▸ q.1.2)]
        have h : (p ≫ flagMap out inn k d ν) ≫
            repForget out inn k d (Subtype.val : {a // a ∉ A} → Ω) =
              (AffineSpace.map _ (flagForget out inn k d ν (Subtype.val : {a // a ∉ A} → Ω)) ≫
                repExtend (flagMap _ _ k d ν)) ≫ repForget out inn k d Subtype.val := by
          rw [Category.assoc, Category.assoc, (isPullback_repExtend _).w,
            AffineSpace.map_over_assoc, flagForget_flagMap]
        have := congrArg (fun z => pointMatrix z ⟨b.1, hb⟩ b.2.1 b.2.2) h
        rwa [pointMatrix_comp_repForget, pointMatrix_comp_repForget] at this
  · rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      affinePoint_appTop, map_zero, zero_add, Int.cast_one, one_mul, flagPairing]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rfl

end ComparisonTheorems.GeometricCanonicalBasis
