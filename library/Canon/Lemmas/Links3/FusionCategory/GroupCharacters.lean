import Canon.Lemmas.TensorCat.ClassFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.TensorCat.Verlinde

/-!
# Fusion characters of the categories of graded vector spaces

The characters of the fusion ring of `Vec_G^ω` are the homomorphisms of monoids from the finite
group `G` to the multiplicative monoid (`Published3.isFusionCharacter_vecG_iff_exists_monoidHom`).
-/

namespace Published3

open CategoryTheory TensorCat

/-- The characters of the fusion ring of `Vec_G^ω`, read on the group, are the homomorphisms from
`G` to the multiplicative monoid. -/
theorem isFusionCharacter_vecG_iff_exists_monoidHom {k : Type*} [Field k] [IsAlgClosed k]
    {G : Type*} [Group G] [Fintype G] (ω : groupCohomology.mulCocycles₃ G kˣ)
    [Fintype (SimpleClass (VecG k ω))] {R : Type*} [CommSemiring R]
    (χ : SimpleClass (VecG k ω) → R) :
    IsFusionCharacter k χ ↔ ∃ f : G →* R, ∀ g, χ (VecG.simpleClassEquiv k ω g) = f g := by
  classical
  have h1 (g h : G) : ∑ c : SimpleClass (VecG k ω),
      (fusionCoeff k (VecG.simpleClassEquiv k ω g).out (VecG.simpleClassEquiv k ω h).out c.out : R)
        * χ c = χ (VecG.simpleClassEquiv k ω (g * h)) := by
    rw [← VecG.sum_simpleClassEquiv, Finset.sum_eq_single (g * h)]
    · rw [VecG.fusionCoeff_out_simpleClassEquiv, if_pos rfl, Nat.cast_one, one_mul]
    · intro l _ hl
      rw [VecG.fusionCoeff_out_simpleClassEquiv, if_neg hl.symm, Nat.cast_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [IsFusionCharacter, VecG.unit_eq_simpleClassEquiv_one]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨⟨⟨fun g => χ (VecG.simpleClassEquiv k ω g), h2⟩, fun g h => by rw [h3, h1]⟩,
      fun _ => rfl⟩
  · rintro ⟨f, hf⟩
    refine ⟨(hf 1).trans (map_one f), fun a b => ?_⟩
    obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv k ω).surjective a
    obtain ⟨h, rfl⟩ := (VecG.simpleClassEquiv k ω).surjective b
    rw [h1, hf, hf, hf, map_mul]

end Published3
