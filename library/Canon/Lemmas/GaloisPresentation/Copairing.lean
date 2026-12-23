import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.Bimod.Grading
import Canon.Lemmas.Bimod.GradedCopairing
import Canon.Lemmas.TensorCat.GradingEpi

/-!
# The homogeneous parts of a central copairing

Let `γ` be a grading of a linear monoidal category `D` by a group `G`, `B` an algebra of `D`
and `b : 𝟙 ⟶ B ⊗ B` a copairing. As the unit object has degree `1`, `b` is the sum of its parts
`b_g = b ≫ (P_g ⊗ P_{g⁻¹})`, where `P_g` is the projection of `B` onto its part of degree `g`.
If `b` is central and splits the product, `G` has prime order `p`, and `B` is connected and not
of degree `1`, then each part has the same product: `μ(b_g) = p⁻¹ • η`.

* `TensorCat.Grading.comp_proj_whiskerRight`: projecting the first leg of a copairing projects
  the second leg.
* `TensorCat.Grading.copairing_proj_mul`: `μ(b_g) = p⁻¹ • η`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

namespace Grading

section Copairing

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] {G : Type*} [Group G] [DecidableEq G] (γ : Grading G D) (B : Mon D)

/-- Projecting the first leg of a copairing onto its part of degree `g` projects the second leg
onto its part of degree `g⁻¹`. -/
theorem comp_proj_whiskerRight (b : 𝟙_ D ⟶ B.X ⊗ B.X) (g : G) :
    b ≫ γ.proj g B.X ▷ B.X = b ≫ (γ.proj g B.X ⊗ₘ γ.proj g⁻¹ B.X) :=
  γ.comp_whiskerRight_proj B.X B.X b g

end Copairing

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D] [MonoidalPreadditive D] [MonoidalLinear k D]

omit [IsAlgClosed k] [CharZero k] [IsFusion k D] in
/-- Let `B` be a connected algebra, not of degree `1`, of a fusion category graded by the
cyclic group with `p` elements, `p` prime, and `b` a central copairing of `B` that splits the
product. Then the product of each homogeneous part of `b` is `p⁻¹ • η`. -/
theorem copairing_proj_mul {p : ℕ} (hp : p.Prime)
    (γ : Grading (Multiplicative (ZMod p)) D) (B : Mon D)
    (hconn : Module.finrank k (𝟙_ D ⟶ B.X) = 1) (hB : ¬ γ.component 1 B.X)
    {b : 𝟙_ D ⟶ B.X ⊗ B.X}
    (hcentral : (λ_ B.X).inv ≫ b ▷ B.X ≫ (α_ B.X B.X B.X).hom ≫ B.X ◁ μ[B.X] =
      (ρ_ B.X).inv ≫ B.X ◁ b ≫ (α_ B.X B.X B.X).inv ≫ μ[B.X] ▷ B.X)
    (hmul : b ≫ μ[B.X] = η[B.X]) (g : Multiplicative (ZMod p)) :
    b ≫ (γ.proj g B.X ⊗ₘ γ.proj g⁻¹ B.X) ≫ μ[B.X] = (p : k)⁻¹ • η[B.X] := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨i, hi1, hi⟩ : ∃ i : Multiplicative (ZMod p), i ≠ 1 ∧ γ.proj i B.X ≠ 0 := by
    by_contra hcon
    refine hB (γ.of_proj_eq_zero fun a ha => ?_)
    by_contra ha0
    exact hcon ⟨a, ha, ha0⟩
  have hp' : (Nat.card (Multiplicative (ZMod p))).Prime := by rw [hcard]; exact hp
  have h := (γ.copairing_proj_whiskerRight_mul_of_prime (k := k) hp' hconn hcentral hmul
    hi1 hi).2 g
  rw [← Category.assoc, ← γ.comp_whiskerRight_proj, Category.assoc, h.1, hcard]

end Grading

end TensorCat
