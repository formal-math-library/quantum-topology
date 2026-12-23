import Canon.Lemmas.Bimod.CornerAlgebra
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.GaloisPresentation.Copairing
import Canon.Lemmas.GaloisPresentation.DegreeOne

/-!
# The part of degree one of a connected special Frobenius algebra

Let `D` be a fusion category graded by the cyclic group with `p` elements, `p` prime, and `B`
a connected special Frobenius algebra of `D` that is not of degree `1`. A subalgebra `B₀` of
`B` that is its part of degree `1` is again a connected special Frobenius algebra: for the
copairing `b` of `B`, `p •` the part of bidegree `(1, 1)` of `b` is a central copairing of `B₀`
whose product is the unit, so that `B₀` is separable, and `B₀` is connected.

* `TensorCat.Grading.finrank_unit_retract`: the morphisms from the unit object to an object
  and to its part of degree `1` are the same.
* `TensorCat.isSeparableAlgebra_of_proj_one`, `TensorCat.isSpecialFrobenius_of_proj_one`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

/-- The morphisms from the unit object of a graded linear category to an object and to its
part of degree `1` are the same. -/
theorem Grading.finrank_unit_retract {k : Type w} [Field k] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] {G : Type*} [Group G] [DecidableEq G]
    (γ : Grading G D) {B Z : D} (ι : Z ⟶ B) (π : B ⟶ Z) (hιπ : ι ≫ π = 𝟙 Z)
    (hπι : π ≫ ι = γ.proj 1 B) :
    Module.finrank k (𝟙_ D ⟶ Z) = Module.finrank k (𝟙_ D ⟶ B) := by
  let e : (𝟙_ D ⟶ Z) ≃ₗ[k] (𝟙_ D ⟶ B) :=
    { toFun := fun f => f ≫ ι
      map_add' := fun f g => Preadditive.add_comp _ _ _ f g ι
      map_smul' := fun c f => Linear.smul_comp _ _ _ c f ι
      invFun := fun g => g ≫ π
      left_inv := fun f => by
        change (f ≫ ι) ≫ π = f
        rw [Category.assoc, hιπ, Category.comp_id]
      right_inv := fun g => by
        change (g ≫ π) ≫ ι = g
        rw [Category.assoc, hπι, Grading.comp_proj_of_mem γ γ.unit_mem, if_pos rfl] }
  exact e.finrank_eq

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D] [MonoidalPreadditive D] [MonoidalLinear k D]

omit [IsAlgClosed k] [IsFusion k D] in
/-- The part of degree `1` of a connected algebra with a central copairing that splits the
product, not of degree `1`, of a linear monoidal category graded by a cyclic group of prime
order `p` is separable: `p •` the part of bidegree `(1, 1)` of the copairing is a central
copairing of the subalgebra whose product is the unit. -/
theorem isSeparableAlgebra_of_proj_one {p : ℕ} (hp : p.Prime)
    (γ : Grading (Multiplicative (ZMod p)) D) (B : Mon D)
    (hconn : Module.finrank k (𝟙_ D ⟶ B.X) = 1) (hB : ¬ γ.component 1 B.X)
    {b : 𝟙_ D ⟶ B.X ⊗ B.X}
    (hcentral : (λ_ B.X).inv ≫ b ▷ B.X ≫ (α_ B.X B.X B.X).hom ≫ B.X ◁ μ[B.X] =
      (ρ_ B.X).inv ≫ B.X ◁ b ≫ (α_ B.X B.X B.X).inv ≫ μ[B.X] ▷ B.X)
    (hmul : b ≫ μ[B.X] = η[B.X]) (B₀ : Mon D) (ι : B₀ ⟶ B) (π : B.X ⟶ B₀.X)
    (hιπ : ι.hom ≫ π = 𝟙 B₀.X) (hπι : π ≫ ι.hom = γ.proj 1 B.X) :
    IsSeparableAlgebra B₀.X := by
  have hpk : (p : k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hB₀ : γ.component 1 B₀.X := γ.of_splitting_proj ι.hom π hιπ hπι
  have h1 := Grading.copairing_proj_mul k hp γ B hconn hB hcentral hmul 1
  have hl : ι.hom ▷ B.X ≫ μ[B.X] ≫ π = B₀.X ◁ π ≫ μ[B₀.X] := by
    rw [← Category.assoc, γ.retraction_mul_left ι π hB₀ hιπ hπι]
  have hr : B.X ◁ ι.hom ≫ μ[B.X] ≫ π = π ▷ B₀.X ≫ μ[B₀.X] := by
    rw [← Category.assoc, γ.retraction_mul_right ι π hB₀ hιπ hπι]
  have hη₀ : η[B.X] ≫ π = η[B₀.X] := by
    rw [← IsMonHom.one_hom ι.hom, Category.assoc, hιπ, Category.comp_id]
  have hkey : b ≫ γ.proj 1 B.X ▷ B.X ≫ μ[B.X] ≫ π = (p : k)⁻¹ • η[B₀.X] := by
    calc b ≫ γ.proj 1 B.X ▷ B.X ≫ μ[B.X] ≫ π
        = (b ≫ (γ.proj 1 B.X ⊗ₘ γ.proj 1⁻¹ B.X) ≫ μ[B.X]) ≫ π := by
          rw [← Category.assoc b, Grading.comp_proj_whiskerRight γ B b 1]
          simp only [Category.assoc]
      _ = (p : k)⁻¹ • η[B₀.X] := by rw [h1, Linear.smul_comp, hη₀]
  refine isSeparableAlgebra_of_central_copairing ((p : k) • (b ≫ (π ⊗ₘ π))) ?_ ?_
  · have h := copairing_of_retract_central ι.hom π hl hr b hcentral
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
    rw [h]
  · rw [Linear.smul_comp, copairing_of_retract_mul ι.hom π hl b, hπι, hkey, smul_smul,
      mul_inv_cancel₀ hpk, one_smul]

omit [IsAlgClosed k] in
/-- The part of degree `1` of a connected special Frobenius algebra, not of degree `1`, of a
fusion category graded by a cyclic group of prime order is a connected special Frobenius
algebra. -/
theorem isSpecialFrobenius_of_proj_one {p : ℕ} (hp : p.Prime)
    (γ : Grading (Multiplicative (ZMod p)) D) (B : Mon D) (hfrob : IsSpecialFrobenius B.X)
    (hconn : Module.finrank k (𝟙_ D ⟶ B.X) = 1) (hB : ¬ γ.component 1 B.X)
    (B₀ : Mon D) (ι : B₀ ⟶ B) (π : B.X ⟶ B₀.X) (hιπ : ι.hom ≫ π = 𝟙 B₀.X)
    (hπι : π ≫ ι.hom = γ.proj 1 B.X) :
    IsSpecialFrobenius B₀.X ∧ Module.finrank k (𝟙_ D ⟶ B₀.X) = 1 := by
  obtain ⟨ε, b, -, -, hb, hμ⟩ := hfrob
  have hsep := isSeparableAlgebra_of_proj_one k hp γ B hconn hB hb hμ B₀ ι π hιπ hπι
  have hconn' : Module.finrank k (𝟙_ D ⟶ B₀.X) = 1 := by
    rw [Grading.finrank_unit_retract γ ι.hom π hιπ hπι, hconn]
  exact ⟨isSpecialFrobenius_of_isSeparableAlgebra k B₀ hsep hconn', hconn'⟩

end TensorCat
