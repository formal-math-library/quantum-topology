import Canon.Lemmas.Bimod.Grading
import Canon.Lemmas.TensorCat.GradingEpi

/-!
# The part of degree one of an algebra of a graded category

Let `γ` be a grading of a monoidal preadditive category `D` in which idempotents split and `B`
an algebra of `D`. The image `B₀` of the
projection of `B` onto its part of degree `1` is a subalgebra of `B`, and the retraction of
`B` onto `B₀` is a morphism of `B₀`-`B₀`-bimodules.

* `TensorCat.Grading.exists_mon_proj_one`: the subalgebra, with its inclusion and retraction.
* `TensorCat.Grading.retraction_mul_left`, `TensorCat.Grading.retraction_mul_right`: the
  retraction commutes with the two actions of the subalgebra.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

namespace Grading

section Retraction

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] {G : Type*} [Group G] [DecidableEq G] (γ : Grading G D)
  {B₀ B : Mon D} (ι : B₀ ⟶ B) (π : B.X ⟶ B₀.X)

/-- A retraction of an algebra `B` onto a subalgebra `B₀` of degree `1` that induces the
projection of `B` onto its part of degree `1` commutes with the left action of `B₀`. -/
theorem retraction_mul_left (hB₀ : γ.component 1 B₀.X) (hιπ : ι.hom ≫ π = 𝟙 B₀.X)
    (hπι : π ≫ ι.hom = γ.proj 1 B.X) :
    (ι.hom ▷ B.X ≫ μ[B.X]) ≫ π = B₀.X ◁ π ≫ μ[B₀.X] := by
  have key : ((ι.hom ▷ B.X ≫ μ[B.X]) ≫ π) ≫ ι.hom = (B₀.X ◁ π ≫ μ[B₀.X]) ≫ ι.hom := by
    calc ((ι.hom ▷ B.X ≫ μ[B.X]) ≫ π) ≫ ι.hom
        = γ.proj 1 (B₀.X ⊗ B.X) ≫ ι.hom ▷ B.X ≫ μ[B.X] := by
          rw [Category.assoc, hπι, ← proj_naturality]
      _ = B₀.X ◁ (π ≫ ι.hom) ≫ ι.hom ▷ B.X ≫ μ[B.X] := by
          rw [proj_tensor_of_mem_one_left γ hB₀, hπι]
      _ = (B₀.X ◁ π ≫ μ[B₀.X]) ≫ ι.hom := by
          rw [Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def', Category.assoc,
            MonoidalCategory.whiskerLeft_comp, Category.assoc]
  calc (ι.hom ▷ B.X ≫ μ[B.X]) ≫ π = (((ι.hom ▷ B.X ≫ μ[B.X]) ≫ π) ≫ ι.hom) ≫ π := by
        rw [Category.assoc _ ι.hom π, hιπ, Category.comp_id]
    _ = B₀.X ◁ π ≫ μ[B₀.X] := by rw [key, Category.assoc, hιπ, Category.comp_id]

/-- A retraction of an algebra `B` onto a subalgebra `B₀` of degree `1` that induces the
projection of `B` onto its part of degree `1` commutes with the right action of `B₀`. -/
theorem retraction_mul_right (hB₀ : γ.component 1 B₀.X) (hιπ : ι.hom ≫ π = 𝟙 B₀.X)
    (hπι : π ≫ ι.hom = γ.proj 1 B.X) :
    (B.X ◁ ι.hom ≫ μ[B.X]) ≫ π = π ▷ B₀.X ≫ μ[B₀.X] := by
  have key : ((B.X ◁ ι.hom ≫ μ[B.X]) ≫ π) ≫ ι.hom = (π ▷ B₀.X ≫ μ[B₀.X]) ≫ ι.hom := by
    calc ((B.X ◁ ι.hom ≫ μ[B.X]) ≫ π) ≫ ι.hom
        = γ.proj 1 (B.X ⊗ B₀.X) ≫ B.X ◁ ι.hom ≫ μ[B.X] := by
          rw [Category.assoc, hπι, ← proj_naturality]
      _ = (π ≫ ι.hom) ▷ B₀.X ≫ B.X ◁ ι.hom ≫ μ[B.X] := by
          rw [proj_tensor_of_mem_one_right γ hB₀, hπι]
      _ = (π ▷ B₀.X ≫ μ[B₀.X]) ≫ ι.hom := by
          rw [Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc,
            MonoidalCategory.comp_whiskerRight, Category.assoc]
  calc (B.X ◁ ι.hom ≫ μ[B.X]) ≫ π = (((B.X ◁ ι.hom ≫ μ[B.X]) ≫ π) ≫ ι.hom) ≫ π := by
        rw [Category.assoc _ ι.hom π, hιπ, Category.comp_id]
    _ = π ▷ B₀.X ≫ μ[B₀.X] := by rw [key, Category.assoc, hιπ, Category.comp_id]

end Retraction

/-- The part of degree `1` of an algebra `B` of a graded category in which idempotents split is
a subalgebra: an algebra `B₀` of degree `1` with a morphism of algebras `ι : B₀ ⟶ B` and a
retraction `π` of `ι` such that `π ≫ ι` is the projection of `B` onto its part of degree `1`. -/
theorem exists_mon_proj_one {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
    [IsIdempotentComplete D] {G : Type*} [Group G] [DecidableEq G]
    (γ : Grading G D) (B : Mon D) :
    ∃ (B₀ : Mon D) (ι : B₀ ⟶ B) (π : B.X ⟶ B₀.X),
      γ.component 1 B₀.X ∧ ι.hom ≫ π = 𝟙 B₀.X ∧ π ≫ ι.hom = γ.proj 1 B.X := by
  obtain ⟨Z, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split B.X (γ.proj 1 B.X)
    (by rw [proj_comp_proj, if_pos rfl])
  have hZ : γ.component 1 Z := γ.of_splitting_proj i q hiq hqi
  have hη : (η[B.X] ≫ q) ≫ i = η[B.X] := by
    rw [Category.assoc, hqi, comp_proj_of_mem γ γ.unit_mem, if_pos rfl]
  have hμ : ((i ⊗ₘ i) ≫ μ[B.X] ≫ q) ≫ i = (i ⊗ₘ i) ≫ μ[B.X] := by
    have h := comp_proj_of_mem γ (γ.tensor_mem hZ hZ) ((i ⊗ₘ i) ≫ μ[B.X]) 1
    rw [if_pos (mul_one 1).symm] at h
    rw [Category.assoc, Category.assoc, hqi, ← Category.assoc, h]
  let mZ : MonObj Z :=
    { one := η[B.X] ≫ q
      mul := (i ⊗ₘ i) ≫ μ[B.X] ≫ q
      one_mul := by
        calc (η[B.X] ≫ q) ▷ Z ≫ (i ⊗ₘ i) ≫ μ[B.X] ≫ q
            = (((η[B.X] ≫ q) ≫ i) ⊗ₘ i) ≫ μ[B.X] ≫ q := by
              rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
          _ = (λ_ Z).hom ≫ i ≫ q := by
              rw [hη, ← Category.assoc, MonObj.one_mul_hom, Category.assoc]
          _ = (λ_ Z).hom := by rw [hiq, Category.comp_id]
      mul_one := by
        calc Z ◁ (η[B.X] ≫ q) ≫ (i ⊗ₘ i) ≫ μ[B.X] ≫ q
            = (i ⊗ₘ ((η[B.X] ≫ q) ≫ i)) ≫ μ[B.X] ≫ q := by
              rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
          _ = (ρ_ Z).hom ≫ i ≫ q := by
              rw [hη, ← Category.assoc, MonObj.mul_one_hom, Category.assoc]
          _ = (ρ_ Z).hom := by rw [hiq, Category.comp_id]
      mul_assoc := by
        calc ((i ⊗ₘ i) ≫ μ[B.X] ≫ q) ▷ Z ≫ (i ⊗ₘ i) ≫ μ[B.X] ≫ q
            = ((((i ⊗ₘ i) ≫ μ[B.X] ≫ q) ≫ i) ⊗ₘ i) ≫ μ[B.X] ≫ q := by
              rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
          _ = ((i ⊗ₘ i) ⊗ₘ i) ≫ (μ[B.X] ▷ B.X ≫ μ[B.X]) ≫ q := by
              rw [hμ, ← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc,
                Category.comp_id]
          _ = (α_ Z Z Z).hom ≫ (i ⊗ₘ (((i ⊗ₘ i) ≫ μ[B.X] ≫ q) ≫ i)) ≫ μ[B.X] ≫ q := by
              rw [MonObj.mul_assoc, hμ, ← id_tensorHom, Category.assoc, Category.assoc,
                associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]
          _ = (α_ Z Z Z).hom ≫ Z ◁ ((i ⊗ₘ i) ≫ μ[B.X] ≫ q) ≫ (i ⊗ₘ i) ≫ μ[B.X] ≫ q := by
              rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp] }
  have hi : IsMonHom i := ⟨hη, hμ⟩
  exact ⟨Mon.mk Z, Mon.Hom.mk i, q, hZ, hiq, hqi⟩

end Grading

end TensorCat
