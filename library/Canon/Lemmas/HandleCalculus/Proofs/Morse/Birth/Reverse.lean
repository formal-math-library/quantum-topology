/-
A birth turned upside down.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush

/-!
# Births and paths of the negative functions

In a turned chart an inserted pair of indices two and three of a function on a four-manifold is an
inserted pair of indices one and two of the negative function.

## Main results

* `HandleCalculus.IsBirth.neg_two`: the birth turned upside down.
* `HandleCalculus.AreMorseHomotopic.neg`: the negatives of joined functions are joined.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace BirthModel

/-- The coordinates `(-p₀, p₃, p₁, p₂)`. -/
def turnOver : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  let L : Space 3 ≃ₗ[ℝ] Space 3 :=
    { toFun := fun x => !₂[-x 0, x 3, x 1, x 2]
      invFun := fun x => !₂[-x 0, x 2, x 3, x 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }
  { L with
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [L, Fin.sum_univ_four]
      ring }

theorem turnOver_apply (x : Space 3) : turnOver x = !₂[-x 0, x 3, x 1, x 2] := rfl

/-- Turning over takes the regular model of one sign to minus that of two. -/
theorem flat_turnOver (x : Space 3) :
    flat (morseSign 1) (turnOver x) = -flat (morseSign 2) x := by
  simp [flat, transForm, turnOver_apply, morseSign, Fin.sum_univ_three]
  ring

/-- Turning over takes the model with a pair of indices one and two to minus that with a pair of
indices two and three. -/
theorem height_turnOver (m : ℝ) (x : Space 3) :
    height (morseSign 1) m (turnOver x) = -height (morseSign 2) m x := by
  have hc : coeff m (turnOver x) = coeff m x := by
    simp only [coeff, cutoff, turnOver.norm_map]
  rw [height, height, hc]
  simp [transForm, turnOver_apply, morseSign, Fin.sum_univ_three]
  ring

end BirthModel

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- **A birth of indices two and three is one of indices one and two of the negative function.** -/
theorem IsBirth.neg_two {G G' : M → ℝ} {a c : ℝ} {ψ : OpenPartialHomeomorph M (Space 3)}
    (h : IsBirth G G' 2 a c ψ) :
    IsBirth (fun x => -G x) (fun x => -G' x) 1 a (-c)
      (ψ.transHomeomorph turnOver.toHomeomorph) where
  le := by norm_num
  scale_pos := h.scale_pos
  mem_atlas := transHomeomorph_mem_maximalAtlas_of_contDiff h.mem_atlas _
    turnOver.contDiff turnOver.symm.contDiff
  closedBall_subset y hy := by
    show turnOver.symm y ∈ ψ.target
    exact h.closedBall_subset (by simpa [turnOver.symm.norm_map] using hy)
  eq_flat x hx := by
    show -G x = a * flat (morseSign 1) (turnOver (ψ x)) + -c
    rw [h.eq_flat x hx, flat_turnOver]
    ring
  eq_height x hx := by
    show -G' x = a * height (morseSign 1) 0 (turnOver (ψ x)) + -c
    rw [h.eq_height x hx, height_turnOver]
    ring
  eq_outside x hx := by rw [h.eq_outside x hx]

/-- The negatives of the ends of a path of Morse functions are joined by such a path. -/
theorem AreMorseHomotopic.neg {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f g : M → ℝ}
    (h : AreMorseHomotopic n f g) :
    AreMorseHomotopic n (fun x => -f x) fun x => -g x :=
  let ⟨H, hH, hm, h0, h1⟩ := h
  ⟨fun t x => -H t x, hH.neg, fun t ht => (hm t ht).neg, by simp [h0], by simp [h1]⟩

end HandleCalculus
end
