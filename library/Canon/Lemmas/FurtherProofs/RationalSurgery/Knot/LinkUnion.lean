/-
The union of two links of a normed space with disjoint images, and links moved into a ball.
-/
import Canon.Knot.Basic

/-!
# Unions of links and links inside a ball

* `Knot.Link.append L₁ L₂ h`: the link whose components are those of `L₁` followed by those of
  `L₂`, for two links of a normed space whose images are disjoint.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot
open FurtherProofs.RationalSurgery

namespace Link

open _root_.Knot.Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}

/-- The union of two links of a normed space with disjoint images: the components of `L₁`,
numbered first, followed by the components of `L₂`. -/
def append (L₁ : Link 𝓘(ℝ, F) F m) (L₂ : Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) : Link 𝓘(ℝ, F) F (m + n) :=
  ofContDiff (fun k => Fin.addCases (fun i => L₁ i) (fun j => L₂ j) k)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa using L₁.contDiff i
      · simpa using L₂.contDiff j)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa using L₁.periodic i
      · simpa using L₂.periodic j)
    (fun k t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa using L₁.deriv_ne_zero i t
      · simpa using L₂.deriv_ne_zero j t)
    (fun k l s t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
        refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l
      · intro e
        simp only [Fin.addCases_left] at e
        obtain ⟨rfl, hk⟩ := L₁.injective e
        exact ⟨rfl, hk⟩
      · intro e
        simp only [Fin.addCases_left, Fin.addCases_right] at e
        exact absurd e (h i j' s t)
      · intro e
        simp only [Fin.addCases_left, Fin.addCases_right] at e
        exact absurd e.symm (h i' j t s)
      · intro e
        simp only [Fin.addCases_right] at e
        obtain ⟨rfl, hk⟩ := L₂.injective e
        exact ⟨rfl, hk⟩)

/-- The first `m` components of the link `L₁.append L₂ h` are the components of `L₁`. -/
@[simp] theorem append_castAdd (L₁ : Link 𝓘(ℝ, F) F m) (L₂ : Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) (i : Fin m) (t : ℝ) :
    L₁.append L₂ h (Fin.castAdd n i) t = L₁ i t := by
  simp [append]

/-- The last `n` components of the link `L₁.append L₂ h` are the components of `L₂`. -/
@[simp] theorem append_natAdd (L₁ : Link 𝓘(ℝ, F) F m) (L₂ : Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) (j : Fin n) (t : ℝ) :
    L₁.append L₂ h (Fin.natAdd m j) t = L₂ j t := by
  simp [append]

end Link

end FurtherProofs.RationalSurgery.Knot
