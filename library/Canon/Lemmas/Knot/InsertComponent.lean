/-
Adding a component to a link.
-/
import Canon.Knot.Basic

/-!
# Adding a component to a link

A link in a normed space together with one more closed curve, disjoint from it, is a link with
one more component.  The new component may take any place `j₀` in the numbering; the old
components keep their order.

## Main definitions

* `Knot.Link.insertNth L j₀ C`: the link `L` with the closed curve `C` added as the component
  `j₀`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The link `L` in a normed space together with one more component: the closed curve `C`,
smooth, periodic, with nowhere vanishing velocity, injective on the circle and disjoint from
`L`, becomes the component `j₀`, and the `i`-th component of `L` becomes the component
`j₀.succAbove i`. -/
def insertNth (L : Link 𝓘(ℝ, F) F n) (j₀ : Fin (n + 1)) (C : ℝ → F) (hC : ContDiff ℝ ∞ C)
    (hper : Function.Periodic C (2 * Real.pi)) (hderiv : ∀ t, deriv C t ≠ 0)
    (hinj : ∀ s t, C s = C t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdisj : ∀ i s t, L i s ≠ C t) : Link 𝓘(ℝ, F) F (n + 1) :=
  Link.ofContDiff (j₀.insertNth (α := fun _ => ℝ → F) C fun i => L i)
    (fun j => by
      refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
      · rw [Fin.insertNth_apply_same]
        exact hC
      · rw [Fin.insertNth_apply_succAbove]
        exact L.contDiff i)
    (fun j => by
      refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
      · rw [Fin.insertNth_apply_same]
        exact hper
      · rw [Fin.insertNth_apply_succAbove]
        exact L.periodic i)
    (fun j => by
      refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
      · rw [Fin.insertNth_apply_same]
        exact hderiv
      · rw [Fin.insertNth_apply_succAbove]
        exact L.deriv_ne_zero i)
    (fun j j' => by
      refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
      · refine Fin.succAboveCases j₀ ?_ (fun i' => ?_) j'
        · intro s t h
          rw [Fin.insertNth_apply_same] at h
          exact ⟨rfl, hinj s t h⟩
        · intro s t h
          rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
          exact absurd h.symm (hdisj i' t s)
      · refine Fin.succAboveCases j₀ ?_ (fun i' => ?_) j'
        · intro s t h
          rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
          exact absurd h (hdisj i s t)
        · intro s t h
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at h
          obtain ⟨rfl, hk⟩ := L.injective h
          exact ⟨rfl, hk⟩)

/-- The new component of a link with an added component. -/
@[simp] theorem insertNth_apply_same (L : Link 𝓘(ℝ, F) F n) (j₀ : Fin (n + 1)) (C : ℝ → F)
    (hC : ContDiff ℝ ∞ C) (hper : Function.Periodic C (2 * Real.pi))
    (hderiv : ∀ t, deriv C t ≠ 0) (hinj : ∀ s t, C s = C t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdisj : ∀ i s t, L i s ≠ C t) (t : ℝ) :
    L.insertNth j₀ C hC hper hderiv hinj hdisj j₀ t = C t := by
  show (j₀.insertNth (α := fun _ => ℝ → F) C fun i => L i) j₀ t = C t
  rw [Fin.insertNth_apply_same]

/-- The old components of a link with an added component. -/
@[simp] theorem insertNth_apply_succAbove (L : Link 𝓘(ℝ, F) F n) (j₀ : Fin (n + 1)) (C : ℝ → F)
    (hC : ContDiff ℝ ∞ C) (hper : Function.Periodic C (2 * Real.pi))
    (hderiv : ∀ t, deriv C t ≠ 0) (hinj : ∀ s t, C s = C t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdisj : ∀ i s t, L i s ≠ C t) (i : Fin n) (t : ℝ) :
    L.insertNth j₀ C hC hper hderiv hinj hdisj (j₀.succAbove i) t = L i t := by
  show (j₀.insertNth (α := fun _ => ℝ → F) C fun i => L i) (j₀.succAbove i) t = L i t
  rw [Fin.insertNth_apply_succAbove]

end Link

end Knot
