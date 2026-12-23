/-
Framed closed curves through the same oriented points have equivalent links.
-/
import Canon.Lemmas.Homfly.Writhe.Reparam
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.Isotopy

/-!
# The link of curves that show a picture

Systems of framed closed curves through the same points in the same directions have equivalent
links. Two systems that show one picture in the cube and agree outside it are of this kind.

## Main results

* `Homfly.Writhe.IsFramed.exists_equivalent_link`: the equivalence.
* `Homfly.Writhe.Shows.exists_dir`: curves showing one picture have the same oriented points.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Skein
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n n' : ℕ} {c N : Fin n → ℝ → R3} {c' N' : Fin n' → ℝ → R3}

/-- Framed closed curves through the same points in the same directions have equivalent links. -/
theorem IsFramed.exists_equivalent_link (h : IsFramed c N) (h' : IsFramed c' N')
    (hsub : ∀ i t, ∃ j s, c i t = c' j s ∧ ∃ p > (0 : ℝ), deriv (c i) t = p • deriv (c' j) s)
    (hsub' : ∀ j s, ∃ i t, c' j s = c i t) :
    ∃ hn : n = n', (hn ▸ h.link).Equivalent h'.link := by
  obtain ⟨σ, θ, hθ, hpos, -, hc⟩ := h.exists_reparam h' hsub hsub'
  obtain rfl : n = n' := by simpa using Fintype.card_congr σ
  refine ⟨rfl, (Knot.Link.equivalent_of_range_subset h'.link h.link σ (fun i => ?_)
    fun i => ?_).symm⟩
  · rintro x ⟨s, rfl⟩
    refine ⟨θ i (s / (2 * Real.pi)) * (2 * Real.pi), ?_⟩
    rw [h.link_apply, h'.link_apply, mul_div_assoc, div_self (by positivity), mul_one]
    exact (hc i _).symm
  · refine ⟨0, θ i 0 * (2 * Real.pi), ?_, deriv (θ i) 0, hpos i 0, ?_⟩
    · rw [h.link_apply, h'.link_apply, mul_div_assoc, div_self (by positivity), mul_one, zero_div]
      exact hc i 0
    · rw [h.deriv_link, h'.deriv_link, mul_div_assoc, div_self (by positivity), mul_one, zero_div,
        smul_comm, h'.deriv_lift (hθ i) (hc i) 0]

/-- Curves showing one picture and agreeing outside run through the same points in the same
directions. -/
theorem Shows.exists_dir {β M M' : Fin 2 → ℝ → R3} (hs : Shows β M c N) (hs' : Shows β M' c' N')
    (h : IsFramed c N) (hag : Agree c N c' N') (i : Fin n) (t : ℝ) :
    ∃ j s, c i t = c' j s ∧ ∃ p > (0 : ℝ), deriv (c i) t = p • deriv (c' j) s := by
  by_cases hb : c i t ∈ standardBall
  · obtain ⟨r, x, hx, e⟩ := hs.mem i t hb
    obtain ⟨i', t', e₁, ⟨p, hp, hd⟩, -⟩ := hs.exists_eq r x hx
    obtain ⟨j, s, e₂, ⟨q, hq, hd'⟩, -⟩ := hs'.exists_eq r x hx
    refine ⟨j, s, e.trans e₂.symm, p / q, div_pos hp hq, ?_⟩
    rw [(h.eq_of_eq (e.trans e₁.symm)).2.1, hd, hd', smul_smul, div_mul_cancel₀ p hq.ne']
  · obtain ⟨j, s, e, e', -⟩ := hag i t hb
    exact ⟨j, s, e, e'⟩

end Homfly.Writhe
