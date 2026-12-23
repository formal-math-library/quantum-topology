/-
Systems of closed curves with the same oriented points differ by reparametrisations.
-/
import Canon.Lemmas.Homfly.Writhe.Match

/-!
# Closed curves with the same oriented points

## Main results

* `Homfly.Writhe.IsFramed.exists_reparam`: the renumbering and the reparametrisations of degree
  one between two systems of framed closed curves through the same points in the same directions.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n n' : ℕ} {c N : Fin n → ℝ → R3} {c' N' : Fin n' → ℝ → R3}

/-- Systems of framed closed curves through the same points in the same directions differ by a
renumbering and reparametrisations of degree one. -/
theorem IsFramed.exists_reparam (h : IsFramed c N) (h' : IsFramed c' N')
    (hsub : ∀ i t, ∃ j s, c i t = c' j s ∧ ∃ p > (0 : ℝ), deriv (c i) t = p • deriv (c' j) s)
    (hsub' : ∀ j s, ∃ i t, c' j s = c i t) :
    ∃ (σ : Fin n ≃ Fin n') (θ : Fin n → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (θ i)) ∧
      (∀ i t, 0 < deriv (θ i) t) ∧ (∀ i t, θ i (t + 1) = θ i t + 1) ∧
      ∀ i t, c i t = c' (σ i) (θ i t) := by
  choose σ θ hθ hlift using fun i => h'.exists_lift (h.contDiff i) fun t => by
    obtain ⟨j, s, e, -⟩ := hsub i t
    exact ⟨j, s, e⟩
  have hpos : ∀ i t, 0 < deriv (θ i) t := fun i t => by
    obtain ⟨j, s, e, p, hp, hd⟩ := hsub i t
    obtain ⟨hj, hdd, -⟩ := h'.eq_of_eq (e.symm.trans (hlift i t))
    subst hj
    rw [hdd, h'.deriv_lift (hθ i) (hlift i)] at hd
    rwa [smul_left_injective ℝ (h'.deriv_ne _ _) hd]
  have hmono : ∀ i, StrictMono (θ i) := fun i => strictMono_of_deriv_pos (hpos i)
  have h1 : ∀ i t, θ i (t + 1) = θ i t + 1 := fun i => h'.lift_add_one (h.periodic i)
    (fun s t e => (h.inj i i s t e).2) (hθ i).continuous (hmono i) (hlift i)
  have hinj : Injective σ := fun i i' e => by
    obtain ⟨t, ht⟩ := surjective_of_period (hθ i').continuous (h1 i') (θ i 0)
    exact (h.inj i i' 0 t (by rw [hlift i 0, hlift i' t, ht, e])).1
  have hsurj : Surjective σ := fun j => by
    obtain ⟨i, t, e⟩ := hsub' j 0
    exact ⟨i, ((h'.inj _ _ _ _ (e.trans (hlift i t))).1).symm⟩
  exact ⟨Equiv.ofBijective σ ⟨hinj, hsurj⟩, θ, hθ, hpos, h1, hlift⟩

end Homfly.Writhe
