import Mathlib.LinearAlgebra.Pi

/-!
# Complements in a product of modules

If `p k` and `q k` are complementary submodules of `φ k` for every `k`, then the submodules of
the product `∀ k, φ k` cut out by `p` and by `q` componentwise are complementary.
-/

namespace LieSuperalgebraB

variable {R : Type*} {ι : Type*} [Ring R] {φ : ι → Type*} [∀ k, AddCommGroup (φ k)]
  [∀ k, Module R (φ k)]

/-- Componentwise complements are complements in the product. -/
theorem isCompl_pi_univ {p q : ∀ k, Submodule R (φ k)} (h : ∀ k, IsCompl (p k) (q k)) :
    IsCompl (Submodule.pi Set.univ p) (Submodule.pi Set.univ q) := by
  refine IsCompl.of_eq ?_ ?_
  · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨hp, hq⟩ := Submodule.mem_inf.1 hx
    funext k
    have hk : x k ∈ p k ⊓ q k := Submodule.mem_inf.2 ⟨hp k (Set.mem_univ k), hq k (Set.mem_univ k)⟩
    rw [(h k).inf_eq_bot] at hk
    exact (Submodule.mem_bot R).1 hk
  · refine eq_top_iff.2 fun x _ => ?_
    have hx : ∀ k, ∃ a ∈ p k, ∃ b ∈ q k, a + b = x k := fun k =>
      Submodule.mem_sup.1 (by rw [(h k).sup_eq_top]; exact Submodule.mem_top)
    choose a ha b hb hab using hx
    have : x = a + b := funext fun k => (hab k).symm
    rw [this]
    exact Submodule.add_mem_sup (fun k _ => ha k) (fun k _ => hb k)

end LieSuperalgebraB
