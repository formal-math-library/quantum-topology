import Canon.Lemmas.OblomkovRozansky.RootOperators

/-!
# Regular characters

A regular character of `G × B^ℓ × T_sc` is polynomial without zeros along a root subgroup, hence
trivial on it.
-/

noncomputable section

open MatrixFactorization Polynomial

namespace FurtherTheory

/-- A regular character is trivial on the root subgroups. -/
theorem character_rootSubgroup {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {χ : EquivGroup G n ℓ →* ℂˣ} (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (a : Root n ℓ) (t : ℂ) : χ (rootSubgroup a t) = 1 := by
  obtain ⟨p, hp⟩ := exists_eval_eq_of_mem_polyRing (comp_rootSubgroup_mem_polyRing a 1 hχ)
  have hp' : ∀ s, (χ (rootSubgroup a s) : ℂ) = p.eval s := fun s => by
    simpa using congrFun hp s
  have hmul : p * p.comp (-X) = 1 := Polynomial.funext fun s => by
    rw [eval_mul, eval_comp, ← hp', eval_neg, eval_X, ← hp', ← Units.val_mul, ← map_mul,
      ← rootSubgroup_add, add_neg_cancel, rootSubgroup_zero, map_one, Units.val_one, eval_one]
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hmul)
  have h0 := hp' 0
  rw [rootSubgroup_zero, map_one, ← hc, eval_C] at h0
  exact Units.ext ((hp' t).trans (by rw [← hc, eval_C, ← h0]))

end FurtherTheory
