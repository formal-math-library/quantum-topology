/-
Root spaces of a Lie superalgebra with non-degenerate Killing form.
-/
import Canon.Lemmas.LieSuper.Kac.IsotropicRoot

/-!
# Root spaces are lines of one parity

Let `g` be a finite-dimensional Lie superalgebra over a field of characteristic zero with a
Cartan subspace `H`, metrized by a form `B` of which the Killing form is a non-zero multiple.
This file collects, for an arbitrary non-zero linear form `α` on `H`, what the three analyses of
rank one (even roots, odd roots of non-zero length, isotropic roots) give together.

## Main statements

* `LieSuperalgebraB.IsCartanSubspace.weightSpace_le_part_zero_or_le_part_one`: the weight space
  of `α ≠ 0` is even or odd.
* `LieSuperalgebraB.IsCartanSubspace.finrank_weightSpace_eq_one_of_ne_bot`,
  `LieSuperalgebraB.IsCartanSubspace.exists_eq_smul_of_mem_weightSpace`: it is a line when it is
  not zero.
* `LieSuperalgebraB.IsCartanSubspace.weightSpace_add_self_inf_part_zero_ne_bot`: twice an odd
  root of non-zero length is an even root;
  `LieSuperalgebraB.IsCartanSubspace.weightSpace_add_self_eq_bot_of_weightForm_self_eq_zero`:
  twice an isotropic root is not a root.
-/

namespace LieSuperalgebraB

namespace IsCartanSubspace

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}
  {α : Module.Dual K H}

/-- A weight space of a Cartan subspace without non-zero even vector is odd. -/
theorem weightSpace_le_part_one_of_inf_part_zero_eq_bot (hH : g.IsCartanSubspace H)
    (hev : g.weightSpace H α ⊓ g.part 0 = ⊥) : g.weightSpace H α ≤ g.part 1 := by
  intro v hv
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ :=
    Submodule.mem_sup.mp (weightSpace_le_inf_part_sup_inf_part hH.le_part_zero α hv)
  rw [hev, Submodule.mem_bot] at hv₀
  rw [hv₀, zero_add]
  exact hv₁.2

/-- The opposite of a weight with a non-zero vector of degree `i` has a non-zero vector of
degree `i`. -/
theorem weightSpace_neg_inf_part_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    {i : ZMod 2} (hi : g.weightSpace H α ⊓ g.part i ≠ ⊥) :
    g.weightSpace H (-α) ⊓ g.part i ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  obtain ⟨w, hw, hwi, hvw⟩ := hH.exists_form_ne_zero_of_mem_part h hv.1 hv.2 hv0
  refine (Submodule.ne_bot_iff _).mpr ⟨w, ⟨hw, hwi⟩, fun h0 => hvw ?_⟩
  rw [h0, map_zero]

variable [CharZero K] [FiniteDimensional K L]

/-- **Root spaces have one parity.**  In a Lie superalgebra with trivial centre, the weight
space of a non-zero linear form on a Cartan subspace is even or odd. -/
theorem weightSpace_le_part_zero_or_le_part_one (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) (hα : α ≠ 0) :
    g.weightSpace H α ≤ g.part 0 ∨ g.weightSpace H α ≤ g.part 1 := by
  by_cases hev : g.weightSpace H α ⊓ g.part 0 = ⊥
  · exact Or.inr (hH.weightSpace_le_part_one_of_inf_part_zero_eq_bot hev)
  · exact Or.inl (hH.weightSpace_le_part_zero h hz hα hev)

/-- **Root spaces are lines**, when the Killing form is a non-zero multiple of the metrizing
form: the weight space of a non-zero linear form on a Cartan subspace has dimension one if it is
not zero. -/
theorem finrank_weightSpace_eq_one_of_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) (hα : α ≠ 0)
    (hne : g.weightSpace H α ≠ ⊥) : Module.finrank K (g.weightSpace H α) = 1 := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x hx => h.eq_zero_of_bracket_eq_zero hc hκ hx
  by_cases hev : g.weightSpace H α ⊓ g.part 0 = ⊥
  · by_cases hαα : weightForm B H α α = 0
    · exact hH.finrank_weightSpace_eq_one_of_weightForm_self_eq_zero h hc hκ hα hαα hne
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact hH.finrank_weightSpace_eq_one_of_mem_part_one h hαα hx
        (hH.weightSpace_le_part_one_of_inf_part_zero_eq_bot hev hx) hx0
  · exact hH.finrank_weightSpace_eq_one h hz hα hev

/-- Root spaces are lines, in terms of vectors: any vector of a non-zero weight is a multiple
of any non-zero vector of the same weight. -/
theorem exists_eq_smul_of_mem_weightSpace (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) (hα : α ≠ 0)
    {v : L} (hv : v ∈ g.weightSpace H α) (hv0 : v ≠ 0) {w : L} (hw : w ∈ g.weightSpace H α) :
    ∃ k : K, w = k • v := by
  have hne : g.weightSpace H α ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨v, hv, hv0⟩
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : g.weightSpace H α)
    (fun h0 => hv0 (congrArg Subtype.val h0))).mp
      (hH.finrank_weightSpace_eq_one_of_ne_bot h hc hκ hα hne) ⟨w, hw⟩
  exact ⟨k, (congrArg Subtype.val hk).symm⟩

/-- **Twice an odd root of non-zero length is an even root.** -/
theorem weightSpace_add_self_inf_part_zero_ne_bot (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hαα : weightForm B H α α ≠ 0)
    (hodd : g.weightSpace H α ⊓ g.part 1 ≠ ⊥) : g.weightSpace H (α + α) ⊓ g.part 0 ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hodd
  exact (Submodule.ne_bot_iff _).mpr ⟨g.bracket x x,
    ⟨g.bracket_mem_weightSpace hH.le_part_zero hx.1 hx.1,
      g.bracket_mem_part_zero_of_mem_part_one hx.2 hx.2⟩,
    hH.bracket_self_ne_zero_of_mem_part_one h hαα hx.1 hx.2 hx0⟩

/-- **Twice an isotropic root is not a root**, when the Killing form is a non-zero multiple of
the metrizing form. -/
theorem weightSpace_add_self_eq_bot_of_weightForm_self_eq_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) (hα : α ≠ 0)
    (hαα : weightForm B H α α = 0) (hne : g.weightSpace H α ≠ ⊥) :
    g.weightSpace H (α + α) = ⊥ := by
  by_contra h2
  rw [← two_smul K α] at h2
  rcases hH.eq_of_weightSpace_smul_ne_bot_of_weightForm_self_eq_zero h hc hκ hα hαα hne h2
    with h1 | h1 | h1
  · exact two_ne_zero h1
  · exact one_ne_zero (by linear_combination h1 : (1 : K) = 0)
  · exact three_ne_zero (by linear_combination h1 : (3 : K) = 0)

end IsCartanSubspace

end LieSuperalgebraB
