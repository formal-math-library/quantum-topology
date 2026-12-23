/-
Discrete commutative groups of translations and of isometries of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.CuspChart
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.VertexLattice
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Discrete commutative groups

A discrete group of translations of a normed space is cyclic or contains two independent elements:
if any two elements are dependent, a shortest one generates.  So a commutative group of isometries
of hyperbolic 3-space that acts freely and discretely is cyclic or contains two independent
elements.  Either all its elements have one axis, or they fix one point of the boundary, and their
squares are translations of a horosphere there.

## Main results

* `UniversalPairing.isCyclic_or_exists_independent`: translations.
* `UniversalPairing.isCyclic_or_exists_independent_of_discrete`: isometries.
-/

open Function Hyperbolic Hyperbolic.HalfSpaceModel

namespace UniversalPairing

/-- **Discrete groups of translations** are cyclic or contain two independent elements. -/
theorem isCyclic_or_exists_independent {P E : Type*} [Group P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (τ : P →* Multiplicative E) (hτ : Injective τ)
    (hfin : ∀ R : ℝ, {a | ‖(τ a).toAdd‖ ≤ R}.Finite) :
    IsCyclic P ∨ ∃ a b : P, ∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0 := by
  refine or_iff_not_imp_right.2 fun hind => ?_
  push Not at hind
  by_cases htriv : ∀ a : P, a = 1
  · exact ⟨1, fun a => ⟨0, (htriv _).trans (htriv a).symm⟩⟩
  push Not at htriv
  obtain ⟨a₀, ha₀⟩ := htriv
  obtain ⟨a, ⟨ha1, ha⟩, hmin⟩ := Set.exists_min_image {a | a ≠ 1 ∧ ‖(τ a).toAdd‖ ≤ ‖(τ a₀).toAdd‖}
    (fun a => ‖(τ a).toAdd‖) ((hfin _).subset fun a h => h.2) ⟨a₀, ha₀, le_rfl⟩
  have hne : ∀ {b : P}, b ≠ 1 → (τ b).toAdd ≠ 0 := fun hb h =>
    hb (hτ ((toAdd_eq_zero.1 h).trans (map_one τ).symm))
  have hpos := norm_pos_iff.2 (hne ha1)
  refine ⟨a, fun b => ?_⟩
  obtain ⟨i, j, hij, h0⟩ := hind a b
  have h1 : (i : ℝ) • (τ a).toAdd + (j : ℝ) • (τ b).toAdd = 0 := by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    simpa using congrArg (fun x => (τ x).toAdd) hij
  have hj : (j : ℝ) ≠ 0 := fun hj => by
    have hi : (i : ℝ) ≠ 0 := fun hi => h0 (by exact_mod_cast hi) (by exact_mod_cast hj)
    rw [hj, zero_smul, add_zero, smul_eq_zero] at h1
    exact h1.elim hi (hne ha1)
  have h2 : (τ b).toAdd = (-(i : ℝ) / j) • (τ a).toAdd := by
    rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hj, neg_smul]
    exact eq_neg_of_add_eq_zero_right h1
  set r := -(i : ℝ) / j
  have h3 : (τ (b * (a ^ round r)⁻¹)).toAdd = (r - round r) • (τ a).toAdd := by
    rw [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, h2, sub_smul,
      Int.cast_smul_eq_zsmul, sub_eq_add_neg]
  have h4 : ‖(τ (b * (a ^ round r)⁻¹)).toAdd‖ < ‖(τ a).toAdd‖ := by
    rw [h3, norm_smul, Real.norm_eq_abs]
    nlinarith [abs_sub_round r]
  by_contra hb
  have h5 := hmin (b * (a ^ round r)⁻¹) ⟨fun h => hb ⟨round r, (mul_inv_eq_one.1 h).symm⟩,
    h4.le.trans ha⟩
  exact h4.not_ge h5

variable {Γ : Subgroup (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- **Commutative groups of isometries** of hyperbolic 3-space that are free and discrete are cyclic
or contain two independent elements. -/
theorem isCyclic_or_exists_independent_of_discrete (hfree : ∀ γ ∈ Γ, ∀ p, γ p = p → γ = 1)
    (hfin : ∀ p r, {γ | γ ∈ Γ ∧ dist (γ p) p ≤ r}.Finite) {P : Type*} [Group P]
    (hcomm : ∀ a b : P, Commute a b) (ρ : P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
    (hρ : Injective ρ) (hΓ : ∀ a, ρ a ∈ Γ) :
    IsCyclic P ∨ ∃ a b : P, ∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0 := by
  by_cases htriv : ∀ a : P, a = 1
  · exact .inl ⟨1, fun a => ⟨0, (htriv _).trans (htriv a).symm⟩⟩
  push Not at htriv
  obtain ⟨l, hl⟩ := htriv
  have hne : ∀ {a : P}, a ≠ 1 → ρ a ≠ 1 := fun ha h => ha (hρ (h.trans (map_one ρ).symm))
  have hfix : ∀ {a : P}, a ≠ 1 → fixedBoundary (ρ a) = fixedBoundary (ρ l) := fun ha =>
    fixedBoundary_eq_of_commute hfree hfin (hΓ _) (hΓ _) (hne ha) (hne hl) ((hcomm _ _).map ρ)
  rcases fixedBoundary_subsingleton_or_pair hfree hfin (hΓ l) (hne hl) with hs | ⟨ξ, η, hne', he⟩
  · -- translations
    obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hfree hfin (hΓ l) (hne hl)
    obtain ⟨c, rfl⟩ := exists_cuspPoint_eq ξ
    have htr : ∀ a : P, ∃ v : EuclideanSpace ℝ (Fin 2), ∀ x,
        horiz (c (ρ a (ρ a x))) = horiz (c x) + v ∧ (c (ρ a (ρ a x))).height = (c x).height := by
      intro a
      rcases eq_or_ne a 1 with rfl | ha
      · exact ⟨0, fun x => by simp⟩
      · exact exists_sq_eq_translation hfree ⟨hΓ a, hfix ha ▸ hξ⟩ (hfix ha ▸ hs)
    choose v hv using htr
    let o : HalfSpaceModel 2 := c.symm (mk' 0 1 one_pos)
    have hco : c o = mk' 0 1 one_pos := c.apply_symm_apply _
    have hvo : ∀ a, horiz (c (ρ a (ρ a o))) = v a := fun a => by
      rw [(hv a o).1, hco, horiz_mk', zero_add]
    let τ : P →* Multiplicative (EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun a => .ofAdd (v a)
        map_one' := congrArg Multiplicative.ofAdd (by
          rw [← hvo, map_one]
          exact (congrArg horiz hco).trans (horiz_mk' _ _ _))
        map_mul' := fun a b => congrArg Multiplicative.ofAdd (by
          rw [← hvo, map_mul]
          have h := DFunLike.congr_fun ((hcomm a b).map ρ).eq
          simp only [IsometryEquiv.mul_apply] at h ⊢
          rw [← h (ρ b o), (hv a _).1, hvo, add_comm]
          rfl) }
    have hsq : ∀ {a : P}, a * a = 1 → a = 1 := fun {a} h => by
      by_contra ha
      exact pow_ne_one hfree (hΓ a) (hne ha) two_ne_zero (by rw [pow_two, ← map_mul, h, map_one])
    refine isCyclic_or_exists_independent τ ((injective_iff_map_eq_one τ).2 fun a ha => ?_)
      fun R => ?_
    · replace ha : v a = 0 := ha
      refine hsq (hρ ((hfree _ (hΓ _) o (c.injective (ext_horiz ?_ ?_))).trans (map_one ρ).symm))
      · rw [map_mul, IsometryEquiv.mul_apply, (hv a o).1, ha, add_zero]
      · rw [map_mul, IsometryEquiv.mul_apply, (hv a o).2]
    · refine ((hfin o (1 + (R ^ 2 + 1 ^ 2 + 1) / (2 * 1))).preimage (f := fun a => ρ (a * a))
        fun a _ b _ h => ?_).subset fun a ha => ⟨hΓ _, ?_⟩
      · refine mul_inv_eq_one.1 (hsq ?_)
        rw [(hcomm b⁻¹ a).mul_mul_mul_comm, show a * a = b * b from hρ h]
        group
      · have h1 := hv a o
        rw [hco, horiz_mk', height_mk', zero_add] at h1
        change Dist.dist (ρ (a * a) o) o ≤ _
        rw [← c.isometry.dist_eq, map_mul, IsometryEquiv.mul_apply, hco]
        refine dist_le_of_bounds (height_mk' _ _ _) one_pos h1.2.ge h1.2.le ?_
        rw [h1.1, horiz_mk', sub_zero]
        exact ha
  · left
    obtain ⟨p, -, hp⟩ := exists_forall_mem_zpowers hfree hfin hne'
    refine isCyclic_of_injective (ρ.codRestrict (Subgroup.zpowers p) fun a => ?_) fun a b h =>
      hρ (congrArg Subtype.val h)
    rcases eq_or_ne a 1 with rfl | ha
    · rw [map_one]
      exact one_mem _
    · exact hp _ (hΓ a) (hfix ha ▸ he ▸ Set.mem_insert _ _)
        (hfix ha ▸ he ▸ Set.mem_insert_of_mem _ rfl)

end UniversalPairing
