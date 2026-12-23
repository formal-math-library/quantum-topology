/-
Chuckrow's theorem: limits of discrete faithful representations are discrete and faithful.
-/
import Canon.Lemmas.Hyperbolic.Jorgensen
import Mathlib.GroupTheory.Finiteness

/-!
# Chuckrow's theorem

Let `G` be a finitely generated, torsion free group that is not commutative, and let a sequence of
injective homomorphisms `G →* SL(2, ℂ)` with discrete images converge at every element of `G`.
Then the limit is injective and has discrete image.

An element `g` whose limit is close to `1` satisfies, at every late term of the sequence and for
every generator `s`, the condition under which Jørgensen's inequality makes `g` and `s` commute.
So `g` is central.  The centre is trivial, because the centraliser of a nontrivial element of a
torsion free subgroup of `SL(2, ℂ)` is commutative.

## Main results

* `Hyperbolic.eq_one_of_mem_center`: the centre of such a group is trivial.
* `Hyperbolic.injective_and_discreteTopology_range_of_tendsto`: Chuckrow's theorem.
-/

open Matrix Filter Topology
open scoped MatrixGroups

namespace Hyperbolic

/-- A torsion free group that is not commutative and embeds in `SL(2, ℂ)` has trivial centre. -/
theorem eq_one_of_mem_center {G : Type*} [Group G]
    (htf : ∀ g : G, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) (hnc : ∃ x y : G, ¬ Commute x y)
    {σ : G →* SL(2, ℂ)} (hσ : Function.Injective σ) {g : G} (hg : ∀ x, Commute g x) : g = 1 := by
  by_contra hg1
  obtain ⟨x, y, hxy⟩ := hnc
  have h1 : σ g ≠ 1 := fun h => hg1 (hσ (h.trans (map_one σ).symm))
  have h2 : σ g ≠ -1 := fun h => by
    refine hg1 (htf g 2 two_pos (hσ ?_))
    rw [map_pow, h, map_one]
    simp
  have h := commute_of_commute_of_ne h1 h2 ((hg x).map σ) ((hg y).map σ)
  exact hxy (hσ (by rw [map_mul, map_mul, h.eq]))

/-- **Chuckrow's theorem.** If injective homomorphisms with discrete images of a finitely
generated, torsion free, noncommutative group into `SL(2, ℂ)` converge pointwise, then the limit
is injective and has discrete image. -/
theorem injective_and_discreteTopology_range_of_tendsto {G : Type*} [Group G] [Group.FG G]
    (htf : ∀ g : G, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) (hnc : ∃ x y : G, ¬ Commute x y)
    {ρ : ℕ → G →* SL(2, ℂ)} {σ : G →* SL(2, ℂ)} (hinj : ∀ n, Function.Injective (ρ n))
    (hdisc : ∀ n, DiscreteTopology (ρ n).range)
    (hlim : ∀ g, Tendsto (fun n => ρ n g) atTop (𝓝 (σ g))) :
    Function.Injective σ ∧ DiscreteTopology σ.range := by
  obtain ⟨S, hS⟩ := Group.fg_def.1 ‹Group.FG G›
  obtain ⟨F, hF⟩ : ∃ F : SL(2, ℂ) → SL(2, ℂ) → ℝ, F = fun A B =>
      ‖A.val.trace ^ 2 - 4‖ + ‖(A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).val.trace - 2‖ := ⟨_, rfl⟩
  have hFc : Continuous fun p : SL(2, ℂ) × SL(2, ℂ) => F p.1 p.2 := by
    simp only [hF, Matrix.trace_fin_two]
    fun_prop
  -- a neighbourhood of `1` whose only preimage is the identity
  set U : Set (SL(2, ℂ)) := {A | ∀ s ∈ S, F A (σ s) < 1} with hU
  have hUopen : IsOpen U := by
    have h : U = ⋂ s ∈ S, {A | F A (σ s) < 1} := by
      ext A
      simp [hU]
    rw [h]
    exact isOpen_biInter_finset fun s _ =>
      isOpen_lt (hFc.comp (continuous_id.prodMk continuous_const)) continuous_const
  have h1U : (1 : SL(2, ℂ)) ∈ U := fun s _ => by
    rw [hF]
    norm_num
  have key : ∀ g, σ g ∈ U → g = 1 := by
    intro g hg
    refine eq_one_of_mem_center htf hnc (hinj 0) ?_
    have hgen : ∀ s ∈ S, Commute g s := by
      intro s hs
      have ht : Tendsto (fun n => F (ρ n g) (ρ n s)) atTop (𝓝 (F (σ g) (σ s))) :=
        (hFc.tendsto _).comp ((hlim g).prodMk_nhds (hlim s))
      obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (hg s hs))).exists
      have := hdisc n
      have htf' : ∀ A ∈ (ρ n).range, ∀ k : ℕ, 0 < k → A ^ k = 1 → A = 1 := by
        rintro A ⟨a, rfl⟩ k hk hk1
        rw [htf a k hk (hinj n (by rw [map_pow, hk1, map_one])), map_one]
      rw [hF] at hn
      have h := commute_of_jorgensen_lt (fun A hA k hk h => .inl (htf' A hA k hk h)) (A := ρ n g) (B := ρ n s) ⟨g, rfl⟩ ⟨s, rfl⟩ hn
      exact hinj n (by rw [map_mul, map_mul, h.eq])
    intro x
    have hx : x ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem s hs => exact hgen s (Finset.mem_coe.1 hs)
    | one => exact Commute.one_right g
    | mul a b _ _ ha hb => exact ha.mul_right hb
    | inv a _ ha => exact ha.inv_right
  refine ⟨(injective_iff_map_eq_one σ).2 fun g hg => key g (hg ▸ h1U), ?_⟩
  refine discreteTopology_iff_isOpen_singleton_one.2 ?_
  have h : ({1} : Set σ.range) = Subtype.val ⁻¹' U := by
    ext ⟨A, g, rfl⟩
    constructor
    · intro hA
      have hA' : σ g = 1 := congrArg Subtype.val hA
      change σ g ∈ U
      rw [hA']
      exact h1U
    · intro hA
      rw [Set.mem_singleton_iff]
      exact Subtype.ext ((congrArg σ (key g hA)).trans (map_one σ))
  rw [h]
  exact hUopen.preimage continuous_subtype_val

end Hyperbolic
