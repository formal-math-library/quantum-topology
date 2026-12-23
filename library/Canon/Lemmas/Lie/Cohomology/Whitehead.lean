import Canon.Lemmas.Lie.Cohomology.Basic
import Canon.Lemmas.Lie.Cohomology.CasimirFamily
import Canon.Lemmas.Lie.Cohomology.TraceFormZero
import Mathlib.Algebra.Lie.Solvable

/-!
# The two Whitehead lemmas

Let `L` be a finite-dimensional Lie algebra over a field of characteristic zero whose Killing
form is non-degenerate, and `V` a finite-dimensional representation of `L`.  Then every
1-cocycle and every 2-cocycle of `L` with values in `V` is a coboundary.

The proof is by induction on the dimension of `V`: either `L` acts trivially, or `V` has a
Lie submodule other than `⊥` and `⊤`, or the Casimir operator of `V` is bijective.

## Main statements

* `LieAlgebra.IsKilling.derivedSeries_one_eq_top`: a Lie algebra with non-degenerate Killing
  form is perfect.
* `LieAlgebra.IsKilling.isTrivial_or_exists_lieSubmodule_or_exists_casimir`: the trichotomy.
* `LieAlgebra.IsKilling.h1Vanishes`, `LieAlgebra.IsKilling.h2Vanishes`: the two Whitehead lemmas.
-/

open scoped TensorProduct

namespace LieAlgebra.IsKilling

open LieModule LieModule.Cohomology

/-- A finite-dimensional Lie algebra with non-degenerate Killing form is perfect: it is equal to
its derived algebra. -/
theorem derivedSeries_one_eq_top (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsKilling K L] : LieAlgebra.derivedSeries K L 1 = ⊤ := by
  have hmem : ∀ y z : L, ⁅y, z⁆ ∈ LieAlgebra.derivedSeries K L 1 := fun y z => by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top z)
  have hab : IsLieAbelian ((LieAlgebra.derivedSeries K L 1).killingCompl : LieIdeal K L) := by
    rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, LieSubmodule.lie_eq_bot_iff]
    intro x hx y _
    refine (IsKilling.killingForm_nondegenerate K L).1 _ fun z => ?_
    rw [killingForm, LieModule.traceForm_apply_lie_apply K L L x y z,
      LieModule.traceForm_comm K L L]
    exact (LieIdeal.mem_killingCompl K L _).mp hx _ (hmem y z)
  have hbot : (LieAlgebra.derivedSeries K L 1).killingCompl = ⊥ :=
    IsKilling.ideal_eq_bot_of_isLieAbelian _
  have hc := LieIdeal.isCompl_killingCompl (LieAlgebra.derivedSeries K L 1)
  rw [hbot] at hc
  exact eq_top_of_isCompl_bot hc

variable (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
  [LieAlgebra.IsKilling K L]

/-- A finite-dimensional representation of `L` has trivial action, or a Lie submodule other than
`⊥` and `⊤`, or an invariant tensor of `L` whose Casimir operator on it is bijective. -/
theorem isTrivial_or_exists_lieSubmodule_or_exists_casimir
    (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [Module.Finite K V] :
    LieModule.IsTrivial L V ∨ (∃ W : LieSubmodule K L V, W ≠ ⊥ ∧ W ≠ ⊤) ∨
      ∃ (n : ℕ) (x y : Fin n → L),
        (∀ z : L, ∑ i, (⁅z, x i⁆ ⊗ₜ[K] y i + x i ⊗ₜ[K] ⁅z, y i⁆) = 0) ∧
        Function.Bijective (∑ i, toEnd K L V (x i) ∘ₗ toEnd K L V (y i) : Module.End K V) := by
  obtain ⟨n, x, y, hinv, htr, h0⟩ := exists_casimir_family K L V
  set c : Module.End K V := ∑ i, toEnd K L V (x i) ∘ₗ toEnd K L V (y i) with hc
  -- the kernel of the Casimir operator is a Lie submodule
  let W : LieSubmodule K L V :=
    { LinearMap.ker c with
      lie_mem := fun {z m} hm => by
        have hm' : c m = 0 := hm
        show c ⁅z, m⁆ = 0
        rw [← lie_casimir_apply x y hinv z m, hm', lie_zero] }
  have hW : ∀ m : V, m ∈ W ↔ c m = 0 := fun m => Iff.rfl
  by_cases hbot : W = ⊥
  · -- the Casimir operator is injective, hence bijective
    refine Or.inr (Or.inr ⟨n, x, y, hinv, ?_⟩)
    have hinj : Function.Injective c := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro m hm
      have : m ∈ W := (hW m).2 hm
      rw [hbot] at this
      exact (LieSubmodule.mem_bot m).1 this
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  by_cases htop : W = ⊤
  · -- the Casimir operator vanishes, so its trace `n` is zero and the trace form vanishes
    have hc0 : c = 0 := by
      refine LinearMap.ext fun m => ?_
      have : m ∈ W := by rw [htop]; exact LieSubmodule.mem_top m
      exact (hW m).1 this
    have hn : n = 0 := by
      have h : (n : K) = 0 := by rw [← htr, hc0, map_zero]
      exact_mod_cast h
    rcases LieModule.isTrivial_or_exists_lieSubmodule_of_traceForm_eq_zero K L V
      (derivedSeries_one_eq_top K L) (h0 hn) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨W, hbot, htop⟩)

/-- A Lie submodule other than `⊥` and `⊤` of a finite-dimensional representation, and the
quotient by it, have smaller dimension. -/
private theorem finrank_lt_of_ne_bot_of_ne_top {K L V : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [Module.Finite K V] (W : LieSubmodule K L V) (hbot : W ≠ ⊥) (htop : W ≠ ⊤) :
    Module.finrank K W < Module.finrank K V ∧ Module.finrank K (V ⧸ W) < Module.finrank K V := by
  have h1 : (W : Submodule K V) ≠ ⊤ := fun h => htop ((LieSubmodule.toSubmodule_eq_top W).1 h)
  have h2 : (W : Submodule K V) ≠ ⊥ := fun h => hbot ((LieSubmodule.toSubmodule_eq_bot W).1 h)
  have h3 : Module.finrank K (V ⧸ (W : Submodule K V)) + Module.finrank K (W : Submodule K V) =
      Module.finrank K V := Submodule.finrank_quotient_add_finrank _
  have h4 : 0 < Module.finrank K (W : Submodule K V) :=
    Nat.pos_of_ne_zero fun h => h2 (Submodule.finrank_eq_zero.1 h)
  exact ⟨Submodule.finrank_lt h1, by
    show Module.finrank K (V ⧸ (W : Submodule K V)) < Module.finrank K V
    exact (lt_add_of_pos_right _ h4).trans_eq h3⟩

/-- Whitehead's first lemma, by induction on the dimension of the representation. -/
private theorem h1Vanishes_aux (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
      [Module.Finite K V], Module.finrank K V = n → H1Vanishes K L V := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ _ hn
    rcases isTrivial_or_exists_lieSubmodule_or_exists_casimir K L V with
      h | ⟨W, hbot, htop⟩ | ⟨m, x, y, hinv, hc⟩
    · exact H1Vanishes.of_isTrivial (derivedSeries_one_eq_top K L)
    · obtain ⟨h1, h2⟩ := finrank_lt_of_ne_bot_of_ne_top W hbot htop
      have : Module.Finite K W := inferInstanceAs (Module.Finite K (W : Submodule K V))
      have : Module.Finite K (V ⧸ W) :=
        inferInstanceAs (Module.Finite K (V ⧸ (W : Submodule K V)))
      exact H1Vanishes.of_lieSubmodule_of_quotient W (ih _ (hn ▸ h1) W rfl)
        (ih _ (hn ▸ h2) (V ⧸ W) rfl)
    · exact H1Vanishes.of_casimir x y hinv hc

/-- **Whitehead's first lemma.** -/
theorem h1Vanishes (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [Module.Finite K V] : H1Vanishes K L V :=
  h1Vanishes_aux K L _ V rfl

/-- Whitehead's second lemma, by induction on the dimension of the representation. -/
private theorem h2Vanishes_aux (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
      [Module.Finite K V], Module.finrank K V = n → H2Vanishes K L V := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ _ hn
    rcases isTrivial_or_exists_lieSubmodule_or_exists_casimir K L V with
      h | ⟨W, hbot, htop⟩ | ⟨m, x, y, hinv, hc⟩
    · exact H2Vanishes.of_isTrivial (h1Vanishes K L (L →ₗ[K] V))
    · obtain ⟨h1, h2⟩ := finrank_lt_of_ne_bot_of_ne_top W hbot htop
      have : Module.Finite K W := inferInstanceAs (Module.Finite K (W : Submodule K V))
      have : Module.Finite K (V ⧸ W) :=
        inferInstanceAs (Module.Finite K (V ⧸ (W : Submodule K V)))
      exact H2Vanishes.of_lieSubmodule_of_quotient W (ih _ (hn ▸ h1) W rfl)
        (ih _ (hn ▸ h2) (V ⧸ W) rfl)
    · exact H2Vanishes.of_casimir x y hinv hc

/-- **Whitehead's second lemma.** -/
theorem h2Vanishes (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [Module.Finite K V] : H2Vanishes K L V :=
  h2Vanishes_aux K L _ V rfl

end LieAlgebra.IsKilling
