/-
Commutators of Green operators with moving maps of the values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum

/-!
# Commutators with moving maps of the values

Let `R` be the inverse of `L + β`, where `L` is a differential operator over the line and `β` is a
constant term of order zero.  Let maps `γ` of the values, which depend on the time, commute with `L`
up to the term `κ`.  It is enough to know this for test functions.

## Main definition

* `FurtherProofs.InstantonKnot.commutatorTerm β γ κ`: the term for `L + β`.

## Main results

* `FurtherProofs.InstantonKnot.fibreMul_comm_of_denseRange`: **the commutator with `R`.**
* `FurtherProofs.InstantonKnot.comp_commutatorTerm_add`: the terms of inverse maps.
-/

open Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)
open scoped BoundedContinuousFunction Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem fibreMul_mul (b b' : ℝ →ᵇ H →L[ℝ] H) (f : SquarePaths H) :
    fibreMul volume 2 (b * b') f = fibreMul volume 2 b (fibreMul volume 2 b' f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul b (fibreMul volume 2 b' f), coeFn_fibreMul b' f,
    coeFn_fibreMul (b * b') f] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- The commutator of `L + β` with `γ`, if `κ` is the one of `L`. -/
def commutatorTerm (β : H →L[ℝ] H) (γ κ : ℝ →ᵇ H →L[ℝ] H) : ℝ →ᵇ H →L[ℝ] H :=
  κ + (.const ℝ β * γ - γ * .const ℝ β)

variable {β : H →L[ℝ] H} {γ κ : ℝ →ᵇ H →L[ℝ] H}

/-- The commutator with the identity. -/
theorem commutatorTerm_id : commutatorTerm β (.const ℝ (.id ℝ H)) 0 = 0 := by
  refine BoundedContinuousFunction.ext fun t => ?_
  change 0 + (β ∘L .id ℝ H - .id ℝ H ∘L β) = 0
  simp

/-- Commutators with static maps are static. -/
theorem commutatorTerm_eq_const (hγ : γ = .const ℝ (γ 0)) (hκ : κ = .const ℝ (κ 0)) :
    commutatorTerm β γ κ = .const ℝ (commutatorTerm β γ κ 0) := by
  rw [hγ, hκ]
  rfl

theorem continuous_commutatorTerm {Z : Type*} [TopologicalSpace Z] {γ κ : Z → ℝ →ᵇ H →L[ℝ] H}
    (hγ : Continuous γ) (hκ : Continuous κ) :
    Continuous fun z => commutatorTerm β (γ z) (κ z) :=
  hκ.add ((continuous_const.mul hγ).sub (hγ.mul continuous_const))

theorem tendsto_commutatorTerm {l : Filter ℝ} {g k : H →L[ℝ] H} (hg : Tendsto γ l (𝓝 g))
    (hk : Tendsto κ l (𝓝 k)) :
    Tendsto (commutatorTerm β γ κ) l (𝓝 (k + (β ∘L g - g ∘L β))) :=
  hk.add ((tendsto_const_nhds.mul hg).sub (hg.mul tendsto_const_nhds))

/-- **The commutator with a Green operator** is known if it is known on a dense set. -/
theorem fibreMul_comm_of_denseRange {R : PathOperator H} {𝒱 : Type*} {f p l : 𝒱 → SquarePaths H}
    (hf : DenseRange f) (hp : ∀ V, R (f V) = p V)
    (hl : ∀ V, f V = l V + fibreMul volume 2 (.const ℝ β) (p V)) (A : 𝒱 → 𝒱)
    (hA : ∀ V, fibreMul volume 2 γ (p V) = p (A V))
    (hκ : ∀ V, l (A V) = fibreMul volume 2 γ (l V) + fibreMul volume 2 κ (p V))
    (g : SquarePaths H) : fibreMul volume 2 γ (R g) =
      R (fibreMul volume 2 γ g + fibreMul volume 2 (commutatorTerm β γ κ) (R g)) := by
  refine hf.induction_on (p := fun g => fibreMul volume 2 γ (R g) =
    R (fibreMul volume 2 γ g + fibreMul volume 2 (commutatorTerm β γ κ) (R g))) g
    (isClosed_eq (by fun_prop) (by fun_prop)) fun V => ?_
  rw [hp, hA, ← hp]
  refine congrArg R ?_
  rw [hl, hκ, ← hA, hl V, commutatorTerm, map_add, map_add, map_sub, add_apply, sub_apply,
    fibreMul_mul, fibreMul_mul]
  abel

/-- The terms of inverse maps. -/
theorem comp_commutatorTerm_add {γ' κ' : ℝ →ᵇ H →L[ℝ] H} {t : ℝ} (h : γ t ∘L γ' t = .id ℝ H)
    (hκ : γ t ∘L κ' t + κ t ∘L γ' t = 0) :
    γ t ∘L commutatorTerm β γ' κ' t + commutatorTerm β γ κ t ∘L γ' t = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 (x : H) : γ t (γ' t x) = x := DFunLike.congr_fun h x
  have h2 : γ t (κ' t x) + κ t (γ' t x) = 0 := DFunLike.congr_fun hκ x
  change γ t (κ' t x + (β (γ' t x) - γ' t (β x))) +
    (κ t (γ' t x) + (β (γ t (γ' t x)) - γ t (β (γ' t x)))) = 0
  rw [map_add, map_sub, h1, h1, ← h2]
  abel

end FurtherProofs.InstantonKnot
