/-
The energy cost of a state of the Walker–Wang model.
-/
import Canon.LatticeConjectures.WalkerWang.Hamiltonian
import Canon.Lemmas.FusionTheory.WalkerWang.Plaquette
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Locality
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The energy cost of a state

Up to a constant, the Walker–Wang Hamiltonian is the sum of the projections onto the states that
violate its terms. So the energy of a state exceeds that of the ground states by the square norms of
its violating parts.

## Main definition

* `FurtherTheorems.WalkerWang.violation`: the part of a state that violates a term.

## Main results

* `FurtherTheorems.WalkerWang.energyCost_eq_sum`: the energy cost is that of the violating parts.
* `FurtherTheorems.WalkerWang.energyCost_eq_iff`: when it comes from given terms alone.
* `FurtherTheorems.WalkerWang.energyCost_le`, `FurtherTheorems.WalkerWang.le_energyCost`: bounds by the
  number of violated terms.
-/

open LatticeConjectures

namespace FurtherTheorems.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P} {T : FusionTheory M} {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}} {U : Finset V} {S : Finset P}
  {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}

variable (L T B b) in
/-- The part of a state that violates a term of the Walker–Wang Hamiltonian: that of a vertex or
that of a two-cell. -/
noncomputable def violation : V ⊕ P → EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Sum.elim (fun v => 1 - T.vertexProj Γ b v) fun p => 1 - L.plaquetteOp T B b p

/-- Taking the violating part is an orthogonal projection. -/
theorem isStarProjection_violation (i : V ⊕ P) : IsStarProjection (violation L T B b i) :=
  i.rec (fun v => (FusionTheory.isStarProjection_vertexProj v).one_sub)
    fun p => (L.isStarProjection_plaquetteOp B b p).one_sub

variable [Fintype P]

/-- **The energy cost of a state** is the sum of the square norms of its violating parts. -/
theorem energyCost_eq_sum :
    (inner ℂ x (L.hamiltonian T B b x)).re + (Fintype.card V + Fintype.card P) * ‖x‖ ^ 2 =
      ∑ i, ‖violation L T B b i x‖ ^ 2 := by
  have h i : ‖violation L T B b i x‖ ^ 2 = (inner ℂ x (violation L T B b i x)).re := by
    have hi := isStarProjection_violation (L := L) (T := T) (B := B) (b := b) i
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hi.isSelfAdjoint.star_eq, RCLike.re_to_complex,
      ← mul_apply_eq_comp, hi.isIdempotentElem.eq]
  rw [Fintype.sum_congr _ _ h]
  simp [violation, PlaquetteCurves.hamiltonian, inner_sub_right, inner_sum, ← Complex.ofReal_pow]
  ring

/-- **The energy cost of a state** comes from the vertices in `U` and the two-cells in `S` if and
only if the state satisfies the terms of all others. -/
theorem energyCost_eq_iff :
    (inner ℂ x (L.hamiltonian T B b x)).re + (Fintype.card V + Fintype.card P) * ‖x‖ ^ 2 =
      ∑ w ∈ U, ‖x - T.vertexProj Γ b w x‖ ^ 2 + ∑ p ∈ S, ‖x - L.plaquetteOp T B b p x‖ ^ 2 ↔
      (∀ w ∉ U, T.vertexProj Γ b w x = x) ∧ ∀ p ∉ S, L.plaquetteOp T B b p x = x := by
  classical
  have h := Finset.sum_add_sum_compl (U.disjSum S) fun i => ‖violation L T B b i x‖ ^ 2
  rw [energyCost_eq_sum, ← h, Finset.sum_disjSum]
  refine add_eq_left.trans ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).trans ?_)
  simp [violation, sub_eq_zero, eq_comm (a := x)]

/-- **The energy cost of a state** is at most the number of terms that it may violate. -/
theorem energyCost_le (hU : ∀ w ∉ U, T.vertexProj Γ b w x = x)
    (hS : ∀ p ∉ S, L.plaquetteOp T B b p x = x) :
    (inner ℂ x (L.hamiltonian T B b x)).re + (Fintype.card V + Fintype.card P) * ‖x‖ ^ 2 ≤
      (U.card + S.card) * ‖x‖ ^ 2 := by
  rw [energyCost_eq_iff.2 ⟨hU, hS⟩, add_mul, ← nsmul_eq_mul, ← nsmul_eq_mul]
  have h (i : V ⊕ P) : ‖violation L T B b i x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_of_opNorm_le _
      (isStarProjection_violation i).norm_le x).trans_eq (one_mul _)) 2
  exact add_le_add (Finset.sum_le_card_nsmul _ _ _ fun w _ => h (Sum.inl w))
    (Finset.sum_le_card_nsmul _ _ _ fun p _ => h (Sum.inr p))

/-- **The energy cost of a state** is at least the number of two-cells whose terms vanish on it. -/
theorem le_energyCost {S : Set P} (hS : ∀ p ∈ S, L.plaquetteOp T B b p x = 0) :
    S.ncard * ‖x‖ ^ 2 ≤
      (inner ℂ x (L.hamiltonian T B b x)).re + (Fintype.card V + Fintype.card P) * ‖x‖ ^ 2 := by
  classical
  rw [energyCost_eq_sum, Fintype.sum_sum_type, Set.ncard_eq_toFinset_card', ← nsmul_eq_mul]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _))
  simp [violation, hS p (Set.mem_toFinset.1 hp)]

end FurtherTheorems.WalkerWang
