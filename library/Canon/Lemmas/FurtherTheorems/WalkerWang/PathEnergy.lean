/-
The energy of excited states of the Walker–Wang model.
-/
import Canon.LatticeConjectures.WalkerWang.Hamiltonian
import Canon.Lemmas.FusionTheory.WalkerWang.Plaquette
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Locality
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The energy of excited states

The energy of a state exceeds that of the ground states by its parts that violate the terms of the
Walker–Wang Hamiltonian. So an operator that commutes with all but some terms raises the energy of a
ground state by at most the number of these terms.

## Main results

* `FurtherTheorems.WalkerWang.inner_hamiltonian_add`
* `FurtherTheorems.WalkerWang.inner_hamiltonian_le`
* `FurtherTheorems.WalkerWang.ncard_mul_le_inner_hamiltonian`
-/

open LatticeConjectures

namespace FurtherTheorems.WalkerWang

/-- The square of the part of a vector outside the range of a projection. -/
theorem norm_sub_sq_of_isStarProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsStarProjection A) (x : H) :
    ‖x - A x‖ ^ 2 = ‖x‖ ^ 2 - (inner ℂ x (A x)).re := by
  have h : inner ℂ (A x) (A x) = inner ℂ x (A x) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hA.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hA.isIdempotentElem.eq]
  rw [@norm_sub_sq ℂ, ← inner_self_eq_norm_sq (𝕜 := ℂ) (A x), h, RCLike.re_to_complex]
  ring

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Γ : CombinatorialMapB D V E F} (L : PlaquetteCurves Γ P) {T : FusionTheory M} (B : T.Braiding)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- **The energy of a state** exceeds `-(|V| + |P|)` by its parts that violate the terms. -/
theorem inner_hamiltonian_add (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    (inner ℂ x (L.hamiltonian T B b x)).re + (Fintype.card V + Fintype.card P) * ‖x‖ ^ 2 =
      ∑ w, ‖x - T.vertexProj Γ b w x‖ ^ 2 + ∑ p, ‖x - L.plaquetteOp T B b p x‖ ^ 2 := by
  have h₁ w := norm_sub_sq_of_isStarProjection
    (FusionTheory.isStarProjection_vertexProj (T := T) (Γ := Γ) (b := b) w) x
  have h₂ p := norm_sub_sq_of_isStarProjection (L.isStarProjection_plaquetteOp B b p) x
  simp only [h₁, h₂, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    PlaquetteCurves.hamiltonian, sub_apply, neg_apply, sum_apply, inner_sub_right, inner_neg_right,
    inner_sum, Complex.sub_re, Complex.neg_re, Complex.re_sum]
  ring

/-- **The energy is that of some terms** if and only if a state violates no others. -/
theorem inner_hamiltonian_add_eq_iff {U : Finset V} {S : Finset P}
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} :
    (inner ℂ x (L.hamiltonian T B b x)).re + (Fintype.card V + Fintype.card P) * ‖x‖ ^ 2 =
      ∑ w ∈ U, ‖x - T.vertexProj Γ b w x‖ ^ 2 + ∑ p ∈ S, ‖x - L.plaquetteOp T B b p x‖ ^ 2 ↔
      (∀ w ∉ U, T.vertexProj Γ b w x = x) ∧ ∀ p ∉ S, L.plaquetteOp T B b p x = x := by
  classical
  have h₁ := Finset.sum_nonneg fun w (_ : w ∈ Uᶜ) => sq_nonneg ‖x - T.vertexProj Γ b w x‖
  have h₂ := Finset.sum_nonneg fun p (_ : p ∈ Sᶜ) => sq_nonneg ‖x - L.plaquetteOp T B b p x‖
  rw [inner_hamiltonian_add, ← Finset.sum_add_sum_compl U, ← Finset.sum_add_sum_compl S,
    add_add_add_comm, add_eq_left, add_eq_zero_iff_of_nonneg h₁ h₂]
  simp [Finset.sum_eq_zero_iff_of_nonneg, sub_eq_zero, eq_comm (a := x)]

/-- An operator that commutes with the terms of the Hamiltonian but those in `U` and `S` takes a
ground state to a state whose energy is that of the terms in `U` and `S`. -/
theorem inner_hamiltonian_add_eq {U : Finset V} {S : Finset P}
    {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hV : ∀ w ∉ U, Commute W (T.vertexProj Γ b w)) (hP : ∀ p ∉ S, Commute W (L.plaquetteOp T B b p))
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b) :
    (inner ℂ (W Ω) (L.hamiltonian T B b (W Ω))).re + (Fintype.card V + Fintype.card P) * ‖W Ω‖ ^ 2 =
      ∑ w ∈ U, ‖W Ω - T.vertexProj Γ b w (W Ω)‖ ^ 2 +
        ∑ p ∈ S, ‖W Ω - L.plaquetteOp T B b p (W Ω)‖ ^ 2 := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    ContinuousLinearMap.coe_coe] at hΩ
  exact (inner_hamiltonian_add_eq_iff L B b).2
    ⟨fun w hw => (DFunLike.congr_fun (hV w hw).eq Ω).symm.trans (congrArg W (hΩ.1 w)),
      fun p hp => (DFunLike.congr_fun (hP p hp).eq Ω).symm.trans (congrArg W (hΩ.2 p))⟩

omit [Fintype P] in
/-- The energy of some terms is at most their number. -/
theorem sum_add_sum_le (U : Finset V) (S : Finset P)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ∑ w ∈ U, ‖x - T.vertexProj Γ b w x‖ ^ 2 + ∑ p ∈ S, ‖x - L.plaquetteOp T B b p x‖ ^ 2 ≤
      (U.card + S.card) * ‖x‖ ^ 2 := by
  have h {A : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ] _}
      (hA : IsStarProjection A) : ‖x - A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sub_sq_of_isStarProjection hA, sub_le_self_iff]
    exact (ContinuousLinearMap.IsPositive.of_isStarProjection hA).re_inner_nonneg_right x
  rw [add_mul, ← nsmul_eq_mul, ← nsmul_eq_mul]
  exact add_le_add (Finset.sum_le_card_nsmul _ _ _ fun w _ => h
    (FusionTheory.isStarProjection_vertexProj w)) (Finset.sum_le_card_nsmul _ _ _ fun p _ => h
      (L.isStarProjection_plaquetteOp B b p))

/-- **The energy of an excited state.** An operator that commutes with the terms of the Hamiltonian
but those of two vertices and of the two-cells in `S` raises the energy of a ground state by at most
the number of these terms. -/
theorem inner_hamiltonian_le {u v : V} {S : Set P}
    {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hV : ∀ w, w ≠ u → w ≠ v → Commute W (T.vertexProj Γ b w))
    (hP : ∀ p, p ∉ S → Commute W (L.plaquetteOp T B b p))
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b) :
    (inner ℂ (W Ω) (L.hamiltonian T B b (W Ω))).re ≤
      ((2 + S.ncard : ℝ) - (Fintype.card V + Fintype.card P)) * ‖W Ω‖ ^ 2 := by
  classical
  rw [sub_mul, le_sub_iff_add_le, inner_hamiltonian_add_eq L B b (U := {u, v}) (S := S.toFinset)
    (fun w hw => hV w (by grind) (by grind)) (fun p hp => hP p (by simpa using hp)) hΩ]
  refine (sum_add_sum_le L B b _ _ _).trans ?_
  rw [Set.ncard_eq_toFinset_card']
  gcongr
  exact_mod_cast Finset.card_le_two

/-- **The energy of a state with violated two-cells.** If the operators of the two-cells in `S` have
the value `0` in a state, then its energy exceeds that of the ground states at least by the number
of these two-cells. -/
theorem ncard_mul_le_inner_hamiltonian {S : Set P}
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hx : ∀ p ∈ S, L.plaquetteOp T B b p x = 0) :
    (S.ncard - (Fintype.card V + Fintype.card P) : ℝ) * ‖x‖ ^ 2 ≤
      (inner ℂ x (L.hamiltonian T B b x)).re := by
  classical
  have h := Finset.sum_le_univ_sum_of_nonneg (s := S.toFinset) fun p =>
    sq_nonneg ‖x - L.plaquetteOp T B b p x‖
  rw [Finset.sum_congr rfl fun p hp => by rw [hx p (by simpa using hp), sub_zero],
    Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at h
  have h₁ := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => sq_nonneg ‖x - T.vertexProj Γ b w x‖
  linarith [inner_hamiltonian_add L B b x]

end FurtherTheorems.WalkerWang
