/-
The virtual class at a class that lives at the fixed maps with one graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.FixedLocus
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.Positive
import Canon.Lemmas.GromovWitten.VirtualClass.LineIntegral
import Canon.Lemmas.GromovWitten.VirtualClass.SingleGraph

/-!
# The value of the virtual class at one graph

Let `x` be an equivariant class of the space of stable maps to the sphere that is zero at the fixed
maps with any other graph than `Γ`, and equal to the class of a fixed branch divisor at those with
the graph `Γ`.  The virtual class takes `x` to a positive multiple of the number of covers that
belong to `Γ`.  In genus zero every graph has such covers, so this value is not zero.

## Main results

* `GromovWitten.FixedMaps.graphPullback_pointClass`: the class of a fixed branch divisor at the
  fixed maps with a graph.
* `GromovWitten.FixedMaps.HasLocalForms.apply_eq_hurwitzWeight`: the value of the virtual class.
* `GromovWitten.FixedMaps.HasLocalForms.apply_ne_zero`: it is not zero in genus zero.
-/

open AlgebraicTopology Finset GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open StableMappingClass.Recon Polynomial
open scoped LaurentPolynomial Nat

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d r a b e : ℕ}

/-- **The class of a fixed branch divisor at the fixed maps** with a graph that belongs to this
divisor: the product of the weights of the tangent space at the divisor. -/
theorem graphPullback_pointClass (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    (Γ : FixedGraph g d 0 a b e) {j : Fin (r + 1)} (hj : ∑ v, branchNumber Γ (.inl v) = j) :
    graphPullback hd Γ (ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
      (branchMap_smul hd hr)) (pointClass j)) =
        ((-1) ^ (r - j) * (j : ℕ)! * (r - j)! : ℂ) • X ^ r := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  have h (s : Finset (Fin (r + 1))) : graphPullback hd Γ (∏ k ∈ s,
      (evenHyperplaneClass (branchMap_smul hd hr) - ((k : ℕ) : ℂ) • evenParameter _) :
        evenRing (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d))) =
      (∏ k ∈ s, (((j : ℕ) : ℂ) - (k : ℕ))) • X ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have h1 : graphPullback hd Γ (evenHyperplaneClass (branchMap_smul hd hr) -
          ((k : ℕ) : ℂ) • evenParameter (StableMap.SmallModuli g 0 d)).1 =
          (((j : ℕ) : ℂ) - (k : ℕ)) • X := by
        refine (map_sub (graphPullback hd Γ) _ _).trans ?_
        rw [sub_smul]
        refine congrArg₂ _ (graphPullback_hyperplaneClass hd hr Γ hj) ?_
        exact (map_smul (graphPullback hd Γ) _ _).trans
          (congrArg _ (graphPullback_borelParameter hd Γ))
      rw [prod_insert hk, coe_mul_evenRing, map_mul, ih, h1, prod_insert hk,
        card_insert_of_notMem hk, smul_mul_smul_comm, ← pow_succ']
  have h1 := h (univ.erase j)
  rwa [← evenPullback_pointClass, prod_erase_sub_eq, card_erase_of_mem (mem_univ j), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel] at h1

/-- **The value of the virtual class at one graph**: a positive multiple of the number of covers
that belong to the graph. -/
theorem HasLocalForms.apply_eq_hurwitzWeight {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d}
    {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]} (hc : HasLocalForms hd hr c)
    (Γ : FixedGraph g d 0 a b e) {j : Fin (r + 1)} (hj : ∑ v, branchNumber Γ (.inl v) = j)
    {x : MapCohomology g d} (hx : ∀ {a' b' e' : ℕ} (Γ' : FixedGraph g d 0 a' b' e'),
      (∀ y y', graphMap hd Γ' y' ≠ graphMap hd Γ y) → graphPullback hd Γ' x = 0)
    (hΓ : graphPullback hd Γ x = graphPullback hd Γ (ComplexCohomology.pullback
      (homotopyQuotientMap id (branchMap hd hr) (branchMap_smul hd hr)) (pointClass j))) :
    c x = LaurentPolynomial.C ((j : ℕ)! * (r - j)! * hurwitzWeight j Γ /
      Nat.card {ρ // IsRenumbering ρ Γ ![] Γ ![]}) := by
  refine eq_of_eval₂_eq fun t => ?_
  have h1 := sum_branchNumber_add_two hd Γ
  rw [Fintype.sum_sum_type, hj] at h1
  have h2 : ∏ k, (Γ.degree k : ℂ) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ => Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
  have h3 := (div_eq_iff h2).1 (graphIntegral_eq_lineIntegral Γ hd t.ne_zero
    (eval_graphEuler_mul hd Γ t.ne_zero hr hj))
  have h4 : (-1) ^ (r - j : ℕ) * (t : ℂ) ^ (j + (r - j) : ℕ) * lineIntegral Γ t =
      hurwitzWeight j Γ := integral_line_eq_hurwitzWeight hd Γ t.ne_zero hj (by omega)
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2)] at h4
  have h5 : (((-1) ^ (r - j : ℕ) * (j : ℕ)! * (r - j)! : ℂ) • X ^ r).eval (algebraMap ℂ _ (t : ℂ)) *
      (inverseNormalClass Γ ![] (t : ℂ)).1 =
        ((graphEuler hd Γ).eval (algebraMap ℂ _ (t : ℂ))).1 := by
    rw [eval_graphEuler_eq hd Γ t.ne_zero hr hj, eval_smul, eval_X_pow, ← map_pow, smul_mul_assoc,
      ← Algebra.smul_def, smul_smul]
    rfl
  rw [hc.eval₂_eq_graphIntegral Γ hx, hΓ, graphPullback_pointClass hd hr Γ hj, h5, h3,
    card_symmetryGroup, ← h4, LaurentPolynomial.eval₂_C, RingHom.id_apply]
  push_cast
  field_simp

/-- **The value at one graph is not zero** in genus zero. -/
theorem HasLocalForms.apply_ne_zero {hd : 0 < d} {hr : r + 2 = 2 * 0 + 2 * d}
    {c : MapCohomology 0 d →ₗ[ℂ] ℂ[T;T⁻¹]} (hc : HasLocalForms hd hr c)
    (Γ : FixedGraph 0 d 0 a b e) {j : Fin (r + 1)} (hj : ∑ v, branchNumber Γ (.inl v) = j)
    {x : MapCohomology 0 d} (hx : ∀ {a' b' e' : ℕ} (Γ' : FixedGraph 0 d 0 a' b' e'),
      (∀ y y', graphMap hd Γ' y' ≠ graphMap hd Γ y) → graphPullback hd Γ' x = 0)
    (hΓ : graphPullback hd Γ x = graphPullback hd Γ (ComplexCohomology.pullback
      (homotopyQuotientMap id (branchMap hd hr) (branchMap_smul hd hr)) (pointClass j))) :
    c x ≠ 0 := by
  have : Nonempty {ρ // IsRenumbering ρ Γ ![] Γ ![]} := ⟨⟨1, .one⟩⟩
  rw [hc.apply_eq_hurwitzWeight Γ hj hx hΓ]
  refine (_root_.map_ne_zero LaurentPolynomial.C).2 (div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_)
    (hj ▸ hurwitzWeight_ne_zero hd Γ)) (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
  exacts [Nat.cast_ne_zero.2 (j : ℕ).factorial_ne_zero, Nat.cast_ne_zero.2
    (r - j).factorial_ne_zero]

end GromovWitten.FixedMaps
