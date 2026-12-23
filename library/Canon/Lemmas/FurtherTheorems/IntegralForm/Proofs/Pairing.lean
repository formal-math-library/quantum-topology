/-
The pairing of 3-manifolds with banded tangles with the opposite orientation of others.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointOperator
import Canon.FurtherTheorems.IntegralForm

/-!
# The pairing of 3-manifolds with tangles

Gluing a 3-manifold with a tangle to others with the opposite orientation gives a pairing of formal
combinations, linear in the first and conjugate-linear in the second.  The pairing with a
combination that pairs to zero with all turnbacks descends to the space of the surface with banded
points.

## Main definitions

* `FurtherTheorems.IntegralForm.reversedTest`: a 3-manifold with the opposite orientation as a test.
* `FurtherTheorems.IntegralForm.pairWith`: the pairing with a formal combination.

## Main results

* `FurtherTheorems.IntegralForm.exists_descent`: the pairing with a combination that pairs to zero with
  all turnbacks is a functional on the space.
* `FurtherTheorems.IntegralForm.conj_pairWith`: a pairing which is Hermitian on 3-manifolds is
  Hermitian.
-/

open BordismB WRT WRT.PointStateSpace
open WRT.PointFilling (Test testValue testEval)

noncomputable section

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- A 3-manifold with a tangle and with the opposite orientation, as a test for others. -/
def reversedTest (G : PointFilling P) : Test P := ⟨G.1, G.2.1.reverse, G.2.2.1, G.2.2.2⟩

/-- The pairing of formal combinations of 3-manifolds with the combination `a`. -/
def pairWith (p : ℕ) (A : ℂˣ) (a : PointFilling P →₀ ℂ) : (PointFilling P →₀ ℂ) →ₗ[ℂ] ℂ :=
  a.sum fun G c => starRingEnd ℂ c • testEval p A (reversedTest G)

/-- The pairing with a sum. -/
theorem pairWith_add (a b : PointFilling P →₀ ℂ) :
    pairWith p A (a + b) = pairWith p A a + pairWith p A b :=
  Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_smul])
    fun _ _ _ => by rw [map_add, add_smul]

/-- The pairing with a multiple. -/
theorem pairWith_smul (c : ℂ) (a : PointFilling P →₀ ℂ) :
    pairWith p A (c • a) = starRingEnd ℂ c • pairWith p A a := by
  rw [pairWith, Finsupp.sum_smul_index' fun _ => by rw [map_zero, zero_smul], pairWith,
    Finsupp.smul_sum]
  simp only [smul_eq_mul, map_mul, mul_smul]

/-- The pairing of a 3-manifold with a combination. -/
theorem pairWith_single (a : PointFilling P →₀ ℂ) (F : PointFilling P) (c : ℂ) :
    pairWith p A a (Finsupp.single F c) =
      c * a.sum fun G d => starRingEnd ℂ d * testValue p A (reversedTest G) F := by
  rw [pairWith, Finsupp.sum, LinearMap.sum_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [LinearMap.smul_apply, PointFilling.testEval_single, smul_eq_mul, mul_left_comm]

/-- A 3-manifold has a glued value with the opposite orientation of every other one. -/
theorem isGluedValue_testValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F G : PointFilling P) :
    F.IsGluedValue p A G.2.1.reverse G.2.2.1 (testValue p A (reversedTest G) F) := by
  have := G.1.2
  obtain ⟨z, hz⟩ := FurtherNotions.PointAction.exists_isGluedValue hp hA F G.2.1.reverse
    (reversedTest G).2.2.2
  exact (PointFilling.testValue_eq hp hA (t := reversedTest G) hz).symm ▸ hz

/-- The pairing in the definition of the form is this one. -/
theorem isPairingValue_iff (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F : PointFilling P) (a : PointFilling P →₀ ℂ) (z : ℂ) :
    IsPairingValue p A F a z ↔ z = pairWith p A a (Finsupp.single F 1) := by
  rw [pairWith_single, one_mul]
  refine ⟨?_, fun h => ⟨fun G => testValue p A (reversedTest G) F, fun G _ =>
    isGluedValue_testValue hp hA F G, h⟩⟩
  rintro ⟨v, hv, rfl⟩
  exact Finset.sum_congr rfl fun G hG => congrArg (starRingEnd ℂ (a G) * ·)
    (PointFilling.testValue_eq hp hA (t := reversedTest G) (hv G hG)).symm

/-- The combinations that pair to zero with all turnbacks. -/
def lifts (p : ℕ) (A : ℂˣ) (P : BandedPoints S) : Submodule ℂ (PointFilling P →₀ ℂ) where
  carrier := {a | ∀ T : PointFilling P, T.HasTurnback → pairWith p A a (Finsupp.single T 1) = 0}
  zero_mem' := fun T _ => by simp [pairWith]
  add_mem' := fun ha hb T hT => by
    rw [pairWith_add, LinearMap.add_apply, ha T hT, hb T hT, add_zero]
  smul_mem' := fun c a ha T hT => by
    rw [pairWith_smul, LinearMap.smul_apply, ha T hT, smul_zero]

/-- The pairing with a combination that pairs to zero with the turnbacks descends. -/
theorem exists_descent {a : PointFilling P →₀ ℂ} (ha : a ∈ lifts p A P) :
    ∃ Y : PointStateSpace p A P →ₗ[ℂ] ℂ, ∀ x, Y (mkLinear p A P x) = pairWith p A a x := by
  obtain ⟨Y, hY⟩ := exists_functional (p := p) (A := A) (P := P) (ι := a.support)
    (fun G => starRingEnd ℂ (a G)) (fun G => reversedTest G) fun F hF => by
      have h := ha F hF
      rw [pairWith_single, one_mul, Finsupp.sum, ← Finset.sum_coe_sort] at h
      exact h
  refine ⟨Y, fun x => (hY x).trans ?_⟩
  rw [pairWith, Finsupp.sum, LinearMap.sum_apply]
  exact Finset.sum_coe_sort a.support fun G =>
    (starRingEnd ℂ (a G) • testEval p A (reversedTest G)) x

/-- The vector of a formal combination. -/
theorem sum_smul_mk (a : PointFilling P →₀ ℂ) :
    (a.sum fun G c => c • mk p A G) = mkLinear p A P a := by
  conv_rhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  simp only [mkLinear_single]

/-- The combinations that pair to zero with all turnbacks, as in the definition of the form. -/
theorem mem_lifts_iff (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {a : PointFilling P →₀ ℂ} : a ∈ lifts p A P ↔
      ∀ T : PointFilling P, T.HasTurnback → ∀ z, IsPairingValue p A T a z → z = 0 :=
  forall₂_congr fun T _ => by simp only [isPairingValue_iff hp hA, forall_eq]

/-- A pairing which is Hermitian on 3-manifolds is Hermitian. -/
theorem conj_pairWith (hsymm : ∀ F G : PointFilling P, testValue p A (reversedTest G) F =
      starRingEnd ℂ (testValue p A (reversedTest F) G)) (a b : PointFilling P →₀ ℂ) :
    starRingEnd ℂ (pairWith p A a b) = pairWith p A b a := by
  have key : ∀ a b : PointFilling P →₀ ℂ, pairWith p A a b =
      b.sum fun F c => a.sum fun G d => c * (starRingEnd ℂ d * testValue p A (reversedTest G) F) :=
    fun a b => by
      conv_lhs => rw [← Finsupp.sum_single b]
      rw [map_finsuppSum]
      refine Finset.sum_congr rfl fun F _ => (pairWith_single a F _).trans ?_
      rw [Finsupp.sum, Finset.mul_sum]
      rfl
  rw [key, key, Finsupp.sum_comm]
  simp only [Finsupp.sum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun F _ => ?_
  rw [hsymm F G, Complex.conj_conj, Complex.conj_conj]
  ring

/-- Every vector is the vector of a combination that pairs to zero with the turnbacks, if those of
3-manifolds are. -/
theorem exists_lift
    (hlift : ∀ G : PointFilling P, ∃ a ∈ lifts p A P, mkLinear p A P a = mk p A G)
    (v : PointStateSpace p A P) : ∃ a ∈ lifts p A P, mkLinear p A P a = v := by
  have h : (lifts p A P).map (mkLinear p A P) = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨x, rfl⟩ := mkLinear_surjective v
    rw [← Finsupp.sum_single x, map_finsuppSum]
    refine Submodule.sum_mem _ fun G _ => ?_
    beta_reduce
    rw [mkLinear_single]
    exact Submodule.smul_mem _ _ (Submodule.mem_map.2 (hlift G))
  exact Submodule.mem_map.1 (h.ge Submodule.mem_top)

end FurtherTheorems.IntegralForm

end
