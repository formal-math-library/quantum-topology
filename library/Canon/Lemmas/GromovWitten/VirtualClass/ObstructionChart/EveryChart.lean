/-
The virtual class has the class of every chart of the obstruction theory of the maps.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.MovingEuler
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Degree
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Graph
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Integral
import Canon.Lemmas.GromovWitten.VirtualClass.SingleGraph

/-!
# Every chart of the obstruction theory of the maps

The virtual class of the space of stable maps to the sphere is determined by its values at the fixed
maps.  So it is the class of every chart of an obstruction theory there whose deformations and
obstructions have the Euler classes of the deformations and obstructions of the maps.  No chart is
chosen.

## Main results

* `GromovWitten.FixedMaps.HasLocalForms.hasClass`
-/

open AlgebraicTopology GromovWitten.TorusKnotBrane Polynomial Set StableMappingClass
open StableMappingClass.Moduli StableMappingClass.Recon
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- The value of a polynomial after a change of the parameter. -/
theorem eval_stretch {B : Type} [TopologicalSpace B] (c t : ℂ) (f : (ComplexCohomology B)[X]) :
    (stretch B c f).eval (algebraMap ℂ _ t) = f.eval (algebraMap ℂ _ (c * t)) := by
  rw [eval_eq_sum_range' ((natDegree_stretch_le c f).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_stretch, ← map_pow, ← map_pow, smul_mul_assoc, ← Algebra.commutes, ← Algebra.commutes,
    ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, mul_pow]

/-- The value of a product at a number. -/
theorem eval_mul_algebraMap {R : Type*} [Ring R] [Algebra ℂ R] (p q : R[X]) (t : ℂ) :
    (p * q).eval (algebraMap ℂ R t) = p.eval (algebraMap ℂ R t) * q.eval (algebraMap ℂ R t) :=
  eval₂_mul_noncomm _ _ fun _ => (Algebra.commutes _ _).symm

/-- Two quotients with the same value. -/
private theorem mul_eq_of_mul_eq {R : Type*} [Ring R] {x o y v w p q n : R} (h1 : x * o = y * v)
    (h2 : o * p = v * q) (h3 : n * p = q) (hp : IsUnit p) (hv : IsUnit (v * w)) (cp : Commute p v)
    (cq : Commute q v) : x * n = y := by
  refine hp.mul_right_cancel (hv.mul_right_cancel ?_)
  rw [mul_assoc x, h3, ← mul_assoc, mul_assoc x, cq.eq, ← h2, ← mul_assoc, h1, mul_assoc y, ← cp.eq,
    ← mul_assoc, mul_assoc]

namespace FixedMaps

variable {g d a b e r : ℕ} {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d}
  {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]} {Γ : FixedGraph g d 0 a b e}

/-- The values of a class on the maps with one graph, from the small copies. -/
theorem map_fixedPullback_smallGraphMap (h) (x : MapCohomology g d) :
    (fixedPullback (smallGraphMap hd Γ) h x).map (fromSmall Γ).toRingHom =
      graphPullback hd Γ x := by
  refine (congrArg _ (fixedPullback_comp (graphMap hd Γ) (smul_graphMap hd Γ) _ x)).trans
    ((Polynomial.map_map ..).trans (congrArg (Polynomial.map · _) (RingHom.ext fun y =>
      (transport_pullback _ _ (⟨fun x v => toSmallModuli _ _ (x v), by fun_prop⟩ :
        C(VertexModuli Γ, ∀ v, SmallModuli (Γ.genus v) (numPoints Γ ![] v))) (.id _)
          (ContinuousMap.ext fun z => funext fun v => ?_) y).trans ?_)))
  · cases v <;> rfl
  · exact DFunLike.congr_fun (singularCohomologyRingMap_id (R := ℂ) (X := VertexModuli Γ)) _

/-- The inverse of the Euler class of the virtual normal bundle. -/
theorem inverseNormalClass_mul (Γ : FixedGraph g d 0 a b e) {t : ℂ} (ht : t ≠ 0) :
    have hg := two_lt_numPoints Γ ![]
    inverseNormalClass Γ ![] t *
        ((sectionBundle Γ ![] t t 2).moving.eulerClass hg * (defBundle Γ ![] t).eulerClass hg) =
      (tangentObstruction Γ ![] t).eulerClass hg * (autBundle Γ ![] t).eulerClass hg := by
  intro hg
  rw [inverseNormalClass, TorusBundle.eulerClass_moving_sum, TorusBundle.eulerClass_moving_sum,
    eulerClass_moving_defBundle Γ _ ht, eulerClass_moving_tangentObstruction Γ ht,
    eulerClass_moving_autBundle Γ _ ht]
  refine Ring.inverse_mul_cancel_right _ _ ?_
  rw [← eulerClass_moving_defBundle Γ ![] ht]
  exact (TorusBundle.isUnit_eulerClass_moving _ _).mul (TorusBundle.isUnit_eulerClass_moving _ _)

/-- The class of the base of a chart of the obstruction theory of the maps is the value on the fixed
maps, divided by the Euler class of the virtual normal bundle. -/
theorem GraphObstructionChart.IsOfMaps.eval_mul_eq {K : GraphObstructionChart hd Γ}
    (hK : K.IsOfMaps) {x : MapCohomology g d}
    {y : (ComplexCohomology (SideModuli Γ .inl × SideModuli Γ .inr))[X]}
    (h : stretch _ K.power (fixedPullback (smallGraphMap hd Γ) K.smul_apply x) *
      K.obstructionAction.euler = y * K.action.euler) {t : ℂ} (ht : t ≠ 0) :
    (graphPullback hd Γ x).eval (algebraMap ℂ _ t) * (inverseNormalClass Γ ![] t).1 =
      fromSmall Γ (y.eval (algebraMap ℂ _ (t / K.power))) := by
  have hm : (K.power : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.power_pos.ne'
  have h1 := congrArg (fun p => fromSmall Γ (p.eval (algebraMap ℂ _ (t / K.power)))) h
  simp only [eval_mul_algebraMap, eval_stretch, map_mul, mul_div_cancel₀ _ hm] at h1
  have h2 : fromSmall Γ ((fixedPullback (smallGraphMap hd Γ) K.smul_apply x).eval
      (algebraMap ℂ _ t)) = (graphPullback hd Γ x).eval (algebraMap ℂ _ t) := by
    rw [← map_fixedPullback_smallGraphMap K.smul_apply, ← AlgHom.commutes (fromSmall Γ) t]
    exact (eval_map_apply _ _).symm
  rw [h2] at h1
  obtain ⟨N, q, hq⟩ := K.action.exists_pow_eq_mul_euler K.eq_zero_of_act
  have h3 := congrArg (fun p => fromSmall Γ (p.eval (algebraMap ℂ _ (t / K.power))))
    (hq.trans (K.action.commute_euler q).eq)
  simp only [eval_mul_algebraMap, map_mul, ← monomial_one_right_eq_X_pow, eval_monomial, one_mul,
    ← map_pow, AlgHom.commutes] at h3
  have hg := two_lt_numPoints Γ ![]
  have hu : IsUnit ((sectionBundle Γ ![] t t 2).moving.eulerClass hg *
      (defBundle Γ ![] t).eulerClass hg) := by
    rw [← eulerClass_moving_defBundle Γ ![] ht]
    exact (TorusBundle.isUnit_eulerClass_moving _ _).mul (TorusBundle.isUnit_eulerClass_moving _ _)
  exact mul_eq_of_mul_eq h1 (hK t ht) (congrArg Subtype.val (inverseNormalClass_mul Γ ht))
    (hu.map (evenRing (VertexModuli Γ)).val)
    (h3 ▸ (IsUnit.mk0 _ (pow_ne_zero N (div_ne_zero ht hm))).map _)
    (IsEvenClass.commute (Subtype.prop _) _) (IsEvenClass.commute (Subtype.prop _) _)

/-- A class is zero at the fixed maps with a graph if it vanishes near them. -/
theorem graphPullback_eq_zero {a' b' e' k : ℕ} (Γ' : FixedGraph g d 0 a' b' e')
    {x : singularCocyclesB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k}
    {U : Set (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d))}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ U k)
    (hU : ∀ y u, toHomotopyQuotient (graphMap hd Γ' y, u) ∈ U) :
    graphPullback hd Γ' (ComplexCohomology.of k (Submodule.Quotient.mk x)) = 0 := by
  have h := pullback_of_mk_eq_zero (mem_relativeCochains_iff_forall.1 hx)
    (g := borelInclusion (graphMap hd Γ') (smul_graphMap hd Γ')) fun z => by
      obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
      exact hU z.1 z.2
  rw [graphPullback, AlgHom.comp_apply, fixedPullback_apply, h, map_zero, map_zero]

/-- **The virtual class has the class of every chart** of the obstruction theory of the maps. -/
theorem HasLocalForms.hasClass (hc : HasLocalForms hd hr c) {K : GraphObstructionChart hd Γ}
    (hK : K.IsOfMaps) : K.HasClass (isOrbifoldAtlas_graphAtlas Γ) c := by
  intro k l x w b U S hkl _ hU hx _ _ hw hagree hcup
  have hval (t : ℂˣ) := hK.eval_mul_eq (K.stretch_mul_euler hkl hw hagree hcup) t.ne_zero
  have hm : (K.power : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.power_pos.ne'
  have hdeg : K.degree = Nat.card (symmetryGroup Γ) := K.degree_eq (residueObstructionChart hd Γ)
  refine ⟨(K.degree : ℂ)⁻¹ • (coeffForm (isOrbifoldAtlas_graphAtlas Γ).integral (toPolynomial _
    (ComplexCohomology.of l (Submodule.Quotient.mk b)))).comp (C (K.power : ℂ)⁻¹ * X),
      eq_of_eval₂_eq fun t => ?_, ?_⟩
  · rw [hc.eval₂_eq_graphIntegral Γ (fun Γ' h => graphPullback_eq_zero Γ' hx fun y u => ?_) t,
      hval, ← integral_graphAtlas, ← eval_coeffForm, LaurentPolynomial.eval₂_toLaurent, eval₂_id,
      eval_smul, eval_comp, hdeg, eval_mul, eval_C, eval_X, smul_eq_mul, div_eq_inv_mul]
    refine (hU.superset (mem_univ _)).resolve_right ?_
    rintro ⟨z, hz⟩
    obtain ⟨⟨v, u⟩, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨s, hs⟩ := toOrbitSpace_eq_iff.1 hz
    have h1 : graphMap hd Γ' y = K.toSpace v :=
      (smul_graphMap hd Γ' s.1 y).symm.trans (congrArg Prod.fst hs)
    obtain ⟨z, hz⟩ := K.mem_range_zero_of_toSpace (y := v) fun t => by rw [← h1, smul_graphMap]
    exact h _ y (h1.trans ((congrArg K.toSpace (Subtype.ext hz.symm)).trans (K.toSpace_zero z)))
  · rw [smul_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hm,
      C_1, one_mul, comp_X]

end FixedMaps

end GromovWitten
