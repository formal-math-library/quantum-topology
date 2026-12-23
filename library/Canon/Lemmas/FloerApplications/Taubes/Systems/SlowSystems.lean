/-
Equations on the cylinder whose term moves slowly from one limit to another one.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.PeriodicTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns

/-!
# Slow changes of the limit

Let the term of an equation on the cylinder move slowly through a convex family of nondegenerate
loops.  Then the equation is uniquely solvable, and its sign is a quotient of signs which belong to
its limits.

## Main results

* `FarFloer.Taubes.AreLoopSigns.areLineSigns`: signs for loops are signs for their terms over the
  circle.
* `FarFloer.Taubes.AreLoopSigns.exists_areSlowSigns`: **slow changes of the limit.**
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot FurtherProofs.PropertyP
open scoped BoundedContinuousFunction ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2}

/-- Coherent signs for loops are coherent signs for their terms over the circle. -/
theorem AreLoopSigns.areLineSigns (h : AreLoopSigns σ₀ d) :
    AreLineSigns (Ψ := circleEnd (-1)) (F := circleBundle) ![.id ℝ ℂ, mulI] (.id ℝ ℂ) (.id ℝ ℂ)
      (fun c => (circleMetric.isIdentification_translate c).trivial)
      (fun A : Loop => loopTerm A.1) fun A B => σ₀ A.1 B.1 where
  isInvertible A := exists_loopTerm.choose_spec.2.2 A.1 A.2.1 A.2.2
  orients A B := h.isNormalLine.orients A B
  multiplies A B C := h.isNormalLine.multiplies A B C

/-- **A slow function** from `r` to zero. -/
theorem exists_slow {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (τ : ℤˣ) : ∃ ψ : ℝ → ℝ,
    ContDiff ℝ ∞ ψ ∧ (∀ s, ψ s ∈ Icc 0 r ∧ ‖deriv ψ s‖ ≤ c) ∧
      ∃ R : ℝ, ∀ (τ' : ℤˣ) (s : ℝ), R ≤ (τ' : ℤ) * s → ψ s = if τ' = τ then 0 else r := by
  obtain ⟨C, hC, h⟩ := exists_abs_deriv_slow_le
  let T := r * C / c + 1
  have hT : 0 < T := by positivity
  refine ⟨fun s => r * slowCos T (τ * s),
    contDiff_const.mul ((contDiff_slowCos T).comp (contDiff_const.mul contDiff_id)),
    fun s => ⟨⟨mul_nonneg hr ?_, ?_⟩, ?_⟩, T, fun τ' s hs => ?_⟩
  · have h1 := Real.smoothTransition.nonneg (3 * (τ * s) / T - 1)
    have h2 := Real.smoothTransition.le_one (3 * (τ * s) / T - 1)
    exact Real.cos_nonneg_of_mem_Icc ⟨by rw [slowAngle]; nlinarith [Real.pi_pos],
      by rw [slowAngle]; nlinarith [Real.pi_pos]⟩
  · exact mul_le_of_le_one_right hr ((le_abs_self _).trans (abs_slowCos_le T _))
  · have h1 : HasDerivAt (fun s : ℝ => r * slowCos T (τ * s))
        (r * (deriv (slowCos T) (τ * s) * τ)) s := by
      refine (HasDerivAt.comp s ((contDiff_slowCos T).differentiable (by simp) _).hasDerivAt
        ?_).const_mul r
      simpa using (hasDerivAt_id s).const_mul ((τ : ℤ) : ℝ)
    have h2 : |((τ : ℤ) : ℝ)| = 1 := by obtain h | h := Int.units_eq_one_or τ <;> simp [h]
    rw [h1.deriv, Real.norm_eq_abs, abs_mul, abs_mul, h2, mul_one, abs_of_nonneg hr]
    refine (mul_le_mul_of_nonneg_left (h T hT _).1 hr).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hT, mul_add, mul_div_cancel₀ _ hc.ne', mul_one]
    linarith
  · change r * slowCos T (τ * s) = _
    split_ifs with h1
    · rw [← h1, slowCos_of_ge hT (by linarith), mul_zero]
    · rw [slowCos_of_le hT, mul_one]
      have h2 : ((τ : ℤ) : ℝ) = -((τ' : ℤ) : ℝ) := by
        obtain rfl | rfl := Int.units_eq_one_or τ <;> obtain rfl | rfl := Int.units_eq_one_or τ' <;>
          simp at h1 ⊢
      rw [h2]
      linarith

/-- A system without further unknowns and equations. -/
theorem operator_eq_withoutBorder (a : ℝ × ℝ → ℂ →L[ℝ] ℂ) (L : ℤˣ → ℝ → ℂ →L[ℝ] ℂ) :
    CylinderSystem.operator ⟨a, L, 0, 0, Fin.elim0, Fin.elim0⟩ = withoutBorder (periodicMap a) :=
  (eq_withoutBorder _).trans (congrArg withoutBorder (corner_borderedBy _ _ _ _))

/-- The symbol of the equations. -/
private theorem isDiracSymbol : IsDiracSymbol ![.id ℝ ℂ, mulI] where
  inner_add_inner i j p q := by
    fin_cases i <;> fin_cases j <;> simp [Complex.inner, mulI] <;> ring
  surjective i := by
    fin_cases i
    · exact surjective_id
    · exact fun z => ⟨-I * z, by simp [mulI, ← mul_assoc]⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} {A : V → ℝ → ℂ →L[ℝ] ℂ}

/-- **Slow changes of the limit** are regular, and their signs are quotients. -/
theorem AreLoopSigns.exists_areSlowSigns (h : AreLoopSigns σ₀ d) (hK : IsCompact K)
    (hK' : Convex ℝ K) (hA : ContinuousOn (fun q : V × ℝ => A q.1 q.2) (K ×ˢ univ))
    (hA' : ∀ x ∈ K, IsSymmetricLoop (A x) ∧ IsNondegeneratePotential (A x)) :
    ∃ E, AreSlowSigns σ₀ K A E := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : Continuous fun q : K × ℝ => A q.1 q.2 :=
    hA.comp_continuous (f := fun q : K × ℝ => ((q.1 : V), q.2)) (by fun_prop)
      fun q => ⟨q.1.2, trivial⟩
  let a : C(K, CircleTerm) := ⟨fun x => loopTerm (A x), continuous_loopTerm h1
    (fun x => (hA' x x.2).1.contDiff) fun x => (hA' x x.2).1.periodic⟩
  obtain ⟨c, hc, e, he, h2⟩ := h.areLineSigns.exists_of_slow (a := a)
    (ℓ := fun x => ⟨A x, hA' x x.2⟩) (fun _ => rfl) isDiracSymbol hK'
  have h3 (x : K) : extend Subtype.val e 1 x = e x := Subtype.val_injective.extend_apply e 1 x
  refine ⟨extend Subtype.val e 1, fun x hx => ?_, c, hc, fun ψ L hψ hψ' ⟨R, hR⟩ => ?_⟩
  · exact h3 ⟨x, hx⟩ ▸ he ⟨x, hx⟩
  have hL (σ : ℤˣ) : L σ ∈ K := by
    have h4 : R ≤ (σ : ℤ) * ((σ : ℤ) * R) := le_of_eq (by
      rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul])
    exact hR σ _ h4 ▸ (hψ' _).1
  have hR₁ (s : ℝ) (hs : R ≤ s) : ψ s = L 1 := hR 1 s (by simpa using hs)
  have hR₂ (s : ℝ) (hs : s ≤ -R) : ψ s = L (-1) := hR (-1) s (by simpa using le_neg_of_le_neg hs)
  have hψc := hψ.continuous
  have hcont : Continuous fun p : ℝ × ℝ => A (ψ p.1) p.2 :=
    h1.comp (f := fun p : ℝ × ℝ => ((⟨ψ p.1, (hψ' p.1).1⟩ : K), p.2)) (by fun_prop)
  have hsmooth (s : ℝ) : ContDiff ℝ ∞ fun t => A (ψ s) t := (hA' _ (hψ' s).1).1.contDiff
  have hper (s t : ℝ) : A (ψ s) (t + 1) = A (ψ s) t := (hA' _ (hψ' s).1).1.periodic t
  obtain ⟨b, hb, h4⟩ := exists_cylinderLine_eq hcont hsmooth hper (exists_forall_norm_le_of_ends
    hcont hper (R := R) (fun s t hs => congrArg (A · t) ((hR₁ s hs).trans (hR₁ R le_rfl).symm))
      fun s t hs => congrArg (A · t) ((hR₂ s hs).trans (hR₂ (-R) le_rfl).symm))
  have h5 : b ∈ slowTerms a c (circleEnd (-1)).sign ⟨L 1, hL 1⟩ ⟨L (-1), hL (-1)⟩ := by
    refine ⟨fun t => ⟨ψ (-t), (hψ' _).1⟩, .of_dist_le_mul fun s t => ?_, ?_, ?_, fun t => ?_⟩
    · rw [← dist_neg_neg s]
      exact (lipschitzWith_of_nnnorm_deriv_le (hψ.differentiable (by simp))
        fun s => (hψ' s).2).dist_le_mul _ _
    · filter_upwards [eventually_le_atBot (-R)] with t ht
      exact Subtype.ext (hR₁ _ (le_neg_of_le_neg ht))
    · filter_upwards [eventually_ge_atTop R] with t ht
      exact Subtype.ext (hR₂ _ (neg_le_neg ht))
    · exact (hb t).trans (congrArg (fun s => loopTerm (A (ψ s)))
        ((congrArg Neg.neg (circleEnd_sign_mul t)).trans (neg_neg t)).symm)
  obtain ⟨h6, h7⟩ := h2 _ _ b h5
  intro ℓ
  have h8 : ℓ.operator = withoutBorder (cylinderLine b) :=
    (operator_eq_withoutBorder _ _).trans (congrArg withoutBorder h4)
  refine ⟨⟨hcont, hsmooth, hper, fun σ => (hA' _ (hL σ)).1, fun σ => (hA' _ (hL σ)).2,
    ⟨R, fun σ s t hs => congrArg (A · t) (hR σ s hs)⟩, fun f hf => ?_, ⟨0, rfl⟩,
      h8 ▸ isInvertible_withoutBorder h6⟩, ?_⟩
  · rcases hf with ⟨i, -⟩ | ⟨i, -⟩ <;> exact i.elim0
  · exact (congrArg _ h8).trans (h7.trans (congrArg₂ (· * ·) (h3 ⟨L 1, hL 1⟩)
      (h3 ⟨L (-1), hL (-1)⟩)).symm)

end FarFloer.Taubes
