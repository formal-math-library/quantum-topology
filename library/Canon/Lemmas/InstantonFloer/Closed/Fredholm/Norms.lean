/-
The norm of class `L²_1` over the cylinder is that of the graph of an evolution equation.
-/
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HyperbolicTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSpaces

/-!
# The norm of class `L²_1` over the cylinder

## Main results

* `FurtherProofs.InstantonKnot.IsSquareSpace.norm_value_sq`: the norm of a square integrable
  section over the cylinder.
* `FarTopology.InstantonClosed.Cylinder.exists_graph_bounds`: **the norm of class `L²_1`** is
  equivalent to that of the graph of an evolution equation.
-/

open Module UniformSpace MeasureTheory InstantonFloer.Closed
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.IsSquareSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {φ : ℝ → ℝ}

/-- The norm of a path as a square integrable section. -/
theorem norm_value_sq (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ) (u : U₀) :
    ‖(h.weakSpaces hφ).value u‖ ^ 2 = ∫ t, ‖Real.exp (φ t) • Φ u t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← F.sliceEquiv.inner_map_map, L2.inner_def]
  refine integral_congr_ae ((h.coeFn_sliceEquiv_value hφ u).mono fun t ht => ?_)
  beta_reduce
  rw [ht, real_inner_self_eq_norm_sq]
  beta_reduce
  rw [← Completion.coe_smul, Completion.norm_coe]

end FurtherProofs.InstantonKnot.IsSquareSpace

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The derivative in time of a decaying section is a decaying section. -/
theorem timeDeriv_mem_sections {u : PairPath M} (hu : u ∈ sections e) : timeDeriv u ∈ sections e :=
  have h := (isBddPairPath_of_mem hu).timeDeriv
  have ⟨δ, hδ, hb⟩ := hu.2.2.2
  ⟨h.smooth_fst, h.smooth_snd, h.re_eq_zero, δ, hδ, fun j => hb (j + 1)⟩

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The norm of class `L²` without weights. -/
theorem l2Sq_zero_eq {u : PairPath M} (hu : IsBddPairPath e u) :
    l2Sq e 0 0 u = ∫ t, ‖hu.fieldPath t‖ ^ 2 := by
  rw [l2Sq_eq_mass hu, mass]
  simp

/-- The norm of class `L²_1` without weights. -/
theorem sobolevSq_zero_eq {u : PairPath M} (hu : IsBddPairPath e u) :
    sobolevSq e 0 0 u = (∫ t, ‖hu.fieldPath t‖ ^ 2) + (∫ t, ‖hu.timeDeriv.fieldPath t‖ ^ 2) +
      ∑ i, ∫ t, ‖derivEnd e i (hu.fieldPath t)‖ ^ 2 := by
  rw [sobolevSq_eq_mass hu]
  simp [mass]

/-- The norm of class `L²_1` bounds that of class `L²`. -/
theorem l2Sq_le_sobolevSq {u : PairPath M} (hu : IsBddPairPath e u) :
    l2Sq e 0 0 u ≤ sobolevSq e 0 0 u := by
  rw [l2Sq_zero_eq hu, sobolevSq_zero_eq hu, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

variable [T2Space M] {A₀ : Form M} (hA : IsConnection A₀) {K : ℝ → End ℝ (PairFields e)} {b : ℝ}
  {u v : PairPath M}

/-- The derivative in time and the Hessian are bounded by the equation. -/
private theorem integral_norm_sq_add_le (hK : ∀ t w, ‖K t w‖ ≤ b * ‖w‖) (hu : u ∈ sections e)
    (hv : v ∈ sections e) (h : ∀ t, (isBddPairPath_of_mem hv).fieldPath t =
      (isBddPairPath_of_mem hu).timeDeriv.fieldPath t +
        K t ((isBddPairPath_of_mem hu).fieldPath t) -
          extendedHessianEnd hA ((isBddPairPath_of_mem hu).fieldPath t)) :
    Integrable (fun t => ‖extendedHessianEnd hA ((isBddPairPath_of_mem hu).fieldPath t)‖ ^ 2) ∧
      (∫ t, ‖(isBddPairPath_of_mem hu).timeDeriv.fieldPath t‖ ^ 2) +
        (∫ t, ‖extendedHessianEnd hA ((isBddPairPath_of_mem hu).fieldPath t)‖ ^ 2) ≤
          2 * (∫ t, ‖(isBddPairPath_of_mem hv).fieldPath t‖ ^ 2) +
            2 * b ^ 2 * ∫ t, ‖(isBddPairPath_of_mem hu).fieldPath t‖ ^ 2 := by
  have hp := integrable_norm_sq_of_mem hA hu
  have hp' : Integrable fun t => ‖(isBddPairPath_of_mem hu).timeDeriv.fieldPath t‖ ^ 2 :=
    integrable_norm_sq_of_mem hA (timeDeriv_mem_sections hu)
  have hq := integrable_norm_sq_of_mem hA hv
  have hb := isBddPairPath_of_mem hu
  have hd := hb.hasDerivAt_extendedHessianEnd hA
  have hc := (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).norm
  simp only [Completion.norm_coe] at hc
  have hKs (t : ℝ) : ‖K t (hb.fieldPath t)‖ ^ 2 ≤ b ^ 2 * ‖hb.fieldPath t‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK t _) 2
  have hT : Integrable fun t => ‖extendedHessianEnd hA (hb.fieldPath t)‖ ^ 2 := by
    refine (((hp'.fun_add (hp.const_mul (b ^ 2))).fun_add hq).const_mul 3).mono'
      (hc.pow 2).aestronglyMeasurable (.of_forall fun t => ?_)
    have h1 : extendedHessianEnd hA (hb.fieldPath t) = hb.timeDeriv.fieldPath t +
        K t (hb.fieldPath t) - (isBddPairPath_of_mem hv).fieldPath t := by
      rw [h t]
      abel
    have h2 := (congrArg norm h1).trans_le ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h4 := hKs t
    nlinarith [sq_nonneg (‖hb.timeDeriv.fieldPath t‖ - ‖K t (hb.fieldPath t)‖),
      sq_nonneg (‖hb.timeDeriv.fieldPath t‖ - ‖(isBddPairPath_of_mem hv).fieldPath t‖),
      sq_nonneg (‖K t (hb.fieldPath t)‖ - ‖(isBddPairPath_of_mem hv).fieldPath t‖)]
  have hF (t : ℝ) : HasDerivAt (fun s => ⟪(hb.fieldPath s : Completion (PairFields e)),
      (extendedHessianEnd hA (hb.fieldPath s) : Completion (PairFields e))⟫)
        (2 * ⟪hb.timeDeriv.fieldPath t, extendedHessianEnd hA (hb.fieldPath t)⟫) t := by
    have h1 := (hb.hasDerivAt_fieldPath hA 0 t).inner ℝ (hd t)
    simp only [SpectralFlow.SolvableOperator.embed_zero] at h1
    refine h1.congr_deriv ?_
    rw [Completion.inner_coe, Completion.inner_coe, ← isSymmetric_extendedHessianEnd hA,
      real_inner_comm, two_mul]
  have hc' := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hi : Integrable fun t => 2 * ⟪hb.timeDeriv.fieldPath t,
      extendedHessianEnd hA (hb.fieldPath t)⟫ := by
    have h1 := ((hb.timeDeriv.continuous_coe_fieldPath hA).inner (𝕜 := ℝ)
      (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt)).const_mul 2
    simp only [Completion.inner_coe] at h1
    refine (hp'.fun_add hT).mono' h1.aestronglyMeasurable (.of_forall fun t => ?_)
    have h2 := abs_real_inner_le_norm (hb.timeDeriv.fieldPath t)
      (extendedHessianEnd hA (hb.fieldPath t))
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    nlinarith [sq_nonneg (‖hb.timeDeriv.fieldPath t‖ - ‖extendedHessianEnd hA (hb.fieldPath t)‖)]
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hF hi
    ((hp.fun_add hT).mono' hc'.aestronglyMeasurable (.of_forall fun t => by
      have h2 := abs_real_inner_le_norm (hb.fieldPath t) (extendedHessianEnd hA (hb.fieldPath t))
      rw [Real.norm_eq_abs, Completion.inner_coe]
      nlinarith [sq_nonneg (‖hb.fieldPath t‖ - ‖extendedHessianEnd hA (hb.fieldPath t)‖),
        sq_nonneg ‖hb.fieldPath t‖, sq_nonneg ‖extendedHessianEnd hA (hb.fieldPath t)‖]))
  refine ⟨hT, ?_⟩
  rw [← integral_add hp' hT, ← sub_zero (∫ _, _ + _), ← h0, ← integral_sub (hp'.fun_add hT) hi,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hq.const_mul _) (hp.const_mul _)]
  refine integral_mono ((hp'.fun_add hT).sub hi) ((hq.const_mul _).fun_add (hp.const_mul _))
    fun t => ?_
  have h1 := norm_sub_sq_real (hb.timeDeriv.fieldPath t) (extendedHessianEnd hA (hb.fieldPath t))
  have h2 : hb.timeDeriv.fieldPath t - extendedHessianEnd hA (hb.fieldPath t) =
      (isBddPairPath_of_mem hv).fieldPath t - K t (hb.fieldPath t) := by
    rw [h t]
    abel
  have h3 := pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm h2).trans_le (norm_sub_le _ _)) 2
  have h4 := hKs t
  beta_reduce
  nlinarith [sq_nonneg (‖(isBddPairPath_of_mem hv).fieldPath t‖ - ‖K t (hb.fieldPath t)‖)]

/-- The inequalities between the norms. -/
private theorem graph_aux {a c s w τ β C₁ C₂ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : c + τ ≤ 2 * w + 2 * β * a) (h2 : s ≤ 3 * (C₁ * (a + τ))) (h3 : τ ≤ C₂ * (a + s))
    (h4 : w ≤ 3 * (c + β * a + τ)) :
    a + c + s ≤ ((1 + 3 * C₁) * (2 + 2 * β) + 3 * (1 + β + C₂)) * (w + a) ∧
      w ≤ ((1 + 3 * C₁) * (2 + 2 * β) + 3 * (1 + β + C₂)) * (a + c + s) := by
  have h5 : 0 ≤ (1 + 3 * C₁) * (2 + 2 * β) * (a + c + s) := by positivity
  have h6 : 0 ≤ 3 * (1 + β + C₂) * (w + a) := by positivity
  constructor
  · have h7 : a + c + s ≤ (1 + 3 * C₁) * (a + (c + τ)) := by nlinarith [mul_nonneg hC₁ hc]
    have h8 : a + (c + τ) ≤ (2 + 2 * β) * (w + a) := by nlinarith [mul_nonneg hβ hw]
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 1 + 3 * C₁)
    linarith
  · nlinarith [mul_nonneg hβ hc, mul_nonneg hβ hs, mul_nonneg hC₂ hc]

/-- **The norm of class `L²_1` is that of the graph** of an evolution equation. -/
theorem exists_graph_bounds (hK : ∀ t w, ‖K t w‖ ≤ b * ‖w‖) : ∃ C, 0 ≤ C ∧
    ∀ {u v : PairPath M} (hu : u ∈ sections e) (hv : v ∈ sections e),
      (∀ t, (isBddPairPath_of_mem hv).fieldPath t =
        (isBddPairPath_of_mem hu).timeDeriv.fieldPath t +
          K t ((isBddPairPath_of_mem hu).fieldPath t) -
            extendedHessianEnd hA ((isBddPairPath_of_mem hu).fieldPath t)) →
      sobolevSq e 0 0 u ≤ C * (l2Sq e 0 0 v + l2Sq e 0 0 u) ∧
        l2Sq e 0 0 v ≤ C * sobolevSq e 0 0 u := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_derivEnd_sq_le (e := e) hA
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_extendedHessianEnd_sq_le (e := e) hA
  refine ⟨(1 + 3 * C₁) * (2 + 2 * b ^ 2) + 3 * (1 + b ^ 2 + C₂), by positivity,
    fun {u v} hu hv h => ?_⟩
  obtain ⟨hT, h3⟩ := integral_norm_sq_add_le hA hK hu hv h
  have hb := isBddPairPath_of_mem hu
  have hp := integrable_norm_sq_of_mem hA hu
  have hp' : Integrable fun t => ‖hb.timeDeriv.fieldPath t‖ ^ 2 :=
    integrable_norm_sq_of_mem hA (timeDeriv_mem_sections hu)
  have hd (i : Fin 3) : Integrable fun t => ‖derivEnd e i (hb.fieldPath t)‖ ^ 2 := by
    have h4 := (hb.continuous_derivEnd i).norm
    simp only [Completion.norm_coe] at h4
    exact ((hp.fun_add hT).const_mul C₁).mono' (h4.pow 2).aestronglyMeasurable
      (.of_forall fun t => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (h1 _ i))
  have h4 (i : Fin 3) : ∫ t, ‖derivEnd e i (hb.fieldPath t)‖ ^ 2 ≤ C₁ *
      ((∫ t, ‖hb.fieldPath t‖ ^ 2) + ∫ t, ‖extendedHessianEnd hA (hb.fieldPath t)‖ ^ 2) := by
    rw [← integral_add hp hT, ← integral_const_mul]
    exact integral_mono (hd i) ((hp.fun_add hT).const_mul _) fun t => h1 _ i
  have h5 : ∫ t, ‖extendedHessianEnd hA (hb.fieldPath t)‖ ^ 2 ≤ C₂ *
      ((∫ t, ‖hb.fieldPath t‖ ^ 2) + ∑ i, ∫ t, ‖derivEnd e i (hb.fieldPath t)‖ ^ 2) := by
    rw [← integral_finsetSum _ fun i _ => hd i, ← integral_add hp (integrable_finsetSum _ fun i _ =>
      hd i), ← integral_const_mul]
    exact integral_mono hT ((hp.fun_add (integrable_finsetSum _ fun i _ => hd i)).const_mul _)
      fun t => h2 _
  have h6 : ∫ t, ‖(isBddPairPath_of_mem hv).fieldPath t‖ ^ 2 ≤ 3 *
      ((∫ t, ‖hb.timeDeriv.fieldPath t‖ ^ 2) + b ^ 2 * (∫ t, ‖hb.fieldPath t‖ ^ 2) +
        ∫ t, ‖extendedHessianEnd hA (hb.fieldPath t)‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_add hp' (hp.const_mul _),
      ← integral_add (hp'.fun_add (hp.const_mul _)) hT, ← integral_const_mul]
    refine integral_mono (integrable_norm_sq_of_mem hA hv)
      (((hp'.fun_add (hp.const_mul _)).fun_add hT).const_mul _) fun t => ?_
    have h7 := (congrArg norm (h t)).trans_le ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _)
      le_rfl))
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h9 := pow_le_pow_left₀ (norm_nonneg _) (hK t (hb.fieldPath t)) 2
    rw [mul_pow] at h9
    beta_reduce
    nlinarith [sq_nonneg (‖hb.timeDeriv.fieldPath t‖ - ‖K t (hb.fieldPath t)‖),
      sq_nonneg (‖hb.timeDeriv.fieldPath t‖ - ‖extendedHessianEnd hA (hb.fieldPath t)‖),
      sq_nonneg (‖K t (hb.fieldPath t)‖ - ‖extendedHessianEnd hA (hb.fieldPath t)‖)]
  have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h7
  rw [sobolevSq_zero_eq hb, l2Sq_zero_eq hb, l2Sq_zero_eq (isBddPairPath_of_mem hv)]
  exact graph_aux (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg b)
    hC₁ hC₂ h3 h7 h5 h6

variable {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : PairPath M → PairPath M} {φ : ℝ → ℝ} {a c : ℝ}

/-- **The norm of class `L²_1` with a weight** is that of the graph of a linearised equation. -/
theorem exists_weighted_graph_bounds (hφ : HasRates φ a c) (hK : IsZeroOrderPath hA K B)
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA (smoothField e u t))) :
    ∃ C, 0 ≤ C ∧ ∀ u ∈ smoothPaths M, (fun t => Real.exp (φ t) • u t) ∈ sections e →
      (fun t => Real.exp (φ t) • D u t) ∈ sections e →
        sobolevSq e 0 0 (fun t => Real.exp (φ t) • u t) ≤
          C * (l2Sq e 0 0 (fun t => Real.exp (φ t) • D u t) +
            l2Sq e 0 0 fun t => Real.exp (φ t) • u t) ∧
        l2Sq e 0 0 (fun t => Real.exp (φ t) • D u t) ≤
          C * sobolevSq e 0 0 fun t => Real.exp (φ t) • u t := by
  obtain ⟨C, hC, h⟩ := exists_graph_bounds (e := e) hA (b := ‖B‖ + ‖hφ.rate‖)
    (K := fun t => K t - deriv φ t • LinearMap.id) fun t w => by
      have h1 := (B t).le_of_opNorm_le (B.norm_coe_le_norm t) (w : Completion (PairFields e))
      rw [hK.apply_coe, Completion.norm_coe, Completion.norm_coe] at h1
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add h1 ((norm_smul (deriv φ t) w).trans_le
        (mul_le_mul_of_nonneg_right (hφ.rate.norm_coe_le_norm t) (norm_nonneg _))))
  refine ⟨C, hC, fun u hu h1 h2 => h h1 h2 fun t => toPair_injective ?_⟩
  have h3 : (isBddPairPath_of_mem h1).fieldPath t = Real.exp (φ t) • smoothField e ⟨u, hu⟩ t :=
    toPair_injective (by rw [IsBddPairPath.toPair_fieldPath, map_smul, toPair_smoothField])
  rw [IsBddPairPath.toPair_fieldPath, map_sub, map_add, IsBddPairPath.toPair_fieldPath, h3,
    timeDeriv_smul_time hu.1 hφ.contDiff.exp, Pi.add_apply,
    deriv_exp (hφ.contDiff.differentiable (by simp) t), hD ⟨u, hu⟩]
  have h4 : u t = toPair (smoothField e ⟨u, hu⟩ t) := (toPair_smoothField ⟨u, hu⟩ t).symm
  simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h4]
  module

end FarTopology.InstantonClosed.Cylinder
