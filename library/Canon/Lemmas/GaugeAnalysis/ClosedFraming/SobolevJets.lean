/-
Jet norms of fields of forms and the Sobolev norms of forms.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PairFields
import Canon.Lemmas.InstantonFloer.PerturbationSeries

/-!
# Jet norms and Sobolev norms of forms

For every order the norm `L²_m` of an imaginary form by words in the frame and the jet norm of
its field are equivalent.

## Main definitions and results

* `FarTopology.InstantonClosed.formField`: the field of an imaginary form.
* `FarTopology.InstantonClosed.exists_sobolevNorm_le_jetNorm`: Sobolev norms by jet norms.
* `FarTopology.InstantonClosed.exists_jetNorm_formField_le`: jet norms by Sobolev norms.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The field of an imaginary form, with function zero. -/
def formField (b : Form M) (hb : IsConnection b) : PairFields e :=
  ofPair e (0, b) ⟨contMDiff_const, fun _ => by simp, hb⟩

/-- The inclusion of a component, made imaginary. -/
def componentInclusion (k : Fin 4) : ℍ[ℝ] →L[ℝ] imaginaryValues :=
  imaginaryValues.orthogonalProjectionOnto.comp
    (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
      (Fin 4 → ℍ[ℝ]) →L[ℝ] PairValue).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℍ[ℝ]) k))

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field of a form is the sum of its components. -/
theorem coe_formField (b : Form M) (hb : IsConnection b) :
    ⇑(formField e b hb) = (fun x => componentInclusion 1 (b 0 x)) +
      (fun x => componentInclusion 2 (b 1 x)) + fun x => componentInclusion 3 (b 2 x) := by
  funext x
  simp only [Pi.add_apply]
  simp only [componentInclusion, ContinuousLinearMap.coe_comp, Function.comp_apply, ← map_add]
  refine (imaginaryValues.orthogonalProjectionOnto_mem_subspace_eq_self
    (formField e b hb x)).symm.trans (congrArg _ ?_)
  ext k : 1
  rw [← pairVec_toPair, show toPair (formField e b hb) = (0, b) from toPair_ofPair _ _]
  fin_cases k <;> simp [pairVec]

/-- A derivative along a word is bounded by the jet norm of its length. -/
theorem meanNorm_iteratedDeriv_le_jetNorm {m : ℕ} {w : List (Fin 3)} (hw : w.length ≤ m)
    (f : M → ℍ[ℝ]) : meanNorm e.toFun (e.iteratedDeriv w f) ≤ jetNorm e.toFun m f := by
  induction w using List.reverseRecOn generalizing m f with
  | nil => exact meanNorm_le_jetNorm m f
  | append_singleton v a ih =>
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by simp at hw; omega⟩
    rw [show e.iteratedDeriv (v ++ [a]) f = e.iteratedDeriv v (e.deriv a f) by
      simp [OrientedFrame.iteratedDeriv, List.foldr_append]]
    exact (ih (m := m) (by simpa using hw) (e.deriv a f)).trans (jetNorm_frameDeriv_le m f a)

/-- A jet norm is bounded by the derivatives along the words up to its length. -/
theorem jetNorm_le_of_forall_word {m : ℕ} {f : M → ℍ[ℝ]} {S : ℝ}
    (h : ∀ w : List (Fin 3), w.length ≤ m → meanNorm e.toFun (e.iteratedDeriv w f) ≤ S) :
    jetNorm e.toFun m f ≤ 4 ^ m * S := by
  induction m generalizing f with
  | zero => simpa [jetNorm, OrientedFrame.iteratedDeriv] using h [] le_rfl
  | succ m ih =>
    have h0 : meanNorm e.toFun f ≤ S := by
      simpa [OrientedFrame.iteratedDeriv] using h [] (Nat.zero_le _)
    have h1 : ∀ a, jetNorm e.toFun m (Manifold.frameDeriv e.toFun a f) ≤ 4 ^ m * S := fun a =>
      ih fun v hv => by
        have := h (v ++ [a]) (by simpa using hv)
        rwa [OrientedFrame.iteratedDeriv, List.foldr_append] at this
    have h2 : S ≤ 4 ^ m * S :=
      le_mul_of_one_le_left (ENNReal.toReal_nonneg.trans h0) (one_le_pow₀ (by norm_num))
    refine (add_le_add (h0.trans h2) (Finset.sum_le_sum fun a _ => h1 a)).trans_eq ?_
    simp
    ring

variable [CompactSpace M]

/-- The square of a Sobolev norm is the sum of the squares over the words. -/
theorem sobolevNorm_two_sq {b : Form M} (hb : IsConnection b) (m : ℕ) :
    sobolevNorm e m 2 b ^ 2 = ∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin 3, ∑ a,
      meanNorm e.toFun (e.iteratedDeriv (List.ofFn w) (b a)) ^ 2 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hc : ∀ (w : List (Fin 3)) a, Continuous (e.iteratedDeriv w (b a)) := fun w a =>
    (e.contMDiff_iteratedDeriv w (hb a).1).continuous
  have hint : ∀ {g : M → ℝ}, Continuous g → Integrable g (Manifold.frameVolume e.toFun) :=
    fun hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [sobolevNorm, Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (integral_nonneg fun _ => by positivity),
    integral_finsetSum _ fun j _ => hint (continuous_finsetSum _ fun w _ =>
      continuous_finsetSum _ fun a _ => (hc _ a).norm.fun_pow 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun w _ =>
    hint (continuous_finsetSum _ fun a _ => (hc _ a).norm.fun_pow 2)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_finsetSum _ fun a _ => hint ((hc _ a).norm.fun_pow 2)]
  exact Finset.sum_congr rfl fun a _ => (meanNorm_sq e.isFrame (hc _ a)).symm

omit [CompactSpace M] in
/-- A Sobolev norm is not negative. -/
theorem sobolevNorm_two_nonneg (m : ℕ) (b : Form M) : 0 ≤ sobolevNorm e m 2 b :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

/-- A derivative along a word is bounded by the Sobolev norm. -/
theorem meanNorm_iteratedDeriv_le_sobolevNorm {b : Form M} (hb : IsConnection b) {m : ℕ}
    {w : List (Fin 3)} (hw : w.length ≤ m) (a : Fin 3) :
    meanNorm e.toFun (e.iteratedDeriv w (b a)) ≤ sobolevNorm e m 2 b := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (sobolevNorm_two_nonneg m b) ?_
  rw [sobolevNorm_two_sq hb m]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ v : Fin j → Fin 3, ∑ c,
      meanNorm e.toFun (e.iteratedDeriv (List.ofFn v) (b c)) ^ 2)
    (fun j _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun c _ => sq_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hw)))
  refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin w.length → Fin 3 => ∑ c,
      meanNorm e.toFun (e.iteratedDeriv (List.ofFn v) (b c)) ^ 2)
    (fun v _ => Finset.sum_nonneg fun c _ => sq_nonneg _) (Finset.mem_univ w.get))
  refine le_trans ?_ (Finset.single_le_sum (fun c _ => sq_nonneg _) (Finset.mem_univ a))
  rw [List.ofFn_get]

/-- **A Sobolev norm of the form of a field is bounded by its jet norm.** -/
theorem exists_sobolevNorm_le_jetNorm (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PairFields e,
    sobolevNorm e m 2 (toPair u).2 ≤ C * jetNorm e.toFun m ⇑u := by
  choose C hC hC' using fun a : Fin 3 => exists_jetNorm_clm_le e.isFrame m
    (contMDiff_const (I := 𝓡 3) (c := (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ).comp
      imaginaryValues.subtypeL))
  set N : ℝ := ∑ j ∈ Finset.range (m + 1), ∑ _w : Fin j → Fin 3, ∑ a : Fin 3, C a ^ 2
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun a _ => sq_nonneg _
  refine ⟨Real.sqrt N, Real.sqrt_nonneg _, fun u => ?_⟩
  have hJ := jetNorm_nonneg (e := e.toFun) m ⇑u
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hJ) ?_
  rw [sobolevNorm_two_sq (isSmoothPair_toPair u).2.2, mul_pow, Real.sq_sqrt hN]
  simp only [N, Finset.sum_mul, ← mul_pow]
  refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun a _ => ?_
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
  exact (meanNorm_iteratedDeriv_le_jetNorm (by
    simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hj)) _).trans (hC' a ⇑u u.contMDiff)

/-- **The jet norm of the field of a form is bounded by its Sobolev norm.** -/
theorem exists_jetNorm_formField_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Form M)
    (hb : IsConnection b), jetNorm e.toFun m ⇑(formField e b hb) ≤ C * sobolevNorm e m 2 b := by
  choose C hC hC' using fun k : Fin 4 => exists_jetNorm_clm_le (F := ℍ[ℝ]) (G := imaginaryValues)
    e.isFrame m (Z := fun _ => componentInclusion k) contMDiff_const
  refine ⟨(C 1 + C 2 + C 3) * 4 ^ m, by have := hC 1; have := hC 2; have := hC 3; positivity,
    fun b hb => ?_⟩
  have hs : ∀ (k : Fin 4) (a : Fin 3),
      ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞ fun x => componentInclusion k (b a x) := fun k a =>
    (ContinuousLinearMap.contMDiff (E := ℍ[ℝ]) (F := imaginaryValues)
      (componentInclusion k)).comp (hb a).1
  have hle : ∀ (k : Fin 4) (a : Fin 3),
      jetNorm e.toFun m (fun x => componentInclusion k (b a x)) ≤
        C k * (4 ^ m * sobolevNorm e m 2 b) := fun k a =>
    (hC' k (b a) (hb a).1).trans (mul_le_mul_of_nonneg_left
      (jetNorm_le_of_forall_word fun w hw => meanNorm_iteratedDeriv_le_sobolevNorm hb hw a) (hC k))
  rw [coe_formField]
  refine (jetNorm_add_le (F := imaginaryValues) e.isFrame m ((hs 1 0).add (hs 2 1))
    (hs 3 2)).trans ?_
  refine (add_le_add_left (jetNorm_add_le (F := imaginaryValues) e.isFrame m (hs 1 0) (hs 2 1))
    _).trans ?_
  linarith [hle 1 0, hle 2 1, hle 3 2]

end FarTopology.InstantonClosed
