/-
The operators along a constant line have no kernel on the orientation sections.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexEnd
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily

/-!
# No kernel along a constant line

If `v' = L v` with `L` symmetric and constant in the time, the pairing `⟪v s, v (c - s)⟫` does not
depend on `s`.  If `v' = L v - J v` with moreover `J` skew, `J² = -1` and commuting with `L`, it
and `⟪J v s, v (c - s)⟫` turn with the time at a constant speed, so the sum of their squares does
not depend on `s`.  Where `v` decays exponentially at `+∞` and grows slower than every exponential
at `-∞` both pairings tend to zero, so `v` vanishes.

## Main results

* `FarTopology.InstantonClosed.eq_zero_of_linearizedOperator_orientation`: the linearised
  operator along a constant line has no kernel on the orientation sections.
* `FarTopology.InstantonClosed.eq_zero_of_complexOperator_orientation`: nor has the complex linear
  operator along it.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A field bounded at every point has a square mean bounded by the same. -/
theorem exists_norm_le_of_bound (e : OrientedFrame o) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (v : PairFields e) (R : ℝ),
      (∀ x, ‖(toPair v).1 x‖ ≤ R ∧ ∀ a, ‖(toPair v).2 a x‖ ≤ R) → ‖v‖ ≤ K * |R| := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  refine ⟨Real.sqrt (4 * (Manifold.frameVolume e.toFun).real univ), Real.sqrt_nonneg _,
    fun v R hR => ?_⟩
  have hb : ∀ x, ‖pairInner (toPair v) (toPair v) x‖ ≤ 4 * |R| ^ 2 := fun x => by
    have hsq : ∀ {q : ℍ[ℝ]}, ‖q‖ ≤ R → ‖q‖ ^ 2 ≤ |R| ^ 2 := fun h =>
      pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_abs_self R)) 2
    simp only [pairInner, real_inner_self_eq_norm_sq, Real.norm_eq_abs, Fin.sum_univ_three]
    rw [abs_of_nonneg (by positivity)]
    linarith [hsq (hR x).1, hsq ((hR x).2 0), hsq ((hR x).2 1), hsq ((hR x).2 2)]
  rw [norm_eq_sqrt_real_inner, inner_eq_integral_pairInner,
    ← Real.sqrt_sq (abs_nonneg R), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans_eq ?_
  ring

/-- An orientation section, as fields: the square mean decays exponentially at `+∞` and grows
slower than every exponential at `-∞`. -/
theorem exists_norm_le_of_mem_orientationSections {v : ℝ → PairFields e}
    (hv : (fun t => toPair (v t)) ∈ orientationSections e) :
    ∃ δ > 0, ∃ C : ℝ, (∀ t, 0 ≤ t → ‖v t‖ ≤ C * Real.exp (-δ * t)) ∧
      ∀ t ≤ 0, ‖v t‖ ≤ C * Real.exp (-(δ / 2) * t) := by
  obtain ⟨-, -, -, ⟨δ, hδ, hdec⟩, hgrow⟩ := hv
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_of_bound e
  obtain ⟨C, hC⟩ := hdec 0 []
  obtain ⟨D, hD⟩ := hgrow (δ / 2) (half_pos hδ) 0 []
  refine ⟨δ, hδ, K * (|C| + |D|), fun t ht => ?_, fun t ht => ?_⟩
  · refine (hK (v t) _ (hC t ht)).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg ht, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg D)) hK0) (Real.exp_pos _).le
  · refine (hK (v t) _ (hD t ht)).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonpos ht, ← mul_assoc, mul_neg, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg C)) hK0) (Real.exp_pos _).le

/-- The reflected product of an orientation section tends to zero. -/
theorem tendsto_norm_mul_norm_reflect {v : ℝ → PairFields e}
    (hv : (fun t => toPair (v t)) ∈ orientationSections e) (c : ℝ) :
    Tendsto (fun s => ‖v s‖ * ‖v (c - s)‖) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, C, hpos, hneg⟩ := exists_norm_le_of_mem_orientationSections hv
  have hlim : Tendsto (fun s : ℝ => C * C * (Real.exp (-(δ / 2) * c) * Real.exp (-(δ / 2) * s)))
      atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop_of_neg (by linarith : -(δ / 2) < 0))
    simpa using ((h.const_mul _).const_mul (C * C))
  refine squeeze_zero' (.of_forall fun s => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop c] with s hs hsc
  have h1 := hpos s hs
  refine (mul_le_mul h1 (hneg (c - s) (by linarith)) (norm_nonneg _)
    ((norm_nonneg _).trans h1)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

variable [T2Space M]

/-- **The derivative of the reflected pairing** of two smooth paths of fields. -/
theorem hasDerivAt_inner_reflect {v v' w w' : ℝ → PairFields e}
    (hv : IsSmoothPairPath fun t => toPair (v t))
    (hv' : ∀ t, timeDeriv (fun t => toPair (v t)) t = toPair (v' t))
    (hw : IsSmoothPairPath fun t => toPair (w t))
    (hw' : ∀ t, timeDeriv (fun t => toPair (w t)) t = toPair (w' t)) (c s : ℝ) :
    HasDerivAt (fun r => ⟪v r, w (c - r)⟫) (⟪v' s, w (c - s)⟫ - ⟪v s, w' (c - s)⟫) s := by
  simp only [inner_eq_integral_pairInner, ← hv', ← hw']
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {k : M → ℝ}, Continuous k → Integrable k (Manifold.frameVolume e.toFun) :=
    fun hk => hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : ∀ {F : ℝ → M → ℍ[ℝ]} {ρ : ℝ → ℝ}, IsSmoothFamily F → Continuous ρ →
      Continuous fun p : ℝ × M => F (ρ p.1) p.2 := fun hF hρ =>
    hF.continuous.comp ((hρ.comp continuous_fst).prodMk continuous_snd)
  have hτ : Continuous fun r : ℝ => c - r := continuous_const.sub continuous_id
  have hcont : ∀ {A B : PairPath M}, IsSmoothPairPath A → IsSmoothPairPath B →
      Continuous fun p : ℝ × M => pairInner (A p.1) (B (c - p.1)) p.2 := fun {A B} hA hB => by
    simp only [pairInner]
    exact ((hk hA.1 continuous_id).inner (hk hB.1 hτ)).add
      (continuous_finsetSum _ fun a _ => (hk (hA.2 a) continuous_id).inner (hk (hB.2 a) hτ))
  have hdv : IsSmoothPairPath (timeDeriv fun t => toPair (v t)) :=
    ⟨contMDiff_timeDeriv hv.1, fun a => contMDiff_timeDeriv (hv.2 a)⟩
  have hdw : IsSmoothPairPath (timeDeriv fun t => toPair (w t)) :=
    ⟨contMDiff_timeDeriv hw.1, fun a => contMDiff_timeDeriv (hw.2 a)⟩
  have hslice : ∀ {k : ℝ × M → ℝ}, Continuous k → ∀ r, Continuous fun x => k (r, x) :=
    fun hk r => hk.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_family e
    (f' := fun r x => pairInner (timeDeriv (fun t => toPair (v t)) r) (toPair (w (c - r))) x -
      pairInner (toPair (v r)) (timeDeriv (fun t => toPair (w t)) (c - r)) x)
    (fun r => hslice (hcont hv hw) r) ((hcont hdv hw).sub (hcont hv hdw)) (fun r x => ?_)
    s).congr_deriv ?_
  · have k : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → ∀ q,
        HasDerivAt (fun s => F s x) (deriv (fun s => F s x) q) q := fun hF q =>
      ((contDiff_time hF x).differentiable (by simp) q).hasDerivAt
    refine (((k hv.1 r).inner ℝ ((k hw.1 (c - r)).comp_const_sub c r)).add
      (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
        (k (hv.2 a) r).inner ℝ ((k (hw.2 a) (c - r)).comp_const_sub c r))).congr_deriv ?_
    simp only [pairInner, timeDeriv, inner_neg_right, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    abel
  · exact integral_sub (hint (hslice (hcont hdv hw) s)) (hint (hslice (hcont hv hdw) s))

variable {P : PerturbationFamily e} {π : P.Element}

/-- **The linearised operator along a constant line has no kernel on the orientation
sections.** -/
theorem eq_zero_of_linearizedOperator_orientation {α : Form M} (hα : IsConnection α)
    {u : PairPath M} (hu : u ∈ orientationSections e)
    (h : linearizedOperator P π (fun _ => α) u = 0) : u = 0 := by
  obtain ⟨v, rfl⟩ : ∃ v : ℝ → PairFields e, (fun t => toPair (v t)) = u :=
    ⟨fun t => ofPair e (u t) ⟨contMDiff_slice (F := fun r => (u r).1) hu.1 t,
      fun x => (hu.2.2.1 t x).1, fun a => ⟨contMDiff_slice (F := fun r => (u r).2 a) (hu.2.1 a) t,
        fun x => (hu.2.2.1 t x).2 a⟩⟩, funext fun t => toPair_ofPair _ _⟩
  have hd : ∀ t, timeDeriv (fun t => toPair (v t)) t = toPair (hessianEnd P π hα (v t)) :=
    fun t => by rw [toPair_hessianEnd]; exact sub_eq_zero.1 (congrFun h t)
  have hvs : IsSmoothPairPath fun t => toPair (v t) := ⟨hu.1, hu.2.1⟩
  have hsym : (hessianEnd P π hα).IsSymmetric :=
    (isSymmetric_extendedHessianEnd hα).add (isSymmetric_gradientDerivEnd P π hα)
  funext t
  have hg : ∀ s, HasDerivAt (fun r => ⟪v r, v (2 * t - r)⟫) 0 s := fun s =>
    (hasDerivAt_inner_reflect hvs hd hvs hd (2 * t) s).congr_deriv (by rw [hsym, sub_self])
  have hconst : ∀ s, ⟪v s, v (2 * t - s)⟫ = ⟪v t, v (2 * t - t)⟫ := fun s =>
    is_const_of_deriv_eq_zero (fun r => (hg r).differentiableAt) (fun r => (hg r).deriv) s t
  have h0 : ⟪v t, v (2 * t - t)⟫ = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun s => (hconst s).symm)
    (squeeze_zero_norm (fun s => norm_inner_le_norm _ _) (tendsto_norm_mul_norm_reflect hu _))
  rw [two_mul, add_sub_cancel_right, inner_self_eq_zero] at h0
  simp [h0]

/-- **The complex linear operator along a constant line has no kernel on the orientation
sections.** -/
theorem eq_zero_of_complexOperator_orientation {α : Form M} (hα : IsConnection α)
    {u : PairPath M} (hu : u ∈ orientationSections e)
    (h : pathOperator (fun _ => hessian P π α) (fun _ => 1) u = 0) : u = 0 := by
  obtain ⟨v, rfl⟩ : ∃ v : ℝ → PairFields e, (fun t => toPair (v t)) = u :=
    ⟨fun t => ofPair e (u t) ⟨contMDiff_slice (F := fun r => (u r).1) hu.1 t,
      fun x => (hu.2.2.1 t x).1, fun a => ⟨contMDiff_slice (F := fun r => (u r).2 a) (hu.2.1 a) t,
        fun x => (hu.2.2.1 t x).2 a⟩⟩, funext fun t => toPair_ofPair _ _⟩
  set J := Cylinder.pairIEnd e
  set L := Cylinder.complexPart J (hessianEnd P π hα) with hL
  have hJ : ∀ a b, ⟪J a, b⟫ = -⟪a, J b⟫ := Cylinder.inner_pairIEnd
  have hJJ : ∀ a, J (J a) = -a := Cylinder.pairIEnd_pairIEnd
  have hsym : L.IsSymmetric := Cylinder.isSymmetric_complexPart hJ
    ((isSymmetric_extendedHessianEnd hα).add (isSymmetric_gradientDerivEnd P π hα))
  have hcomm : ∀ a, L (J a) = J (L a) := Cylinder.complexPart_comm hJJ
  have hd : ∀ t, timeDeriv (fun t => toPair (v t)) t = toPair (L (v t) - J (v t)) := fun t => by
    have h1 : timeDeriv (fun t => toPair (v t)) t +
        deformedOperator (hessian P π α) 1 (toPair (v t)) = 0 := congrFun h t
    rw [Cylinder.deformedOperator_toPair P π hα] at h1
    rw [eq_neg_of_add_eq_zero_left h1, ← map_neg]
    congr 1
    rw [hL]
    module
  have hvs : IsSmoothPairPath fun t => toPair (v t) := ⟨hu.1, hu.2.1⟩
  have hJv : IsSmoothPairPath fun t => toPair (J (v t)) := by
    simp only [J, Cylinder.toPair_pairIEnd]
    refine ⟨(hvs.2 0).neg, fun a => ?_⟩
    fin_cases a
    exacts [hvs.1, hvs.2 2, (hvs.2 1).neg]
  have hdJ : ∀ t, timeDeriv (fun t => toPair (J (v t))) t = toPair (J (L (v t) - J (v t))) :=
    fun t => by
    simp only [J, Cylinder.toPair_pairIEnd]
    rw [← hd t]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · exact deriv.neg
    · fin_cases a
      exacts [rfl, rfl, deriv.neg]
  funext t
  set g : ℝ → ℝ := fun r => ⟪v r, v (2 * t - r)⟫ with hgd
  set k : ℝ → ℝ := fun r => ⟪J (v r), v (2 * t - r)⟫ with hkd
  have hg : ∀ s, HasDerivAt g (-2 * k s) s := fun s =>
    (hasDerivAt_inner_reflect hvs hd hvs hd (2 * t) s).congr_deriv (by
      simp only [hkd, inner_sub_left, inner_sub_right, hsym (v s) _, hJ (v s)]
      ring)
  have hk : ∀ s, HasDerivAt k (2 * g s) s := fun s =>
    (hasDerivAt_inner_reflect hJv hdJ hvs hd (2 * t) s).congr_deriv (by
      simp only [hgd, map_sub, inner_sub_left, inner_sub_right, hJJ, inner_neg_left, ← hcomm,
        hsym (J (v s)) _, hJ (v s) (J _), inner_neg_right]
      ring)
  have hq : ∀ s, HasDerivAt (fun r => g r ^ 2 + k r ^ 2) 0 s := fun s =>
    (((hg s).pow 2).add ((hk s).pow 2)).congr_deriv (by push_cast; ring)
  have hconst : ∀ s, g s ^ 2 + k s ^ 2 = g t ^ 2 + k t ^ 2 := fun s =>
    is_const_of_deriv_eq_zero (fun r => (hq r).differentiableAt) (fun r => (hq r).deriv) s t
  have hgz : Tendsto g atTop (𝓝 0) :=
    squeeze_zero_norm (fun s => norm_inner_le_norm _ _) (tendsto_norm_mul_norm_reflect hu _)
  have hkz : Tendsto k atTop (𝓝 0) := squeeze_zero_norm
    (fun s => (norm_inner_le_norm _ _).trans_eq (by rw [Cylinder.norm_pairIEnd]))
    (tendsto_norm_mul_norm_reflect hu _)
  have h0 : g t ^ 2 + k t ^ 2 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun s => (hconst s).symm) (by simpa using (hgz.pow 2).add (hkz.pow 2))
  have hgt : g t = 0 := by nlinarith [sq_nonneg (g t), sq_nonneg (k t)]
  simp only [hgd, two_mul, add_sub_cancel_right, inner_self_eq_zero] at hgt
  simp [hgt]

end FarTopology.InstantonClosed

end
