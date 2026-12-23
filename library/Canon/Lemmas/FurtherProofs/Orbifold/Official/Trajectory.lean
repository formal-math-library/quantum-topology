/-
Trajectories of a marked bundle over a closed bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.WeightedPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormBounds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PairPath
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Readings

/-!
# Trajectories

The trajectories of a perturbed Chern-Simons function on a marked bundle over a closed bifold are
those of its slice term.  On the official side the paths approach their ends exponentially with all
their derivatives in the charts; on the other side only the velocity is bounded.

## Main results

* `FurtherProofs.Orbifold.Official.isFlowLine_of_isTrajectory`,
  `FurtherProofs.Orbifold.Official.isTrajectory_of_isFlowLine`: the two directions.
-/

open scoped ContDiff Topology Quaternion NNReal
open Set Filter Module
open FurtherProofs.InstantonKnot (IsWeightedOn imaginary pairsIn tendsto_mul_exp valuesIn)
open FurtherProofs.InstantonKnot.Official (exists_bound_iff)

noncomputable section

namespace FurtherProofs.Orbifold

section Readings

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {w : ℝ → ℝ}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Bounds of paths of one-forms** in charts, as pairs. -/
theorem QuaternionBundle.IsConnectionPath.isReadingPath_formPair (ha : F.IsConnectionPath a)
    (hw : ∀ t, 0 ≤ w t) (h : ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × N,
      F.forms.cylinder.orderSize m (fun p => a p.1 p.2) p ≤ C * ENNReal.ofReal (w p.1)) :
    IsReadingPath F.imaginaryPairs.readings w fun t => formPair (ha.isConnection t) := by
  have h1 : IsParallel F.forms (F.toMetricBundle.prod F.forms)
      ((WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).symm.toLinearMap ∘ₗ
        .inr ℝ _ _) :=
    ⟨fun {k x} _ v => WithLp.ofLp_injective 2 (Prod.ext (map_zero (F.cover.turn k x)) rfl),
      fun {k x} _ i v => WithLp.ofLp_injective 2 (Prod.ext (map_zero (F.cover.form k i x)) rfl)⟩
  have h2 := ((MetricBundle.isParallel_projection
    (F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms)).comp h1).cylinder
  have hL (v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      ‖((pairsIn imaginary (valuesIn 3 imaginary)).orthogonalProjectionOnto.toLinearMap ∘ₗ
        ((WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).symm.toLinearMap ∘ₗ
          .inr ℝ _ _)) v‖ ≤ ‖v‖ :=
    ((pairsIn imaginary (valuesIn 3 imaginary)).norm_orthogonalProjectionOnto_apply_le
      (WithLp.toLp 2 ((0 : ℍ[ℝ]), v))).trans_eq (WithLp.norm_toLp_snd 2 _ _ v)
  have h4 : (fun q : ℝ × N => formPair (ha.isConnection q.1) q.2) = fun q =>
      ((pairsIn imaginary (valuesIn 3 imaginary)).orthogonalProjectionOnto.toLinearMap ∘ₗ
        ((WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).symm.toLinearMap ∘ₗ
          .inr ℝ _ _)) (a q.1 q.2) := funext fun q =>
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (formPair (ha.isConnection q.1) q.2)).symm
  refine (MetricBundle.isReadingPath_iff hw).2 ⟨?_, fun m => ?_⟩
  · rw [h4]
    exact h2.isSmooth ha.isSmooth
  · obtain ⟨C, hC⟩ := h m
    exact ⟨C, fun p => by rw [h4]; exact (h2.orderSize_le hL m ha.isSmooth p).trans (hC p)⟩

end Readings

namespace Official

open InstantonWeb GaugeAnalysis

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {K : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) {w : ℝ → ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Bounds of paths of one-forms** in the official charts. -/
theorem isWeightedOn_ofForm {a : ℝ → Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA hB).IsConnectionPath a) (hw : ∀ t, 0 ≤ w t)
    (h : ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × Bifold A,
      (quaternionBundle g ho hA hB).forms.cylinder.orderSize m (fun p => a p.1 p.2) p ≤
        C * ENNReal.ofReal (w p.1)) (i : A.Index) (μ : Fin 3) :
    IsWeightedOn w (A.domain i)
      fun z : ℝ × Coord 3 => ofForm g hA P (a z.1) i z.2 μ := by
  have h1 := ha.isReadingPath_formPair hw h
  refine isWeightedOn_snd g ho hA hB
    (u := fun t => (pairEquiv g ho hA hB).symm (formPair (ha.isConnection t))) hw ?_ i μ
  simpa only [LinearEquiv.apply_symm_apply] using h1

omit [MeasurableSpace M] [BorelSpace M] in
/-- The difference of the connections of two functions. -/
theorem add_ofForm_sub_add_ofForm {a b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA hB).IsConnection a)
    (hb : (quaternionBundle g ho hA hB).IsConnection b) :
    B + ofForm g hA P a - (B + ofForm g hA P b) = ofForm g hA P (a - b) := by
  have h := isOneForm_sub (isConnection_add hB (isOneForm_ofForm g ho hA hB ha.1))
    (isConnection_add hB (isOneForm_ofForm g ho hA hB hb.1))
  rw [← ofForm_toForm g hA h, add_sub_add_left_eq_sub, toForm_sub, toForm_ofForm g hA P ha.2,
    toForm_ofForm g hA P hb.2]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Exponentially small differences** in the official charts. -/
theorem isExpSmall_ofForm {δ : ℝ} (hδ : 0 < δ) {S : Set ℝ}
    {a : ℝ → Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA hB).IsConnectionPath a) (hw : ∀ t, 0 ≤ w t)
    (hS : ∀ t ∈ S, w t = Real.exp (-δ * |t|))
    (h : ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × Bifold A,
      (quaternionBundle g ho hA hB).forms.cylinder.orderSize m (fun p => a p.1 p.2) p ≤
        C * ENNReal.ofReal (w p.1)) :
    IsExpSmall S fun t => ((0 : FrameZeroForm A), ofForm g hA P (a t)) := by
  refine ⟨δ, hδ, fun i C hC hCA k => ?_⟩
  have h1 (μ : Fin 3) : ∃ c, ∀ t ∈ S, ∀ x ∈ C, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 =>
      ofForm g hA P (a p.1) i p.2 μ) (t, x)‖ ≤ c * Real.exp (-δ * |t|) := by
    obtain ⟨c, hc⟩ :=
      ((isWeightedOn_ofForm g ho hA hB ha hw h i μ).2 C hC hCA k).exists_bound k le_rfl
    exact ⟨c, fun t ht x hx => (hc (t, x) ⟨mem_univ _, hx⟩).trans_eq (by rw [← hS t ht])⟩
  have h2 : ∃ c, ∀ t ∈ S, ∀ x ∈ C, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 =>
      (0 : FrameZeroForm A) i p.2) (t, x)‖ ≤ c * Real.exp (-δ * |t|) := by
    refine ⟨0, fun t _ x _ => le_of_eq ?_⟩
    rw [zero_mul, norm_eq_zero]
    exact congrFun iteratedFDeriv_fun_zero (t, x)
  exact (exists_bound_iff (u := fun t => ((0 : FrameZeroForm A), ofForm g hA P (a t)))
    fun t => (Real.exp_pos _).le).2 ⟨h2, h1⟩

variable [IsManifold I ∞ M] {U v : Set M} {π : InstantonWeb.Perturbation A U v}
  {L : SpinLift P (U \ (K ∪ v))}
  {S : SliceTerm (quaternionBundle g ho hA hB)} {X Y : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Trajectories are official trajectories.** -/
theorem isFlowLine_of_isTrajectory (hS : IsTermOf g ho hA π L hB S) (h : S.IsTrajectory X Y a) :
    InstantonWeb.IsFlowLine g π L (B + ofForm g hA P X)
      (B + ofForm g hA P Y) fun t => B + ofForm g hA P (a t) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨h1, h2, h3⟩ := isFlowLine_ofForm g ho hA hB hS h.isFlowLine
  obtain ⟨hX, -⟩ := h.exists_orderSize_left_le hE
  obtain ⟨hY, -⟩ := h.exists_orderSize_right_le hE
  obtain ⟨δ, hδ, h4⟩ := h.exists_orderSize_sub_left_le hE
  obtain ⟨δ', hδ', h5⟩ := h.exists_orderSize_sub_right_le hE
  have hp {Z : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hZ : S.IsCritical Z) :
      (quaternionBundle g ho hA hB).IsConnectionPath fun t => a t - Z := by
    refine ⟨h.isFlowLine.isConnectionPath.isSmooth.sub hZ.1.1.comp_snd, fun t x i => ?_⟩
    rw [Pi.sub_apply, PiLp.sub_apply, Quaternion.re_sub, hZ.1.2,
      (h.isFlowLine.isConnectionPath.isConnection t).2, sub_zero]
  have he {Z : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hZ : S.IsCritical Z) (t : ℝ) :=
    add_ofForm_sub_add_ofForm g ho hA hB (h.isFlowLine.isConnectionPath.isConnection t) hZ.1
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp only [he hX]
    exact isExpSmall_ofForm g ho hA hB (w := fun t => Real.exp (-δ * max (-t) 0)) hδ (hp hX)
      (fun t => (Real.exp_pos _).le)
      (fun t ht => by rw [max_eq_left (neg_nonneg.2 ht), abs_of_nonpos ht]) h4
  · simp only [he hY]
    exact isExpSmall_ofForm g ho hA hB (w := fun t => Real.exp (-δ' * max t 0)) hδ' (hp hY)
      (fun t => (Real.exp_pos _).le) (fun t ht => by rw [max_eq_left ht, abs_of_nonneg ht]) h5

variable {α β : FrameOneForm A} {C : ℝ → FrameOneForm A}

include ho in
omit [MeasurableSpace M] [BorelSpace M] in
/-- The half of a trajectory which tends to one of its ends. -/
private theorem exists_norm_toForm_sub_le (hα : P.IsConnection α) (hC : ∀ t, P.IsConnection (C t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (hd : ∀ t i μ, ∀ x ∈ A.domain i,
      deriv (fun s => C s i x μ) t + vectorField g π L (C t) i x μ = 0) {J : Set ℝ}
    (h : IsExpSmall J fun t => ((0 : FrameZeroForm A), C t - α)) : ∃ δ > 0, ∃ c, 0 ≤ c ∧
      ∀ t ∈ J, ∀ p, ‖toForm g hA (C t - α) p‖ ≤ c * Real.exp (-δ * |t|) ∧
        ‖toForm g hA (vectorField g π L (C t)) p‖ ≤ c * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, h1⟩ := h
  have he (t : J) : 0 ≤ Real.exp (-δ * |(t : ℝ)|) := (Real.exp_pos _).le
  obtain ⟨c, hc⟩ := exists_norm_toForm_le_mul g ho hA hα (b := fun t : J => C t - α)
    (fun t => isOneForm_sub (hC t) hα) he fun i K hK hKi => by
      obtain ⟨c, hc⟩ := h1 i K hK hKi 0
      refine ⟨c, fun t x hx μ => ?_⟩
      have h2 := (hc t t.2 x hx).2 μ
      rwa [norm_iteratedFDeriv_zero] at h2
  obtain ⟨d, hd'⟩ := exists_norm_toForm_le_mul g ho hA hα
    (b := fun t : J => fun i => (A.domain i).indicator (vectorField g π L (C t) i))
    (fun t => isOneForm_vectorField g ho hA π L (hC t)) he fun i K hK hKi => by
      obtain ⟨c, hc⟩ := h1 i K hK hKi 1
      refine ⟨c, fun t x hx μ => ?_⟩
      have h2 := (hc t t.2 x hx).2 μ
      rw [norm_iteratedFDeriv_one] at h2
      refine le_trans ?_ h2
      have hi := (A.isOpen_domain i).mem_nhds (hKi hx)
      have ha : ContDiffAt ℝ ∞ (fun q : ℝ × Coord 3 => α i q.2 μ) ((t : ℝ), x) :=
        ((hα.1 i μ).contDiffAt hi).comp ((t : ℝ), x) contDiffAt_snd
      have h3 : DifferentiableAt ℝ
          (fun q : ℝ × Coord 3 => C q.1 i q.2 μ - α i q.2 μ) ((t : ℝ), x) :=
        (((hs i μ).contDiffAt (prod_mem_nhds univ_mem hi)).sub ha).differentiableAt (by simp)
      have h4 := h3.hasFDerivAt.comp_hasDerivAt (t : ℝ)
        ((hasDerivAt_id (t : ℝ)).prodMk (hasDerivAt_const (t : ℝ) x))
      have h5 : HasDerivAt (fun s => C s i x μ)
          (fderiv ℝ (fun q : ℝ × Coord 3 => (C q.1 - α) i q.2 μ) ((t : ℝ), x) (1, 0)) (t : ℝ) := by
        refine (h4.add_const (α i x μ)).congr_of_eventuallyEq (.of_forall fun s => ?_)
        exact (sub_add_cancel (C s i x μ) (α i x μ)).symm
      have h6 := eq_neg_of_add_eq_zero_right (hd t i μ x (hKi hx))
      rw [indicator_of_mem (hKi hx), h6, h5.deriv, norm_neg]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      simp [Prod.norm_def]
  refine ⟨δ, hδ, |c| + |d|, by positivity, fun t ht p => ⟨(hc ⟨t, ht⟩ p).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le), ?_⟩⟩
  · exact (le_abs_self c).trans (le_add_of_nonneg_right (abs_nonneg d))
  · rw [← toForm_indicator]
    exact (hd' ⟨t, ht⟩ p).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self d).trans (le_add_of_nonneg_left (abs_nonneg c))) (Real.exp_pos _).le)

/-- **Official trajectories are trajectories.** -/
theorem isTrajectory_of_isFlowLine (hS : IsTermOf g ho hA π L hB S) (hα : P.IsConnection α)
    (hβ : P.IsConnection β) (h : InstantonWeb.IsFlowLine g π L α β C) :
    S.IsTrajectory (toForm g hA (α - B)) (toForm g hA (β - B))
      fun t => toForm g hA (C t - B) := by
  obtain ⟨hC, hs, hd, h1, h2⟩ := h
  have hf := isFlowLine_toForm g ho hA hB hS hC hs hd
  obtain ⟨δ, hδ, c, hc, h3⟩ := exists_norm_toForm_sub_le g ho hA hα hC hs hd h1
  obtain ⟨δ', hδ', c', hc', h4⟩ := exists_norm_toForm_sub_le g ho hA hβ hC hs hd h2
  have key {γ : FrameOneForm A} {l : Filter ℝ} {δ c : ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop)
      (hδ : 0 < δ) (p : Bifold A)
      (h : ∀ᶠ t in l, ‖toForm g hA (C t - γ) p‖ ≤ c * Real.exp (-δ * |t|)) :
      Tendsto (fun t => toForm g hA (C t - B) p) l
        (𝓝 (toForm g hA (γ - B) p)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (h.mono fun t ht => ?_)
      ((tendsto_mul_exp hδ c).comp hl))
    have h5 : C t - γ = (C t - B) - (γ - B) := (sub_sub_sub_cancel_right _ _ _).symm
    rw [h5, toForm_sub] at ht
    exact ht
  refine ⟨hf, ⟨min δ δ', lt_min hδ hδ', c + c', fun t x => ?_⟩, fun p => ?_, fun p => ?_⟩
  · rw [hf.velocity_eq (mem_univ t), norm_neg, ← toForm_vectorField_eq g ho hA hB hS (hC t)]
    rcases le_total t 0 with ht | ht
    · refine (h3 t ht x).2.trans (mul_le_mul (le_add_of_nonneg_right hc') (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (add_nonneg hc hc'))
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg t)
    · refine (h4 t ht x).2.trans (mul_le_mul (le_add_of_nonneg_left hc) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (add_nonneg hc hc'))
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg t)
  · exact key tendsto_abs_atBot_atTop hδ p ((eventually_le_atBot 0).mono fun t ht => (h3 t ht p).1)
  · exact key tendsto_abs_atTop_atTop hδ' p ((eventually_ge_atTop 0).mono fun t ht => (h4 t ht p).1)

end Official

end FurtherProofs.Orbifold
