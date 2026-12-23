/-
The path of the slices of a monopole in a long neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.OneEnd
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineJets

/-!
# Monopoles in a long neck

In temporal gauge on both halves a monopole on a four-manifold with a long neck is a trajectory of
the slice on each half of the neck.  In the middle the two gauges differ by a gauge transformation
which does not depend on the time.  So the two trajectories are one, up to this transformation.

## Main results

* `FurtherProofs.MonopoleKnot.IsFlowOn.exists_union`: trajectories which agree for some time.
* `FurtherProofs.MonopoleKnot.exists_neck_path`: the path in the neck.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (contMDiff_direction)

/-- **Trajectories which agree for some time** are one trajectory.  The times run in the direction
of `σ`. -/
theorem IsFlowOn.exists_union {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {J J' : Set ℝ} {z z' : ℝ → MonopoleFloer.Field Y} (h : IsFlowOn he u p J z)
    (h' : IsFlowOn he u p J' z') {σ c δ : ℝ} (hδ : 0 < δ)
    (hzz' : ∀ t, |σ * t - c| < δ → z t = z' t) :
    ∃ w, IsFlowOn he u p {t | t ∈ J ∧ σ * t < c + δ ∨ t ∈ J' ∧ c - δ < σ * t} w ∧
      (∀ t, σ * t < c + δ → w t = z t) ∧ ∀ t, c - δ < σ * t → w t = z' t := by
  have hσ : Continuous fun t => σ * t := by fun_prop
  set w : ℝ → MonopoleFloer.Field Y := fun t => if σ * t ≤ c then z t else z' t with hw
  have h1 (t : ℝ) (ht : σ * t < c + δ) : w t = z t := by
    by_cases h2 : σ * t ≤ c
    · exact if_pos h2
    · exact (if_neg h2).trans (hzz' t (abs_lt.2 ⟨by linarith, by linarith⟩)).symm
  have h2 (t : ℝ) (ht : c - δ < σ * t) : w t = z' t := by
    by_cases h3 : σ * t ≤ c
    · exact (if_pos h3).trans (hzz' t (abs_lt.2 ⟨by linarith, by linarith⟩))
    · exact if_neg h3
  have h3 (t : ℝ) (ht : σ * t < c + δ) : w =ᶠ[𝓝 t] z :=
    (hσ.continuousAt.eventually_lt continuousAt_const ht).mono h1
  have h4 (t : ℝ) (ht : c - δ < σ * t) : w =ᶠ[𝓝 t] z' :=
    (continuousAt_const.eventually_lt hσ.continuousAt ht).mono h2
  have h5 {v : ℝ → MonopoleFloer.Field Y} {t : ℝ} (hv : w =ᶠ[𝓝 t] v) :
      timeDeriv 1 w t = timeDeriv 1 v t := by
    simp only [timeDeriv_one]
    exact Prod.ext (funext fun y => (hv.fun_comp fun x => x.1 y).deriv_eq)
      (funext fun y => (hv.fun_comp fun x => x.2 y).deriv_eq)
  refine ⟨w, ⟨?_, ?_⟩, h1, h2⟩
  · have h6 (t : ℝ) : ∃ v, IsSmoothFamily v ∧ w =ᶠ[𝓝 t] v := by
      rcases lt_or_ge (σ * t) (c + δ) with ht | ht
      · exact ⟨z, h.1, h3 t ht⟩
      · exact ⟨z', h'.1, h4 t (by linarith)⟩
    constructor <;> intro q <;> obtain ⟨v, hv, hwv⟩ := h6 q.1
    · exact (hv.1 q).congr_of_eventuallyEq (((continuous_fst.tendsto q).eventually hwv).mono
        fun s hs => congrArg (fun x => x.1 s.2) hs)
    · exact (hv.2 q).congr_of_eventuallyEq (((continuous_fst.tendsto q).eventually hwv).mono
        fun s hs => congrArg (fun x => x.2 s.2) hs)
  · rintro t (⟨ht, ht'⟩ | ⟨ht, ht'⟩)
    · rw [h5 (h3 t ht'), h.2 t ht, h1 t ht']
    · rw [h5 (h4 t ht'), h'.2 t ht, h2 t ht']

/-- The derivative of a function of norm one. -/
private theorem deriv_eq_of_norm_eq_one {a : ℝ → ℂ} {a' : ℂ} {t : ℝ} (ha : HasDerivAt a a' t)
    (h1 : ∀ s, ‖a s‖ = 1) : a' = a t * (((a t)⁻¹ * a').im * Complex.I) := by
  have h2 := ha.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun s => by simp [h1]))
  have h3 : ((a t)⁻¹ * a').re = 0 := by
    rw [Complex.inv_eq_conj (h1 t)]
    simpa [Complex.inner, mul_comm] using h2
  have h4 : ((a t)⁻¹ * a').im * Complex.I = (a t)⁻¹ * a' := Complex.ext (by simp [h3]) (by simp)
  rw [h4, mul_inv_cancel_left₀ (norm_ne_zero_iff.1 ((h1 t).trans_ne one_ne_zero))]

/-- Functions of norm one with the same logarithmic derivatives have a constant ratio. -/
private theorem mul_inv_eq_of_im_eq {a b : ℝ → ℂ} {J : Set ℝ} (hJ : Convex ℝ J)
    (ha : ∀ t ∈ J, DifferentiableAt ℝ a t) (hb : ∀ t ∈ J, DifferentiableAt ℝ b t)
    (ha1 : ∀ t, ‖a t‖ = 1) (hb1 : ∀ t, ‖b t‖ = 1)
    (h : ∀ t ∈ J, ((a t)⁻¹ * deriv a t).im = ((b t)⁻¹ * deriv b t).im) {s t : ℝ} (hs : s ∈ J)
    (ht : t ∈ J) : a t * (b t)⁻¹ = a s * (b s)⁻¹ := by
  have hb0 (t : ℝ) : b t ≠ 0 := norm_ne_zero_iff.1 ((hb1 t).trans_ne one_ne_zero)
  have h1 (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt (fun t => a t * (b t)⁻¹) 0 J t := by
    refine (((ha t ht).hasDerivAt.mul ((hb t ht).hasDerivAt.inv (hb0 t))).congr_deriv
      ?_).hasDerivWithinAt
    rw [deriv_eq_of_norm_eq_one (ha t ht).hasDerivAt ha1,
      deriv_eq_of_norm_eq_one (hb t ht).hasDerivAt hb1, h t ht, Pi.inv_apply]
    field_simp [hb0 t]
    simp
  have h2 := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le h1 (C := 0) (by simp) hs ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h2

/-- The times between two bounds, in the direction of a sign. -/
private theorem convex_sign (σ a b : ℝ) : Convex ℝ {t : ℝ | σ * t ∈ Icc a b} :=
  (convex_Icc a b).linear_preimage (LinearMap.mul ℝ ℝ σ)

/-- Functions are differentiable along a neck. -/
private theorem SpincBundle.Neck.differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) {t : ℝ} (ht : t ∈ N.times) (y : N.datum.Slice) :
    DifferentiableAt ℝ (fun s => g (N.map (s, y))) t :=
  ((((hg _).comp (t, y) (N.isIdentification_plus.toIsIdentification.contMDiffAt
    (N.source_map ▸ ⟨ht, trivial⟩))).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt).differentiableAt (by simp)

/-- **Monopoles in temporal gauge on an end** are trajectories. -/
private theorem SpincBundle.End.exists_isFlowOn_slice {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (e : S.End)
    {v : M → PairSpace} (hv : S.pairs.IsSmooth v) {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g)
    (hg1 : ∀ x, ‖g x‖ = 1) {a b : ℝ} (ha : 0 < a)
    (ht : ∀ t, a ≤ t → e.time (gauge T g v) (e.sign * t) = 0)
    (heq : ∀ t y, a ≤ t → t ≤ b →
      S.equation v (e.map (e.sign * t, y)) + e.term 1 v (e.map (e.sign * t, y)) = 0) :
    ∃ z, IsFlowOn e.datum.isLocalFrameOn e.datum.field (fun _ => e.datum.perturbation)
        {t | e.sign * t ∈ Icc a b} z ∧
      ∀ t, e.sign * t ∈ Icc a b → z t = e.slice (gauge T g v) t := by
  have hσ (t : ℝ) : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  refine e.toNeck.exists_isFlowOn_slice (isSmooth_gauge hv hg hg1) (convex_sign _ a b).ordConnected
    (half_pos ha) (fun t ht s hs => (e.mem_times s).2 ?_) (fun t h => ?_) fun t h y => ?_
  · have h1 := ht.1
    rcases mul_self_eq_one_iff.1 e.sign_mul_self with h | h <;> rw [h] at h1 ⊢ <;>
      linarith [hs.1, hs.2]
  · simpa only [hσ] using ht (e.sign * t) h.1
  · have h1 := heq (e.sign * t) y h.1 h.2
    rw [hσ] at h1
    rw [e.toNeck.equation_add_term_gauge hg hg1 hv, h1, map_zero]

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'} {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [I''.Boundaryless] {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R]
  {T'' : MetricFrame I'' R 4} {S'' : SpincBundle T''} {r : ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

/-- **The path in the neck.**  Pairs on the halves which agree in the middle of the neck and are
monopoles in temporal gauge after gauge transformations are the slices of one trajectory, on the
right half up to a gauge transformation of the slice. -/
theorem exists_neck_path (k : K) (hε : ε' k = -ε k) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hr₁ : t₁ ≤ r / 4 + 3) (hr : 4 / 3 ≤ r) {v : L → PairSpace} {v' : R → PairSpace}
    (hv : S'.pairs.IsSmooth v) (hv' : S''.pairs.IsSmooth v')
    (hvv' : ∀ t y, |t - (r + 3)| ≤ 3 / 4 * r →
      v' (W''.map (.inl k) (ε k * (t - (2 * r + 6)), y)) = v (W'.map (.inl k) (ε k * t, y)))
    {g : L → ℂ} {g' : R → ℂ} (hg : ContMDiff I' 𝓘(ℝ, ℂ) ∞ g ∧ ∀ x, ‖g x‖ = 1)
    (hg' : ContMDiff I'' 𝓘(ℝ, ℂ) ∞ g' ∧ ∀ x, ‖g' x‖ = 1)
    (ht : ∀ t, t₁ ≤ t → (W'.toEnd (.inl k)).time (gauge T' g v) (ε k * t) = 0)
    (ht' : ∀ t, t₁ ≤ t → (W''.toEnd (.inl k)).time (gauge T'' g' v') (ε' k * t) = 0)
    (heq : ∀ t y, t₁ ≤ t → t ≤ r + 4 → S'.equation v (W'.map (.inl k) (ε k * t, y)) +
      (W'.toEnd (.inl k)).term 1 v (W'.map (.inl k) (ε k * t, y)) = 0)
    (heq' : ∀ t y, t₁ ≤ t → t ≤ r + 4 → S''.equation v' (W''.map (.inl k) (ε' k * t, y)) +
      (W''.toEnd (.inl k)).term 1 v' (W''.map (.inl k) (ε' k * t, y)) = 0) :
    ∃ h ∈ gaugeGroup (N k).Slice, (∀ t y, |t - (r + 3)| ≤ 3 / 4 * r →
        g' (W''.map (.inl k) (ε k * (t - (2 * r + 6)), y)) =
          h y * g (W'.map (.inl k) (ε k * t, y))) ∧
      ∃ z : ℝ → MonopoleFloer.Field (N k).Slice,
        IsFlowOn (N k).isLocalFrameOn (N k).field (fun _ => (N k).perturbation)
          {t | ε k * t ∈ Icc t₁ (2 * r + 6 - t₁)} (fun t => z (ε k * t)) ∧
        (∀ t, t₁ ≤ t → t ≤ r + 3 → (W'.toEnd (.inl k)).slice (gauge T' g v) (ε k * t) = z t) ∧
        ∀ t, t₁ ≤ t → t ≤ r + 3 → (W''.toEnd (.inl k)).slice (gauge T'' g' v') (ε' k * t) =
          gaugeField (N k).isLocalFrameOn (N k).field h (z (2 * r + 6 - t)) := by
  have hσ : ε k * ε k = 1 := W'.sign_mul_self (.inl k)
  have hσσ (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, hσ, one_mul]
  have hε' (t : ℝ) : ε k * (t - (2 * r + 6)) = ε' k * (2 * r + 6 - t) := by
    rw [hε]
    ring
  have hmem {t : ℝ} (ht : 0 < t) : ε k * t ∈ (W'.toEnd (.inl k)).times := by
    show 0 < ε k * (ε k * t)
    rwa [hσσ]
  have hmem' {t : ℝ} (ht : 0 < t) : ε' k * t ∈ (W''.toEnd (.inl k)).times := by
    show 0 < ε' k * (ε' k * t)
    rwa [← mul_assoc, show ε' k * ε' k = 1 from W''.sign_mul_self (.inl k), one_mul]
  obtain ⟨z₁, hz₁, hzv₁⟩ := (W'.toEnd (.inl k)).exists_isFlowOn_slice hv hg.1 hg.2 ht₁ ht heq
  obtain ⟨z₂, hz₂, hzv₂⟩ := (W''.toEnd (.inl k)).exists_isFlowOn_slice hv' hg'.1 hg'.2 ht₁ ht' heq'
  -- the ratio of the gauge transformations does not depend on the time
  have hρ (t : ℝ) (h : |t - (r + 3)| ≤ 3 / 4 * r) (y : (N k).Slice) :
      ((g' (W''.map (.inl k) (ε k * (t - (2 * r + 6)), y)))⁻¹ *
        deriv (fun s => g' (W''.map (.inl k) (s, y))) (ε k * (t - (2 * r + 6)))).im =
      ((g (W'.map (.inl k) (ε k * t, y)))⁻¹ *
        deriv (fun s => g (W'.map (.inl k) (s, y))) (ε k * t)).im := by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have h3 := sub_eq_zero.1 (((W'.toEnd (.inl k)).toNeck.time_gauge (v := v) hg.1
      (hmem (t := t) (by linarith)) y).symm.trans (congrFun (ht t (by linarith)) y))
    have h4 := sub_eq_zero.1 (((W''.toEnd (.inl k)).toNeck.time_gauge (v := v') hg'.1
      (hmem' (t := 2 * r + 6 - t) (by linarith)) y).symm.trans
        (congrFun (ht' (2 * r + 6 - t) (by linarith)) y))
    rw [← hε'] at h4
    refine h4.symm.trans (Eq.trans ?_ h3)
    have h5 := congrArg (fun q : PairSpace => q.fst 0) (hvv' t y h)
    exact (congrArg (fun q : PairSpace => q.fst 0)
      ((W''.toEnd (.inl k)).toNeck.toPath_time_slice v' (_, y))).trans (h5.trans
        (congrArg (fun q : PairSpace => q.fst 0)
          ((W'.toEnd (.inl k)).toNeck.toPath_time_slice v (_, y))).symm)
  set h : (N k).Slice → ℂ := fun y => g' (W''.map (.inl k) (ε k * (r + 3 - (2 * r + 6)), y)) *
    (g (W'.map (.inl k) (ε k * (r + 3), y)))⁻¹
  have hh : h ∈ gaugeGroup (N k).Slice := by
    refine mul_mem_gaugeGroup ?_ (inv_mem_gaugeGroup
      ((W'.toEnd (.inl k)).toNeck.mem_gaugeGroup hg.1 hg.2 (hmem (by linarith))))
    rw [hε']
    exact (W''.toEnd (.inl k)).toNeck.mem_gaugeGroup hg'.1 hg'.2 (hmem' (by linarith))
  have hrat (t : ℝ) (y : (N k).Slice) (h1 : |t - (r + 3)| ≤ 3 / 4 * r) :
      g' (W''.map (.inl k) (ε k * (t - (2 * r + 6)), y)) =
        h y * g (W'.map (.inl k) (ε k * t, y)) := by
    have hJ {t : ℝ} (h1 : |t - (r + 3)| ≤ 3 / 4 * r) :
        ε k * t ∈ {t | ε k * t ∈ Icc (r + 3 - 3 / 4 * r) (r + 3 + 3 / 4 * r)} := by
      rw [mem_ofPred_eq, hσσ]
      constructor <;> linarith [abs_le.1 h1]
    have hJ' {p : ℝ → Prop} (hp : ∀ t, |t - (r + 3)| ≤ 3 / 4 * r → p (ε k * t)) (t : ℝ)
        (h1 : t ∈ {t | ε k * t ∈ Icc (r + 3 - 3 / 4 * r) (r + 3 + 3 / 4 * r)}) : p t := by
      have h2 := hp (ε k * t) (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      rwa [hσσ] at h2
    have h2 := mul_inv_eq_of_im_eq (convex_sign (ε k) (r + 3 - 3 / 4 * r) (r + 3 + 3 / 4 * r))
      (a := fun s => g' (W''.map (.inl k) (s - ε k * (2 * r + 6), y)))
      (b := fun s => g (W'.map (.inl k) (s, y))) (s := ε k * (r + 3)) (t := ε k * t)
      (hJ' fun t ht => ?_) (hJ' fun t ht => ?_) (fun s => hg'.2 _) (fun s => hg.2 _)
      (hJ' fun t ht => ?_) (hJ (by simp; linarith)) (hJ h1)
    · simp only [← mul_sub] at h2
      exact (mul_inv_eq_iff_eq_mul₀ (norm_ne_zero_iff.1 ((hg.2 _).trans_ne one_ne_zero))).1 h2
    · refine (differentiableAt_comp_sub_const (f := fun s => g' (W''.map (.inl k) (s, y)))).2 ?_
      rw [← mul_sub, hε']
      exact (W''.toEnd (.inl k)).toNeck.differentiableAt hg'.1
        (hmem' (by linarith [(abs_le.1 ht).2])) y
    · exact (W'.toEnd (.inl k)).toNeck.differentiableAt hg.1
        (hmem (by linarith [(abs_le.1 ht).1])) y
    · rw [deriv_comp_sub_const (f := fun s => g' (W''.map (.inl k) (s, y))), ← mul_sub]
      exact hρ t ht y
  refine ⟨h, hh, hrat, ?_⟩
  -- the slices in both gauges
  set he := (N k).isLocalFrameOn
  have hf := (N k).contMDiff_field
  have h0 := (N k).field_ne_zero
  have hn := contMDiff_direction he (N k).field hf h0
  have hslice (t : ℝ) (h1 : |t - (r + 3)| ≤ 3 / 4 * r) :
      (W''.toEnd (.inl k)).slice (gauge T'' g' v') (ε k * (t - (2 * r + 6))) =
        gaugeField he (N k).field h ((W'.toEnd (.inl k)).slice (gauge T' g v) (ε k * t)) := by
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 := SpincBundle.Neck.slice_gauge (N := (W'.toEnd (.inl k)).toNeck) (u := v) hg.1
      (hmem (t := t) (by linarith))
    have h5 := SpincBundle.Neck.slice_gauge (N := (W''.toEnd (.inl k)).toNeck) (u := v') hg'.1
      (hmem' (t := 2 * r + 6 - t) (by linarith))
    rw [← hε'] at h5
    have h6 : (W''.toEnd (.inl k)).slice v' (ε k * (t - (2 * r + 6))) =
        (W'.toEnd (.inl k)).slice v (ε k * t) := SliceDatum.slices_congr fun y => hvv' t y h1
    refine h5.trans ((congrArg₂ (gaugeField he (N k).field) (funext fun y => (hrat t y h1).trans
      (mul_comm _ _)) h6).trans ?_)
    exact (gaugeField_gaugeField h0 hh ((W'.toEnd (.inl k)).toNeck.mem_gaugeGroup hg.1 hg.2
      (hmem (by linarith))) _).symm.trans (congrArg (gaugeField he (N k).field h) h4).symm
  have hinv {h : (N k).Slice → ℂ} (hh : h ∈ gaugeGroup (N k).Slice)
      (x : MonopoleFloer.Field (N k).Slice) :
      gaugeField he (N k).field (fun y => (h y)⁻¹) (gaugeField he (N k).field h x) = x := by
    have h1 (y : (N k).Slice) : h y * (h y)⁻¹ = 1 :=
      mul_inv_cancel₀ (norm_ne_zero_iff.1 ((hh.2 y).trans_ne one_ne_zero))
    simp only [gaugeField_gaugeField h0 (inv_mem_gaugeGroup hh) hh, h1, gaugeField_one]
  have hz₃ := ((hz₂.shift (-(ε k * (2 * r + 6)))).gaugeField hf h0 (inv_mem_gaugeGroup hh)
    fun t _ x hx => apply_gaugeField_of_isTame (N k).isTame h0 hn (inv_mem_gaugeGroup hh) hx)
  have hε'' (t : ℝ) : ε' k * (t + -(ε k * (2 * r + 6))) = 2 * r + 6 - ε k * t := by
    rw [hε, mul_add, neg_mul_neg, hσσ]
    ring
  have hz₁' (t : ℝ) (h1 : t₁ ≤ ε k * t) (h2 : ε k * t ≤ r + 4) :
      z₁ t = (W'.toEnd (.inl k)).slice (gauge T' g v) t := hzv₁ t ⟨h1, h2⟩
  have hz₂' (t : ℝ) (h1 : t₁ ≤ ε' k * t) (h2 : ε' k * t ≤ r + 4) :
      z₂ t = (W''.toEnd (.inl k)).slice (gauge T'' g' v') t := hzv₂ t ⟨h1, h2⟩
  obtain ⟨w, hw, hw₁, hw₂⟩ := IsFlowOn.exists_union hz₁ hz₃ (σ := ε k) (c := r + 3) one_pos
    fun t ht => by
      obtain ⟨h1, h2⟩ := abs_lt.1 ht
      have h3 := hslice (ε k * t) (by linarith)
      rw [mul_sub, hσσ] at h3
      rw [hz₁' t (by linarith) (by linarith), hz₂' _ (by rw [hε'']; linarith)
        (by rw [hε'']; linarith), ← sub_eq_add_neg]
      exact (hinv hh _).symm.trans (congrArg _ h3.symm)
  refine ⟨fun t => w (ε k * t), ?_, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
  · simp only [hσσ]
    refine hw.mono fun t ht => ?_
    obtain ⟨h1, h2⟩ := ht
    rcases lt_or_ge (ε k * t) (r + 4) with h3 | h3
    · exact .inl ⟨⟨h1, h3.le⟩, by linarith⟩
    · refine .inr ⟨?_, by linarith⟩
      show ε' k * (t + -(ε k * (2 * r + 6))) ∈ Icc t₁ (r + 4)
      rw [hε'']
      constructor <;> linarith
  · refine ((hw₁ (ε k * t) ?_).trans (hz₁' _ ?_ ?_)).symm <;> rw [hσσ] <;> linarith
  · have h3 := hw₂ (ε k * (2 * r + 6 - t)) (by rw [hσσ]; linarith)
    have h4 : ε k * (2 * r + 6 - t) + -(ε k * (2 * r + 6)) = ε' k * t := by
      rw [hε]
      ring
    have h5 : ε' k * (ε' k * t) = t := by
      rw [← mul_assoc, show ε' k * ε' k = 1 from W''.sign_mul_self (.inl k), one_mul]
    rw [h4, hz₂' _ (by rw [h5]; exact h1) (by rw [h5]; linarith)] at h3
    have h6 := hinv (inv_mem_gaugeGroup hh)
      ((W''.toEnd (.inl k)).slice (gauge T'' g' v') (ε' k * t))
    simp only [inv_inv] at h6
    exact h6.symm.trans (congrArg (gaugeField he (N k).field h) h3.symm)

end FurtherProofs.MonopoleKnot
