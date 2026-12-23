/-
Forms which tend exponentially to a form on the slices of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceConnection

/-!
# Exponential limits on product ends

## Main definitions

* `FurtherProofs.PropertyP.HasExpLimit τ R j A β`: on the end the form `A` tends exponentially to
  the form `β` on the slices.

## Main results

* `FurtherProofs.PropertyP.HasExpLimit.memLp`: the distance from the limit is in `L²` and `L⁴`.
* `FurtherProofs.PropertyP.IsProductEnd.exists_hasExpLimit`: gauge transformations of the end
  extend to the manifold, up to a gauge transformation of the slices.
* `FurtherProofs.PropertyP.HasExpLimit.gaugeTransform`: limits of transforms.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- On the end the form `A` tends exponentially to the form `β` on the slices. -/
def HasExpLimit {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (τ : M → ℝ)
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M)
    (A : Fin 4 → M → ℍ[ℝ]) (β : Fin 3 → N → ℍ[ℝ]) : Prop :=
  ∃ δ > 0, ∃ K : ℝ, ∀ x, 1 ≤ τ x → ∀ i,
    ‖A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2‖ ≤ K * Real.exp (-δ * τ x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]}

omit [CompactSpace N] in
theorem HasExpLimit.hasFormLimit (h : HasExpLimit τ R j A β) : HasFormLimit τ R j A β := by
  obtain ⟨δ, hδ, K, hK⟩ := h
  intro ε hε
  have h1 : Tendsto (fun t => K * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul K
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
  exact ⟨max T 1, fun x hx i => (hK x ((le_max_right _ _).trans hx.le) i).trans
    (hT _ ((le_max_left _ _).trans hx.le))⟩

/-- It is enough to have the bound on late slices. -/
theorem IsProductEnd.hasExpLimit (h : IsProductEnd G f e τ R j) (hA : ∀ i, Continuous (A i))
    (hβ : ∀ i, Continuous (β i)) {δ K T : ℝ} (hδ : 0 < δ) (hK : ∀ x, T ≤ τ x → ∀ i,
      ‖A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2‖ ≤
        K * Real.exp (-δ * τ x)) : HasExpLimit τ R j A β := by
  have h1 : ∀ p ∈ Icc 1 T ×ˢ (univ : Set N), 0 < p.1 := fun p hp => one_pos.trans_le hp.1.1
  have h2 : ContinuousOn (fun p i => A i (j p) - ∑ l : Fin 3, R p.2 l.succ i • β l p.2)
      (Icc 1 T ×ˢ univ) := by
    refine continuousOn_pi.2 fun i => ((hA i).comp_continuousOn
      (j.continuousOn.mono fun p hp => h.mem_source (h1 p hp))).sub (Continuous.continuousOn ?_)
    exact continuous_finsetSum _ fun l _ =>
      ((h.contMDiff_turn _ _).continuous.comp continuous_snd).smul ((hβ l).comp continuous_snd)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn h2
  refine ⟨δ, hδ, max K (max C 0 * Real.exp (δ * T)), fun x hx i => ?_⟩
  rcases le_or_gt T (τ x) with h3 | h3
  · exact (hK x h3 i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  obtain ⟨y, hy⟩ := h.exists_eq (one_pos.trans_le hx)
  have h4 := (norm_le_pi_norm _ i).trans (hC (τ x, y) ⟨⟨hx, h3.le⟩, mem_univ _⟩)
  have hy' : j.symm x = (τ x, y) := by
    conv_lhs => rw [← hy, j.left_inv (h.mem_source (p := (τ x, y)) (one_pos.trans_le hx))]
  rw [hy] at h4
  rw [hy']
  refine (h4.trans (le_max_left _ 0)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  rw [mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp (by nlinarith))

section Gauge

variable [IsManifold J ∞ N]

omit [CompactSpace N] [IsManifold J ∞ N] in
/-- **Transforms by products** with gauge transformations of the slices are as far from the
transform of the limit. -/
theorem IsProductEnd.norm_gaugeTransform_sub (h : IsProductEnd G f e τ R j) {g w : M → ℍ[ℝ]}
    {v : N → ℍ[ℝ]} (hv : v ∈ gaugeGroup J q) {x : M} (hx : 0 < τ x)
    (hg : g =ᶠ[𝓝 x] fun z => w z * v (j.symm z).2) (hw : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w x)
    (hw0 : w x ≠ 0) (i : Fin 4) :
    ‖gaugeTransform e g A i x -
        ∑ l : Fin 3, R (j.symm x).2 l.succ i • gaugeTransform f v β l (j.symm x).2‖ =
      ‖gaugeTransform e w A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2‖ := by
  rw [h.gaugeTransform_eq_add hv.1 hx hg hw hw0]
  set y := (j.symm x).2
  have h1 : (v y)⁻¹ * gaugeTransform e w A i x * v y + (v y)⁻¹ * ∑ l : Fin 3,
      R y l.succ i • frameDeriv f l v y - ∑ l : Fin 3, R y l.succ i • gaugeTransform f v β l y =
        (v y)⁻¹ * (gaugeTransform e w A i x - ∑ l : Fin 3, R y l.succ i • β l y) * v y := by
    simp only [gaugeTransform, smul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, sub_mul,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    abel
  rw [h1, norm_mul, norm_mul, norm_inv, hv.2.1, inv_one, one_mul, mul_one]

/-- **Gauge transformations of the end** extend to the manifold, up to a gauge transformation of the
slices. -/
theorem IsProductEnd.exists_hasExpLimit [IsManifold I ∞ M] [BoundarylessManifold I M]
    [BoundarylessManifold J N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (h : IsProductEnd G f e τ R j) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q) (ht' : IsTwist f q) (hτ : Continuous τ)
    (hA : IsConnection I q A) (hβ : IsConnection J q β) {w : M → ℍ[ℝ]} (hw : IsTwisted q w)
    {c : ℝ} (hc : 0 < c) (hwc : ∀ x, c ≤ τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1)
    {δ K : ℝ} (hδ : 0 < δ)
    (hK : ∀ x, c ≤ τ x → ∀ i, ‖gaugeTransform e w A i x -
      ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2‖ ≤ K * Real.exp (-δ * τ x)) :
    ∃ v ∈ gaugeGroup J q, ∃ g ∈ gaugeGroup I q, (∀ x, τ x ≤ c → g x = 1) ∧
      HasExpLimit τ R j (gaugeTransform e g A) (gaugeTransform f v β) := by
  obtain ⟨v, hv, g, hg, hg1, hgw⟩ := h.exists_mem_gaugeGroup_eq_mul ht.ne_zero hτ hw hc hwc
  refine ⟨v, hv, g, hg, hg1, h.hasExpLimit (K := K) (T := c + 2)
    (fun i => (hA.gaugeTransform ht he hg i).1.continuous)
    (fun i => (hβ.gaugeTransform ht' hf hv i).1.continuous) hδ fun x hx i => ?_⟩
  obtain ⟨hw1, hw2⟩ := hwc x (by linarith)
  rw [h.norm_gaugeTransform_sub hv (by linarith) (by
    filter_upwards [(isOpen_lt continuous_const hτ).mem_nhds (show c + 1 < τ x by linarith)]
      with z hz using hgw z (le_of_lt hz)) (hw1.mdifferentiableAt (by simp))
    (norm_ne_zero_iff.1 (by simp [hw2]))]
  exact hK x (by linarith) i

omit [CompactSpace N] [IsManifold J ∞ N] in
/-- **Transforms which do not depend on the time** are as far from the transform of the limit. -/
theorem IsProductEnd.norm_gaugeTransform_sub_of_eq (h : IsProductEnd G f e τ R j)
    (hτ : Continuous τ) {u : M → ℍ[ℝ]} {v : N → ℍ[ℝ]} (hv : v ∈ gaugeGroup J q)
    (huv : ∀ t y, 1 ≤ t → u (j (t, y)) = v y) {x : M} (hx : 1 < τ x) (i : Fin 4) :
    ‖gaugeTransform e u A i x -
        ∑ l : Fin 3, R (j.symm x).2 l.succ i • gaugeTransform f v β l (j.symm x).2‖ =
      ‖A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2‖ := by
  rw [h.norm_gaugeTransform_sub (w := 1) hv (one_pos.trans hx) (by
    filter_upwards [(isOpen_lt continuous_const hτ).mem_nhds hx] with z hz
    have hz' : 1 < τ z := hz
    obtain ⟨y, hy⟩ := h.exists_eq (one_pos.trans hz')
    rw [Pi.one_apply, one_mul, ← hy, huv _ y hz'.le,
      j.left_inv (h.mem_source (p := (τ z, y)) (one_pos.trans hz'))]) mdifferentiableAt_const
    one_ne_zero, gaugeTransform_one]

/-- **Limits of transforms** by a gauge transformation which does not depend on the time. -/
theorem HasExpLimit.gaugeTransform [IsManifold I ∞ M] [BoundarylessManifold I M]
    [BoundarylessManifold J N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hlim : HasExpLimit τ R j A β) (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hτ : Continuous τ) (hA : IsConnection I q A) (hβ : IsConnection J q β)
    {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) {v : N → ℍ[ℝ]} (hv : v ∈ gaugeGroup J q)
    (huv : ∀ t y, 1 ≤ t → u (j (t, y)) = v y) :
    HasExpLimit τ R j (gaugeTransform e u A) (gaugeTransform f v β) := by
  obtain ⟨δ, hδ, K, hK⟩ := hlim
  refine h.hasExpLimit (K := K) (T := 2) (fun i => (hA.gaugeTransform ht he hu i).1.continuous)
    (fun i => (hβ.gaugeTransform ht' hf hv i).1.continuous) hδ fun x hx i => ?_
  rw [h.norm_gaugeTransform_sub_of_eq hτ hv huv (by linarith)]
  exact hK x (by linarith) i

end Gauge

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N]

/-- The distance from the limit is in `L²` and `L⁴`. -/
theorem HasExpLimit.memLp (hlim : HasExpLimit τ R j A β) (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (hτ : Continuous τ)
    (hA : ∀ i, Continuous (A i)) (hβ : ∀ i, Continuous (β i)) {p : ℝ≥0∞}
    (hp : p ∈ ({2, 4} : Set ℝ≥0∞)) (i : Fin 4) :
    MemLp (fun x => A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2) p
      ((frameVolume e).restrict {x | 1 ≤ τ x}) := by
  obtain ⟨δ, hδ, K, hK⟩ := hlim
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_le_of_exp hf he hτ.measurable hδ
  have hm : MeasurableSet {x | 1 ≤ τ x} := measurableSet_le measurable_const hτ.measurable
  refine ⟨ContinuousOn.aestronglyMeasurable ((hA i).continuousOn.sub ?_) hm, (hC _ (Ici 1) |K| 0 0
    measurableSet_Ici (Ici_subset_Ioi.2 one_pos) (abs_nonneg _) (fun x hx => ?_) p hp).trans_lt
      ENNReal.ofReal_lt_top⟩
  · have h1 : ContinuousOn (fun x => (j.symm x).2) {x | 1 ≤ τ x} :=
      continuous_snd.comp_continuousOn (j.continuousOn_symm.mono fun x hx =>
        h.target_eq.superset (show 0 < τ x from one_pos.trans_le hx))
    exact (continuous_finsetSum _ fun l _ => (h.contMDiff_turn _ _).continuous.smul
      (hβ l)).comp_continuousOn h1
  · have hx0 : (1 : ℝ) ≤ τ x := hx
    refine (hK x hx i).trans ?_
    rw [sub_zero, abs_of_pos (one_pos.trans_le hx0)]
    have h2 := Real.exp_pos (-δ * τ x)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) h2.le, mul_nonneg (abs_nonneg K) h2.le]

end FurtherProofs.PropertyP
