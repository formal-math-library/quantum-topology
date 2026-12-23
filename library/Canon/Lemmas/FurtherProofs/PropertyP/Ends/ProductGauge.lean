/-
Bounded transforms of connections on product ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bounded transforms on product ends

A connection on a manifold with product ends, which a gauge transformation of the ends makes
bounded there, has a bounded transform: up to a factor which does not depend on the time the gauge
transformation is trivial on one slice, so it extends to the manifold.

## Main result

* `FurtherProofs.PropertyP.IsProductEnd.exists_mem_gaugeGroup_bounded`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Derivatives of functions on the slices** in the frame of the manifold. -/
theorem IsProductEnd.frameDeriv_comp_snd_symm (h : IsProductEnd G f e τ R j)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : N → F}
    (hv : ContMDiff J 𝓘(ℝ, F) ∞ v) {p : ℝ × N} (hp : 0 < p.1) (k : Fin 4) :
    frameDeriv e k (fun x => v (j.symm x).2) (j p) =
      ∑ i : Fin 3, R p.2 i.succ k • frameDeriv f i v p.2 := by
  have hpt := j.map_source (h.mem_source hp)
  have h1 : MDifferentiableAt I 𝓘(ℝ, F) (fun x => v (j.symm x).2) (j p) :=
    ((hv.comp contMDiff_snd).contMDiffAt.comp (j p)
      (h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds hpt))).mdifferentiableAt (by simp)
  have h2 : (fun p => v (j.symm (j p)).2) =ᶠ[𝓝 p] fun p => v p.2 := by
    filter_upwards [j.open_source.mem_nhds (h.mem_source hp)] with p' hp'
    rw [j.left_inv hp']
  have h3 : frameDeriv (turnedFrame f R) k (fun p => v (j.symm (j p)).2) p =
      frameDeriv (turnedFrame f R) k (fun p => v p.2) p := by
    unfold frameDeriv
    rw [h2.mfderiv_eq]
    rfl
  have h4 : frameDeriv (turnedFrame f R) k (fun p => v p.2) p =
      ∑ i, R p.2 i k • frameDeriv (cylinderFrame f) i (fun p => v p.2) p := by
    unfold frameDeriv turnedFrame
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [← h.frameDeriv_comp hp h1 k, h3, h4, Fin.sum_univ_succ]
  simp only [frameDeriv_cylinderFrame_comp_snd hv, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
    smul_zero, zero_add]

/-- Functions on the slices have bounded derivatives on the end. -/
theorem IsProductEnd.exists_norm_frameDeriv_le [CompactSpace N] [IsManifold J ∞ N]
    [FiniteDimensional ℝ E'] (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : N → F}
    (hv : ContMDiff J 𝓘(ℝ, F) ∞ v) :
    ∃ K : ℝ, ∀ p : ℝ × N, 0 < p.1 → ∀ k,
      ‖frameDeriv e k (fun x => v (j.symm x).2) (j p)‖ ≤ K := by
  have hD : ∀ k, Continuous fun y => ∑ i : Fin 3, R y i.succ k • frameDeriv f i v y := fun k =>
    continuous_finsetSum _ fun i _ => (h.contMDiff_turn i.succ k).continuous.smul
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf i).continuous hv (by simp))
  choose K hK using fun k => isCompact_univ.exists_bound_of_continuousOn (hD k).continuousOn
  refine ⟨∑ k, |K k|, fun p hp k => ?_⟩
  rw [h.frameDeriv_comp_snd_symm hv hp]
  exact (hK k p.2 (mem_univ _)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))

/-- **Transforms by products** with functions on the slices. -/
theorem IsProductEnd.gaugeTransform_eq_add (h : IsProductEnd G f e τ R j) {A : Fin 4 → M → ℍ[ℝ]}
    {g w : M → ℍ[ℝ]} {v : N → ℍ[ℝ]} (hv : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ v) {x : M} (hx : 0 < τ x)
    (hg : g =ᶠ[𝓝 x] fun z => w z * v (j.symm z).2) (hw : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w x)
    (hw0 : w x ≠ 0) (i : Fin 4) : gaugeTransform e g A i x =
      (v (j.symm x).2)⁻¹ * gaugeTransform e w A i x * v (j.symm x).2 + (v (j.symm x).2)⁻¹ *
        ∑ l : Fin 3, R (j.symm x).2 l.succ i • frameDeriv f l v (j.symm x).2 := by
  obtain ⟨y, hy⟩ := h.exists_eq hx
  have hy' : j.symm x = (τ x, y) := by
    conv_lhs => rw [← hy, j.left_inv (h.mem_source (p := (τ x, y)) hx)]
  set v' : M → ℍ[ℝ] := fun z => v (j.symm z).2
  have hv's : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v' x := (hv.contMDiffAt.comp x
    (contMDiffAt_snd.comp x (h.contMDiffOn_symm.contMDiffAt
      (j.open_target.mem_nhds (h.target_eq.superset hx))))).mdifferentiableAt (by simp)
  have h1 := h.frameDeriv_comp_snd_symm hv (p := (τ x, y)) hx i
  rw [hy] at h1
  have hd : frameDeriv e i g x = w x * frameDeriv e i v' x + frameDeriv e i w x * v' x := by
    rw [← frameDeriv_fun_mul e i hw hv's]
    unfold frameDeriv
    rw [hg.mfderiv_eq]
    rfl
  have h2 : (w x)⁻¹ * (w x * frameDeriv e i v' x) = frameDeriv e i v' x := by
    rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  rw [gaugeTransform, hd, hg.self_of_nhds, gaugeTransform, mul_inv_rev, hy', ← h1]
  have h3 : v' x = v y := congrArg (fun p => v p.2) hy'
  rw [← h3]
  simp only [mul_add, add_mul, mul_assoc, h2]
  abel

/-- A time which stops at `c`. -/
private def delayedTime (c s : ℝ) : ℝ := c + (s - c) * Real.smoothTransition (s - c)

private theorem contDiff_delayedTime (c : ℝ) : ContDiff ℝ ∞ (delayedTime c) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

private theorem delayedTime_of_le {c s : ℝ} (h : s ≤ c) : delayedTime c s = c := by
  rw [delayedTime, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

private theorem delayedTime_of_ge {c s : ℝ} (h : c + 1 ≤ s) : delayedTime c s = s := by
  rw [delayedTime, Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

private theorem le_delayedTime (c s : ℝ) : c ≤ delayedTime c s := by
  rcases le_total s c with h | h
  · exact (delayedTime_of_le h).ge
  · exact le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.2 h) (Real.smoothTransition.nonneg _))

/-- **Gauge transformations of the ends extend** to the manifold, up to a factor which does not
depend on the time. -/
theorem IsProductEnd.exists_mem_gaugeGroup_eq_mul [IsManifold J ∞ N]
    (h : IsProductEnd G f e τ R j) (hq : ∀ g, q g ≠ 0) (hτ : Continuous τ) {w : M → ℍ[ℝ]}
    (hw : IsTwisted q w) {c : ℝ} (hc : 0 < c)
    (hwc : ∀ x, c ≤ τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1) :
    ∃ v ∈ gaugeGroup J q, ∃ g ∈ gaugeGroup I q, (∀ x, τ x ≤ c → g x = 1) ∧
      ∀ x, c + 1 ≤ τ x → g x = w x * v (j.symm x).2 := by
  have hj : ∀ {s y}, c ≤ s → c ≤ τ (j (s, y)) := fun {s y} hs => by
    rwa [h.height _ (hc.trans_le hs)]
  -- the gauge transformation on one slice
  set v : N → ℍ[ℝ] := fun y => w (j (c, y)) with hv
  have hvg : v ∈ gaugeGroup J q := by
    refine ⟨fun y => (hwc _ (hj le_rfl)).1.comp y ((h.contMDiffAt (p := (c, y)) hc).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)), fun y => (hwc _ (hj le_rfl)).2, fun g y => ?_⟩
    rw [hv]
    simp only [h.smul g c y hc, hw g]
    rw [mul_assoc, inv_mul_cancel₀ (hq g), mul_one]
  have hsymm : ∀ {x}, 0 < τ x → ∃ y, x = j (τ x, y) ∧ j.symm x = (τ x, y) := fun {x} hx => by
    obtain ⟨y, hy⟩ := h.exists_eq hx
    refine ⟨y, hy.symm, ?_⟩
    conv_lhs => rw [← hy, j.left_inv (h.mem_source (p := (τ x, y)) hx)]
  set g : M → ℍ[ℝ] := fun x => if 0 < τ x then
    w (j (delayedTime c (j.symm x).1, (j.symm x).2)) * (v (j.symm x).2)⁻¹ else 1 with hg
  have hgpos : ∀ {y s}, 0 < s → g (j (s, y)) = w (j (delayedTime c s, y)) * (v y)⁻¹ :=
    fun {y s} hs => by
      rw [hg]
      simp only [h.height (s, y) hs, if_pos hs, j.left_inv (h.mem_source (p := (s, y)) hs)]
  have hv0 : ∀ y, v y ≠ 0 := ne_zero_of_mem_gaugeGroup hvg
  have hg1 : ∀ x, τ x ≤ c → g x = 1 := fun x hx => by
    by_cases h0 : 0 < τ x
    · obtain ⟨y, hy, -⟩ := hsymm h0
      rw [hy, hgpos h0, delayedTime_of_le hx]
      exact mul_inv_cancel₀ (hv0 y)
    · rw [hg]
      exact if_neg h0
  have hgs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g := fun x => by
    rcases lt_or_ge (τ x) c with hx | hx
    · refine contMDiffAt_const (c := (1 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds hx] with z hz using hg1 z hz.le
    · have hx0 : 0 < τ x := hc.trans_le hx
      obtain ⟨y, -, hy⟩ := hsymm hx0
      have h1 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ j.symm x :=
        h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds (by rw [h.target_eq]; exact hx0))
      have h2 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞
          (fun z => (delayedTime c (j.symm z).1, (j.symm z).2)) x :=
        ((contDiff_delayedTime c).contMDiff.contMDiffAt.comp x
          (contMDiffAt_fst.comp x h1)).prodMk (contMDiffAt_snd.comp x h1)
      have h3 : 0 < delayedTime c (j.symm x).1 := hc.trans_le (le_delayedTime c _)
      refine ContMDiffAt.congr_of_eventuallyEq (f := fun z =>
        w (j (delayedTime c (j.symm z).1, (j.symm z).2)) * (v (j.symm z).2)⁻¹)
        (contDiff_mul.contMDiff.contMDiffAt.comp x (ContMDiffAt.prodMk_space
          ((hwc _ (hj (le_delayedTime c _))).1.comp x ((h.contMDiffAt h3).comp x h2))
          ((inv_mem_gaugeGroup hvg).1.contMDiffAt.comp x (contMDiffAt_snd.comp x h1)))) ?_
      filter_upwards [(isOpen_lt continuous_const hτ).mem_nhds hx0] with z hz
      rw [hg]
      exact if_pos hz
  refine ⟨fun y => (v y)⁻¹, inv_mem_gaugeGroup hvg, g, ⟨hgs, fun x => ?_, fun a x => ?_⟩, hg1,
    fun x hx => ?_⟩
  · rcases le_or_gt (τ x) c with hx | hx
    · rw [hg1 x hx, norm_one]
    · obtain ⟨y, hy, -⟩ := hsymm (hc.trans hx)
      rw [hy, hgpos (hc.trans hx), norm_mul, norm_inv, hvg.2.1,
        (hwc _ (hj (le_delayedTime c _))).2, inv_one, mul_one]
  · have hpos : ∀ (b : G) (z : M), 0 < τ z → 0 < τ (b • z) := fun b z hz => by
      obtain ⟨y, hy, -⟩ := hsymm hz
      rw [hy, ← h.smul b _ y hz, h.height _ hz]
      exact hz
    by_cases hx : 0 < τ x
    · obtain ⟨y, hy, -⟩ := hsymm hx
      have h1 : v (a • y) = q a * v y * (q a)⁻¹ := by
        rw [← hvg.2.2, mul_assoc, mul_inv_cancel₀ (hq a), mul_one]
      have h2 := h.smul a (delayedTime c (τ x)) y (hc.trans_le (le_delayedTime c _))
      rw [hy, ← h.smul a _ y hx, hgpos hx, hgpos hx, h2, hw, h1, mul_inv_rev, mul_inv_rev, inv_inv]
      simp only [mul_assoc, inv_mul_cancel₀ (hq a), mul_one]
      rw [← mul_assoc (q a)⁻¹ (q a), inv_mul_cancel₀ (hq a), one_mul]
    · have hx' : ¬0 < τ (a • x) := fun h1 => hx (by simpa using hpos a⁻¹ _ h1)
      rw [hg1 x ((not_lt.1 hx).trans hc.le), hg1 _ ((not_lt.1 hx').trans hc.le), one_mul, mul_one]
  · obtain ⟨y, hy, hy'⟩ := hsymm (show 0 < τ x by linarith)
    rw [hy']
    conv_lhs => rw [hy, hgpos (by linarith), delayedTime_of_ge hx, ← hy]

/-- **Bounded transforms.**  A connection with a bounded transform on the ends has one by a gauge
transformation of the whole manifold. -/
theorem IsProductEnd.exists_mem_gaugeGroup_bounded [CompactSpace N] [IsManifold J ∞ N]
    [FiniteDimensional ℝ E'] [IsManifold I ∞ M] (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q) (hτ : Continuous τ)
    {A : Fin 4 → M → ℍ[ℝ]} {w : M → ℍ[ℝ]} (hw : IsTwisted q w) {t C : ℝ}
    (hwt : ∀ x, t < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 ∧
      ∀ i, ‖gaugeTransform e w A i x‖ ≤ C) :
    ∃ g ∈ gaugeGroup I q, (∀ x, τ x ≤ 0 → g x = 1) ∧
      ∃ K r : ℝ, ∀ i x, r < τ x → ‖gaugeTransform e g A i x‖ ≤ K := by
  have hc0 : 0 < max t 0 + 1 := by positivity
  have hct : t < max t 0 + 1 := (le_max_left t 0).trans_lt (lt_add_one _)
  obtain ⟨v, hv, g, hg, hg1, hgw⟩ := h.exists_mem_gaugeGroup_eq_mul ht.ne_zero hτ hw hc0
    fun x hx => (hwt x (hct.trans_le hx)).imp_right And.left
  obtain ⟨K, hK⟩ := h.exists_norm_frameDeriv_le hf hv.1
  refine ⟨g, hg, fun x hx => hg1 x (hx.trans hc0.le), C + K, max t 0 + 2, fun i x hx => ?_⟩
  obtain ⟨hw1, hw2, hw3⟩ := hwt x (by linarith)
  have hx0 : 0 < τ x := by linarith
  obtain ⟨y, hy⟩ := h.exists_eq hx0
  have h1 := hK (τ x, y) hx0 i
  rw [h.frameDeriv_comp_snd_symm hv.1 (p := (τ x, y)) hx0 i] at h1
  rw [h.gaugeTransform_eq_add hv.1 hx0 (by
    filter_upwards [(isOpen_lt continuous_const hτ).mem_nhds hx] with z hz
      using hgw z (by linarith [show max t 0 + 2 < τ z from hz])) (hw1.mdifferentiableAt (by simp))
    (norm_ne_zero_iff.1 (by simp [hw2])) i]
  have hy' : j.symm x = (τ x, y) := by
    conv_lhs => rw [← hy, j.left_inv (h.mem_source (p := (τ x, y)) hx0)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_inv, hv.2.1, inv_one, one_mul, mul_one]
    exact hw3 i
  · rw [norm_mul, norm_inv, hv.2.1, inv_one, one_mul, hy']
    exact h1

end FurtherProofs.PropertyP
