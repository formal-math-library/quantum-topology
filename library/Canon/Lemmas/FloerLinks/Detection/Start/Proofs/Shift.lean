/-
Lemmas only: a parallel of the core of a tube is ambient isotopic to the core.
-/
import Canon.Knot.Ambient
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Radial
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Shifting the core of a tube

In a tube, translate each disc by `t • w₀` damped linearly to zero at a fixed radius beyond `‖w₀‖`.
The maps are homeomorphisms equal to the identity outside a compact part of the tube, so they give
an ambient isotopy from the core to the parallel at `w₀`.

## Main results

* `FloerLinks.Detection.continuous_extend_family`
* `FloerLinks.Detection.ambientIsotopic_core_parallel`
-/

noncomputable section

open Set Metric Function Topology

namespace FloerLinks.Detection

/-- The damped translation of a disc. -/
def shiftDisc (w₀ : ℂ) (t : ℝ) (w : ℂ) : ℂ :=
  w + (t * max 0 (1 - ‖w‖ / (2 * ‖w₀‖ + 1))) • w₀

/-- The damped translation is a translation by `t` times less than a contraction. -/
theorem exists_lipschitzWith_shift (w₀ : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ κ : NNReal, κ < 1 ∧
      LipschitzWith κ fun w : ℂ => (t * max 0 (1 - ‖w‖ / (2 * ‖w₀‖ + 1))) • w₀ := by
  have hR : 0 < 2 * ‖w₀‖ + 1 := by positivity
  refine ⟨(‖w₀‖ / (2 * ‖w₀‖ + 1)).toNNReal, ?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  · rw [Real.toNNReal_lt_one]
    exact (div_lt_one hR).2 (by linarith [norm_nonneg w₀])
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ht.1]
  have h₁ : |max 0 (1 - ‖a‖ / (2 * ‖w₀‖ + 1)) - max 0 (1 - ‖b‖ / (2 * ‖w₀‖ + 1))| ≤
      ‖a - b‖ / (2 * ‖w₀‖ + 1) := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hR, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le a b) hR.le
  calc t * |max 0 (1 - ‖a‖ / (2 * ‖w₀‖ + 1)) - max 0 (1 - ‖b‖ / (2 * ‖w₀‖ + 1))| * ‖w₀‖
      ≤ 1 * (‖a - b‖ / (2 * ‖w₀‖ + 1)) * ‖w₀‖ := by
        gcongr
        exact ht.2
    _ = _ := by rw [Real.coe_toNNReal _ (by positivity)]; ring

/-- The damped translation is a bijection of the disc's plane. -/
theorem bijective_shiftDisc (w₀ : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Bijective (shiftDisc w₀ t) := by
  obtain ⟨κ, hκ, hlip⟩ := exists_lipschitzWith_shift w₀ ht
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · by_contra hne
    have h' := hlip.dist_le_mul a b
    have hd : 0 < dist a b := dist_pos.2 hne
    have he : dist a b = dist ((t * max 0 (1 - ‖a‖ / (2 * ‖w₀‖ + 1))) • w₀)
        ((t * max 0 (1 - ‖b‖ / (2 * ‖w₀‖ + 1))) • w₀) := by
      simp only [shiftDisc] at h
      rw [dist_eq_norm, dist_eq_norm, ← norm_neg]
      congr 1
      linear_combination -h
    rw [← he] at h'
    have hκ' : (κ : ℝ) < 1 := by exact_mod_cast hκ
    nlinarith
  · have hc : ContractingWith κ fun w : ℂ =>
        y - (t * max 0 (1 - ‖w‖ / (2 * ‖w₀‖ + 1))) • w₀ :=
      ⟨hκ, LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_sub_left]; exact hlip.dist_le_mul a b⟩
    refine ⟨hc.fixedPoint _, ?_⟩
    have h := hc.fixedPoint_isFixedPt
    simp only [IsFixedPt] at h
    simp only [shiftDisc]
    linear_combination -h

/-- A continuous family of maps of the solid torus that are the identity outside a compact set,
extended by the identity from a tube, is continuous. -/
theorem continuous_extend_family {X : Type*} [TopologicalSpace X] [T2Space X] {T : Type*}
    [TopologicalSpace T] {Y : Type*} [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f)
        {D : Set Y}
    (hD : IsCompact D) {g : T → Y → Y} (hid : ∀ t, ∀ p ∉ D, g t p = p)
    (hg : Continuous fun q : T × Y => g q.1 q.2) :
    Continuous fun q : T × X => extend f (f ∘ g q.1) id q.2 := by
  have hfD : IsClosed (f '' D) := (hD.image hf.continuous).isClosed
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  by_cases hx : x ∈ range f
  · obtain ⟨p, rfl⟩ := hx
    refine ((IsOpenEmbedding.id.prodMap hf).continuousAt_iff (x := (t, p))).1 ?_
    have : (fun q : T × X => extend f (f ∘ g q.1) id q.2) ∘ Prod.map id f =
        fun q : T × Y => f (g q.1 q.2) :=
      funext fun q => hf.injective.extend_apply _ _ q.2
    rw [this]
    exact (hf.continuous.comp hg).continuousAt
  · have hev : ∀ᶠ q : T × X in 𝓝 (t, x), q.2 = extend f (f ∘ g q.1) id q.2 := by
      have hxD : x ∉ f '' D := fun h => hx (image_subset_range _ _ h)
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually (hfD.isOpen_compl.mem_nhds hxD)]
        with q hq
      by_cases h : q.2 ∈ range f
      · obtain ⟨p, hp⟩ := h
        rw [← hp, hf.injective.extend_apply, comp_apply, hid _ _ fun hpD => hq ⟨p, hpD, hp⟩]
      · rw [extend_apply' _ _ _ h, id]
    exact continuous_snd.continuousAt.congr hev

/-- **A parallel of the core of a tube is ambient isotopic to the core.** -/
theorem ambientIsotopic_core_parallel {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {f : Circle × ℂ → X} (hf : IsOpenEmbedding f) (w₀ : ℂ) :
    Knot.AmbientIsotopic (range fun z => f (z, 0)) (range fun z => f (z, w₀)) := by
  set g : ℝ → Circle × ℂ → Circle × ℂ := fun t p => (p.1, shiftDisc w₀ t p.2)
  set D : Set (Circle × ℂ) := univ ×ˢ closedBall 0 (2 * ‖w₀‖ + 1)
  have hD : IsCompact D := isCompact_univ.prod (isCompact_closedBall _ _)
  have hid : ∀ t, ∀ p ∉ D, g t p = p := fun t p hp => by
    have h : 2 * ‖w₀‖ + 1 < ‖p.2‖ := by simpa [D] using hp
    have h' : 1 - ‖p.2‖ / (2 * ‖w₀‖ + 1) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
    simp [g, shiftDisc, max_eq_left h']
  let H : ℝ → X → X := fun t => extend f (f ∘ g t) id
  have hin : ∀ t p, H t (f p) = f (g t p) := fun t p => hf.injective.extend_apply _ _ p
  have hout : ∀ t x, x ∉ range f → H t x = x := fun t x hx => extend_apply' _ _ _ hx
  have hgc : Continuous fun q : unitInterval × (Circle × ℂ) => g q.1 q.2 := by
    simp only [g, shiftDisc]
    fun_prop
  have hHc : Continuous fun q : unitInterval × X => H q.1 q.2 :=
    continuous_extend_family hf hD (fun _ => hid _) hgc
  have hbij : ∀ t : unitInterval, Bijective (H t) := fun t => by
    have hgb : Bijective (g t) := bijective_id.prodMap (bijective_shiftDisc w₀ t.2)
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ range f <;> by_cases hy : y ∈ range f
      · obtain ⟨p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hy
        rw [hin, hin] at h
        rw [hgb.1 (hf.injective h)]
      · obtain ⟨p, rfl⟩ := hx
        rw [hin, hout _ _ hy] at h
        exact absurd ⟨_, h⟩ hy
      · obtain ⟨q, rfl⟩ := hy
        rw [hin, hout _ _ hx] at h
        exact absurd ⟨_, h.symm⟩ hx
      · rwa [hout _ _ hx, hout _ _ hy] at h
    · by_cases hy : y ∈ range f
      · obtain ⟨p, rfl⟩ := hy
        obtain ⟨q, rfl⟩ := hgb.2 p
        exact ⟨f q, hin _ _⟩
      · exact ⟨y, hout _ _ hy⟩
  let h : unitInterval → X ≃ₜ X := fun t =>
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hbij t))
      (hHc.comp (Continuous.prodMk_right t))
  refine ⟨h, hHc, Homeomorph.ext fun x => ?_, ?_⟩
  · show H (0 : unitInterval) x = x
    by_cases hx : x ∈ range f
    · obtain ⟨p, rfl⟩ := hx
      rw [hin]
      simp [g, shiftDisc]
    · exact hout _ _ hx
  · show H (1 : unitInterval) '' _ = _
    rw [← range_comp]
    congr 1
    funext z
    simp only [comp_apply]
    rw [hin]
    simp [g, shiftDisc]

end FloerLinks.Detection
