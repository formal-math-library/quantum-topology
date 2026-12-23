/-
Flattening a link of the solid torus near the whole heights.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.FlatHeight
import Canon.Lemmas.FurtherTheory.TangleClosure.SeamParameter
import Canon.Lemmas.FurtherTheory.TangleClosure.TubeFamily

/-!
# Flattened links

If the height along the components of a link of the solid torus is affine near the whole heights,
the points of the link near a whole height form graphs over the height.  Composing these graphs
with a flattening of the height is an isotopy.

## Main results

* `FurtherTheory.TangleClosure.IsTube.exists_period`: the height changes by a constant over a
  period.
* `FurtherTheory.TangleClosure.IsTube.exists_flattened`: the flattened link.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi.Seam

variable {m : ℕ} {e : Fin m → ℝ → ℂ × ℝ}

namespace IsTube

variable (he : IsTube e)
include he

/-- The height changes by a constant whole number over a period. -/
theorem exists_period (j : Fin m) :
    ∃ k : ℤ, ∀ t, e j (t + 2 * Real.pi) = ((e j t).1, (e j t).2 + k) := by
  choose k hk using he.period j
  have hc : Continuous k := by
    refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
    have : (Int.cast ∘ k : ℝ → ℝ) = fun t => (e j (t + 2 * Real.pi)).2 - (e j t).2 :=
      funext fun t => by simp [hk]
    rw [this]
    have hce := (he.contDiff j).continuous.snd
    exact (hce.comp (continuous_id.add continuous_const)).sub hce
  exact ⟨k 0, fun t => by rw [hk, PreconnectedSpace.constant inferInstance hc]⟩

/-- The height is a smooth function of the parameter. -/
theorem contDiff_height (j : Fin m) : ContDiff ℝ ∞ fun t => (e j t).2 := (he.contDiff j).snd

/-- **The flattened link.**  Near the whole heights the components, graphs over the height there,
are composed with the flattening. -/
theorem exists_flattened {δ₁ : ℝ} (hδ₁ : δ₁ ≤ 1 / 2) {a : Fin m → ℝ} (ha : ∀ j, 0 < a j)
    (habs : ∀ j t (k : ℤ), |(e j t).2 - k| < δ₁ → |deriv (fun s => (e j s).2) t| = a j)
    {δ : ℝ} {θ : ℝ → ℝ} (hθ : IsFlattening δ θ) (hδ : δ < δ₁) :
    ∃ κ : Fin m → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (κ j)) ∧
      (∀ j t, κ j (t + 2 * Real.pi) = κ j t + 2 * Real.pi) ∧
      (∀ j t, (e j (κ j t)).2 = θ (e j t).2) ∧
      (∀ j t, (∀ k : ℤ, (e j t).2 ≠ k) → 0 < deriv (κ j) t) ∧
      IsTube (fun j t => ((e j (κ j t)).1, (e j t).2)) ∧
      ∀ L M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m, IsTubeLift L e →
        IsTubeLift M (fun j t => ((e j (κ j t)).1, (e j t).2)) → L.AnnularIsotopic M := by
  set h : Fin m → ℝ → ℝ := fun j t => (e j t).2 with hh
  have hs : ∀ j, ContDiff ℝ ∞ (h j) := he.contDiff_height
  have hds : ∀ j, ContDiff ℝ ∞ (deriv (h j)) := fun j => (contDiff_infty_iff_deriv.1 (hs j)).2
  choose K hK using he.exists_period
  have hper : ∀ j t, h j (t + 2 * Real.pi) = h j t + K j := fun j t => by simp only [hh, hK]
  have hdper : ∀ j, Function.Periodic (deriv (h j)) (2 * Real.pi) := fun j t => by
    rw [← deriv_comp_add_const, show (fun x => h j (x + 2 * Real.pi)) = fun x => h j x + K j from
      funext (hper j), deriv_add_const]
  -- the change of parameter at the time `s`
  set x : ℝ → Fin m → ℝ → ℝ := fun s j t =>
    s * (θ (h j t) - h j t) * deriv (h j) t / a j ^ 2 with hx
  have hid : ∀ j t, (∀ k : ℤ, δ₁ ≤ |h j t - k|) → θ (h j t) = h j t := fun j t ht =>
    hθ.eq_self _ fun k => hδ.le.trans (ht k)
  have hzone : ∀ (k : ℤ) y, y ∈ Ioo (k - δ₁ : ℝ) (k + δ₁) → θ y ∈ Ioo (k - δ₁ : ℝ) (k + δ₁) := by
    intro k y hy
    have hend : ∀ s : ℝ, |s| = δ₁ → θ (k + s) = k + s := fun s hs' => by
      refine hθ.eq_self _ fun l => ?_
      rcases eq_or_ne k l with rfl | hkl
      · rw [add_sub_cancel_left, hs']
        exact hδ.le
      · have h1 : (1 : ℝ) ≤ |((k - l : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hkl)
        have h2 : |((k - l : ℤ) : ℝ)| ≤ |(k : ℝ) + s - l| + |s| := by
          have := abs_sub_abs_le_abs_sub ((k - l : ℤ) : ℝ) (-s)
          rw [abs_neg] at this
          push_cast at this ⊢
          rw [show (k : ℝ) + s - l = k - l - -s by ring]
          linarith
        rw [hs'] at h2
        linarith
    have h0 : 0 ≤ δ₁ := by linarith [hy.1, hy.2]
    have h1 := hθ.strictMono hy.1
    have h2 := hθ.strictMono hy.2
    rw [sub_eq_add_neg, hend _ (by rw [abs_neg, abs_of_nonneg h0]), ← sub_eq_add_neg] at h1
    rw [hend _ (abs_of_nonneg h0)] at h2
    exact ⟨h1, h2⟩
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j t, h j (t + x s j t) = h j t + s * (θ (h j t) - h j t) ∧
      deriv (h j) (t + x s j t) = deriv (h j) t := by
    intro s hs1 j t
    by_cases hk : ∃ k : ℤ, |h j t - k| < δ₁
    · obtain ⟨k, hk⟩ := hk
      have hmem : h j t ∈ Ioo (k - δ₁ : ℝ) (k + δ₁) := by
        obtain ⟨h1, h2⟩ := abs_lt.1 hk
        exact ⟨by linarith, by linarith⟩
      have hab : ∀ t', h j t' ∈ Ioo (k - δ₁ : ℝ) (k + δ₁) → |deriv (h j) t'| = a j := fun t' ht' =>
        habs j t' k (abs_lt.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
      have hsq : deriv (h j) t ^ 2 = a j ^ 2 := by rw [← sq_abs, hab t hmem]
      have hxe : h j t + x s j t * deriv (h j) t = h j t + s * (θ (h j t) - h j t) := by
        have := (ha j).ne'
        simp only [hx]
        field_simp
        rw [hsq]
        ring
      have hmem' : h j t + x s j t * deriv (h j) t ∈ Ioo (k - δ₁ : ℝ) (k + δ₁) := by
        rw [hxe]
        have := (convex_Ioo (k - δ₁ : ℝ) (k + δ₁)) hmem (hzone k _ hmem) (sub_nonneg.2 hs1.2)
          hs1.1 (sub_add_cancel 1 s)
        simp only [smul_eq_mul] at this
        convert this using 1
        ring
      have := eq_affine_of_abs_deriv (hs j) (ha j) hab hmem hmem'
      exact ⟨this.1.trans hxe, this.2⟩
    · simp only [not_exists, not_lt] at hk
      have h0 : x s j t = 0 := by simp [hx, hid j t hk]
      rw [h0, add_zero, hid j t hk, sub_self, mul_zero, add_zero]
      exact ⟨rfl, rfl⟩
  have hxper : ∀ s j t, x s j (t + 2 * Real.pi) = x s j t := fun s j t => by
    simp only [hx, hper, hθ.add_int, hdper j t, add_sub_add_right_eq_sub]
  have hxs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => x p.1 j p.2 := fun j =>
    ((contDiff_fst.mul (((hθ.contDiff.comp (hs j)).sub (hs j)).comp contDiff_snd)).mul
      ((hds j).comp contDiff_snd)).div_const _
  have hxs' : ∀ s j, ContDiff ℝ ∞ (x s j) := fun s j =>
    (hxs j).comp (f := fun t : ℝ => (s, t)) (contDiff_const.prodMk contDiff_id)
  -- where the slope vanishes nothing moves
  have hstill : ∀ j t, (∀ k : ℤ, δ₁ ≤ |h j t - k|) → ∀ᶠ t' in 𝓝 t, ∀ s, x s j t' = 0 := by
    intro j t ht
    have hc : Continuous fun t' => |h j t' - h j t| :=
      ((hs j).continuous.sub continuous_const).abs
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show |h j t - h j t| < δ₁ - δ by
      rw [sub_self, abs_zero]; linarith))] with t' ht' s
    have : θ (h j t') = h j t' := hθ.eq_self _ fun k => by
      have h1 := abs_sub_abs_le_abs_sub (h j t - k) (h j t - h j t')
      rw [sub_sub_sub_cancel_left, abs_sub_comm (h j t) (h j t')] at h1
      linarith [ht k]
    simp [hx, this]
  have hslope : ∀ j t, deriv (h j) t = 0 → ∀ k : ℤ, δ₁ ≤ |h j t - k| := fun j t h0 k => by
    by_contra hk
    have := habs j t k (not_le.1 hk)
    rw [show deriv (fun s => (e j s).2) t = deriv (h j) t from rfl, h0, abs_zero] at this
    exact (ha j).ne this
  have htube : ∀ s ∈ Icc (0 : ℝ) 1, IsTube fun j t => ((e j (t + x s j t)).1, (e j t).2) := by
    intro s hs1
    have hcd : ∀ j, ContDiff ℝ ∞ fun t => (e j (t + x s j t)).1 := fun j =>
      ((he.contDiff j).comp (contDiff_id.add (hxs' s j))).fst
    refine ⟨fun j => (hcd j).prodMk (hs j), fun j t => he.norm_lt j _, fun j t => ⟨K j, ?_⟩,
      fun j t h0 => ?_, fun i j t t' k hk => ?_⟩
    · rw [hxper, add_right_comm, hK, hK]
    · have hd : HasDerivAt (fun t => ((e j (t + x s j t)).1, (e j t).2))
          (deriv (fun t => (e j (t + x s j t)).1) t, deriv (h j) t) t :=
        ((hcd j).differentiable (by simp) t).hasDerivAt.prodMk
          ((hs j).differentiable (by simp) t).hasDerivAt
      rw [hd.deriv] at h0
      have h1 : deriv (h j) t = 0 := congrArg Prod.snd h0
      refine he.deriv_ne_zero j t ?_
      have hev : (fun t => ((e j (t + x s j t)).1, (e j t).2)) =ᶠ[𝓝 t] e j := by
        filter_upwards [hstill j t (hslope j t h1)] with t' ht'
        rw [ht', add_zero]
      rw [← hev.deriv_eq, hd.deriv, h0]
    · have hz : (e i (t + x s i t)).1 = (e j (t' + x s j t')).1 := (Prod.mk.inj hk).1
      have hy : h i t = h j t' + k := (Prod.mk.inj hk).2
      obtain ⟨h1, h2⟩ := key s hs1 i t
      obtain ⟨h3, h4⟩ := key s hs1 j t'
      have hmove : θ (h i t) - h i t = θ (h j t') - h j t' := by
        rw [hy, hθ.add_int, add_sub_add_right_eq_sub]
      have hy' : h i (t + x s i t) = h j (t' + x s j t') + k := by
        rw [h1, h3, hmove, hy]
        ring
      obtain ⟨rfl, l, hl⟩ := he.injective i j _ _ k (Prod.ext hz hy')
      refine ⟨rfl, l, ?_⟩
      have h5 : deriv (h i) t = deriv (h i) t' := by
        rw [← h2, ← h4, show t + x s i t = t' + x s i t' + l * (2 * Real.pi) by linarith]
        exact (hdper i).int_mul l _
      have h6 : x s i t = x s i t' := by simp only [hx, hmove, h5]
      rw [h6] at hl
      linarith
  refine ⟨fun j t => t + x 1 j t, fun j => contDiff_id.add (hxs' 1 j), fun j t => ?_,
    fun j t => ?_, fun j t ht => ?_, htube 1 ⟨zero_le_one, le_rfl⟩, fun L M hL hM => ?_⟩
  · show t + 2 * Real.pi + x 1 j (t + 2 * Real.pi) = t + x 1 j t + 2 * Real.pi
    rw [hxper]
    ring
  · have := (key 1 ⟨zero_le_one, le_rfl⟩ j t).1
    rw [one_mul, add_sub_cancel] at this
    exact this
  · have hκ : HasDerivAt (fun t => t + x 1 j t) (deriv (fun t => t + x 1 j t) t) t :=
      ((contDiff_id.add (hxs' 1 j)).differentiable (by simp) t).hasDerivAt
    by_cases h0 : deriv (h j) t = 0
    · have hev : (fun t => t + x 1 j t) =ᶠ[𝓝 t] id := by
        filter_upwards [hstill j t (hslope j t h0)] with t' ht'
        rw [ht', add_zero, id]
      rw [hev.deriv_eq, deriv_id]
      exact one_pos
    · have h1 := ((hs j).differentiable (by simp) (t + x 1 j t)).hasDerivAt.comp t hκ
      have h2 := (hθ.contDiff.differentiable (by simp) (h j t)).hasDerivAt.comp t
        ((hs j).differentiable (by simp) t).hasDerivAt
      have he' : h j ∘ (fun t => t + x 1 j t) = θ ∘ h j := funext fun t => by
        have := (key 1 ⟨zero_le_one, le_rfl⟩ j t).1
        rw [one_mul, add_sub_cancel] at this
        exact this
      rw [he'] at h1
      have h3 := h1.unique h2
      rw [(key 1 ⟨zero_le_one, le_rfl⟩ j t).2, mul_comm] at h3
      rw [mul_right_cancel₀ h0 h3]
      exact hθ.deriv_pos _ ht
  · have hτ : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
      ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
    refine annularIsotopic_of_isTube (e := fun u j t =>
      ((e j (t + x (Real.smoothTransition u) j t)).1, (e j t).2)) (fun j => ?_)
      (fun u => htube _ (hτ u)) ?_ (by simpa only [Real.smoothTransition.one] using hM)
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => x (Real.smoothTransition p.1) j p.2 :=
        (hxs j).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
      exact ((he.contDiff j).comp (contDiff_snd.add h1)).fst.prodMk ((hs j).comp contDiff_snd)
    · have h0 : ∀ j t, x 0 j t = 0 := fun j t => by simp [hx]
      simpa only [Real.smoothTransition.zero, h0, add_zero, Prod.mk.eta] using hL

end IsTube

end TangleClosure

end FurtherTheory

end
