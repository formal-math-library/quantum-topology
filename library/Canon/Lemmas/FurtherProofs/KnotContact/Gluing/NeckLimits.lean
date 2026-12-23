/-
Limits of targets, and of moved maps of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Stretch
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Limits of targets and of moved maps

When the length of the neck tends to infinity, the targets tend to that of the upper disc and, seen
from below, to that of a lower one.  Maps of the half plane that converge after some symmetries do
so after near ones too.

## Main results

* `KnotContact.Gluing.IsAbove.tendstoTarget`, `KnotContact.Gluing.IsBelow.tendstoTarget`: the limits
  of targets with long necks.
* `KnotContact.Gluing.tendstoTarget_congr`: the same targets have the same limits.
* `KnotContact.Gluing.tendstoLocallyUniformlyOn_iff_tendsto`: locally uniform convergence is
  convergence of maps of the open half plane.
* `KnotContact.Gluing.tendsto_move_mul`, `KnotContact.Gluing.tendsto_smul_boundary`: small changes
  of symmetries.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target TendstoTarget punctured isOpen_punctured tendstoSmoothlyOn_of_eventually)

/-- The same targets have the same limits. -/
theorem tendstoTarget_congr {T X : ℕ → Target} {T' : Target} (h : TendstoTarget T T')
    (hX : ∀ m, (T m).IsSame (X m)) : TendstoTarget X T' :=
  ⟨h.1.congr isOpen_punctured fun m => (hX m).1, h.2.congr isOpen_punctured fun m => (hX m).2⟩

section Targets

variable {T : ℝ → Target} {T₁ : Target} {b : ℝ} {s : ℕ → ℝ}

/-- The targets with long necks tend to that of the upper disc. -/
theorem IsAbove.tendstoTarget (h : IsAbove T T₁ b) (hs : Tendsto s atTop atTop) :
    TendstoTarget (fun m => T (s m)) T₁ := by
  have h1 : ∀ x ∈ punctured, ∃ O ∈ 𝓝 x, ∀ᶠ m in atTop, ∀ y ∈ O, y ∈ punctured ∧
      b * Real.exp (-s m) ≤ ‖y.2‖ := by
    intro x hx
    have hx' : 0 < ‖x.2‖ := norm_pos_iff.2 hx
    have h2 : Tendsto (fun m => b * Real.exp (-s m)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs).const_mul b
    refine ⟨{y | ‖x.2‖ / 2 < ‖y.2‖}, (isOpen_lt continuous_const continuous_snd.norm).mem_nhds
      (half_lt_self hx'), (h2.eventually_lt_const (half_pos hx')).mono fun m hm y hy => ?_⟩
    exact ⟨norm_pos_iff.1 ((half_pos hx').trans hy), (hm.trans hy).le⟩
  refine ⟨tendstoSmoothlyOn_of_eventually fun x hx => ?_,
    tendstoSmoothlyOn_of_eventually fun x hx => ?_⟩ <;>
  · obtain ⟨O, hO, h2⟩ := h1 x hx
    refine ⟨O, hO, h2.mono fun m hm y hy => ?_⟩
    first
    | exact (h _ y (hm y hy).1 (hm y hy).2).1
    | exact (h _ y (hm y hy).1 (hm y hy).2).2

/-- Seen after multiplication of the covectors the targets with long necks tend to that of the lower
discs. -/
theorem IsBelow.tendstoTarget (h : IsBelow T T₁ b) (hs : Tendsto s atTop atTop) :
    TendstoTarget (fun m => (T (s m)).scale (Real.exp (-s m))) T₁ := by
  have h1 : ∀ x ∈ punctured, ∃ O ∈ 𝓝 x, ∀ᶠ m in atTop, ∀ y ∈ O, y ∈ punctured ∧
      b * ‖y.2‖ ≤ Real.exp (s m) := by
    intro x hx
    refine ⟨{y | y ∈ punctured ∧ ‖y.2‖ < ‖x.2‖ + 1}, inter_mem (isOpen_punctured.mem_nhds hx)
      ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds (lt_add_one ‖x.2‖)),
      ((Real.tendsto_exp_atTop.comp hs).eventually_ge_atTop (|b| * (‖x.2‖ + 1))).mono
        fun m hm y hy => ⟨hy.1, ?_⟩⟩
    exact ((mul_le_mul_of_nonneg_right (le_abs_self b) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg b))).trans hm
  refine ⟨tendstoSmoothlyOn_of_eventually fun x hx => ?_,
    tendstoSmoothlyOn_of_eventually fun x hx => ?_⟩ <;>
  · obtain ⟨O, hO, h2⟩ := h1 x hx
    refine ⟨O, hO, h2.mono fun m hm y hy => ?_⟩
    first
    | exact (h _ y (hm y hy).1 (hm y hy).2).1
    | exact (h _ y (hm y hy).1 (hm y hy).2).2

end Targets

variable {g α β : ℕ → SL(2, ℝ)}

/-- Small symmetries move points near the boundary a little. -/
theorem tendsto_smul_of_tendsto {x : ℝ} {z : ℕ → ℍ} (hz : Tendsto (fun m => (z m : ℂ)) atTop (𝓝 x))
    (hα : Tendsto α atTop (𝓝 1)) : Tendsto (fun m => ((α m • z m : ℍ) : ℂ)) atTop (𝓝 x) := by
  have h1 (i j) : Tendsto (fun m => ((α m i j : ℝ) : ℂ)) atTop (𝓝 ((1 : SL(2, ℝ)) i j : ℝ)) := by
    have h2 : Continuous fun k : SL(2, ℝ) => ((k i j : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.matrix_elem i j)
    exact (h2.tendsto 1).comp hα
  simpa [coe_specialLinearGroup_apply, Pi.div_def] using
    ((h1 0 0).mul hz |>.add (h1 0 1)).div ((h1 1 0).mul hz |>.add (h1 1 1)) (by simp)

/-- Small changes of symmetries do not matter near the boundary. -/
theorem tendsto_smul_boundary {x : ℝ} (hg : Tendsto (fun m => ((g m • I : ℍ) : ℂ)) atTop (𝓝 x))
    (hα : Tendsto α atTop (𝓝 1)) (hβ : Tendsto β atTop (𝓝 1)) :
    Tendsto (fun m => (((α m * g m * β m) • I : ℍ) : ℂ)) atTop (𝓝 x) := by
  simp only [mul_assoc, mul_smul]
  refine tendsto_smul_of_tendsto ?_ hα
  have h1 : Continuous fun k : SL(2, ℝ) => Real.exp (dist (k • I) I) - 1 := by fun_prop
  have h2 := ((Complex.continuous_im.tendsto _).comp hg).mul ((h1.tendsto 1).comp hβ)
  rw [Complex.ofReal_im, zero_mul] at h2
  refine hg.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h2)
  have h3 := dist_coe_le (g m • β m • I) (g m • I)
  rwa [dist_smul, dist_comm] at h3

/-- Locally uniform convergence on the open half plane. -/
theorem tendstoLocallyUniformlyOn_iff_tendsto {F : ℕ → ℂ → Phase} {w : ℂ → Phase} {U : ℕ → HalfMap}
    {W : HalfMap} (hF : ∀ m (z : ℍ), F m z = U m z) (hW : ∀ z : ℍ, W z = w z) :
    TendstoLocallyUniformlyOn F w atTop {z | 0 < z.im} ↔ Tendsto U atTop (𝓝 W) := by
  have hz (z : ℍ) : 𝓝[{z | 0 < z.im}] (z : ℂ) = map UpperHalfPlane.coe (𝓝 z) := by
    rw [isOpenEmbedding_coe.map_nhds_eq, (isOpen_lt continuous_const
      Complex.continuous_im).nhdsWithin_eq z.im_pos]
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformlyOn_iff_forall_tendsto, tendstoLocallyUniformly_iff_forall_tendsto]
  have key (z : ℍ) : Tendsto (fun y : ℕ × ℂ => (w y.2, F y.1 y.2))
      (atTop ×ˢ 𝓝[{z | 0 < z.im}] (z : ℂ)) (uniformity Phase) ↔
        Tendsto (fun y : ℕ × ℍ => (W y.2, U y.1 y.2)) (atTop ×ˢ 𝓝 z) (uniformity Phase) := by
    rw [hz, ← map_id (f := atTop), prod_map_map_eq, tendsto_map'_iff]
    simp only [Function.comp_def, hW, ← hF]
    rfl
  exact ⟨fun h z => (key z).1 (h z z.im_pos), fun h z hz => (key ⟨z, hz⟩).2 (h _)⟩

/-- Maps that converge after some symmetries do so after near ones. -/
theorem tendsto_move_mul {U : ℕ → HalfMap} {W : HalfMap} {s : ℕ → ℝ}
    (hU : Tendsto (fun m => (U m).move (g m) (s m)) atTop (𝓝 W)) (hβ : Tendsto β atTop (𝓝 1)) :
    Tendsto (fun m => (U m).move (g m * β m) (s m)) atTop (𝓝 W) := by
  let A (k : SL(2, ℝ)) : C(ℍ, ℍ) := ⟨fun z => k • z, continuous_const_smul k⟩
  have hA : Continuous A := ContinuousMap.continuous_of_continuous_uncurry _ continuous_smul
  have h1 := hU.compCM ((hA.tendsto 1).comp hβ)
  convert h1 using 2 with m
  · ext z <;> simp [HalfMap.move, A, mul_smul]
  · ext z <;> simp [A]

/-- The values of a moved map. -/
theorem moved_eq {v : HalfMap} {u : ℂ → Phase} (h : ∀ z : ℍ, v z = u z) (a b c : ℝ) {z : ℂ}
    (hz : 0 < z.im) :
    v.moved a b c z = scaleFibre (Real.exp c) (u (b + Real.exp a * z)) := by
  have h1 : 0 < (b + Real.exp a * z : ℂ).im :=
    (mul_pos (Real.exp_pos a) hz).trans_eq (Compactness.im_affine b _ z).symm
  have h2 : v.toComplex (b + Real.exp a * z) = u (b + Real.exp a * z) :=
    (v.toComplex_coe ⟨_, h1⟩).trans (h _)
  rw [HalfMap.moved, add_comm _ (b : ℂ), h2]
  rfl

/-- A map moved by an affine map. -/
theorem move_eq_moved {g : SL(2, ℝ)} {a b : ℝ}
    (hg : ∀ z : ℍ, ((g • z : ℍ) : ℂ) = b + Real.exp a * z) (v : HalfMap) (s : ℝ) (z : ℍ) :
    v.move g (Real.exp s) z = v.moved a b s z := by
  have h : v.toComplex (b + Real.exp a * z) = v (g • z) := by rw [← hg, v.toComplex_coe]
  rw [HalfMap.moved, add_comm _ (b : ℂ), h]
  rfl

end KnotContact.Gluing
