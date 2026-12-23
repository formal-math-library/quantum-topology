/-
The circle of a closure over a fixed point of the auxiliary surface.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.GaugeAnalysis.Closure.Dual
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The standard curve of a closure

When the diffeomorphism of the seam fixes a point `q` of the auxiliary surface the segment
`[0, π]` over `q` closes up.  The angle `t / 2`, taken modulo `π`, parametrises it by the circle:
near the seam the level in the band is `-t / 2`, so the curve is smooth and crosses the seam
with speed.

## Main definitions

* `GaugeAnalysis.Closure.Seam.loop`: the circle over a point.

## Main results

* `GaugeAnalysis.Closure.Seam.contMDiff_loop`, `GaugeAnalysis.Closure.Seam.isEmbedding_loop`: it is
  smoothly embedded.
* `GaugeAnalysis.Closure.Seam.isStandardCurve_range_loop`: it is a standard curve of the closure.
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- A curve along which a real function is affine and not constant has non-zero velocity. -/
theorem mfderiv_ne_zero_of_eventually_affine {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {c : ℝ → Y} {F : Y → ℝ} {t a b : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c t) (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (c t))
    (ha : a ≠ 0) (h : F ∘ c =ᶠ[𝓝 t] fun s => a * s + b) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) ≠ 0 := by
  intro h0
  have h1 := DFunLike.congr_fun (mfderiv_comp t hF hc) (1 : ℝ)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (F ∘ c) t (1 : ℝ) = a := by
    have hd : HasDerivAt (fun s : ℝ => a * s + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    rw [mfderiv_eq_fderiv, h.fderiv_eq, hd.hasFDerivAt.fderiv]
    exact one_smul ℝ a
  refine ha (h2.symm.trans (h1.trans ?_))
  show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = 0
  rw [h0, map_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M}

namespace Discs

variable {n : ℕ} (d : Discs g n)

/-- The body has a point off the rims. -/
theorem exists_mem_body_forall_ne_rim : ∃ q ∈ d.body, ∀ i z, d.band i (z, 0) ≠ q := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j⟩⟩
  · obtain ⟨q⟩ : Nonempty (Surface.standard g) := (isOfType_standard g).connectedSpace.toNonempty
    exact ⟨q, d.mem_body.2 fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  · refine ⟨d.disc j 2, d.mem_body.2 fun i u e => ?_, fun i z e => ?_⟩
    · rw [(d.eq_of_disc_eq e).2]
      norm_num
    · have := congrArg norm (d.eq_of_disc_eq e).2
      rw [norm_bandPolar] at this
      norm_num at this

end Discs

namespace Seam

variable {B : Bulk K γ d} {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} (S : Seam B E E' h)

/-- The circle over a point of the auxiliary surface. -/
def loop (q : Surface.standard g) (z : Circle) : S.Y :=
  S.cap (q, toIcoMod Real.pi_pos 0 (Complex.arg (z : ℂ) / 2))

/-- The circle at the point of parameter `t` is over the angle `t / 2` modulo `π`. -/
theorem loop_exp (q : Surface.standard g) (t : ℝ) :
    S.loop q (Circle.exp t) = S.cap (q, toIcoMod Real.pi_pos 0 (t / 2)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  rw [loop, show toIcoMod Real.pi_pos 0 (Complex.arg (Circle.exp t : ℂ) / 2) =
    toIcoMod Real.pi_pos 0 (t / 2) from (toIcoMod_eq_toIcoMod Real.pi_pos).2
      ⟨-m, by rw [hm, zsmul_eq_mul]; push_cast; ring⟩]

variable {q : Surface.standard g} (hh : h (E.kB q) = E'.kB q)

include hh in
/-- Near the seam the circle is a level of the band. -/
theorem cap_toIcoMod_of_abs_lt (hq : q ∈ d.punctured) {u : ℝ} (hu : |u| < π / 2) :
    S.cap (q, toIcoMod Real.pi_pos 0 u) = S.jS (-u, E.kB q) := by
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  rcases le_or_gt 0 u with h0 | h0
  · rw [(toIcoMod_eq_self Real.pi_pos).2 ⟨h0, by linarith [Real.pi_pos]⟩,
      S.cap_eq_band_left hq ⟨h0, hu2⟩]
  · have hmod : toIcoMod Real.pi_pos 0 u = u + π := by
      rw [show toIcoMod Real.pi_pos 0 u = toIcoMod Real.pi_pos 0 (u + π) from
        (toIcoMod_periodic Real.pi_pos 0 u).symm]
      exact (toIcoMod_eq_self Real.pi_pos).2 ⟨by linarith, by linarith⟩
    rw [hmod, S.cap_eq_band_right hq ⟨by linarith, by linarith⟩, ← hh, h.symm_apply_apply]
    congr 2
    ring

omit S in
/-- Every angle is `k π` away from `[0, π)`. -/
theorem exists_int_sub_mem_Ico (t : ℝ) :
    ∃ k : ℤ, toIcoMod Real.pi_pos 0 t = t - k * π ∧ t - k * π ∈ Ico 0 π := by
  refine ⟨toIcoDiv Real.pi_pos 0 t, ?_, ?_⟩
  · rw [toIcoMod, zsmul_eq_mul]
  · have := toIcoMod_mem_Ico' Real.pi_pos t
    rwa [toIcoMod, zsmul_eq_mul] at this

include hh in
/-- Near a parameter on the seam the circle is a level of the band. -/
theorem loop_eventually_seam (hq : q ∈ d.punctured) (k : ℤ) :
    (fun s => S.loop q (Circle.exp s)) =ᶠ[𝓝 (2 * (k * π))]
      fun s => S.jS (-(s / 2 - k * π), E.kB q) := by
  filter_upwards [Ioo_mem_nhds (show 2 * (k * π) - π < 2 * ((k : ℝ) * π) by linarith [Real.pi_pos])
    (show 2 * ((k : ℝ) * π) < 2 * (k * π) + π by linarith [Real.pi_pos])] with s hs
  rw [S.loop_exp, show toIcoMod Real.pi_pos 0 (s / 2) = toIcoMod Real.pi_pos 0 (s / 2 - k * π) from
    (toIcoMod_eq_toIcoMod Real.pi_pos).2 ⟨-k, by rw [zsmul_eq_mul]; push_cast; ring⟩]
  exact S.cap_toIcoMod_of_abs_lt hh hq
    (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- Near a parameter off the seam the circle is a segment of the middle. -/
theorem loop_eventually_middle (k : ℤ) {t : ℝ} (ht : t / 2 - k * π ∈ Ioo 0 π) :
    (fun s => S.loop q (Circle.exp s)) =ᶠ[𝓝 t]
      fun s => S.jW (B.jB (q, s / 2 - k * π)) := by
  filter_upwards [(show ContinuousAt (fun s : ℝ => s / 2 - k * π) t by fun_prop).eventually
    (isOpen_Ioo.mem_nhds ht)] with s hs
  rw [S.loop_exp, show toIcoMod Real.pi_pos 0 (s / 2) = toIcoMod Real.pi_pos 0 (s / 2 - k * π) from
    (toIcoMod_eq_toIcoMod Real.pi_pos).2 ⟨-k, by rw [zsmul_eq_mul]; push_cast; ring⟩,
    (toIcoMod_eq_self Real.pi_pos).2 ⟨hs.1.le, by rw [zero_add]; exact hs.2⟩]
  exact S.cap_of_mem hs

include hh in
/-- The circle is smooth along the parameter, with non-zero velocity, and where it meets the seam
the angular form of the dual function on its velocity is not zero. -/
theorem loop_exp_regular (hq : q ∈ d.punctured) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => S.loop q (Circle.exp s)) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => S.loop q (Circle.exp s)) t (1 : ℝ) ≠ 0 ∧
      (S.dual (S.loop q (Circle.exp t)) = 1 →
        Manifold.angularForm (𝓡 3) S.dual (S.loop q (Circle.exp t))
          (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => S.loop q (Circle.exp s)) t (1 : ℝ)) ≠ 0) := by
  let c : ℝ → S.Y := fun s => S.loop q (Circle.exp s)
  obtain ⟨k, -, hk⟩ := exists_int_sub_mem_Ico (t / 2)
  have hcurve : ∀ (A : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => s / 2 - A) t := fun A =>
    ((contDiff_id.div_const 2).sub contDiff_const).contMDiff.contMDiffAt
  rcases hk.1.eq_or_lt with h0 | h0
  · obtain rfl : t = 2 * (k * π) := by linarith
    have he := S.loop_eventually_seam hh hq k
    have hband : ((-(2 * (k * π) / 2 - k * π), E.kB q) : ℝ × E.S) ∈ bandOpens E.S :=
      mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (2 * (k * π)) :=
      ((S.isLocalDiffeomorphAt_jS _ hband).contMDiffAt.comp (2 * (k * π))
        ((hcurve _).neg.prodMk contMDiffAt_const)).congr_of_eventuallyEq he
    have hc0 : c (2 * (k * π)) = S.jS (-(2 * (k * π) / 2 - k * π), E.kB q) := he.self_of_nhds
    have hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) S.height (c (2 * (k * π))) :=
      (hc0 ▸ S.contMDiffAt_height hband).mdifferentiableAt (by simp)
    have hlin : S.height ∘ c =ᶠ[𝓝 (2 * ((k : ℝ) * π))] fun s => -(1 / 2) * s + (1 + k * π) := by
      filter_upwards [he, Ioo_mem_nhds
        (show 2 * (k * π) - 1 < 2 * ((k : ℝ) * π) by linarith)
        (show 2 * ((k : ℝ) * π) < 2 * (k * π) + 1 by linarith)] with s hs hs'
      show S.height (S.loop q (Circle.exp s)) = _
      rw [hs, S.height_jS (mem_bandOpens.2 ⟨by linarith [hs'.2, Real.pi_gt_three],
          by linarith [hs'.1, Real.pi_gt_three]⟩),
        seamHeight_of_abs_le (abs_le.2 ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)]
      ring
    have hd := hs.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    refine ⟨hs, mfderiv_ne_zero_of_eventually_affine hd hH (by norm_num) hlin, fun _ => ?_⟩
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => S.height (c s)) (2 * (k * π)) :=
      hH.comp _ hd
    have hval : mvfderiv 𝓘(ℝ, ℝ) (fun s => S.height (c s)) (2 * (k * π)) (1 : ℝ) = -(1 / 2) := by
      have hl : HasDerivAt (fun s : ℝ => -(1 / 2) * s + (1 + k * π)) (-(1 / 2)) (2 * (k * π)) := by
        simpa using ((hasDerivAt_id _).const_mul (-(1 / 2) : ℝ)).add_const (1 + (k : ℝ) * π)
      show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (S.height ∘ c) (2 * (k * π)) (1 : ℝ) = _
      rw [mfderiv_eq_fderiv, hlin.fderiv_eq, hl.hasFDerivAt.fderiv]
      exact one_smul ℝ _
    have hneg := KnotClosure.angularForm_neg_exp hm (1 : ℝ)
    rw [hval] at hneg
    rw [← KnotClosure.angularForm_comp ((S.contMDiff_dual _).mdifferentiableAt (by simp)) hd (1 : ℝ)]
    exact ne_of_eq_of_ne hneg (by norm_num)
  · have hI : t / 2 - k * π ∈ Ioo 0 π := ⟨h0, hk.2⟩
    have he := S.loop_eventually_middle (q := q) k hI
    have hd := (B.isLocalDiffeomorphAt_jB (q, t / 2 - k * π) ⟨hq, hI⟩).comp _ _
      (S.isLocalDiffeomorph_jW _)
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c t :=
      (ContMDiffAt.comp (g := S.jW ∘ B.jB) (f := fun s : ℝ => (q, s / 2 - k * π)) t hd.contMDiffAt
        (contMDiffAt_const.prodMk (hcurve _))).congr_of_eventuallyEq he
    have hc0 : c t = (S.jW ∘ B.jB) (q, t / 2 - k * π) := he.self_of_nhds
    refine ⟨hs, mfderiv_ne_zero_of_eventually_affine (F := fun y => (hd.localInverse y).2)
      (hs.mdifferentiableAt (by simp)) ?_ (show (1 / 2 : ℝ) ≠ 0 by norm_num) (b := -(k * π)) ?_,
      fun e => ?_⟩
    · show MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) _ (c t)
      rw [hc0]
      exact (contMDiffAt_snd.comp _ hd.localInverse_contMDiffAt).mdifferentiableAt (by simp)
    · filter_upwards [he, (show ContinuousAt (fun s : ℝ => (q, s / 2 - k * π)) t by fun_prop).eventually
          (hd.localInverse.open_target.mem_nhds hd.localInverse_mem_target)] with s hs hs'
      show (hd.localInverse (S.loop q (Circle.exp s))).2 = _
      rw [hs, show S.jW (B.jB (q, s / 2 - k * π)) = (S.jW ∘ B.jB) (q, s / 2 - k * π) from rfl,
        hd.localInverse_left_inv hs']
      ring
    · obtain ⟨x, hx⟩ := S.dual_eq_one_iff.1 e
      exact absurd (hx.trans hc0) (S.jS_zero_ne x _)

include hh in
/-- The circle is smooth. -/
theorem contMDiff_loop (hq : q ∈ d.punctured) : ContMDiff (𝓡 1) (𝓡 3) ∞ (S.loop q) := by
  intro z
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp t :=
    Manifold.isLocalDiffeomorph_circleExp t
  have ht : hd.localInverse (Circle.exp t) = t :=
    hd.localInverse_left_inv hd.localInverse_mem_target
  refine ((S.loop_exp_regular hh hq t).1.comp_of_eq hd.localInverse_contMDiffAt ht)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source] with w hw
  show S.loop q w = S.loop q (Circle.exp (hd.localInverse w))
  rw [hd.localInverse_right_inv hw]

/-- The circle is injective. -/
theorem injective_loop (hq : q ∈ d.body) : Injective (S.loop q) := by
  intro z z' e
  let u : Circle → Icc (-1 : ℝ) 1 := fun z =>
    ⟨cos (toIcoMod Real.pi_pos 0 (Complex.arg (z : ℂ) / 2)), neg_one_le_cos _, cos_le_one _⟩
  have hI := fun z : Circle => toIcoMod_mem_Ico' Real.pi_pos (Complex.arg (z : ℂ) / 2)
  have hu : ∀ z, S.inclT (u z, ⟨q, hq⟩) = S.loop q z := fun z => by
    show S.cap (q, arccos (cos _)) = _
    rw [arccos_cos (hI z).1 (hI z).2.le]
    rfl
  have hne : ∀ z, (u z : ℝ) ≠ -1 := fun z h' => by
    have := congrArg arccos h'
    rw [arccos_cos (hI z).1 (hI z).2.le, arccos_neg_one] at this
    exact (hI z).2.ne this
  rcases S.eq_or_ends_of_inclT_eq ((hu z).trans (e.trans (hu z').symm)) with h' | ⟨-, h'⟩ | ⟨h', -⟩
  · have h2 := congrArg arccos (congrArg Subtype.val (Prod.mk.inj h').1)
    rw [arccos_cos (hI z).1 (hI z).2.le, arccos_cos (hI z').1 (hI z').2.le] at h2
    obtain ⟨k, hk⟩ := (toIcoMod_eq_toIcoMod Real.pi_pos).1 h2
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    refine Circle.exp_eq_exp.2 ⟨-k, ?_⟩
    rw [zsmul_eq_mul] at hk
    push_cast
    linarith
  · exact absurd h' (hne z')
  · exact absurd h' (hne z)

include hh in
/-- The circle is the image of the segment over the point. -/
theorem range_loop (hq : q ∈ d.body) :
    range (S.loop q) = S.inclT '' {p | p.2 = ⟨q, hq⟩} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    have hI := toIcoMod_mem_Ico' Real.pi_pos (Complex.arg (z : ℂ) / 2)
    refine ⟨(⟨cos (toIcoMod Real.pi_pos 0 (Complex.arg (z : ℂ) / 2)), neg_one_le_cos _,
      cos_le_one _⟩, ⟨q, hq⟩), rfl, ?_⟩
    show S.cap (q, arccos (cos _)) = _
    rw [arccos_cos hI.1 hI.2.le]
    rfl
  · rintro _ ⟨⟨t, q'⟩, rfl, rfl⟩
    refine ⟨Circle.exp (2 * arccos t), ?_⟩
    rw [S.loop_exp, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    rcases (arccos_le_pi (t : ℝ)).eq_or_lt with h0 | h0
    · show _ = S.cap (q, arccos t)
      have hπ : toIcoMod Real.pi_pos 0 π = 0 := by
        simpa using toIcoMod_apply_right Real.pi_pos (0 : ℝ)
      rw [h0, S.cap_pi, ← hh, h.symm_apply_apply, hπ, S.cap_zero]
    · rw [(toIcoMod_eq_self Real.pi_pos).2 ⟨arccos_nonneg _, by rw [zero_add]; exact h0⟩]
      rfl

include hh in
/-- The circle is a standard curve of the closure. -/
theorem isStandardCurve_range_loop [CompactSpace S.Y] (hT : γ.tori = ∅) (hq : q ∈ d.body)
    (hr : ∀ i z, d.band i (z, 0) ≠ q) :
    InstantonFloer.Admissible.IsStandardCurve (S.closure hT) (range (S.loop q)) := by
  have hp := d.body_subset_punctured hq
  let c : C^∞⟮𝓡 1, Circle; 𝓡 3, S.Y⟯ := ⟨S.loop q, S.contMDiff_loop hh hp⟩
  refine ⟨⟨1, fun _ => c, fun _ => (c.contMDiff.continuous.isClosedEmbedding
    (S.injective_loop hq)).isEmbedding, fun k l hkl => absurd (Subsingleton.elim k l) hkl,
    (iUnion_const _).symm, fun _ t => (S.loop_exp_regular hh hp t).2⟩,
    (⟨q, hq⟩ : d.body), ?_, ?_, S.range_loop hh hq⟩
  · show (⟨q, hq⟩ : d.body) ∉ TopManifold.boundary 2 d.body
    rw [d.boundary_body]
    intro hb
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hb
    exact hr i z (congrArg Subtype.val hz)
  · refine (S.inclT_top (t := ⟨1, by norm_num⟩) rfl ⟨q, hq⟩).trans
      (Eq.trans ?_ (S.inclT_bottom (t := ⟨-1, by norm_num⟩) rfl ⟨q, hq⟩).symm)
    rw [← hh, h.symm_apply_apply]

end Seam

end GaugeAnalysis.Closure
