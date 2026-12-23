/-
A flat band through the ball from pole to pole.
-/
import Canon.Lemmas.FurtherTheory.PointStateSpace.BallTangle
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BallArc.Graph
import Canon.Lemmas.Skein.Relative.TransverseToBoundary

/-!
# A flat band through the ball

The band `(s, t) ↦ (- g u sin (l t), 0, u cos (l t))`, `u = 1 - 2 s`, in the closed unit ball runs
from one pole to the other in the plane of the first and last coordinates.  For a profile `g` of
the absolute value it follows the radii near the sphere.

* `FurtherTheorems.GraphLikeBasis.BallArc.isRelLinkParam_rect`,
  `FurtherTheorems.GraphLikeBasis.BallArc.isTransverseToBoundary_rect`: the band is a relative framed
  link.
* `FurtherTheorems.GraphLikeBasis.BallArc.outCollar_mem_iff`: near the sphere it lies over its ends.
-/

open scoped Manifold ContDiff Topology
open BordismB Set WRT FurtherTheory

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.BallArc

/-- The band of the half-width `l` in space. -/
def band (g : ℝ → ℝ) (l : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(g (1 - 2 * q.1) * Real.sin (l * q.2)), 0, (1 - 2 * q.1) * Real.cos (l * q.2))

variable {g : ℝ → ℝ} {l : ℝ}

/-- The band is smooth. -/
theorem contDiff_band (hg : IsAbsProfile g) : ContDiff ℝ ∞ (band g l) := by
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - 2 * q.1 :=
    contDiff_const.sub (contDiff_const.mul contDiff_fst)
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ => l * q.2 := contDiff_const.mul contDiff_snd
  exact ((hg.contDiff.comp hu).mul (Real.contDiff_sin.comp ht)).neg.prodMk
    (contDiff_const.prodMk (hu.mul (Real.contDiff_cos.comp ht)))

/-- The angles of the band are those of `[-1, 1]` at most. -/
theorem mul_mem (h0 : 0 < l) (h1 : l ≤ 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    l * t ∈ Icc (-1 : ℝ) 1 :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- The band is injective. -/
theorem eq_of_band_eq (hg : IsAbsProfile g) (h0 : 0 < l) (h1 : l ≤ 1) {q q' : ℝ × ℝ}
    (hq : q.2 ∈ Icc (-1 : ℝ) 1) (hq' : q'.2 ∈ Icc (-1 : ℝ) 1) (h : band g l q = band g l q') :
    q = q' := by
  have hc := Real.cos_pos_of_le_one (abs_le.2 (mul_mem h0 h1 hq))
  have hc' := Real.cos_pos_of_le_one (abs_le.2 (mul_mem h0 h1 hq'))
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  have e3 := (Prod.mk.inj e2).2
  -- the squares of the first coordinates of the parameters agree
  have key : ∀ {u u' T T' : ℝ}, 0 < Real.cos T → 0 < Real.cos T' →
      g u * Real.sin T = g u' * Real.sin T' → u * Real.cos T = u' * Real.cos T' →
      ¬ u ^ 2 < u' ^ 2 := by
    intro u u' T T' hc hc' e1 e3 hlt
    have k3 : u ^ 2 * Real.cos T ^ 2 = u' ^ 2 * Real.cos T' ^ 2 := by
      rw [← mul_pow, ← mul_pow, e3]
    have k1 : g u ^ 2 * Real.sin T ^ 2 = g u' ^ 2 * Real.sin T' ^ 2 := by
      rw [← mul_pow, ← mul_pow, e1]
    have hcc : Real.cos T' ^ 2 < Real.cos T ^ 2 := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith [pow_pos hc' 2, sq_nonneg u]
    have hss : Real.sin T ^ 2 < Real.sin T' ^ 2 := by
      rw [Real.sin_sq, Real.sin_sq]; linarith
    have hgg : g u ^ 2 ≤ g u' ^ 2 :=
      pow_le_pow_left₀ (hg.pos u).le (hg.mono u u' hlt.le) 2
    nlinarith [pow_pos (hg.pos u') 2, sq_nonneg (Real.sin T)]
  have e1' := neg_injective e1
  have hsq : (1 - 2 * q.1) ^ 2 = (1 - 2 * q'.1) ^ 2 :=
    le_antisymm (not_lt.1 (key hc' hc e1'.symm e3.symm)) (not_lt.1 (key hc hc' e1' e3))
  have hu : 1 - 2 * q.1 = 1 - 2 * q'.1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · rw [h] at e3 ⊢
      have : (1 - 2 * q'.1) * (Real.cos (l * q.2) + Real.cos (l * q'.2)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · rw [h, neg_zero]
      · linarith
  rw [hu] at e1'
  have hs := injOn_sin (mul_mem h0 h1 hq) (mul_mem h0 h1 hq')
    (mul_left_cancel₀ (hg.pos _).ne' e1')
  exact Prod.ext (by linarith) (mul_left_cancel₀ h0.ne' hs)

/-- The band is immersed. -/
theorem injective_fderiv_band (hg : IsAbsProfile g) (h0 : 0 < l) (h1 : l ≤ 1) {q : ℝ × ℝ}
    (hq : q.2 ∈ Icc (-1 : ℝ) 1) : Function.Injective (fderiv ℝ (band g l) q) := by
  set u := 1 - 2 * q.1 with hu
  set T := l * q.2 with hT
  have hc := Real.cos_pos_of_le_one (abs_le.2 (mul_mem h0 h1 hq))
  have du : HasFDerivAt (fun p : ℝ × ℝ => 1 - 2 * p.1) (-((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))
      q := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul 2).const_sub 1
  have dT : HasFDerivAt (fun p : ℝ × ℝ => l * p.2) (l • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul l
  have dg : HasFDerivAt (fun p : ℝ × ℝ => g (1 - 2 * p.1)) _ q :=
    (hg.contDiff.differentiable (by simp) u).hasDerivAt.comp_hasFDerivAt q du
  have d := ((dg.mul dT.sin).neg).prodMk
    ((hasFDerivAt_const (0 : ℝ) q).prodMk (du.mul dT.cos))
  have hd : fderiv ℝ (band g l) q = _ := d.fderiv
  rw [hd]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨e1, e2⟩ := Prod.mk.inj hv
  have e3 := (Prod.mk.inj e2).2
  simp [← hu, ← hT] at e1 e3
  have hpos : 0 < u * deriv g u * Real.sin T ^ 2 + g u * Real.cos T ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (hg.mul_deriv_nonneg u) (sq_nonneg _))
      (mul_pos (hg.pos u) (pow_pos hc 2))
  have hv1 : v.1 = 0 := by
    have : (u * deriv g u * Real.sin T ^ 2 + g u * Real.cos T ^ 2) * v.1 = 0 := by
      linear_combination (1 / 2) * u * Real.sin T * e1 - (1 / 2) * g u * Real.cos T * e3
    exact (mul_eq_zero.1 this).resolve_left hpos.ne'
  refine Prod.ext hv1 ?_
  have hne : g u * Real.cos T * l ≠ 0 := mul_ne_zero (mul_ne_zero (hg.pos u).ne' hc.ne') h0.ne'
  have : g u * Real.cos T * l * v.2 = 0 := by
    rw [hv1] at e1
    linear_combination -e1
  exact (mul_eq_zero.1 this).resolve_left hne

/-- The band lies in the closed ball and meets the sphere in its two ends. -/
theorem sqNorm_band (hg : IsAbsProfile g) {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    BallTangle.sqNorm (band g l q) ≤ 1 ∧
      (BallTangle.sqNorm (band g l q) = 1 ↔ q.1 = 0 ∨ q.1 = 1) := by
  have hg1 : g 1 = 1 := by rw [hg.eq_abs 1 (by norm_num), abs_one]
  have hT := Real.sin_sq_add_cos_sq (l * q.2)
  have hn : BallTangle.sqNorm (band g l q) = g (1 - 2 * q.1) ^ 2 * Real.sin (l * q.2) ^ 2 +
      (1 - 2 * q.1) ^ 2 * Real.cos (l * q.2) ^ 2 := by
    simp only [BallTangle.sqNorm, band]; ring
  set u := 1 - 2 * q.1 with hu
  have hends : q.1 = 0 ∨ q.1 = 1 → BallTangle.sqNorm (band g l q) = 1 := fun h => by
    have hu1 : u ^ 2 = 1 := by rcases h with h | h <;> rw [hu, h] <;> norm_num
    have hgu : g u = 1 := le_antisymm
      ((hg.mono u 1 (by linarith)).trans hg1.le) (hg1.ge.trans (hg.mono 1 u (by linarith)))
    rw [hn, hgu, hu1]; linarith
  by_cases h : q.1 = 0 ∨ q.1 = 1
  · exact ⟨(hends h).le, fun _ => h, hends⟩
  · rw [not_or] at h
    have h0 := lt_of_le_of_ne hq.1 (Ne.symm h.1)
    have h1 := lt_of_le_of_ne hq.2 h.2
    have hul : |u| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hgl : g u < 1 := by
      rcases le_or_gt (1 / 2) |u| with hh | hh
      · rwa [hg.eq_abs u hh]
      · refine (hg.mono u (1 / 2) ?_).trans_lt ?_
        · nlinarith [sq_abs u, abs_nonneg u]
        · rw [hg.eq_abs (1 / 2) (le_abs_self _), abs_of_pos] <;> norm_num
    have hlt : BallTangle.sqNorm (band g l q) < 1 := by
      have e1 : g u ^ 2 < 1 := by nlinarith [hg.pos u]
      have e2 : u ^ 2 < 1 := by nlinarith [sq_abs u, abs_nonneg u]
      rw [hn]
      rcases (sq_nonneg (Real.sin (l * q.2))).eq_or_lt with h | h
      · rw [← h] at hT ⊢
        rw [mul_zero, zero_add, show Real.cos (l * q.2) ^ 2 = 1 by linarith, mul_one]
        exact e2
      · nlinarith [sq_nonneg (Real.cos (l * q.2))]
    exact ⟨hlt.le, fun h' => absurd h' hlt.ne, fun h' => absurd h' (by tauto)⟩

variable (B : CGP.UnitBall.Model)

/-- The coordinate vector in space. -/
def vec (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p.1, p.2.1, p.2.2]

/-- The norm of the coordinate vector. -/
theorem norm_vec_sq (p : ℝ × ℝ × ℝ) : ‖vec p‖ ^ 2 = BallTangle.sqNorm p := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [vec, BallTangle.sqNorm]

/-- The radial projection to the unit sphere is smooth off the origin. -/
private theorem exists_radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (p : Metric.sphere (0 : E) 1) :
    ∃ R : E → Metric.sphere (0 : E) 1, ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ R {v | v ≠ 0} ∧
      ∀ v, v ≠ 0 → ‖v‖ • (R v : E) = v := by
  have hex : ∀ v : E, ∃ y : Metric.sphere (0 : E) 1, v ≠ 0 → (y : E) = ‖v‖⁻¹ • v := fun v => by
    by_cases hv : v = 0
    · exact ⟨p, fun h => absurd hv h⟩
    · exact ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])⟩,
        fun _ => rfl⟩
  choose R hR using hex
  have hd : ∀ v : E, v ≠ 0 → ContDiffAt ℝ ∞ (fun w : E => (R w : E)) v := fun v hv => by
    have hi : ContDiffAt ℝ ∞ (fun w : E => w) v := contDiffAt_id
    have h : ContDiffAt ℝ ∞ (fun w : E => ‖w‖⁻¹ • w) v :=
      ((hi.norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).smul hi
    exact h.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hv) fun w hw => hR w hw)
  refine ⟨R, fun v hv => ?_, fun v hv => by
    rw [hR v hv, smul_inv_smul₀ (norm_ne_zero_iff.2 hv)]⟩
  let U : TopologicalSpace.Opens E := ⟨{w | w ≠ 0}, isOpen_ne⟩
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun w : U => (R (w : E) : E) := fun w =>
    (contMDiffAt_subtype_iff (f := fun w : E => (R w : E))).2 (hd w w.2).contMDiffAt
  have h : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ fun w : U => R (w : E) :=
    hf.codRestrict_sphere (n := n) fun w => (R (w : E)).2
  exact ((contMDiffAt_subtype_iff (f := R) (x := (⟨v, hv⟩ : U))).1
    (h ⟨v, hv⟩)).contMDiffWithinAt

/-- A smooth map into the closed ball of space is smooth into the model of the ball. -/
theorem contMDiffOn_σ_comp {a : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a) {D : Set (ℝ × ℝ)}
    (h : ∀ q ∈ D, BallTangle.sqNorm (a q) ≤ 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun q => B.σ (a q)) D := by
  intro q hq
  rcases (h q hq).lt_or_eq with hlt | heq
  · exact ((B.contMDiffOn_σ.contMDiffAt (CGP.UnitBall.Model.isOpen_openBall.mem_nhds hlt)).comp q
      ha.contMDiff.contMDiffAt).contMDiffWithinAt
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨R, hR, hR'⟩ := exists_radial (E := EuclideanSpace ℝ (Fin (2 + 1))) (n := 2)
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp [EuclideanSpace.norm_single])⟩
  have hv : ContDiff ℝ ∞ fun x => vec (a x) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_fst.comp ha
    · exact contDiff_fst.comp (contDiff_snd.comp ha)
    · exact contDiff_snd.comp (contDiff_snd.comp ha)
  set D' := D ∩ {x | 7 / 8 < ‖vec (a x)‖}
  have h1 : ∀ x ∈ D', ‖vec (a x)‖ ≤ 1 := fun x hx => by
    have := norm_vec_sq (a x)
    nlinarith [h x hx.1, norm_nonneg (vec (a x))]
  have hne : ∀ x ∈ D', vec (a x) ≠ 0 := fun x hx =>
    norm_pos_iff.1 (lt_trans (by norm_num) hx.2)
  have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
      (fun x => Manifold.halfLineMk (1 - ‖vec (a x)‖)) D' :=
    Manifold.contMDiffOn_iff_halfLineCoord_comp.2
      ((contMDiffOn_iff_contDiffOn.2 (contDiffOn_const.sub
        (hv.contDiffOn.norm ℝ hne))).congr fun x hx =>
          Manifold.halfLineCoord_mk_of_nonneg (sub_nonneg.2 (h1 x hx)))
  have hr : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun x => R (vec (a x))) D' :=
    hR.comp hv.contMDiff.contMDiffOn fun x hx => hne x hx
  have hD' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun x => B.σ (a x)) D' := by
    refine (B.W.isLocalDiffeomorph_outCollar.contMDiff.comp_contMDiffOn (hh.prodMk hr)).congr
      fun x hx => ?_
    have hc : (Manifold.halfLineMk (1 - ‖vec (a x)‖)).1 0 = 1 - ‖vec (a x)‖ :=
      Manifold.halfLineCoord_mk_of_nonneg (sub_nonneg.2 (h1 x hx))
    have h8 : 7 / 8 < ‖vec (a x)‖ := hx.2
    have hlt : (Manifold.halfLineMk (1 - ‖vec (a x)‖)).1 0 < 1 / 8 := by rw [hc]; linarith
    have e := B.ι_outCollar _ hlt (R (vec (a x)))
    have e2 := hR' (vec (a x)) (hne x hx)
    rw [hc, sub_sub_cancel] at e
    refine (congrArg B.σ (Eq.trans ?_ e.symm)).trans (B.σ_ι _)
    exact Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e2).symm
      (Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e2).symm
        (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e2).symm)
  refine (hD' q ⟨hq, ?_⟩).mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hv.continuous.norm.continuousAt.eventually (lt_mem_nhds ?_))))
  all_goals
    have := norm_vec_sq (a q)
    show 7 / 8 < ‖vec (a q)‖
    nlinarith [norm_nonneg (vec (a q))]

/-- The band in the model of the ball. -/
def rect (g : ℝ → ℝ) (l : ℝ) (q : ℝ × ℝ) : B.W.carrier := B.σ (band g l q)

/-- On the band `ι` undoes `σ`. -/
theorem ι_rect (hg : IsAbsProfile g) {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    B.ι (rect B g l q) = band g l q :=
  B.ι_σ (sqNorm_band hg hq).1

/-- The band in the ball is immersed. -/
theorem injective_mfderivWithin_rect (hg : IsAbsProfile g) (h0 : 0 < l) (h1 : l ≤ 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (rect B g l)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q) := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) q hq
  have hs := contMDiffOn_σ_comp B (contDiff_band (l := l) hg)
    fun x (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) => (sqNorm_band hg hx.1).1
  have hc := mfderiv_comp_mfderivWithin q
    ((B.isSpaceModel.1 (rect B g l q)).mdifferentiableAt (by simp))
    ((hs q hq).mdifferentiableWithinAt (by simp)) hu.uniqueMDiffWithinAt
  have hEq : EqOn (B.ι ∘ rect B g l) (band g l) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun x hx => ι_rect B hg hx.1
  have hc' := (mfderivWithin_congr hEq (hEq hq)).symm.trans hc
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv hu
    ((contDiff_band hg).differentiable (by simp) q)] at hc'
  intro v w h
  exact injective_fderiv_band hg h0 h1 hq.2 ((DFunLike.congr_fun hc' v).trans
    ((congrArg _ h).trans (DFunLike.congr_fun hc' w).symm))

/-- The sign of a pole gives the end of the band there. -/
theorem band_of_pole (hg : IsAbsProfile g) (e : Fin 2) {r : ℝ} (hr : 1 / 2 ≤ r) (t : ℝ) :
    band g l ((1 - SpherePoints.poleSign e * r) / 2, t) =
      (r * SpherePoints.curve e (-(l * t)) 0, r * SpherePoints.curve e (-(l * t)) 1,
        r * SpherePoints.curve e (-(l * t)) 2) := by
  have hu : 1 - 2 * ((1 - SpherePoints.poleSign e * r) / 2) = SpherePoints.poleSign e * r := by ring
  have ha : |SpherePoints.poleSign e * r| = r := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)]
    fin_cases e <;> simp [SpherePoints.poleSign]
  simp only [band, hu, hg.eq_abs _ (ha.symm ▸ hr), ha, SpherePoints.curve, Real.sin_neg,
    Real.cos_neg, Matrix.cons_val]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · simp; ring

/-- At its ends the band runs against the arcs round the poles. -/
theorem rect_end (hg : IsAbsProfile g) (e : Fin 2) (t : ℝ) :
    rect B g l (if e = 0 then 0 else 1, t) =
      B.W.outCollar (Manifold.halfLineMk 0, SpherePoints.arc e (-(l * t))) := by
  have h := band_of_pole (l := l) hg e (r := 1) (by norm_num) t
  have he : (1 - SpherePoints.poleSign e * 1) / 2 = if e = 0 then 0 else 1 := by
    fin_cases e <;> norm_num [SpherePoints.poleSign]
  rw [he] at h
  simp only [one_mul] at h
  exact (congrArg B.σ (h.trans (B.ι_outEnd (SpherePoints.arc e (-(l * t)))).symm)).trans (B.σ_ι _)

/-- Near the sphere the band lies over its ends. -/
theorem outCollar_mem_iff (hg : IsAbsProfile g) {h : ℝ} (hh : 0 ≤ h)
    (hh' : h < 1 / 8) (y : SpherePoints.sphereSurface.surface.carrier) :
    B.W.outCollar (Manifold.halfLineMk h, y) ∈ rect B g l '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ↔
      ∃ e : Fin 2, ∃ t ∈ Icc (-1 : ℝ) 1, SpherePoints.arc e (l * t) = y := by
  have hc : (Manifold.halfLineMk h).1 0 = h := Manifold.halfLineCoord_mk_of_nonneg hh
  have hι := fun y => B.ι_outCollar (Manifold.halfLineMk h) (by rwa [hc]) y
  simp only [hc] at hι
  constructor
  · rintro ⟨q, hq, he⟩
    have h2 := (ι_rect B hg hq.1).symm.trans ((congrArg B.ι he).trans (hι y))
    have hn : BallTangle.sqNorm (band g l q) = (1 - h) ^ 2 := by
      rw [h2, BallTangle.sqNorm]
      linear_combination (1 - h) ^ 2 * BallTangle.sum_sq_coe y
    set u := 1 - 2 * q.1 with hu
    have hT := Real.sin_sq_add_cos_sq (l * q.2)
    have hn' : BallTangle.sqNorm (band g l q) = g u ^ 2 * Real.sin (l * q.2) ^ 2 +
        u ^ 2 * Real.cos (l * q.2) ^ 2 := by
      simp only [BallTangle.sqNorm, band]; ring
    have hhalf : 1 / 2 ≤ |u| := by
      by_contra hlt
      rw [not_le] at hlt
      have hu2 : u ^ 2 < 1 / 4 := by nlinarith [sq_abs u, abs_nonneg u]
      have hgu : g u ≤ 1 / 2 := by
        refine (hg.mono u (1 / 2) (by linarith)).trans ?_
        rw [hg.eq_abs (1 / 2) (le_abs_self _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hgu2 : g u ^ 2 ≤ 1 / 4 := by nlinarith [hg.pos u]
      nlinarith [sq_nonneg (Real.sin (l * q.2)), sq_nonneg (Real.cos (l * q.2))]
    obtain ⟨e, he⟩ : ∃ e : Fin 2, SpherePoints.poleSign e * |u| = u := by
      rcases le_or_gt 0 u with h | h
      · exact ⟨0, by simp [SpherePoints.poleSign, abs_of_nonneg h]⟩
      · exact ⟨1, by simp [SpherePoints.poleSign, abs_of_neg h]⟩
    have hq1 : q = ((1 - SpherePoints.poleSign e * |u|) / 2, q.2) :=
      Prod.ext (by rw [he, hu]; ring) rfl
    have hb := band_of_pole (l := l) hg e hhalf q.2
    rw [← hq1] at hb
    have hr : |u| = 1 - h := by
      refine (sq_eq_sq₀ (abs_nonneg _) (by linarith)).1 ?_
      rw [← hn, hn', hg.eq_abs u hhalf, sq_abs]
      linear_combination (-(u ^ 2)) * hT
    rw [hb, hr] at h2
    obtain ⟨e0, e12⟩ := Prod.mk.inj h2
    obtain ⟨e1, e2⟩ := Prod.mk.inj e12
    have hne : (1 - h : ℝ) ≠ 0 := by linarith
    refine ⟨e, -q.2, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩, Subtype.ext ?_⟩
    show SpherePoints.curve e (l * -q.2) = y.1
    rw [mul_neg]
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hne e0
    · exact mul_left_cancel₀ hne e1
    · exact mul_left_cancel₀ hne e2
  · rintro ⟨e, t, ht, rfl⟩
    refine ⟨((1 - SpherePoints.poleSign e * (1 - h)) / 2, -t),
      ⟨?_, by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    · fin_cases e <;> simp [SpherePoints.poleSign] <;> constructor <;> linarith
    · refine (congrArg B.σ ?_).trans (B.σ_ι _)
      rw [band_of_pole hg e (by linarith) (-t), hι, mul_neg, neg_neg]
      rfl

/-- **The band is a relative framed link** with its ends as framed points: the first one run
along the arc round its pole and the second one against it. -/
theorem isRelLinkParam_rect (hg : IsAbsProfile g) (h0 : 0 < l) (h1 : l ≤ 1) {k : ℕ}
    {ξ : Fin k → ℝ → B.W.carrier} {i₀ i₁ : Fin k} (hi : ∀ i, i = i₀ ∨ i = i₁)
    (hξ₀ : ∀ t ∈ Icc (-1 : ℝ) 1,
      ξ i₀ t = B.W.outCollar (Manifold.halfLineMk 0, SpherePoints.arc 0 (l * t)))
    (hξ₁ : ∀ t ∈ Icc (-1 : ℝ) 1,
      ξ i₁ t = B.W.outCollar (Manifold.halfLineMk 0, SpherePoints.arc 1 (-(l * t)))) :
    Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ (Fin.elim0 : Fin 0 → ℝ × ℝ → B.W.carrier)
      fun _ : Fin 1 => rect B g l := by
  have e0 : ∀ t, rect B g l (0, t) = _ := rect_end B (l := l) hg 0
  have e1 : ∀ t, rect B g l (1, t) = _ := rect_end B (l := l) hg 1
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0,
    fun _ => contMDiffOn_σ_comp B (contDiff_band hg) fun q hq => (sqNorm_band hg hq.1).1,
    fun _ q hq => injective_mfderivWithin_rect B hg h0 h1 hq,
    fun j j' q hq q' hq' h => ⟨Subsingleton.elim _ _, eq_of_band_eq hg h0 h1 hq.2 hq'.2 ?_⟩,
    fun i => i.elim0, fun _ q hq => ⟨mem_univ _, ?_⟩, fun _ => ⟨i₀, i₁, fun t ht => ⟨?_, ?_⟩⟩,
    fun i => ⟨0, ?_⟩⟩
  · rw [← ι_rect B hg hq.1, ← ι_rect B hg hq'.1]
    exact congrArg B.ι h
  · rw [Skein.regionBoundary, frontier_univ, empty_union, univ_inter, BallTangle.mem_boundary_iff,
      ι_rect B hg hq.1]
    exact (sqNorm_band hg hq.1).2
  · exact (e0 t).trans (by rw [hξ₀ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, mul_neg])
  · exact (e1 t).trans (hξ₁ t ht).symm
  · rcases hi i with rfl | rfl
    · exact Or.inl ((e0 0).trans (by rw [hξ₀ 0 hz, mul_zero, neg_zero]))
    · exact Or.inr ((e1 0).trans (hξ₁ 0 hz).symm)

/-- The band leaves the sphere along the radii, so it is transverse to it. -/
theorem isTransverseToBoundary_rect (hg : IsAbsProfile g) :
    Skein.IsTransverseToBoundary (𝓡∂ (2 + 1)) univ fun _ : Fin 1 => rect B g l := by
  refine .of_hasDerivWithinAt (fun _ => contMDiffOn_σ_comp B (contDiff_band hg) fun q hq =>
    (sqNorm_band hg hq.1).1) fun _ s hs t _ => ?_
  have hs01 : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
  have h1 : ∀ t, 1 - BallTangle.sqNorm (B.ι (rect B g l (s, t))) = 0 := fun t => by
    rw [ι_rect B hg (q := (s, t)) hs01, (sqNorm_band hg (q := (s, t)) hs01).2.2 hs, sub_self]
  refine ⟨fun x => 1 - BallTangle.sqNorm (B.ι x), 4 * (1 - 2 * s), ?_, ?_, ?_, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> norm_num
  · have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 - BallTangle.sqNorm p := by
      unfold BallTangle.sqNorm
      fun_prop
    exact (hn.contMDiff.comp B.isSpaceModel.1).mdifferentiableAt (by simp)
  · exact fun t' _ => (h1 t').trans (h1 t).symm
  · have hd : HasDerivAt (fun u => 1 - (1 - 2 * u) ^ 2) (4 * (1 - 2 * s)) s :=
      ((((hasDerivAt_id' s).const_mul 2).const_sub 1).pow 2).const_sub 1 |>.congr_deriv (by
        norm_num
        ring)
    have hv : ∀ u ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ |1 - 2 * u| →
        1 - BallTangle.sqNorm (B.ι (rect B g l (u, t))) = 1 - (1 - 2 * u) ^ 2 := fun u hu h => by
      rw [ι_rect B hg (q := (u, t)) hu, BallTangle.sqNorm, band, hg.eq_abs _ h]
      linear_combination (-Real.sin (l * t) ^ 2) * sq_abs (1 - 2 * u) -
        (1 - 2 * u) ^ 2 * Real.sin_sq_add_cos_sq (l * t)
    have hs2 : 1 / 2 < |1 - 2 * s| := by rcases hs with rfl | rfl <;> norm_num
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hv s hs01 hs2.le)
    have hc : Continuous fun u : ℝ => |1 - 2 * u| := by fun_prop
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds hs2))] with u hu hu2
    exact hv u hu hu2.le
  · refine Filter.Eventually.of_forall fun x hx hb => ?_
    rw [Skein.regionBoundary, frontier_univ, empty_union, univ_inter,
      BallTangle.mem_boundary_iff] at hb
    have hx' : 1 - BallTangle.sqNorm (B.ι (rect B g l (s, t))) < 1 - BallTangle.sqNorm (B.ι x) := hx
    rw [h1, hb, sub_self] at hx'
    exact hx'.false

end FurtherTheorems.GraphLikeBasis.BallArc
