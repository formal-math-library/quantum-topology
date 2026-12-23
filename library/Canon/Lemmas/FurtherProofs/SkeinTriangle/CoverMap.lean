/-
A map to the branched double cover of the three changes of a crossing.
-/
import Canon.Lemmas.Manifold.SmoothRoot
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Axis
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Cone
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Stretch

/-!
# A map to the branched double cover

The lines over the interior of the ball are known.  On each line a vector is chosen so that the
diagonal of its symmetric matrix has the right size.  Far from the core of the solid tori it is also
stretched, in order to reach the places outside the ball.

## Main definitions

* `FurtherProofs.SkeinTriangle.tripleRadius`: the size of the diagonal at a time and a place.
* `FurtherProofs.SkeinTriangle.padding`: the number by which the squares of the coordinates grow,
  at a given distance from the core.
* `FurtherProofs.SkeinTriangle.coverMap h τ c m`: the map, when the lines are given by `m`.

## Main results

* `FurtherProofs.SkeinTriangle.IsInnerMap.coneMap_coverMap`: the symmetric matrices.
* `FurtherProofs.SkeinTriangle.IsInnerMap.contMDiffAt_coverMap`: the map is smooth.
-/

open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (pairing)
open FurtherProofs.InstantonKnot.Circuit
open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Fin 3 → ℝ} {p : ProjectivePlane}

/-! ### The size of the diagonal -/

/-- The size of the diagonal at a time and a place. -/
def tripleRadius (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (τ : Fin 3 → ℝ)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ := h (x.1 - τ (change τ x.1), x.2)

section

variable (hh : IsSaddleRadius h)
include hh

theorem tripleRadius_nonneg (x : ℝ × EuclideanSpace ℝ (Fin 3)) : 0 ≤ tripleRadius h τ x := by
  obtain hx | hx := lt_or_ge (‖x.2‖ ^ 2) (7 / 8)
  · exact (hh.pos _ hx).le
  · exact (hh.eq_zero _ hx).ge

theorem contDiff_tripleRadius (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) :
    ContDiff ℝ ∞ (tripleRadius h τ) := by
  let F (_ : Fin 3) (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) := h (s, q)
  have hF (j : Fin 3) {s s' : ℝ} (hs : 7 / 8 ≤ s) (hs' : s' ≤ 1 / 8) : F (j + 1) s = F j s' :=
    funext fun q => (hh.eq_of_rest q (Or.inr hs)).trans (hh.eq_of_rest q (Or.inl hs')).symm
  exact contDiff_iff_contDiffAt.2 fun x => (hh.contDiff.comp ((contDiff_fst.sub
    contDiff_const).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq
      ((continuous_fst.continuousAt.eventually (eventually_change_eq h₁ h₀ hF x.1)).mono
        fun y hy => congrFun hy y.2)

/-- Before and after the changes the size depends only on the place. -/
theorem tripleRadius_of_notMem (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) {t : ℝ}
    (ht : t ∉ Ioo (τ 2) (τ 0 + 1)) (x : EuclideanSpace ℝ (Fin 3)) :
    tripleRadius h τ (t, x) = h (0, x) := by
  obtain ht | ht := not_and_or.1 ht
  · rw [tripleRadius, show change τ t = 2 from if_pos (by linarith)]
    exact hh.eq_of_rest x (Or.inl (by linarith))
  · rw [tripleRadius,
      show change τ t = 0 from (if_neg (by linarith)).trans (if_neg (by linarith))]
    exact hh.eq_of_rest x (Or.inr (by linarith))

variable {a : Fin 3 → ℝ} {q : ProjectivePlane} {s t : ℝ} (hs : 0 < s)
include hs

/-- At most one of the stretched vectors has a diagonal of the right size. -/
theorem strictMono_sub_tripleRadius :
    StrictMono fun l => l * s - tripleRadius h τ (t, stretchPlace a q l) := fun _ _ hl =>
  (sub_lt_sub_right (mul_lt_mul_of_pos_right hl hs) _).trans_le
    (sub_le_sub_left (hh.antitone _ (norm_stretchPlace_le hl.le)) _)

/-- One of the stretched vectors has a diagonal of the right size. -/
theorem exists_sub_tripleRadius_eq_zero :
    ∃ l, l * s - tripleRadius h τ (t, stretchPlace a q l) = 0 := by
  have hc : Continuous fun l => l * s - tripleRadius h τ (t, stretchPlace a q l) :=
    (continuous_id.mul continuous_const).sub (hh.contDiff.continuous.comp
      ((continuous_const (y := t - τ (change τ t))).prodMk continuous_stretchPlace))
  refine mem_range_of_exists_le_of_exists_ge hc ⟨0, ?_⟩ ⟨tripleRadius h τ (t, 0) / s, ?_⟩
  · rw [zero_mul, zero_sub, neg_nonpos]
    exact tripleRadius_nonneg hh _
  · rw [div_mul_cancel₀ _ hs.ne', sub_nonneg]
    exact hh.antitone _ (by simp)

end

/-! ### The padding -/

/-- The number by which the squares of the coordinates grow at the distance `x` from the core. -/
def padding (x : ℝ) : ℝ := x * expNegInvGlue (x - 1)

theorem padding_eq_zero {x : ℝ} (hx : x ≤ 1) : padding x = 0 := by
  rw [padding, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hx), mul_zero]

theorem padding_pos {x : ℝ} (hx : 1 < x) : 0 < padding x :=
  mul_pos (one_pos.trans hx) (expNegInvGlue.pos_of_pos (sub_pos.2 hx))

theorem padding_nonneg (x : ℝ) : 0 ≤ padding x := by
  obtain hx | hx := le_or_gt x 1
  exacts [(padding_eq_zero hx).ge, (padding_pos hx).le]

theorem one_lt_of_padding_pos {x : ℝ} (hx : 0 < padding x) : 1 < x := by
  by_contra! h
  exact hx.ne' (padding_eq_zero h)

theorem contDiff_padding : ContDiff ℝ ∞ padding :=
  contDiff_id.mul (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))

/-! ### The map -/

variable {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} {m : ProjectivePlane → ProjectivePlane}

/-- The padding, divided by the squares of the coordinates. -/
def coverWeight (m : ProjectivePlane → ProjectivePlane) (p : ProjectivePlane) (j : Fin 3) : ℝ :=
  padding ‖(tube 0 p).2‖ / share j (m p)

/-- The size of the diagonal for the vector of length one. -/
def coverSize (τ : Fin 3 → ℝ) (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞)
    (m : ProjectivePlane → ProjectivePlane) (p : ProjectivePlane) : ℝ :=
  ((coneMap (1, m p)).1 / tripleAxis τ (c.symm (angle p))).re

/-- The factor with which the size of the diagonal is right. -/
def coverFactor (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (τ : Fin 3 → ℝ)
    (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞) (m : ProjectivePlane → ProjectivePlane)
    (p : ProjectivePlane) : ℝ :=
  Function.invFun (fun l => l * coverSize τ c m p -
    tripleRadius h τ (c.symm (angle p), stretchPlace (coverWeight m p) (m p) l)) 0

/-- The vector over the time and the place of a point of the plane. -/
def coverMap (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (τ : Fin 3 → ℝ)
    (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞) (m : ProjectivePlane → ProjectivePlane)
    (p : ProjectivePlane) : ℝ × ProjectivePlane :=
  stretch (coverWeight m p) (m p) (coverFactor h τ c m p)

theorem coverWeight_nonneg (m : ProjectivePlane → ProjectivePlane) (p : ProjectivePlane)
    (j : Fin 3) : 0 ≤ coverWeight m p j := div_nonneg (padding_nonneg _) (share_nonneg _ _)

/-- The line in the interior of the ball comes back from the vector. -/
theorem monomial_coverMap : monomial (Equiv.refl _)
    (fun j => -Real.log √(coverFactor h τ c m p + coverWeight m p j)) (coverMap h τ c m p).2 =
      m p := by
  refine monomial_monomial.trans ?_
  simp only [Equiv.refl_apply, neg_add_cancel]
  exact monomial_refl

namespace IsInnerMap

variable (hm : IsInnerMap τ c m) (hp : p ∈ cutPlane)
include hm hp

theorem coverSize_spec : 0 < coverSize τ c m p ∧
    (coneMap (1, m p)).1 = coverSize τ c m p * tripleAxis τ (c.symm (angle p)) := by
  obtain ⟨s, hs, h⟩ := hm.exists_eq_mul hp
  have h1 : coverSize τ c m p = s := by
    rw [coverSize, h, mul_div_cancel_right₀ _ (tripleAxis_ne_zero τ _), Complex.ofReal_re]
  rw [h1]
  exact ⟨hs, h⟩

/-- Off the core no coordinate vanishes. -/
theorem share_ne_zero (hw : (tube 0 p).2 ≠ 0) (j : Fin 3) : share j (m p) ≠ 0 := by
  obtain ⟨r, hr⟩ := hm.exists_eq_monomial hp
  exact hr ▸ (tube_ne_zero_iff hp.1 _ r).1 hw j

theorem coverWeight_mul_share (j : Fin 3) :
    coverWeight m p j * share j (m p) = padding ‖(tube 0 p).2‖ := by
  by_cases hw : (tube 0 p).2 = 0
  · rw [coverWeight, hw, norm_zero, padding_eq_zero zero_le_one, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ (hm.share_ne_zero hp hw j)

theorem coverMap_fst :
    (coverMap h τ c m p).1 = coverFactor h τ c m p + 3 * padding ‖(tube 0 p).2‖ :=
  stretch_fst (hm.coverWeight_mul_share hp)

theorem exists_coverMap_eq_monomial :
    ∃ r, (coverMap h τ c m p).2 = monomial (Equiv.swap 1 2) r p := by
  obtain ⟨r, hr⟩ := hm.exists_eq_monomial hp
  exact ⟨_, (congrArg (monomial (Equiv.refl _) _) hr).trans monomial_monomial⟩

variable (hh : IsSaddleRadius h)
include hh

theorem coverFactor_mul_coverSize : coverFactor h τ c m p * coverSize τ c m p = tripleRadius h τ
    (c.symm (angle p), stretchPlace (coverWeight m p) (m p) (coverFactor h τ c m p)) :=
  sub_eq_zero.1 (Function.invFun_eq
    (exists_sub_tripleRadius_eq_zero hh (hm.coverSize_spec hp).1))

/-- There is only one factor. -/
theorem coverFactor_eq {l : ℝ} (hl : l * coverSize τ c m p =
    tripleRadius h τ (c.symm (angle p), stretchPlace (coverWeight m p) (m p) l)) :
    coverFactor h τ c m p = l :=
  (strictMono_sub_tripleRadius hh (hm.coverSize_spec hp).1).injective
    ((sub_eq_zero.2 (hm.coverFactor_mul_coverSize hp hh)).trans (sub_eq_zero.2 hl).symm)

theorem coverFactor_nonneg : 0 ≤ coverFactor h τ c m p :=
  nonneg_of_mul_nonneg_left
    ((tripleRadius_nonneg hh _).trans_eq (hm.coverFactor_mul_coverSize hp hh).symm)
    (hm.coverSize_spec hp).1

/-- Outside the ball the vectors are padded. -/
theorem padding_pos_of_coverFactor_eq_zero (hf : coverFactor h τ c m p = 0) :
    0 < padding ‖(tube 0 p).2‖ := by
  refine (padding_nonneg _).lt_of_ne' fun h0 => ?_
  have h1 := hm.coverFactor_mul_coverSize hp hh
  have h2 : stretchPlace (coverWeight m p) (m p) 0 = 0 :=
    PiLp.ext fun k => by simp [stretchPlace, coverWeight, h0]
  rw [hf, zero_mul, h2] at h1
  exact (hh.pos _ (by norm_num)).ne h1

theorem coverFactor_add_pos (j : Fin 3) : 0 < coverFactor h τ c m p + coverWeight m p j := by
  have h1 := hm.coverFactor_nonneg hp hh
  refine (add_nonneg h1 (coverWeight_nonneg m p j)).lt_of_ne' fun h0 => ?_
  obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg h1 (coverWeight_nonneg m p j)).1 h0
  have h4 := hm.coverWeight_mul_share hp j
  rw [h3, zero_mul] at h4
  exact (hm.padding_pos_of_coverFactor_eq_zero hp hh h2).ne h4

theorem coverMap_pos : 0 < (coverMap h τ c m p).1 := by
  rw [hm.coverMap_fst hp]
  obtain h1 | h1 := (hm.coverFactor_nonneg hp hh).eq_or_lt
  · linarith [hm.padding_pos_of_coverFactor_eq_zero hp hh h1.symm]
  · linarith [padding_nonneg ‖(tube 0 p).2‖]

theorem coneMap_coverMap : coneMap (coverMap h τ c m p) =
    (coverFactor h τ c m p * (coneMap (1, m p)).1,
      √3 • stretchPlace (coverWeight m p) (m p) (coverFactor h τ c m p)) :=
  coneMap_stretch (hm.coverFactor_add_pos hp hh) (hm.coverWeight_mul_share hp)

theorem tripleProj_coverMap : tripleProj c (coverMap h τ c m) p =
    (c.symm (angle p), stretchPlace (coverWeight m p) (m p) (coverFactor h τ c m p)) := by
  rw [tripleProj, hm.coneMap_coverMap hp hh, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- **The matrices of the vectors** are those of the three changes. -/
theorem coneMap_coverMap_eq :
    coneMap (coverMap h τ c m p) = tripleMap h τ (tripleProj c (coverMap h τ c m) p) := by
  rw [hm.tripleProj_coverMap hp hh, hm.coneMap_coverMap hp hh, (hm.coverSize_spec hp).2,
    ← mul_assoc, ← Complex.ofReal_mul, hm.coverFactor_mul_coverSize hp hh]
  rfl

end IsInnerMap

/-! ### Smoothness -/

theorem IsClock.contMDiffAt_symm (hc : IsClock τ c) {z : Circle} (hz : z ≠ -1) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm z :=
  c.symm.contMDiffOn_toFun.contMDiffAt (c.open_target.mem_nhds (hc.target_eq ▸ hz))

theorem IsClock.contMDiffAt_time (hc : IsClock τ c) (hp : p ∈ cutPlane) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => c.symm (angle p)) p :=
  (hc.contMDiffAt_symm hp.2).comp p (contMDiffAt_angle hp.1)

theorem contDiffAt_re_div {z : ℂ × ℂ} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => (z.1 / z.2).re) z := by
  simp only [div_eq_mul_inv]
  exact Complex.reCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.mul (contDiffAt_snd.inv hz))

section

variable (hp : p ∈ cutPlane)
include hp

theorem eventually_padding_eq_zero (hw : (tube 0 p).2 = 0) :
    ∀ᶠ p' in 𝓝 p, padding ‖(tube 0 p').2‖ = 0 := by
  have h1 : ContinuousAt (fun p => ‖(tube 0 p).2‖) p := by
    simp only [norm_tube]
    exact (((continuous_share 0).mul (continuous_share 1)).mul
      (continuous_share 2)).sqrt.continuousAt.div continuous_imbalance.norm.continuousAt
        (norm_ne_zero_iff.2 hp.1)
  exact (h1.eventually (gt_mem_nhds (show ‖(tube 0 p).2‖ < 1 by simp [hw]))).mono
    fun p' hp' => padding_eq_zero hp'.le

/-- Off the core the distance from it is smooth. -/
theorem contMDiffAt_norm_tube (hw : (tube 0 p).2 ≠ 0) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ‖(tube 0 p).2‖) p := by
  have h1 := share_ne_zero_of_tube_ne_zero hw
  exact ((contDiffAt_norm ℝ hw).contMDiffAt (x := (tube 0 p).2)).comp p
    (contMDiffAt_chart hp.1 (h1 1) (h1 2)).snd.snd

end

namespace IsInnerMap

variable (hm : IsInnerMap τ c m) (hp : p ∈ cutPlane)
include hm hp

theorem contMDiffAt : ContMDiffAt (𝓡 4) (𝓡 4) ∞ m p :=
  hm.contMDiffOn.contMDiffAt (isOpen_cutPlane.mem_nhds hp)

theorem contMDiffAt_share (j : Fin 3) : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => share j (m p)) p :=
  (contMDiff_share j).contMDiffAt.comp p (hm.contMDiffAt hp)

theorem contMDiffAt_coverWeight : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) ∞ (coverWeight m) p := by
  refine contMDiffAt_pi_space.2 fun j => ?_
  by_cases hw : (tube 0 p).2 = 0
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_padding_eq_zero hp hw] with p' hp'
    rw [coverWeight, hp', zero_div]
  · exact ContMDiffAt.div₀ (contDiff_padding.contMDiff.contMDiffAt.comp p
      (contMDiffAt_norm_tube hp hw)) (hm.contMDiffAt_share hp j) (hm.share_ne_zero hp hw j)

variable (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0)
include hc h₁ h₀

theorem contMDiffAt_coverSize : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (coverSize τ c m) p := by
  have h1 := (contDiff_tripleAxis h₁ h₀).contMDiff.contMDiffAt.comp p (hc.contMDiffAt_time hp)
  have h2 := (contDiff_fst.contMDiff.comp contMDiff_coneMap).contMDiffAt.comp p
    ((contMDiffAt_const (c := (1 : ℝ))).prodMk (hm.contMDiffAt hp))
  exact ContMDiffAt.comp (g := fun z : ℂ × ℂ => (z.1 / z.2).re) p
    (contDiffAt_re_div (tripleAxis_ne_zero τ _)).contMDiffAt (h2.prodMk_space h1)

variable (hh : IsSaddleRadius h)
include hh

/-- The factor is a simple root of an equation, so it is smooth. -/
theorem contMDiffAt_coverFactor : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (coverFactor h τ c m) p := by
  have hp' := isOpen_cutPlane.eventually_mem hp
  let G (x : ℝ × ℝ × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := x.1 * x.2.1 -
    tripleRadius h τ (x.2.2.1, WithLp.toLp 2 fun k =>
      (√3)⁻¹ * (√(x.1 + x.2.2.2.1 (k + 1)) * √(x.1 + x.2.2.2.1 (k + 2)) * x.2.2.2.2 k))
  let T (p : ProjectivePlane) : ℝ × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    (coverSize τ c m p, c.symm (angle p), coverWeight m p,
      fun k => (pairing (m p) (k + 1, k + 2)).re)
  have hT : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞ T p :=
    (hm.contMDiffAt_coverSize hp hc h₁ h₀).prodMk_space ((hc.contMDiffAt_time hp).prodMk_space
      ((hm.contMDiffAt_coverWeight hp).prodMk_space (contMDiffAt_pi_space.2 fun k =>
        (Complex.reCLM.contDiff.contMDiff.comp (contMDiff_pairing _ _)).contMDiffAt.comp p
          (hm.contMDiffAt hp))))
  have hR := contDiff_tripleRadius hh h₁ h₀
  have hG : Continuous G := by
    have := hR.continuous
    fun_prop
  have hG' : ContDiffAt ℝ ∞ G (coverFactor h τ c m p, T p) := by
    have h1 (j : Fin 3) : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        √(x.1 + x.2.2.2.1 j)) (coverFactor h τ c m p, T p) :=
      ContDiffAt.sqrt (by fun_prop) (hm.coverFactor_add_pos hp hh j).ne'
    exact (contDiffAt_fst.mul contDiffAt_snd.fst).sub (hR.contDiffAt.comp _
      (contDiffAt_snd.snd.fst.prodMk (contDiffAt_euclidean.2 fun k =>
        contDiffAt_const.mul (((h1 _).mul (h1 _)).mul (by fun_prop)))))
  have hF (p' : ProjectivePlane) (hp' : p' ∈ cutPlane) : StrictMono fun l => G (l, T p') :=
    strictMono_sub_tripleRadius hh (hm.coverSize_spec hp').1
  have h0 (p' : ProjectivePlane) (hp' : p' ∈ cutPlane) : G (coverFactor h τ c m p', T p') = 0 :=
    sub_eq_zero.2 (hm.coverFactor_mul_coverSize hp' hh)
  have hl (l : ℝ) : ContinuousAt (fun p => G (l, T p)) p :=
    hG.continuousAt.comp (continuousAt_const.prodMk hT.continuousAt)
  have hd : DifferentiableAt ℝ (fun l => G (l, T p)) (coverFactor h τ c m p) :=
    DifferentiableAt.comp (f := fun l => (l, T p)) _ (hG'.differentiableAt (by simp))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hd' := (hd.hasDerivAt.sub ((hasDerivAt_id _).mul_const
    (coverSize τ c m p))).nonneg_of_monotone fun l l' hll' => by
      simp only [G, T, Pi.sub_apply, id_eq, sub_sub_cancel_left]
      exact neg_le_neg
        (hh.antitone _ (norm_stretchPlace_le (a := coverWeight m p) (q := m p) hll'))
  refine Manifold.contMDiffAt_root (F := fun l p => G (l, T p)) ?_ hd.hasDerivAt ?_ ?_
    (hp'.mono h0)
  · exact ContMDiffAt.comp (f := fun x : ℝ × ProjectivePlane => (x.1, T x.2)) _ hG'.contMDiffAt
      (contMDiffAt_fst.prodMk_space
        (ContMDiffAt.comp (f := Prod.snd) (coverFactor h τ c m p, p) hT contMDiffAt_snd))
  · linarith [(hm.coverSize_spec hp).1]
  · refine tendsto_order.2 ⟨fun l hll => ?_, fun l hll => ?_⟩
    · filter_upwards [hp', (hl l).eventually (gt_mem_nhds ((hF p hp hll).trans_eq (h0 p hp)))]
        with p' hp' h2
      exact (hF p' hp').lt_iff_lt.1 (h2.trans_eq (h0 p' hp').symm)
    · filter_upwards [hp', (hl l).eventually (lt_mem_nhds ((h0 p hp).symm.trans_lt (hF p hp hll)))]
        with p' hp' h2
      exact (hF p' hp').lt_iff_lt.1 ((h0 p' hp').trans_lt h2)

theorem contMDiffAt_coverFactor_add (j : Fin 3) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => coverFactor h τ c m p + coverWeight m p j) p :=
  (hm.contMDiffAt_coverFactor hp hc h₁ h₀ hh).add
    (contMDiffAt_pi_space.1 (hm.contMDiffAt_coverWeight hp) j)

/-- **The map is smooth.** -/
theorem contMDiffAt_coverMap :
    ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ (coverMap h τ c m) p := by
  have h1 := hm.contMDiffAt_coverFactor_add hp hc h₁ h₀ hh
  have h2 (j : Fin 3) := (h1 j).mul (hm.contMDiffAt_share hp j)
  have h3 : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p j => Real.log √(coverFactor h τ c m p + coverWeight m p j)) p :=
    contMDiffAt_pi_space.2 fun j => by
      have h3 := hm.coverFactor_add_pos hp hh j
      have h4 : ContDiffAt ℝ ∞ (fun x => Real.log √x) (coverFactor h τ c m p + coverWeight m p j) :=
        (contDiffAt_id.sqrt h3.ne').log (Real.sqrt_pos.2 h3).ne'
      exact ContMDiffAt.comp (g := fun x => Real.log √x) p h4.contMDiffAt (h1 j)
  refine ContMDiffAt.prodMk ?_ ((contMDiff_monomial _).contMDiffAt.comp p
    (h3.prodMk (hm.contMDiffAt hp)))
  simp only [Fin.sum_univ_three]
  exact ((h2 0).add (h2 1)).add (h2 2)

end IsInnerMap

end FurtherProofs.SkeinTriangle
