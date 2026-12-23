/-
The ovals in the middle of a cut edge and their linking numbers.
-/
import Canon.Bridge.Proofs.Clasper.Model.HairpinLoop
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.CutLoops

/-!
# Ovals in the middle of an edge

In the middle of an edge of a clasper two ovals cross, one in each of the two planes through the
axis of the edge.  They are the cores of the two new leaves of a cut edge, before they are moved.
Drawn in to the edge, each of them closes the half of the edge on its side.  In all cases the two
closed curves have linking number `-1`.

## Main definitions

* `FurtherTheorems.LMOFunctor.cutOval`: the two ovals, drawn in to the edge or not.

## Main results

* `FurtherTheorems.LMOFunctor.linkingIntegral_cutOval`: the linking numbers.
* `FurtherTheorems.LMOFunctor.range_cutOval`: the ovals are the cores of the new leaves.
* `FurtherTheorems.LMOFunctor.exists_mem_hairpin`, `FurtherTheorems.LMOFunctor.cutOval_mem_joint`: drawn
  in to the edge, they run along its halves and in its joints.
-/

open Set Real Canon.Clasper FiniteTypeFoundations

open Canon.ClaspModel (clamp clamp_neg clamp_props contDiff_clamp exists_hasDerivAt_clamp)

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- The map of the axis of an edge which draws it in to the edge if `c` is true. -/
def drawIn (c : Bool) : ℝ → ℝ := if c then clamp 4 6 else id

/-- Drawing in is smooth. -/
theorem contDiff_drawIn (c : Bool) : ContDiff ℝ 2 (drawIn c) := by
  cases c
  · exact contDiff_id
  · exact contDiff_clamp.of_le ENat.LEInfty.out

/-- Drawing in keeps the order of the axis. -/
theorem strictMono_drawIn (c : Bool) : StrictMono (drawIn c) := by
  cases c
  · exact strictMono_id
  · refine strictMono_of_deriv_pos fun t => ?_
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp (b := 4) (B := 6) (by norm_num) (by norm_num) t
    exact hd.trans_eq h.deriv.symm

/-- Drawing in does not move the points up to the joints. -/
theorem drawIn_eq (c : Bool) {x : ℝ} (h : |x| ≤ 4) : drawIn c x = x := by
  cases c
  · rfl
  · exact (clamp_props (by norm_num) (by norm_num) x).1 h

/-- The two ovals in the middle of an edge, drawn in to the edge if `c` is true. -/
def cutOval (c b : Bool) (z : Circle) : Space :=
  if b then !₂[drawIn c (-5 + 13 / 2 * (z : ℂ).re), ovalHeight z, 0]
  else !₂[drawIn c (5 + 13 / 2 * (z : ℂ).re), 0, ovalHeight z]

/-- **The two ovals are disjoint and have linking number `-1`.** -/
theorem linkingIntegral_cutOval (c c' : Bool) :
    (∀ z w, cutOval c true z ≠ cutOval c' false w) ∧
      Knot.linkingIntegral (fun t => cutOval c true (Circle.exp t))
        (fun t => cutOval c' false (Circle.exp t)) = -(4 * π) := by
  have h₁ : drawIn c (-(23 / 2)) < drawIn c' (-(3 / 2)) :=
    (strictMono_drawIn c (by norm_num : -(23 / 2 : ℝ) < -(3 / 2))).trans_eq
      ((drawIn_eq c (by norm_num)).trans (drawIn_eq c' (by norm_num)).symm)
  have h₂ : drawIn c' (-(3 / 2)) < drawIn c (3 / 2) := by
    rw [drawIn_eq c (by norm_num), drawIn_eq c' (by norm_num)]
    norm_num
  have h₃ : drawIn c (3 / 2) < drawIn c' (23 / 2) :=
    ((drawIn_eq c (by norm_num)).trans (drawIn_eq c' (by norm_num)).symm).trans_lt
      (strictMono_drawIn c' (by norm_num))
  let r : ℝ → ℝ := fun x => √(ovalFactor (5 + 13 / 2 * x)) * (13 / 2)
  have hr : ∀ x, 0 < r x := fun x => mul_pos (sqrt_pos.2 (ovalFactor_pos _)) (by norm_num)
  have hrs : ContDiff ℝ 2 r := ((contDiff_sqrt_ovalFactor.comp (contDiff_const.add
    (contDiff_const.mul contDiff_id))).mul contDiff_const).of_le ENat.LEInfty.out
  have hf := contDiff_drawIn c
  have hg := contDiff_drawIn c'
  have hcut : ∀ (c b : Bool) (t : ℝ), cutOval c b (Circle.exp t) =
      if b then !₂[drawIn c (-5 + 13 / 2 * cos t), r (cos t) * sin t, 0]
      else !₂[drawIn c (5 + 13 / 2 * cos t), 0, r (cos t) * sin t] := fun c b t => by
    simp [cutOval, ovalHeight, r, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_assoc]
  let g₁ : ℝ → ℝ → Space := fun v s => !₂[(1 - v) * drawIn c (-5 + 13 / 2 * cos s) + v * cos s,
    ((1 - v) * r (cos s) + v) * sin s, 0]
  let g₂ : ℝ → ℝ → Space := fun v t =>
    !₂[(1 - v) * drawIn c' (5 + 13 / 2 * cos t) + v * (1 + cos t), 0,
      ((1 - v) * r (cos t) + v) * sin t]
  have hne : ∀ v ∈ uIcc (0 : ℝ) 1, ∀ s t, g₁ v s ≠ g₂ v t := fun v hv s t e => by
    rw [uIcc_of_le zero_le_one] at hv
    have hd : ∀ d : ℝ, 0 < d → 0 < (1 - v) * d + v := fun d hd => by
      rcases hv.2.lt_or_eq with h | h
      · linarith [mul_pos (sub_pos.2 h) hd, hv.1]
      · simp [h]
    have e0 := congrArg (fun x : Space => x 0) e
    have e1 := congrArg (fun x : Space => x 1) e
    have e2 := congrArg (fun x : Space => x 2) e
    simp only [g₁, g₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
    have hs := (mul_eq_zero.1 e1).resolve_left (hd _ (hr _)).ne'
    have ht := (mul_eq_zero.1 e2.symm).resolve_left (hd _ (hr _)).ne'
    rcases sin_eq_zero_iff_cos_eq.1 hs with hs | hs <;>
      rcases sin_eq_zero_iff_cos_eq.1 ht with ht | ht <;> rw [hs, ht] at e0 <;> norm_num at e0
    · linarith [hd _ (sub_pos.2 h₃)]
    · linarith [hd _ (sub_pos.2 h₂)]
    · linarith [hd _ (sub_pos.2 (h₁.trans (h₂.trans h₃))), hv.1]
    · linarith [hd _ (sub_pos.2 h₁)]
  refine ⟨fun z w e => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    refine hne 0 (by simp) s t ?_
    simpa [hcut, g₁, g₂] using e
  · have key := Knot.linkingIntegral_eq_of_disjoint_on_uIcc (u := 0) (u' := 1) (g₁ := g₁) (g₂ := g₂)
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [g₁] <;> fun_prop)
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [g₂] <;> fun_prop)
      (fun v s => by simp [g₁]) (fun v t => by simp [g₂]) hne
    rw [← Knot.linkingIntegral_hopfCurve (show (0 : Fin 2) ≠ 1 by decide)]
    refine Eq.trans ?_ (key.trans (congrArg₂ Knot.linkingIntegral ?_ ?_))
    · simp [g₁, g₂, hcut]
    all_goals funext t; simp [g₁, g₂, Knot.hopfCurve]

/-- The ovals are smooth curves. -/
theorem contDiff_cutOval (c b : Bool) : ContDiff ℝ 2 fun t : ℝ => cutOval c b (Circle.exp t) := by
  have hc := contDiff_drawIn c
  have h : ContDiff ℝ 2 fun t : ℝ => ovalHeight (Complex.exp (t * Complex.I)) :=
    (contDiff_ovalHeight.of_le ENat.LEInfty.out).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  refine contDiff_euclidean.2 fun i => ?_
  cases b <;> fin_cases i <;>
    simp [cutOval, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h, contDiff_const] <;> fun_prop

/-- The ovals are closed curves. -/
theorem continuous_cutOval (c b : Bool) : Continuous (cutOval c b) := by
  have hc := (contDiff_drawIn c).continuous
  have h : Continuous fun z : Circle => ovalHeight z :=
    contDiff_ovalHeight.continuous.comp continuous_subtype_val
  have h' : Continuous fun z : Circle => (z : ℂ).re := by fun_prop
  unfold cutOval
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

/-- The ovals have no double points. -/
theorem injective_cutOval (c b : Bool) : Function.Injective (cutOval c b) := fun z w e => by
  have h0 : (z : ℂ).re = (w : ℂ).re := by
    have e0 := congrArg (fun x : Space => x 0) e
    cases b <;> simpa [cutOval, (strictMono_drawIn c).injective.eq_iff] using e0
  have h1 : ovalHeight z = ovalHeight w := by
    cases b
    · exact congrArg (fun x : Space => x 2) e
    · exact congrArg (fun x : Space => x 1) e
  refine Circle.ext (Complex.ext h0 ?_)
  simpa [ovalHeight, h0, (sqrt_pos.2 (ovalFactor_pos _)).ne'] using h1

/-- The oval in its equation. -/
theorem exists_ovalHeight_eq {x y : ℝ}
    (h : y ^ 2 = ovalFactor (5 + 13 / 2 * x) * (169 / 4 * (1 - x ^ 2))) :
    ∃ z : Circle, (z : ℂ).re = x ∧ ovalHeight z = y := by
  have hr := sqrt_pos.2 (ovalFactor_pos (5 + 13 / 2 * x))
  have hr2 := sq_sqrt (ovalFactor_pos (5 + 13 / 2 * x)).le
  set r := √(ovalFactor (5 + 13 / 2 * x))
  refine ⟨⟨⟨x, 2 / 13 * y / r⟩, mem_sphere_zero_iff_norm.2 ?_⟩, rfl, ?_⟩
  · rw [Complex.norm_def, sqrt_eq_one, Complex.normSq_mk]
    rw [← hr2] at h
    field_simp
    linear_combination (4 : ℝ) * h
  · show r * (13 / 2 * (2 / 13 * y / r)) = y
    field_simp

/-- The ovals are the cores of the new leaves, before these are moved. -/
theorem range_cutOval (b : Bool) :
    range (cutOval false b) = leafPlace b '' hairpin ∪ edgeTurn (!b) '' hairpin := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    have hz := ovalHeight_sq (Circle.normSq_coe z)
    rcases le_total (z : ℂ).re 0 with h | h
    · rw [abs_of_nonpos h] at hz
      have hp : ∀ y, y ^ 2 = ovalHeight z ^ 2 → !₂[5 + 13 / 2 * (z : ℂ).re, y, 0] ∈ hairpin :=
        fun y hy => ⟨by simp; linarith, by simp [hy, hz], rfl⟩
      cases b
      · refine Or.inr ⟨_, hp (ovalHeight z) rfl, ?_⟩
        simp [cutOval, drawIn, edgeTurn]
      · refine Or.inl ⟨_, hp (-ovalHeight z) (neg_sq _), ?_⟩
        ext i
        fin_cases i <;> simp [cutOval, drawIn, leafPlace, edgeTurn, joinMap]
        ring
    · rw [abs_of_nonneg h] at hz
      have hp : ∀ y, y ^ 2 = ovalHeight z ^ 2 → !₂[5 - 13 / 2 * (z : ℂ).re, y, 0] ∈ hairpin :=
        fun y hy => ⟨by simp; linarith, by simp [hy, hz], rfl⟩
      cases b
      · refine Or.inl ⟨_, hp (-ovalHeight z) (neg_sq _), ?_⟩
        ext i
        fin_cases i <;> simp [cutOval, drawIn, leafPlace, edgeTurn, joinMap]
        ring
      · refine Or.inr ⟨_, hp (ovalHeight z) rfl, ?_⟩
        ext i
        fin_cases i <;> simp [cutOval, drawIn, edgeTurn]
        ring
  · have key : ∀ p ∈ hairpin, ∀ ε δ : ℤˣ, ∃ z : Circle,
        13 / 2 * (z : ℂ).re = (ε : ℤ) * (p 0 - 5) ∧ ovalHeight z = (δ : ℤ) * p 1 := by
      rintro p ⟨h0, h1, -⟩ ε δ
      have hsq : ∀ ε : ℤˣ, (((ε : ℤ) : ℝ)) ^ 2 = 1 := fun ε => by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
      have hε : ovalFactor (5 + (ε : ℤ) * (p 0 - 5)) = ovalFactor (p 0) := by
        rcases Int.units_eq_one_or ε with rfl | rfl
        · simp
        · rw [← ovalFactor_symm]
          congr 1
          push_cast
          ring
      obtain ⟨z, hz, hz'⟩ := exists_ovalHeight_eq (x := 2 / 13 * ((ε : ℤ) * (p 0 - 5)))
        (y := (δ : ℤ) * p 1) (by
          rw [mul_pow, hsq, h1, ← ovalFactor_mul h0, ← hε, mul_pow, mul_pow, hsq]
          ring_nf)
      exact ⟨z, by rw [hz]; ring, hz'⟩
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨z, hz, hz'⟩ := key p hp (if b then 1 else -1) (-1)
      refine ⟨z, ?_⟩
      cases b <;> ext i <;> fin_cases i <;>
        simp [cutOval, drawIn, leafPlace, edgeTurn, joinMap, hz, hz', hp.2.2] <;> ring
    · obtain ⟨z, hz, hz'⟩ := key p hp (if b then -1 else 1) 1
      refine ⟨z, ?_⟩
      cases b <;> ext i <;> fin_cases i <;> simp [cutOval, drawIn, edgeTurn, hz, hz', hp.2.2]
      ring

/-- Where on the axis of the edge, as it is seen from the side `b`, a point of the oval lies which
closes the half of the edge at this side. -/
def edgeAbscissa (b : Bool) (z : Circle) : ℝ := 5 + (if b then 13 / 2 else -(13 / 2)) * (z : ℂ).re

/-- The oval which closes a half of the edge, as it is seen from the side of this half. -/
theorem edgeTurn_eq_cutOval (b : Bool) (z : Circle) :
    edgeTurn b !₂[clamp 4 6 (edgeAbscissa b z), ovalHeight z, 0] = cutOval true (!b) z := by
  cases b
  · ext i
    fin_cases i <;> simp [edgeAbscissa, cutOval, drawIn, edgeTurn, ← clamp_neg]
    congr 1
    ring
  · simp [edgeAbscissa, cutOval, drawIn, edgeTurn]

/-- The part of the oval which closes a half of the edge lies in the joint. -/
theorem cutOval_mem_joint {b : Bool} {z : Circle} (h : 4 ≤ edgeAbscissa b z) :
    cutOval true (!b) z ∈ edgeTurn b '' joint := by
  have hz := abs_le.1 ((sq_le_one_iff_abs_le_one _).1
    ((ovalHeight_sq (Circle.normSq_coe z)).trans_le (profile_le_one _)))
  refine ⟨_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, edgeTurn_eq_cutOval b z⟩
  · exact (drawIn_eq true (by norm_num)).symm.le.trans ((strictMono_drawIn true).monotone h)
  · exact (abs_lt.1 (clamp_props (by norm_num) (by norm_num) _).2).2.le
  · show -2 ≤ ovalHeight z
    linarith [hz.1]
  · show ovalHeight z ≤ 2
    linarith [hz.2]
  · simp

/-- The other part of the oval is the half of the edge. -/
theorem exists_mem_hairpin {b : Bool} {z : Circle} (h : edgeAbscissa b z ≤ 4) :
    ∃ p ∈ hairpin, p 0 = edgeAbscissa b z ∧ edgeTurn b p = cutOval true (!b) z := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)
  refine ⟨!₂[edgeAbscissa b z, ovalHeight z, 0], ⟨h.trans (by norm_num), ?_, rfl⟩, rfl, ?_⟩
  · refine (ovalHeight_sq (Circle.normSq_coe z)).trans (congrArg hairpinProfile ?_)
    show _ = 5 + _ * (z : ℂ).re
    cases b <;> simp only [edgeAbscissa, Bool.false_eq_true, if_false, if_true] at h ⊢
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  · rw [← edgeTurn_eq_cutOval]
    refine congrArg (fun x => edgeTurn b !₂[x, ovalHeight z, 0])
      (drawIn_eq true (abs_le.2 ⟨?_, h⟩)).symm
    cases b <;> simp only [edgeAbscissa, Bool.false_eq_true, if_false, if_true] <;>
      linarith [hre.1, hre.2]

/-- The half of the edge lies on the oval. -/
theorem exists_cutOval_eq (b : Bool) {p : Space} (hp : p ∈ hairpin) (h : p 0 ≤ 4) :
    ∃ z, edgeAbscissa b z = p 0 ∧ cutOval true (!b) z = edgeTurn b p := by
  have h0 := neg_three_half_le_of_mem hp
  obtain ⟨z, hz, hz'⟩ := exists_ovalHeight_eq (x := (if b then 2 / 13 else -(2 / 13)) * (p 0 - 5))
    (y := p 1) (by
      rw [hp.2.1, ← ovalFactor_mul hp.1]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
      · rw [← ovalFactor_symm]
        ring_nf
      · ring_nf)
  have hzp : edgeAbscissa b z = p 0 := by
    rw [edgeAbscissa, hz]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ring
  refine ⟨z, hzp, ?_⟩
  rw [← edgeTurn_eq_cutOval, hzp, hz', show clamp 4 6 (p 0) = p 0 from
    drawIn_eq true (abs_le.2 ⟨by linarith, h⟩)]
  congr 1
  ext i
  fin_cases i <;> simp [hp.2.2]

/-- The oval which closes a half of the edge lies in the box of this half. -/
theorem cutOval_mem_slab (b : Bool) (z : Circle) :
    cutOval true (!b) z ∈ edgeTurn b '' slab := by
  rcases le_total (edgeAbscissa b z) 4 with h | h
  · obtain ⟨p, hp, -, e⟩ := exists_mem_hairpin h
    exact ⟨p, (hairpin_subset_leafRegion hp).1, e⟩
  · exact image_mono (show joint ⊆ slab from fun p hp =>
      ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩) (cutOval_mem_joint h)

end FurtherTheorems.LMOFunctor

end
