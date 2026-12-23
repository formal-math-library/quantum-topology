/-
The outline over the feet `x = 1` is a parallel of the plat.
-/
import Canon.Bridge.Proofs.Knot.PlaneSumLink
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnulusFrame
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.FootRing
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.ParallelGerm
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# An outline as a parallel of the plat

The annulus between the plat and the outline with its top edge over the feet `x = 1`, moved by the
plane diffeomorphism at the heights up to `1 / 16`, is a germ of parallels of the plat. Each of them
goes along the annulus to the outline, off the base cuff and off the links above the top edge.

## Main results

* `Canon.PlatModel.spaceClass_union_neg`: the opposite framing gives the same class.
* `Canon.PlatModel.exists_isParallelGerm_outline`: the outline as a parallel.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Filter

noncomputable section

namespace Canon.PlatModel

open Canon.Skein
open Knot.SliceRibbon.Lisca.Chessboard (cupFall cupFall_of_abs_le cupFall_nonneg)

variable {R : Type*} [CommRing R] {A : Rˣ} {K : Canon.Knot}

/-! ### Turning the framing -/

/-- A vector across a curve may turn about the curve. -/
theorem linearIndependent_turn {v w : EuclideanSpace ℝ (Fin 3)} (h : LinearIndependent ℝ ![v, w])
    (θ : ℝ) : LinearIndependent ℝ
      ![v, cos θ • w + sin θ • WithLp.toLp 2 (crossProduct v.ofLp w.ofLp)] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  have hn : crossProduct v.ofLp w.ofLp ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2
    (LinearIndependent.pair_iff.2 fun a b hab => h a b (WithLp.ofLp_injective 2 hab))
  intro a b hab
  have h1 : a • v.ofLp + b • (cos θ • w.ofLp + sin θ • crossProduct v.ofLp w.ofLp) = 0 :=
    congrArg WithLp.ofLp hab
  have h2 := congrArg (fun u => dotProduct u (crossProduct v.ofLp w.ofLp)) h1
  simp only [add_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self, smul_add,
    zero_dotProduct, smul_eq_mul, mul_zero, zero_add, ← mul_assoc] at h2
  have h3 : b * sin θ = 0 :=
    (mul_eq_zero.1 h2).resolve_right fun h => hn (dotProduct_self_eq_zero.1 h)
  have h4 := h a (b * cos θ) (by
    rw [smul_add, smul_smul, smul_smul, h3, zero_smul, add_zero] at hab
    exact hab)
  refine ⟨h4.1, ?_⟩
  have h5 : b * (sin θ ^ 2 + cos θ ^ 2) = 0 := by
    linear_combination sin θ * h3 + cos θ * h4.2
  rwa [sin_sq_add_cos_sq, mul_one] at h5

/-- **The opposite framing** of a circle beside a link gives the same class. -/
theorem spaceClass_union_neg {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    (hS : IsLinkIn K.1.imageᶜ S) {p w : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsSpaceKnot p w)
    (hK : ∀ t, p t ∉ K.1.image) (hd : ∀ t, ∀ v ∈ S, v.proj ≠ p t) :
    spaceClass K R A (S ∪ range fun t => spaceFramedPoint (p t) (-w t)) =
      spaceClass K R A (S ∪ range fun t => spaceFramedPoint (p t) (w t)) := by
  have hp : ContDiff ℝ ∞ (deriv p) := contDiff_infty_iff_deriv.1 h.smooth |>.2
  have hn : ContDiff ℝ ∞ fun t => WithLp.toLp 2 (crossProduct (deriv p t).ofLp (w t).ofLp) := by
    have h1 := fun i => contDiff_euclidean.1 hp i
    have h2 := fun i => contDiff_euclidean.1 h.smooth_framing i
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [cross_apply] <;> fun_prop
  have hper : ∀ t, deriv p (t + 1) = deriv p t := fun t => by
    rw [← deriv_comp_add_const, show (fun t => p (t + 1)) = p from funext fun t => (h.periodic t).1]
  have key := spaceClass_union_eq_of_family (R := R) (A := A) hS (P := fun x => p x.2)
    (W := fun x => cos (π * x.1) • w x.2 +
      sin (π * x.1) • WithLp.toLp 2 (crossProduct (deriv p x.2).ofLp (w x.2).ofLp))
    (h.smooth.comp contDiff_snd)
    (((show ContDiff ℝ ∞ fun x : ℝ × ℝ => cos (π * x.1) by fun_prop).smul
        (h.smooth_framing.comp contDiff_snd)).add
      ((show ContDiff ℝ ∞ fun x : ℝ × ℝ => sin (π * x.1) by fun_prop).smul (hn.comp contDiff_snd)))
    (fun u _ => ⟨h.smooth,
      (h.smooth_framing.const_smul (cos (π * u))).add (hn.const_smul (sin (π * u))),
      fun t => ⟨(h.periodic t).1, by simp only [(h.periodic t).2, hper]⟩, h.injective,
      fun t => linearIndependent_turn (h.independent t) _⟩)
    (fun _ _ => hK) fun _ _ => hd
  simpa using key.symm

/-! ### The moved annulus -/

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {c s v : ℝ}

theorem sheetPoint_two_le (hv : v ≤ 1) : sheetPoint c s v 2 ≤ sin (sheetAngle c) :=
  sub_le_self _ (mul_nonneg (sub_nonneg.2 hv) (sheetDrop_nonneg c s))

/-- Below the height `1 / 4` the annulus is vertical. -/
theorem sheetX_sq_of_le (h : sheetPoint c s v 2 ≤ 1 / 4) : sheetX c ^ 2 = 1 := by
  refine sheetX_sq ?_
  rcases le_or_gt |c| (3 / 5) with hc | hc
  · have e : sheetPoint c s v 2 = sin (sheetAngle c) - (1 - v) * sheetDrop c s := rfl
    rwa [e, sheetDrop_of_abs_le hc, mul_zero, sub_zero] at h
  · rcases lt_abs.1 hc with h | h
    · linarith [(sin_sheetAngle_of_lt h).2]
    · linarith [(sin_sheetAngle_of_lt_neg (show c < -(3 / 5) by linarith)).2]

/-- The sides of the annulus are close to those of the sheet. -/
theorem abs_sheetY_sub_le (hv : v ∈ Icc (-1 : ℝ) 1) (h : 3 / 5 < |s|) :
    ∃ y, y ^ 2 = 1 ∧ |sheetY s v - y| < 1 / 100 ∧ (0 ≤ v → |sheetY s v| ∈ Ioc (99 / 100) 1) := by
  have key : ∀ {s}, 3 / 5 < s → |sheetY s v - 1| < 1 / 100 ∧
      (0 ≤ v → |sheetY s v| ∈ Ioc (99 / 100) 1) := fun {s} h => by
    have h1 := armWidth_sq_of_le (cos_armAngle_le (lt_abs.2 (.inl h)))
    rw [pow_eq_one_iff_of_nonneg (armWidth_nonneg (by linarith)) two_ne_zero] at h1
    have h2 := lt_roundedSign h
    have h3 := (abs_le.1 (abs_roundedSign_le s)).2
    rw [sheetY, h1]
    refine ⟨abs_lt.2 ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩, fun h4 => ?_⟩
    rw [abs_of_pos (by nlinarith [hv.2])]
    exact ⟨by nlinarith [hv.2], by nlinarith⟩
  rcases lt_abs.1 h with h | h
  · exact ⟨1, one_pow 2, key h⟩
  · have := key h
    rw [sheetY_neg, abs_neg, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_neg_eq_add] at this
    exact ⟨-1, by norm_num, this⟩

/-- Near the sides of the annulus nothing is moved. -/
theorem liftBelow_sheetPoint_side (hf : IsFootFixing f) (hv : v ∈ Icc (-1 : ℝ) 1)
    (h : 3 / 5 < |s|) :
    liftBelow f f =ᶠ[𝓝 (sheetPoint c s v)] id := by
  rcases lt_or_ge (1 / 16) (sheetPoint c s v 2) with h1 | h1
  · have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds h1)] with q hq
    rw [liftBelow, if_neg (by linarith), if_neg (by linarith), id]
  · obtain ⟨y, hy, h2, -⟩ := abs_sheetY_sub_le hv h
    have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
      (q 0 - sheetX c) ^ 2 + (q 1 - y) ^ 2 := by fun_prop
    have h3 : (sheetPoint c s v 0 - sheetX c) ^ 2 + (sheetPoint c s v 1 - y) ^ 2 < 1 / 100 := by
      change (sheetX c - sheetX c) ^ 2 + (sheetY s v - y) ^ 2 < 1 / 100
      rw [← sq_abs (sheetY s v - y)]
      nlinarith [abs_nonneg (sheetY s v - y)]
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h3)] with q hq
    exact liftBelow_eq_self hf hf (e := (sheetX c, y))
      ⟨sheetX_sq_of_le (h1.trans (by norm_num)), hy⟩ hq.le

/-- Near the annulus the moving map is a diffeomorphism. -/
theorem exists_diffeomorph_sheetPoint (hf : IsFootFixing f) (hcs : c ^ 2 + s ^ 2 = 1)
    (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3),
      liftBelow f f =ᶠ[𝓝 (sheetPoint c s v)] Θ := by
  by_cases hs : 3 / 5 < |s|
  · exact ⟨Diffeomorph.refl _ _ _, liftBelow_sheetPoint_side hf hv hs⟩
  refine ⟨planeLift f, ?_⟩
  have hc : 3 / 5 < |c| := by
    by_contra! h'
    nlinarith [sq_abs c, sq_abs s, abs_nonneg c, abs_nonneg s]
  have hz : sheetPoint c s v 2 < 1 / 16 := by
    refine (sheetPoint_two_le hv.2).trans_lt ?_
    rcases lt_abs.1 hc with h | h
    · linarith [(sin_sheetAngle_of_lt h).2]
    · linarith [(sin_sheetAngle_of_lt_neg (show c < -(3 / 5) by linarith)).2]
  have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hz)] with q hq
  rw [liftBelow, if_pos hq, ite_self]

theorem liftBelow_mem_platSet_iff {q : EuclideanSpace ℝ (Fin 3)}
    (hf : quarterTurn.trans f '' endPoints = endPoints) :
    liftBelow f f q ∈ platSet (quarterTurn.trans f) ↔
      if q 2 < 1 / 16 then q 1 ^ 2 + cupFall (q 2) = 1 ∧ q 0 ^ 2 = 1
      else q 0 ^ 2 + cupFall (q 2) = 1 ∧ q 1 ^ 2 = 1 := by
  split_ifs with h
  · have e : liftBelow f f q = planeLift f q := by
      rw [liftBelow, if_pos h, ite_self]
    rw [e, mem_platSet_iff_of_le hf (q := planeLift f q) (show q 2 ≤ 1 / 4 by linarith),
      Knot.SliceRibbon.Lisca.Chessboard.mem_lowerMap_cups_iff]
    have : (quarterTurn.trans f).symm ((planeLift f q) 0, (planeLift f q) 1) = (q 1, -q 0) := by
      refine (congrArg _ ?_).trans (Diffeomorph.symm_apply_apply _ _)
      rw [Diffeomorph.coe_trans, comp_apply,
        show quarterTurn (q 1, -q 0) = (q 0, q 1) from Prod.ext (neg_neg _) rfl]
      rfl
    rw [this, neg_sq]
    rfl
  · have e : liftBelow f f q = q := by
      rw [liftBelow, if_neg h, if_neg (by linarith)]
    rw [e, mem_platSet_iff_of_nonneg hf (by linarith),
      Knot.SliceRibbon.Lisca.Chessboard.mem_straighten_cups_iff]

/-- The annulus starts at the plat. -/
theorem liftBelow_sheetPoint_zero_mem (hf : quarterTurn.trans f '' endPoints = endPoints)
    (h : c ^ 2 + s ^ 2 = 1) :
    liftBelow f f (sheetPoint c s 0) ∈ platSet (quarterTurn.trans f) := by
  rw [liftBelow_mem_platSet_iff hf]
  have e0 : sheetPoint c s 0 0 = sheetX c := rfl
  have e1 : sheetPoint c s 0 1 = armWidth s := by
    show sheetY s 0 = _
    rw [sheetY, sub_zero, one_mul, zero_mul, add_zero]
  have e2 : sheetPoint c s 0 2 = sin (sheetAngle c) - sheetDrop c s := by
    show _ - (1 - 0) * _ = _
    rw [sub_zero, one_mul]
  have e3 := sheetX_sq_of_le (c := c) (s := s) (v := 0)
  rw [e2] at e3
  rw [e0, e1, e2]
  have hw := armWidth_sq_add s
  have h2 := sin_sheetAngle_ge c
  rcases le_or_gt |c| (3 / 5) with hc | hc
  · have h1 : armWidth s ^ 2 = 1 := armWidth_sq_of_le (cos_armAngle_le (by
      by_contra! h'
      nlinarith [sq_abs c, sq_abs s, abs_nonneg c, abs_nonneg s]))
    rw [sheetDrop_of_abs_le hc, sub_zero] at e3 ⊢
    split_ifs with h3
    · exact ⟨by rw [h1, cupFall_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), add_zero],
        e3 (by linarith)⟩
    · refine ⟨?_, h1⟩
      rw [sheetX, cupFall, mul_pow, cos_sq']
      ring
  · have h1 : sin (sheetAngle c) ≤ 1 / 25 := by
      rcases lt_abs.1 hc with h | h
      · linarith [(sin_sheetAngle_of_lt h).2]
      · exact (sin_sheetAngle_of_lt_neg (by linarith)).2
    have h3 := sheetDrop_nonneg c s
    rw [if_pos (by linarith)]
    refine ⟨?_, e3 (by linarith)⟩
    rcases le_or_gt (4 / 5) |c| with hc' | hc'
    · rw [← hw, sheetDrop, outerSign_sq_of_le hc', one_mul, sub_add_cancel_right, cupFall_neg]
    · have h4 := cos_armAngle_le (s := s) (by
        by_contra! h'
        nlinarith [sq_abs c, sq_abs s, abs_nonneg c, abs_nonneg s])
      have h6 := lt_cos_armAngle s
      have h7 := outerSign_sq_le_one c
      rw [armWidth_sq_of_le h4, cupFall_of_abs_le, add_zero]
      rw [sheetDrop] at h3 ⊢
      exact abs_le.2 ⟨by nlinarith [sq_nonneg (outerSign c)], by linarith⟩

/-- Then the annulus leaves the plat. -/
theorem liftBelow_sheetPoint_notMem (hf : quarterTurn.trans f '' endPoints = endPoints)
    (hv : v ∈ Ioc (0 : ℝ) 1) :
    liftBelow f f (sheetPoint c s v) ∉ platSet (quarterTurn.trans f) := by
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
  have h1 := armWidth_sq_add |s|
  have h2 := armWidth_nonneg (abs_nonneg s)
  have h3 := cupFall_nonneg (cos (armAngle |s|))
  have h4 : armWidth |s| ≤ 1 := by nlinarith
  have h5 := (abs_le.1 (abs_roundedSign_le |s|)).2
  have h6 : sheetPoint c s v 1 ^ 2 = sheetY |s| v ^ 2 := by
    rw [sheetY_abs hv', sq_abs]
    rfl
  rw [liftBelow_mem_platSet_iff hf, h6]
  split_ifs with h
  · rintro ⟨h7, -⟩
    set z := sheetPoint c s v 2 with hz
    have h8 := lt_cos_armAngle s
    have h9 := cos_le_one (armAngle s)
    have h10 := sin_sheetAngle_ge c
    have h11 : -cos (armAngle s) < z := by
      have e : z = sin (sheetAngle c) - (1 - v) * sheetDrop c s := rfl
      have h12 : (1 - v) * outerSign c ^ 2 < 1 := by
        nlinarith [outerSign_sq_le_one c, hv.1, hv.2, sq_nonneg (outerSign c)]
      rw [e, sheetDrop]
      nlinarith
    have h12 : z ^ 2 < 1 := by nlinarith
    rcases eq_or_ne s 0 with rfl | hs
    · have h13 : sheetY |0| v = 0 := by
        simp [sheetY, armWidth, armAngle, roundedSign_zero]
      rw [h13, cupFall] at h7
      nlinarith [pow_pos (verticalStretch_pos z) 2]
    · have h13 : cupFall z ≤ cupFall (cos (armAngle |s|)) := by
        rw [cos_armAngle_abs]
        exact cupFall_mono (by nlinarith) (by nlinarith)
      have h14 := lt_armWidth (abs_pos.2 hs)
      have h15 := sheetY_pos hv' (abs_pos.2 hs)
      have h16 : sheetY |s| v < armWidth |s| := by
        rw [sheetY]
        nlinarith [hv.1]
      nlinarith
  · rintro ⟨-, h7⟩
    have h8 : 0 ≤ sheetY |s| v := by rw [sheetY_abs hv']; exact abs_nonneg _
    have h9 := (pow_eq_one_iff_of_nonneg h8 two_ne_zero).1 h7
    rw [sheetY] at h9
    nlinarith [hv.1, hv.2]

/-- The bottom edge of the outline is low, and its top edge is at the height `sin (1 / 32)`. -/
theorem sin_sheetAngle_of_abs_le (hcs : c ^ 2 + s ^ 2 = 1) (h : |s| ≤ 3 / 5) :
    3 / 5 < c ∧ sin (sheetAngle c) < -(1 / 10) ∨
      c < -(3 / 5) ∧ sin (sheetAngle c) = sin (1 / 32) := by
  have hc : 4 / 5 ≤ |c| := by
    by_contra! h'
    nlinarith [sq_abs c, sq_abs s, abs_nonneg c, abs_nonneg s]
  rcases le_abs.1 hc with h | h
  · refine .inl ⟨by linarith, ?_⟩
    have e : sheetAngle c = 1 / 5 + π := by rw [sheetAngle, roundedSign_of_le h]; ring
    have := sin_gt_sub_cube (x := 1 / 5) (by norm_num)
    rw [e, sin_add_pi]
    norm_num at this ⊢
    linarith
  · refine .inr ⟨by linarith, ?_⟩
    have := roundedSign_of_le h
    rw [roundedSign_neg] at this
    rw [sheetAngle, neg_eq_iff_eq_neg.1 this]
    ring_nf

/-- The annulus is off the upper region. -/
theorem liftBelow_sheetPoint_notMem_upperRegion (hf : IsFootFixing f) (hcs : c ^ 2 + s ^ 2 = 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : liftBelow f f (sheetPoint c s v) ∉ upperRegion := by
  rintro ⟨h1, h2⟩
  rw [liftBelow_apply_two] at h1
  have h3 := sheetPoint_two_le (c := c) (s := s) hv.2
  have hs : 3 / 5 < |s| := by
    by_contra! h
    rcases sin_sheetAngle_of_abs_le hcs h with ⟨-, h4⟩ | ⟨-, h4⟩ <;> linarith [sin_inv_pos]
  have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
  obtain ⟨-, -, -, h4⟩ := abs_sheetY_sub_le hv' hs
  rw [(liftBelow_sheetPoint_side hf hv' hs).eq_of_nhds, id, capDistSq] at h2
  set z := sheetPoint c s v 2 with hz
  have h5 : ((verticalStretch z)⁻¹ * sheetX c) ^ 2 + z ^ 2 = 1 := by
    rcases le_or_gt |c| (3 / 5) with hc | hc
    · have e : z = sin (sheetAngle c) := by
        change _ - _ * sheetDrop c s = _
        rw [sheetDrop_of_abs_le hc, mul_zero, sub_zero]
      rw [e, sheetX, inv_mul_cancel_left₀ (verticalStretch_pos _).ne', cos_sq_add_sin_sq]
    · have h6 : z ≤ 1 / 4 := by
        rcases lt_abs.1 hc with h | h
        · linarith [(sin_sheetAngle_of_lt h).2]
        · linarith [(sin_sheetAngle_of_lt_neg (show c < -(3 / 5) by linarith)).2]
      have h7 := verticalStretch_sq (abs_le.2 ⟨by linarith [sin_inv_pos], h6⟩)
      rw [mul_pow, sheetX_sq_of_le h6, inv_pow, inv_eq_of_mul_eq_one_right h7]
      ring
  have h6 : √(((verticalStretch z)⁻¹ * sheetX c) ^ 2 + z ^ 2) = 1 := by rw [h5, sqrt_one]
  change 1 / 6400 < (√(((verticalStretch z)⁻¹ * sheetX c) ^ 2 + z ^ 2) - 1) ^ 2 +
    (|sheetY s v| - 1) ^ 2 at h2
  rw [h6] at h2
  nlinarith [(h4 hv.1).1, (h4 hv.1).2]

/-- The annulus is off the base cuff. -/
theorem liftBelow_sheetPoint_ne (hf : IsFootFixing f) (hcs : c ^ 2 + s ^ 2 = 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) : liftBelow f f (sheetPoint c s v) ≠ baseCuffPoint t := by
  intro h
  have e : baseCuffPoint t = !₂[axialCoord (π + 1 / 16) (1 + 1 / 100 * cos (2 * π * t)),
      -1 + 1 / 100 * sin (2 * π * t), (1 + 1 / 100 * cos (2 * π * t)) * sin (π + 1 / 16)] :=
    straighten_axialPoint _ _ _
  have hr := abs_ring_radius t
  have h1 := abs_mul_sin_foot_lt hr
  have h2 := sq_axialCoord_sub_one_mul h1.le
  have h3 := axialCoord_foot_neg hr
  have hz := baseCuffPoint_apply_two t
  rw [e] at h hz
  replace hz : (1 + 1 / 100 * cos (2 * π * t)) * sin (π + 1 / 16) ∈ Ioo (-(1 / 10)) 0 := hz
  set x := axialCoord (π + 1 / 16) (1 + 1 / 100 * cos (2 * π * t))
  set z := (1 + 1 / 100 * cos (2 * π * t)) * sin (π + 1 / 16)
  have hc1 := neg_one_le_cos (2 * π * t)
  have hc2 := cos_le_one (2 * π * t)
  have hsq := sin_sq_add_cos_sq (2 * π * t)
  -- nothing is moved near the foot
  have h4 : (x + 1) ^ 2 ≤ 1 / 1000 := by
    have h5 : z ^ 2 ≤ 1 / 100 := by nlinarith [hz.1, hz.2]
    have h6 : (x ^ 2 - 1) ^ 2 ≤ 1 / 1000 := by
      have h7 : -(3 / 100) ≤ x ^ 2 - 1 := by nlinarith
      have h8 : x ^ 2 - 1 ≤ 3 / 100 := by nlinarith
      nlinarith
    have h7 : 1 ≤ (x - 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg (x + 1))]
  have h5 : liftBelow f f !₂[x, -1 + 1 / 100 * sin (2 * π * t), z] =
      !₂[x, -1 + 1 / 100 * sin (2 * π * t), z] :=
    liftBelow_eq_self hf hf (e := (-1, -1)) ⟨by norm_num, by norm_num⟩ (by
      change (x - -1) ^ 2 + (-1 + 1 / 100 * sin (2 * π * t) - -1) ^ 2 ≤ 1 / 100
      nlinarith)
  have h6 := injective_liftBelow (h.trans h5.symm)
  have e0 : sheetX c = x := congrArg (· 0) h6
  have e1 : sheetY s v = -1 + 1 / 100 * sin (2 * π * t) := congrArg (· 1) h6
  have e2 : sheetPoint c s v 2 = z := congrArg (· 2) h6
  have h7 := sheetPoint_two_le (c := c) (s := s) hv.2
  have hs : 3 / 5 < |s| := by
    by_contra! h
    rcases sin_sheetAngle_of_abs_le hcs h with ⟨-, h8⟩ | ⟨h8, -⟩
    · linarith [hz.1]
    · linarith [sheetX_of_lt_neg h8]
  obtain ⟨-, -, -, h8⟩ := abs_sheetY_sub_le ⟨by linarith [hv.1], hv.2⟩ hs
  have h9 := sheetX_sq_of_le (e2.trans_le (by linarith [hz.2]))
  rw [e0] at h9
  rw [h9, sub_self, zero_mul] at h2
  have h10 : cos (2 * π * t) = 0 := by nlinarith
  have h11 := h8 hv.1
  rw [e1, abs_of_neg (by nlinarith)] at h11
  rw [h10] at hsq
  nlinarith [h11.1, h11.2]

/-! ### The germ of parallels -/

theorem exists_diffeomorph_sheetMap (hf : IsFootFixing f) (t θ : ℝ) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3),
      liftBelow f f =ᶠ[𝓝 (sheetMap (t, sin θ))] Θ :=
  exists_diffeomorph_sheetPoint hf (cos_sq_add_sin_sq _) ⟨neg_one_le_sin θ, sin_le_one θ⟩

/-- The moved annulus, with the angle `θ` for the position `sin θ` between the plat and the
outline. -/
def outlineGerm (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  liftBelow f f (sheetMap (x.1, sin x.2))

theorem contDiff_outlineGerm (hf : IsFootFixing f) : ContDiff ℝ ∞ (outlineGerm f) :=
  (contDiff_map (F := liftBelow f f) (contDiff_sheetMap.comp (f := fun x : ℝ × ℝ => (x.1, sin x.2))
    (by fun_prop)) (contDiff_const (c := 0)) fun x => exists_diffeomorph_sheetMap hf x.1 x.2).1

theorem hasDerivAt_sheetMap (t v : ℝ) :
    HasDerivAt (fun v => sheetMap (t, v)) (sheetAway (cos (2 * π * t)) (sin (2 * π * t))) v := by
  have h : (fun v => sheetMap (t, v)) = fun v => sheetMap (t, 0) +
      v • sheetAway (cos (2 * π * t)) (sin (2 * π * t)) := by
    funext v
    ext i
    fin_cases i <;> simp [sheetMap, sheetPoint, sheetAway, sheetY] <;> ring
  rw [h]
  simpa using ((hasDerivAt_id v).smul_const
    (sheetAway (cos (2 * π * t)) (sin (2 * π * t)))).const_add (sheetMap (t, 0))

theorem fderiv_outlineGerm (hf : IsFootFixing f) (t θ : ℝ) :
    fderiv ℝ (outlineGerm f) (t, θ) (1, 0) = deriv (fun t => outlineGerm f (t, θ)) t ∧
      fderiv ℝ (outlineGerm f) (t, θ) (0, 1) = -fderiv ℝ (liftBelow f f) (sheetMap (t, sin θ))
        (sheetFrame (cos θ) 0 t) := by
  obtain ⟨Θ, hΘ⟩ := exists_diffeomorph_sheetMap hf t θ
  have hL := (hΘ.differentiableAt_iff.2 (Θ.contDiff.differentiable (by simp) _)).hasFDerivAt
  have hP := ((contDiff_outlineGerm hf).differentiable (by simp) (t, θ)).hasFDerivAt
  constructor
  · exact (hP.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))).deriv.symm
  · rw [sheetFrame, zero_smul, zero_sub, map_neg, neg_neg]
    exact (hP.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))).unique
      (hL.comp_hasDerivAt θ ((hasDerivAt_sheetMap t (sin θ)).scomp θ (hasDerivAt_sin θ)))

/-- The parallels along the moved annulus are framed circles. -/
theorem isSpaceKnot_outlineGerm (hf : IsFootFixing f) {θ : ℝ} (hθ : θ ∈ Ico 0 (π / 2)) :
    IsSpaceKnot (fun t => outlineGerm f (t, θ))
      fun t => fderiv ℝ (liftBelow f f) (sheetMap (t, sin θ)) (sheetFrame (cos θ) 0 t) :=
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_gt_three], hθ.2⟩
  (isSpaceKnot_sheetMap ⟨sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_gt_three]),
    sin_le_one θ⟩ hc.le le_rfl (.inl hc)).map injective_liftBelow fun t =>
      exists_diffeomorph_sheetMap hf t θ

/-- **The moved annulus is a germ of parallels of the plat.** -/
theorem isParallelGerm_outlineGerm (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f)) : IsParallelGerm K (outlineGerm f) := by
  have h := isSpaceKnot_outlineGerm hf (θ := 0) ⟨le_rfl, by linarith [pi_gt_three]⟩
  refine ⟨contDiff_outlineGerm hf, fun t θ => ?_, h.injective, ?_, fun t => ?_⟩
  · rw [outlineGerm, outlineGerm, sheetMap_add_one]
  · have hsub : range (fun t => outlineGerm f (t, 0)) ⊆ K.1.image := by
      rw [hK]
      rintro _ ⟨t, rfl⟩
      simp only [outlineGerm, sin_zero]
      exact liftBelow_sheetPoint_zero_mem hf.image_quarterTurn_trans (cos_sq_add_sin_sq _)
    rw [Knot.image_eq_range] at hsub ⊢
    let J : Knot := ⟨⟨1, fun _ t => outlineGerm f (t, 0), fun _ => h.smooth,
      fun _ t => (h.periodic t).1, fun _ t => (h.independent t).ne_zero 0,
      fun i j s t e => ⟨Subsingleton.elim i j, h.injective s t e⟩⟩, rfl⟩
    exact Knot.range_curve_eq_of_subset (K := J) hsub
  · obtain ⟨h2, h3⟩ := fderiv_outlineGerm hf t 0
    rw [h2, h3, LinearIndependent.pair_neg_right_iff]
    exact h.independent t

/-! ### The outline -/

/-- The annulus ends at the outline. -/
theorem outline_eq_range (hf : IsFootFixing f) : outline f f (topAngle false) = range fun t =>
    spaceFramedPoint (liftBelow f f (sheetMap (t, 1)))
      (fderiv ℝ (liftBelow f f) (sheetMap (t, 1)) (sheetFrame 0 1 t)) := by
  rw [outline_eq]
  refine congrArg range (funext fun t => ?_)
  have h1 : straighten (axialPoint (rectangleAngle (1 / 32) t) 1 (rectangleSide t)) =
      sheetMap (t, 1) := by
    rw [straighten_axialPoint,
      show rectangleAngle (1 / 32) t = sheetAngle (cos (2 * π * t)) from rfl]
    ext i
    fin_cases i <;> simp [sheetMap, sheetPoint, axialCoord, sheetX, sheetY, rectangleSide]
  obtain ⟨Θ, hΘ⟩ := exists_diffeomorph_sheetMap hf t (π / 2)
  rw [sin_pi_div_two, ← h1] at hΘ
  have h2 := fderiv_comp (axialPoint (rectangleAngle (1 / 32) t) 1 (rectangleSide t))
    (hΘ.differentiableAt_iff.2 (Θ.contDiff.differentiable (by simp) _))
    (straighten.contDiff.differentiable (by simp) _)
  rw [← h1]
  refine congrArg (spaceFramedPoint _) ((DFunLike.congr_fun h2 _).trans ?_)
  rw [sheetFrame, one_smul, zero_smul, sub_zero]
  rfl

/-- **The parallels go along the annulus to the outline.** -/
theorem spaceClass_union_germParallel (A : Rˣ) (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} (hS : IsLinkIn K.1.imageᶜ S)
    (hd : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, ∀ w ∈ S, w.proj ≠ liftBelow f f (sheetMap (t, v)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    spaceClass K R A (outline f f (topAngle false) ∪ S) =
      spaceClass K R A (germParallel (outlineGerm f) u ∪ S) := by
  have hπ := pi_gt_three
  have hc : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hs : ∀ τ ∈ Icc (0 : ℝ) 1, sin (u + τ * (π / 2 - u)) ∈ Ioc 0 1 := fun τ hτ =>
    ⟨sin_pos_of_pos_of_lt_pi (by nlinarith [hu.1, hu.2, hτ.1]) (by nlinarith [hu.1, hu.2, hτ.2]),
      sin_le_one _⟩
  have hPW := contDiff_map (F := liftBelow f f)
    (p := fun x : ℝ × ℝ => sheetMap (x.2, sin (u + x.1 * (π / 2 - u))))
    (w := fun x => sheetFrame ((1 - x.1) * cos u) x.1 x.2)
    (contDiff_sheetMap.comp (f := fun x : ℝ × ℝ => (x.2, sin (u + x.1 * (π / 2 - u))))
      (by fun_prop))
    (contDiff_sheetFrame.comp (f := fun x : ℝ × ℝ => (((1 - x.1) * cos u, x.1), x.2)) (by fun_prop))
    fun x => exists_diffeomorph_sheetMap hf _ _
  have hknot : ∀ τ ∈ Icc (0 : ℝ) 1, IsSpaceKnot
      (fun t => liftBelow f f (sheetMap (t, sin (u + τ * (π / 2 - u)))))
      fun t => fderiv ℝ (liftBelow f f) (sheetMap (t, sin (u + τ * (π / 2 - u))))
        (sheetFrame ((1 - τ) * cos u) τ t) := fun τ hτ => by
    refine (isSpaceKnot_sheetMap ⟨(hs τ hτ).1.le, (hs τ hτ).2⟩
      (mul_nonneg (sub_nonneg.2 hτ.2) hc.le) hτ.1 ?_).map injective_liftBelow fun t =>
        exists_diffeomorph_sheetMap hf t _
    rcases hτ.1.eq_or_lt with h | h
    · exact .inl (by rw [← h, sub_zero, one_mul]; exact hc)
    · exact .inr ⟨(hs τ hτ).1, h⟩
  have hK' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
      liftBelow f f (sheetMap (t, sin (u + τ * (π / 2 - u)))) ∉ K.1.image := fun τ hτ t => by
    rw [hK]
    exact liftBelow_sheetPoint_notMem hf.image_quarterTurn_trans (hs τ hτ)
  have hd' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∀ w ∈ S,
      w.proj ≠ liftBelow f f (sheetMap (t, sin (u + τ * (π / 2 - u)))) := fun τ hτ =>
    hd _ ⟨(hs τ hτ).1.le, (hs τ hτ).2⟩
  have h1 := spaceClass_union_eq_of_family (R := R) (A := A) hS hPW.1 hPW.2 hknot hK' hd'
  have h2 := spaceClass_union_neg (R := R) (A := A) hS (hknot 0 ⟨le_rfl, zero_le_one⟩)
    (hK' 0 ⟨le_rfl, zero_le_one⟩) (hd' 0 ⟨le_rfl, zero_le_one⟩)
  rw [union_comm, union_comm _ S, outline_eq_range hf]
  refine Eq.trans ?_ (h1.symm.trans (h2.symm.trans ?_))
  · simp only [one_mul, sub_self, zero_mul, add_sub_cancel, sin_pi_div_two]
  · refine congrArg (fun T => spaceClass K R A (S ∪ T)) (congrArg range (funext fun t => ?_))
    rw [(fderiv_outlineGerm hf t u).2, outlineGerm]
    simp only [zero_mul, add_zero, sub_zero, one_mul]

/-- **The last outline of a word is a parallel of the plat.** -/
theorem exists_isParallelGerm_outline (A : Rˣ) (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f)) :
    ∃ P, IsParallelGerm K P ∧ ∀ S, IsLinkIn upperRegion S → ∀ u ∈ Ioo (0 : ℝ) 1,
      spaceClass K R A (outline f f (topAngle false) ∪ S) =
          spaceClass K R A (germParallel P u ∪ S) ∧
        IsLinkIn K.1.imageᶜ (baseCuff ∪ S) ∧
        spaceClass K R A (outline f f (topAngle false) ∪ baseCuff ∪ S) =
          spaceClass K R A (germParallel P u ∪ (baseCuff ∪ S)) := by
  refine ⟨outlineGerm f, isParallelGerm_outlineGerm hf hK, fun S hS u hu => ?_⟩
  have hS' : IsLinkIn K.1.imageᶜ S := hS.mono fun q hq h => disjoint_left.1
    (disjoint_platSet hf.image_quarterTurn_trans) (hK ▸ h) (.inr hq)
  have hd : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, ∀ w ∈ S, w.proj ≠ liftBelow f f (sheetMap (t, v)) :=
    fun v hv t w hw e => liftBelow_sheetPoint_notMem_upperRegion hf (cos_sq_add_sin_sq _) hv
      (e ▸ hS.proj_mem hw)
  have hB : IsLinkIn K.1.imageᶜ (baseCuff ∪ S) := by
    have h : IsLinkIn (range baseCuffPoint) baseCuff := isLinkIn_cuff (by norm_num) mem_range_self
    refine (h.union hS (disjoint_left.2 ?_)).mono (union_subset ?_ ?_)
    · rintro _ ⟨t, rfl⟩ h1
      linarith [(baseCuffPoint_apply_two t).2, h1.1, sin_inv_pos]
    · rintro _ ⟨t, rfl⟩ h1
      exact baseCuffPoint_notMem_platSet hf.image_quarterTurn_trans t (hK ▸ h1)
    · exact fun q hq h1 => disjoint_left.1 (disjoint_platSet hf.image_quarterTurn_trans) (hK ▸ h1)
        (.inr hq)
  refine ⟨spaceClass_union_germParallel A hf hK hS' hd hu, hB, ?_⟩
  rw [union_assoc]
  refine spaceClass_union_germParallel A hf hK hB ?_ hu
  rintro v hv t w (⟨t', rfl⟩ | hw)
  · exact (liftBelow_sheetPoint_ne hf (cos_sq_add_sin_sq _) hv t').symm
  · exact hd v hv t w hw

end Canon.PlatModel

end
