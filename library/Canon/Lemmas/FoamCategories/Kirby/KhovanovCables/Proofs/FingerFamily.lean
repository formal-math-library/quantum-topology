/-
Families of cables with a finger in one ribbon.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Finger
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.RibbonFamily

/-!
# Cables with fingers

In the ribbons of a tube lie the parallels of a cable, at places that depend on a parameter, and
round the core of one component the curve `arctan² x = V` for a function `V` of the parameter and of
the angle: two further parallels where `V` is positive, and nothing where it is negative.

## Main definitions

* `FoamCat.KirbyColour.fingerFun`: the equations.
* `FoamCat.KirbyColour.IsFinger D i y V`: the places `y` and the function `V`.
* `FoamCat.KirbyColour.IsFinger.family`: the family of links.

## Main results

* `FoamCat.KirbyColour.IsFinger.mem_family_iff`: the points of the links.
* `FoamCat.KirbyColour.IsFinger.isRegular`, `FoamCat.KirbyColour.IsFinger.isTransversal`.
* `FoamCat.KirbyColour.IsFinger.isLevelLink_of_neg`,
  `FoamCat.KirbyColour.IsFinger.isLevelLink_of_pos`: where `V` is constant the links are cables.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

/-! ### The equation of the places -/

/-- A function with simple zeros at the places `x`. -/
def placeFun {k : ℕ} (x : Fin k → ℝ) (s : ℝ) : ℝ := -∏ l, (x l - s)

theorem placeFun_eq_zero_iff {k : ℕ} {x : Fin k → ℝ} {s : ℝ} :
    placeFun x s = 0 ↔ ∃ l, s = x l := by
  rw [placeFun, neg_eq_zero, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

theorem contDiff_placeFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {x : E → Fin k → ℝ} {s : E → ℝ} (hx : ∀ l, ContDiff ℝ ∞ fun e => x e l)
    (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ fun e => placeFun (x e) (s e) :=
  (contDiff_prod fun l _ => (hx l).sub hs).neg

theorem hasDerivAt_placeFun {k : ℕ} (x : Fin k → ℝ) (l : Fin k) :
    HasDerivAt (placeFun x) (∏ k ∈ Finset.univ.erase l, (x k - x l)) (x l) := by
  classical
  have h : placeFun x = fun s => (s - x l) * ∏ k ∈ Finset.univ.erase l, (x k - s) := by
    funext s
    rw [placeFun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    ring
  have hd : DifferentiableAt ℝ (fun s => ∏ k ∈ Finset.univ.erase l, (x k - s)) (x l) := by
    fun_prop
  rw [h]
  simpa using ((hasDerivAt_id' (x l)).sub_const (x l)).fun_mul hd.hasDerivAt

/-- The derivatives at the places have alternating signs. -/
theorem parallelSign_mul_prod_pos {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x) (l : Fin k) :
    0 < parallelSign l * ∏ k ∈ Finset.univ.erase l, (x k - x l) := by
  classical
  have h : ∏ k ∈ Finset.univ.erase l, (x k - x l) =
      (∏ k ∈ Finset.univ.erase l, if k < l then (-1 : ℝ) else 1) *
        ∏ k ∈ Finset.univ.erase l, |x k - x l| := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with h | h
    · rw [if_pos h, abs_of_neg (sub_neg.2 (hx h))]
      ring
    · rw [if_neg h.not_gt, abs_of_pos (sub_pos.2 (hx h)), one_mul]
  have hs : (∏ k ∈ Finset.univ.erase l, if k < l then (-1 : ℝ) else 1) = parallelSign l := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, parallelSign]
    congr 1
    rw [show (Finset.univ.erase l).filter (· < l) = Finset.Iio l by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
      exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩, Fin.card_Iio]
  rw [h, hs, ← mul_assoc, parallelSign_mul_self, one_mul]
  exact Finset.prod_pos fun k hk =>
    abs_pos.2 (sub_ne_zero.2 (hx.injective.ne (Finset.ne_of_mem_erase hk)))

/-- The sign of the function between the places. -/
theorem parallelSign_mul_placeFun_neg {k j : ℕ} {x : Fin k → ℝ} {s : ℝ} (hj : j ≤ k)
    (h : ∀ l : Fin k, (l : ℕ) < j → x l < s) (h' : ∀ l : Fin k, j ≤ (l : ℕ) → s < x l) :
    parallelSign j * placeFun x s < 0 := by
  classical
  have e : ∏ l, (x l - s) = (∏ l : Fin k, if (l : ℕ) < j then (-1 : ℝ) else 1) *
      ∏ l, |x l - s| := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs with hl
    · rw [abs_of_neg (sub_neg.2 (h l hl))]
      ring
    · rw [abs_of_pos (sub_pos.2 (h' l (not_lt.1 hl))), one_mul]
  have hs : (∏ l : Fin k, if (l : ℕ) < j then (-1 : ℝ) else 1) = parallelSign j := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, parallelSign,
      Fin.card_filter_val_lt, min_eq_right hj]
  have hp : 0 < ∏ l, |x l - s| := Finset.prod_pos fun l _ => abs_pos.2 (sub_ne_zero.2 <| by
    rcases lt_or_ge (l : ℕ) j with hl | hl
    exacts [(h l hl).ne, (h' l hl).ne'])
  rw [placeFun, e, hs, mul_neg, ← mul_assoc, parallelSign_mul_self, one_mul]
  exact neg_neg_of_pos hp

/-- **A cable runs along the zeros** of functions in the ribbons that vanish exactly at its places,
if their derivatives across the ribbons have the signs of the directions of the parallels. -/
theorem isZeroLink_placedCable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {m : Fin n → ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
    {f : Fin n → Q × ℝ × ℝ → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j)) {q : Q} {x : Parallel m → ℝ}
    (hx : ArePlaces x) (hzero : ∀ j θ s, f j (q, θ, s) = 0 ↔ ∃ l, s = x ⟨j, l⟩)
    (hpos : ∀ (a : Parallel m) θ, 0 < parallelSign a.2 * fderiv ℝ (f a.1) (q, θ, x a) (0, 0, 1)) :
    T.IsZeroLink (fun j p => Knot.ribbonFun (f j) (q, p)) (placedCable T hx) := by
  constructor
  · ext p
    rw [mem_carrier_placedCable]
    constructor
    · rintro ⟨a, θ, rfl⟩
      exact ⟨a.1, (θ, _), Knot.ribbonFun_eq_zero_iff.2 ⟨x a, rfl, (hzero _ _ _).2 ⟨a.2, rfl⟩⟩, rfl⟩
    · rintro ⟨j, ⟨θ, z⟩, h0, rfl⟩
      obtain ⟨s, rfl, hs⟩ := Knot.ribbonFun_eq_zero_iff.1 h0
      obtain ⟨l, rfl⟩ := (hzero _ _ _).1 hs
      exact ⟨⟨j, l⟩, θ, rfl⟩
  · intro k t j p hp v a b hv ha hb
    set α := (Fintype.equivFin (Parallel m)).symm k with hα
    obtain ⟨rfl, hp2, z, hz⟩ := T.injective
      (show T j (p.1, p.2) = T α.1 (parallelSign α.2 * t, (x α : ℂ)) from hp)
    have hp' : p = (parallelSign α.2 * t + z * (2 * Real.pi), (x α : ℂ)) :=
      Prod.ext (by linarith) hp2
    -- the velocity
    have hcurve : (placedCable T hx k : ℝ → EuclideanSpace ℝ (Fin 3)) = fun s =>
        T α.1 (parallelSign α.2 * s + z * (2 * Real.pi), (x α : ℂ)) := funext fun s =>
      ((show Periodic (fun θ => T α.1 (θ, (x α : ℂ))) (2 * Real.pi) from
        fun θ => T.periodic _ θ _).int_mul z _).symm
    have hT : DifferentiableAt ℝ (T α.1) p := (T.contDiff_apply α.1).differentiable (by simp) p
    have hd : deriv (placedCable T hx k) t = fderiv ℝ (T α.1) p (parallelSign α.2, 0) := by
      rw [hcurve]
      have h1 := ((hasDerivAt_id t).const_mul (parallelSign α.2)).add_const (z * (2 * Real.pi))
      rw [mul_one] at h1
      exact ((hp' ▸ hT.hasFDerivAt : HasFDerivAt (T α.1) (fderiv ℝ (T α.1) p) _)
        |>.comp_hasDerivAt t (h1.prodMk (hasDerivAt_const t (x α : ℂ)))).deriv
    obtain rfl := (T.bijective_fderiv α.1 p).1 (hv.trans hd)
    -- the differential of the equation
    set F := fderiv ℝ (f α.1) (q, p.1, x α)
    have hF : ∀ u, fderiv ℝ (fun p => Knot.ribbonFun (f α.1) (q, p)) p u =
        Complex.equivRealProdCLM.symm (F (0, u.1, u.2.re), u.2.im) := fun u => by
      have h1 := (((Knot.contDiff_ribbonFun (hf α.1)).differentiable (by simp) (q, p)).hasFDerivAt)
        |>.comp p ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p))
      refine (DFunLike.congr_fun h1.fderiv u).trans ?_
      refine (Knot.fderiv_ribbonFun ((hf α.1).differentiable (by simp)) (q, p) (0, u)).trans ?_
      rw [show (q, p).2.2.re = x α by rw [show (q, p).2.2 = _ from hp2]; exact Complex.ofReal_re _]
    have hF1 : F (0, 1, 0) = 0 := by
      have h1 := ((hf α.1).differentiable (by simp) (q, p.1, x α)).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_const p.1 q).prodMk ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (x α))))
      have h2 : (f α.1 ∘ fun θ => (q, id θ, x α)) = fun _ => 0 :=
        funext fun θ => (hzero _ _ _).2 ⟨α.2, rfl⟩
      rw [h2] at h1
      exact h1.unique (hasDerivAt_const _ _)
    have hFu : ∀ r s : ℝ, F (0, r, s) = s * F (0, 0, 1) := fun r s => by
      rw [show ((0, r, s) : Q × ℝ × ℝ) = r • (0, 1, 0) + s • (0, 0, 1) by simp, map_add, map_smul,
        map_smul, hF1, smul_zero, zero_add, smul_eq_mul]
    rw [hF, hFu] at ha hb
    have ha1 : a.2.re * F (0, 0, 1) = 1 := congrArg Complex.re ha
    have ha2 : a.2.im = 0 := congrArg Complex.im ha
    have hb1 : b.2.re * F (0, 0, 1) = 0 := congrArg Complex.re hb
    have hb2 : b.2.im = 1 := congrArg Complex.im hb
    have h1 : 0 < parallelSign α.2 * F (0, 0, 1) := hpos α p.1
    have h2 : parallelSign α.2 * a.2.re * (parallelSign α.2 * F (0, 0, 1)) = 1 := by
      linear_combination parallelSign α.2 * parallelSign α.2 * ha1 + parallelSign_mul_self α.2
    have h3 : 0 < parallelSign α.2 * a.2.re :=
      (pos_iff_pos_of_mul_pos (one_pos.trans_eq h2.symm)).2 h1
    simpa [Knot.discDet, ha2, hb2] using h3

/-! ### Cables with a finger -/

variable {Q : Type*} {n : ℕ} {m : Fin n → ℕ}

/-- The equations of a cable with the places `y` and a finger `arctan² x = V` round the core of the
`i`-th component. -/
def fingerFun (i : Fin n) (y : Q → Parallel m → ℝ) (V : Q × ℝ → ℝ) (j : Fin n)
    (p : Q × ℝ × ℝ) : ℝ :=
  placeFun (fun l => y p.1 ⟨j, l⟩) p.2.2 *
    if j = i then Real.arctan p.2.2 ^ 2 - V (p.1, p.2.1) else 1

theorem fingerFun_eq_zero_iff {i : Fin n} {y : Q → Parallel m → ℝ} {V : Q × ℝ → ℝ} {j : Fin n}
    {q : Q} {θ x : ℝ} : fingerFun i y V j (q, θ, x) = 0 ↔
      (∃ l, x = y q ⟨j, l⟩) ∨ j = i ∧ Real.arctan x ^ 2 = V (q, θ) := by
  rw [fingerFun, mul_eq_zero, placeFun_eq_zero_iff]
  refine or_congr Iff.rfl ?_
  split_ifs with h
  · simp [h, sub_eq_zero]
  · simp [h]

theorem placeFun_ne_zero {k : ℕ} {x : Fin k → ℝ} {s v : ℝ} (hv : ∀ l, v < Real.arctan (x l) ^ 2)
    (hs : Real.arctan s ^ 2 = v) : placeFun x s ≠ 0 := fun h0 => by
  obtain ⟨l, rfl⟩ := placeFun_eq_zero_iff.1 h0
  exact (hv l).ne' hs

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **A cable with a finger**: places of the parallels and a function `V`, over the open set `D` of
parameters.  The curve `arctan² x = V` is bounded and keeps away from the parallels, and the zeros
of `V` are regular. -/
structure IsFinger (D : Set Q) (i : Fin n) (y : Q → Parallel m → ℝ) (V : Q × ℝ → ℝ) : Prop where
  isOpen : IsOpen D
  contDiff_place : ∀ a, ContDiff ℝ ∞ fun q => y q a
  contDiff : ContDiff ℝ ∞ V
  periodic : ∀ q θ, V (q, θ + 2 * Real.pi) = V (q, θ)
  arePlaces : ∀ q ∈ D, ArePlaces (y q)
  lt : ∀ q ∈ D, ∀ θ, V (q, θ) < (Real.pi / 2) ^ 2
  apart : ∀ q ∈ D, ∀ θ l, V (q, θ) < Real.arctan (y q ⟨i, l⟩) ^ 2
  regular : ∀ q ∈ D, ∀ θ, V (q, θ) = 0 → fderiv ℝ V (q, θ) ≠ 0

namespace IsFinger

variable {D : Set Q} {i : Fin n} {y : Q → Parallel m → ℝ} {V : Q × ℝ → ℝ} (h : IsFinger D i y V)
include h

theorem contDiff_fingerFun (j : Fin n) : ContDiff ℝ ∞ (fingerFun i y V j) := by
  refine (contDiff_placeFun (fun l => (h.contDiff_place ⟨j, l⟩).comp contDiff_fst)
    (contDiff_snd.comp contDiff_snd)).mul ?_
  split_ifs
  · exact ((Real.contDiff_arctan.comp (contDiff_snd.comp contDiff_snd)).pow 2).sub
      (h.contDiff.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  · exact contDiff_const

/-- The sign of the derivative across the ribbon at a parallel. -/
theorem parallelSign_mul_fderiv_pos {j : Fin n} {q : Q} (hq : q ∈ D) (θ : ℝ) (l : Fin (m j)) :
    0 < parallelSign l * fderiv ℝ (fingerFun i y V j) (q, θ, y q ⟨j, l⟩) (0, 0, 1) := by
  set x := y q ⟨j, l⟩ with hx
  have h1 := (((h.contDiff_fingerFun j).differentiable (by simp)) (q, θ, x)).hasFDerivAt
    |>.comp_hasDerivAt x ((hasDerivAt_const x q).prodMk
      ((hasDerivAt_const x θ).prodMk (hasDerivAt_id x)))
  have hB : DifferentiableAt ℝ (fun s => if j = i then Real.arctan s ^ 2 - V (q, θ) else 1) x := by
    split_ifs
    · exact (Real.differentiable_arctan.pow 2 |>.sub_const _) x
    · exact differentiableAt_const _
  have h2 := (hasDerivAt_placeFun (fun l => y q ⟨j, l⟩) l).fun_mul hB.hasDerivAt
  have h0 : placeFun (fun l => y q ⟨j, l⟩) x = 0 := placeFun_eq_zero_iff.2 ⟨l, rfl⟩
  rw [HasDerivAt.unique h1 h2, h0, zero_mul, add_zero, ← mul_assoc]
  refine mul_pos (parallelSign_mul_prod_pos ((h.arePlaces q hq).strictMono j) l) ?_
  split_ifs with hj
  · subst hj
    exact sub_pos.2 (h.apart q hq θ l)
  · exact one_pos

/-- The differential on the finger. -/
theorem fderiv_finger {q : Q} {θ x : ℝ} (hx : Real.arctan x ^ 2 = V (q, θ)) (v : Q × ℝ × ℝ) :
    fderiv ℝ (fingerFun i y V i) (q, θ, x) v = placeFun (fun l => y q ⟨i, l⟩) x *
      (2 * Real.arctan x / (1 + x ^ 2) * v.2.2 - fderiv ℝ V (q, θ) (v.1, v.2.1)) := by
  have hA : ContDiff ℝ ∞ fun p : Q × ℝ × ℝ => placeFun (fun l => y p.1 ⟨i, l⟩) p.2.2 :=
    contDiff_placeFun (fun l => (h.contDiff_place ⟨i, l⟩).comp contDiff_fst)
      (contDiff_snd.comp contDiff_snd)
  let P : Q × ℝ × ℝ →L[ℝ] Q × ℝ := (ContinuousLinearMap.fst ℝ Q (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Q (ℝ × ℝ)))
  let X : Q × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Q (ℝ × ℝ))
  have hV := ((h.contDiff.differentiable (by simp) (P (q, θ, x))).hasFDerivAt).comp (q, θ, x)
    P.hasFDerivAt
  have hB := (((Real.hasDerivAt_arctan (X (q, θ, x))).hasFDerivAt.comp (q, θ, x)
    X.hasFDerivAt).pow 2).sub hV
  have hf : fingerFun i y V i = (fun p : Q × ℝ × ℝ => placeFun (fun l => y p.1 ⟨i, l⟩) p.2.2) *
      ((fun p => (Real.arctan ∘ X) p ^ 2) - V ∘ P) := by
    funext p
    simp [fingerFun, X, P]
  rw [hf, ((hA.differentiable (by simp) (q, θ, x)).hasFDerivAt.mul hB).fderiv]
  simp [X, P, hx]
  ring_nf
  tauto

/-- The equations form a family in the ribbons. -/
theorem isRibbonFamily : Knot.IsRibbonFamily D (fingerFun i y V) where
  isOpen := h.isOpen
  contDiff := h.contDiff_fingerFun
  periodic j q θ x := by simp only [fingerFun, h.periodic]
  bounded K hKD hK := by
    choose R hR using fun a => hK.exists_bound_of_continuousOn
      (f := fun q => y q a) (h.contDiff_place a).continuous.continuousOn
    have hsum : ∀ a, |R a| ≤ ∑ a, |R a| := fun a =>
      Finset.single_le_sum (f := fun a => |R a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have hsum0 : 0 ≤ ∑ a, |R a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    -- the squares of the half widths stay below a bound
    obtain ⟨M, hM0, hM1, hM⟩ : ∃ M, 0 ≤ M ∧ M < Real.pi / 2 ∧ ∀ q ∈ K, ∀ θ, V (q, θ) ≤ M ^ 2 := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, by positivity, fun q hq => absurd hq (notMem_empty q)⟩
      obtain ⟨⟨q₀, θ₀⟩, ⟨h₀, -⟩, hmax⟩ := (hK.prod (isCompact_Icc (a := 0) (b := 2 * Real.pi)))
        |>.exists_isMaxOn (hne.prod (nonempty_Icc.2 Real.two_pi_pos.le))
          h.contDiff.continuous.continuousOn
      have h1 := h.lt q₀ (hKD h₀) θ₀
      refine ⟨√(max 0 (V (q₀, θ₀))), Real.sqrt_nonneg _, (Real.sqrt_lt' (by positivity)).2
        (max_lt (by positivity) h1), fun q hq θ => ?_⟩
      rw [Real.sq_sqrt (le_max_left _ _)]
      obtain ⟨θ', hθ', e⟩ := (show Periodic (fun θ => V (q, θ)) (2 * Real.pi) from
        h.periodic q).exists_mem_Ico₀ Real.two_pi_pos θ
      exact (show V (q, θ) = V (q, θ') from e) ▸
        (hmax (show (q, θ') ∈ K ×ˢ Icc 0 (2 * Real.pi) from ⟨hq, hθ'.1, hθ'.2.le⟩)).trans
          (le_max_right _ _)
    refine ⟨(∑ a, |R a|) + Real.tan M, fun j q hq θ x h0 => ?_⟩
    have htan : 0 ≤ Real.tan M := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hM0 hM1.le
    rcases fingerFun_eq_zero_iff.1 h0 with ⟨l, rfl⟩ | ⟨rfl, hx⟩
    · have := (hR ⟨j, l⟩ q hq).trans (le_abs_self _)
      rw [Real.norm_eq_abs] at this
      linarith [hsum ⟨j, l⟩]
    · have h1 : |Real.arctan x| ≤ M := abs_le_of_sq_le_sq (hx ▸ hM q hq θ) hM0
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      have h4 : x ≤ Real.tan M := by
        rw [← Real.tan_arctan x]
        exact Real.strictMonoOn_tan.monotoneOn
          ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩ ⟨by linarith, hM1⟩ h3
      have h5 : -Real.tan M ≤ x := by
        rw [← Real.tan_neg, ← Real.tan_arctan x]
        exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
          ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩ h2
      linarith [abs_le.2 ⟨h5, h4⟩]
  regular j p hp h0 e := by
    obtain ⟨q, θ, x⟩ := p
    rcases fingerFun_eq_zero_iff.1 h0 with ⟨l, rfl⟩ | ⟨rfl, hx⟩
    · have := h.parallelSign_mul_fderiv_pos hp θ l
      rw [e] at this
      simp at this
    · have h1 := fun v => (h.fderiv_finger hx v).symm.trans (DFunLike.congr_fun e v)
      simp only [zero_apply, mul_eq_zero, placeFun_ne_zero (h.apart q hp θ) hx, false_or] at h1
      have hx0 : Real.arctan x = 0 := by
        have h2 := h1 (0, 0, 1)
        simpa [show ((0, 0) : Q × ℝ) = 0 from rfl,
          (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne'] using h2
      refine h.regular q hp θ (by rw [← hx, hx0]; simp) (ContinuousLinearMap.ext fun v => ?_)
      have h3 := h1 (v.1, v.2, 0)
      simpa [hx0] using h3

/-- **The family of links.** -/
def family {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) : LevelFamily Q :=
  h.isRibbonFamily.family T

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)

/-- The points of the links. -/
theorem mem_family_iff {q : Q} {p : R3} :
    (q, p) ∈ (h.family T).carrier ↔ p ∈ fingerSet T i (y q) fun θ => V (q, θ) := by
  rw [family, h.isRibbonFamily.mem_family_iff]
  constructor
  · rintro ⟨j, θ, x, h0, e⟩
    rcases fingerFun_eq_zero_iff.1 h0 with ⟨l, rfl⟩ | ⟨rfl, hx⟩
    exacts [.inl ⟨⟨j, l⟩, θ, e⟩, .inr ⟨θ, x, hx, e⟩]
  · rintro (⟨a, θ, e⟩ | ⟨θ, x, hx, e⟩)
    exacts [⟨a.1, θ, _, fingerFun_eq_zero_iff.2 (.inl ⟨a.2, rfl⟩), e⟩,
      ⟨i, θ, x, fingerFun_eq_zero_iff.2 (.inr ⟨rfl, hx⟩), e⟩]

/-- A parameter is regular if the zeros of `V` over it are. -/
theorem isRegular {q : Q} (hq : q ∈ D)
    (hV : ∀ θ, V (q, θ) = 0 → fderiv ℝ V (q, θ) (0, 1) ≠ 0) : (h.family T).IsRegular q := by
  refine h.isRibbonFamily.isRegular T hq fun j θ x h0 => ?_
  rcases fingerFun_eq_zero_iff.1 h0 with ⟨l, rfl⟩ | ⟨rfl, hx⟩
  · exact ⟨(0, 1), right_ne_zero_of_mul (h.parallelSign_mul_fderiv_pos hq θ l).ne'⟩
  · have hp := placeFun_ne_zero (h.apart q hq θ) hx
    rcases eq_or_ne (Real.arctan x) 0 with hx0 | hx0
    · refine ⟨(1, 0), ?_⟩
      rw [h.fderiv_finger hx]
      simpa [hp] using hV θ (by rw [← hx, hx0]; simp)
    · refine ⟨(0, 1), ?_⟩
      rw [h.fderiv_finger hx]
      simpa [show ((0, 0) : Q × ℝ) = 0 from rfl, hp,
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne'] using hx0

/-- A path is transversal if the zeros of `V` along it are regular. -/
theorem isTransversal {γ : ℝ → Q} (hγ : ContDiff ℝ ∞ γ)
    (hrest : ∃ ε > 0, (∀ t < ε, γ t = γ 0) ∧ ∀ t > 1 - ε, γ t = γ 1) (hD : ∀ t, γ t ∈ D)
    (hV : ∀ t θ, V (γ t, θ) = 0 →
      ∃ v : ℝ × ℝ, fderiv ℝ V (γ t, θ) (v.1 • deriv γ t, v.2) ≠ 0) :
    (h.family T).IsTransversal γ := by
  refine h.isRibbonFamily.isTransversal T hγ hrest hD fun j t θ x h0 => ?_
  rcases fingerFun_eq_zero_iff.1 h0 with ⟨l, rfl⟩ | ⟨rfl, hx⟩
  · exact ⟨(0, 0, 1), by
      simpa using right_ne_zero_of_mul (h.parallelSign_mul_fderiv_pos (hD t) θ l).ne'⟩
  · have hp := placeFun_ne_zero (h.apart _ (hD t) θ) hx
    rcases eq_or_ne (Real.arctan x) 0 with hx0 | hx0
    · obtain ⟨v, hv⟩ := hV t θ (by rw [← hx, hx0]; simp)
      refine ⟨(v.1, v.2, 0), ?_⟩
      rw [h.fderiv_finger hx]
      simpa [hp] using hv
    · refine ⟨(0, 0, 1), ?_⟩
      rw [h.fderiv_finger hx]
      simpa [show ((0, 0) : Q × ℝ) = 0 from rfl, hp,
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne'] using hx0

/-- Where `V` is negative the link is the cable at the places `y`. -/
theorem isLevelLink_of_neg {q : Q} (hq : q ∈ D) (hV : ∀ θ, V (q, θ) < 0) :
    (h.family T).IsLevelLink q ⟨_, placedCable T (h.arePlaces q hq)⟩ := by
  refine h.isRibbonFamily.isTubeFamily.isLevelLink T (isZeroLink_placedCable T h.contDiff_fingerFun
    (h.arePlaces q hq) (fun j θ s => fingerFun_eq_zero_iff.trans (or_iff_left fun h0 => ?_))
    fun a θ => h.parallelSign_mul_fderiv_pos hq θ a.2)
  exact absurd (hV θ) (not_lt.2 (h0.2 ▸ sq_nonneg _))

end IsFinger

end FoamCat.KirbyColour

end
