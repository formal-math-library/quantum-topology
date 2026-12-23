/-
Reparametrisations of collars of the first annulus.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Collar
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Germ

/-!
# Reparametrised collars

A homeomorphism of the plane that fixes the real line and everything off a small square acts on
the thickened annulus about a point of the middle loop, and Alexander's isotopy lets it die out
towards the boundary.  A collar composed with it, or narrowed, is again a collar.

## Main definitions

* `FloerTheory.BorderedUniqueness.AnnulusCollar.reparam`, `AnnulusCollar.narrow`: the new collars.

## Main results

* `FloerTheory.BorderedUniqueness.exists_collarHomeomorph`: the homeomorphism about a point.
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace FloerTheory.BorderedUniqueness

/-- Circle, width and depth. -/
abbrev CollarDomain : Type := Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1

/-- The middle value of the width. -/
def midWidth : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- The point of the inner side of the collar over a plane point about the angle `a`. -/
def collarPoint (a : ℝ) (z : ℂ) : CollarDomain :=
  (Circle.exp (2 * π * (a + z.re)), projIcc (-1) 1 (by norm_num) z.im, 0)

/-- The angle of a circle point seen from `a`, as a fraction of a turn. -/
def relAngle (a : ℝ) (u : Circle) : ℝ :=
  Complex.arg ((u * Circle.exp (-(2 * π * a)) : Circle) : ℂ) / (2 * π)

theorem exp_add_relAngle (a : ℝ) (u : Circle) :
    Circle.exp (2 * π * (a + relAngle a u)) = u := by
  rw [mul_add, relAngle, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_add, Circle.exp_arg,
    mul_comm u, ← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]

theorem relAngle_exp {a t : ℝ} (h1 : -1 / 2 < t) (h2 : t ≤ 1 / 2) :
    relAngle a (Circle.exp (2 * π * (a + t))) = t := by
  rw [relAngle, ← Circle.exp_add, show 2 * π * (a + t) + -(2 * π * a) = 2 * π * t by ring,
    Circle.arg_exp (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]),
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- A bijection fixed off a square keeps the square. -/
theorem mem_square_of_inverse {A A' : ℂ → ℂ} {R : ℝ} (hA : ∀ z, A' (A z) = z)
    (hfix' : ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → A' z = z) {z : ℂ}
    (hz : |z.re| < R ∧ |z.im| < R) : |(A z).re| < R ∧ |(A z).im| < R := by
  by_contra hcon
  have he : A z = z := (hfix' _ (by
    rw [not_and_or, not_lt, not_lt] at hcon
    exact Or.inr hcon)).symm.trans (hA z)
  rw [he] at hcon
  exact hcon hz

/-- The collar coordinates moved by a plane isotopy about the angle `a`. -/
def shiftMap (a : ℝ) (A : ℝ → ℂ → ℂ) (p : CollarDomain) : CollarDomain :=
  let z : ℂ := ⟨relAngle a p.1, p.2.1⟩
  (p.1 * Circle.exp (2 * π * ((A p.2.2 z).re - z.re)),
    projIcc (-1) 1 (by norm_num) (A p.2.2 z).im, p.2.2)

variable {a R : ℝ} {A A' : ℝ → ℂ → ℂ}

theorem shiftMap_eq_self {p : CollarDomain}
    (h : A p.2.2 ⟨relAngle a p.1, p.2.1⟩ = ⟨relAngle a p.1, p.2.1⟩) : shiftMap a A p = p := by
  obtain ⟨u, x, r⟩ := p
  simp only [shiftMap] at h ⊢
  rw [h]
  simp [projIcc_val]

theorem shiftMap_shiftMap (hR4 : R ≤ 1 / 4) (hA : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, A' τ (A τ z) = z)
    (hfix : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → A τ z = z)
    (hfix' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → A' τ z = z)
    (p : CollarDomain) : shiftMap a A' (shiftMap a A p) = p := by
  set z : ℂ := ⟨relAngle a p.1, p.2.1⟩ with hz
  by_cases hs : |z.re| < R ∧ |z.im| < R
  · obtain ⟨h1, h2⟩ := mem_square_of_inverse (hA _ p.2.2.2) (hfix' _ p.2.2.2) hs
    set w := A p.2.2 z
    have hu : (p.1 * Circle.exp (2 * π * (w.re - z.re))) = Circle.exp (2 * π * (a + w.re)) := by
      conv_lhs => rw [← exp_add_relAngle a p.1, ← Circle.exp_add]
      congr 1
      simp only [hz]
      ring
    have hT : relAngle a (shiftMap a A p).1 = w.re := by
      show relAngle a (p.1 * Circle.exp (2 * π * (w.re - z.re))) = w.re
      rw [hu]
      exact relAngle_exp (by linarith [(abs_lt.1 h1).1]) (by linarith [(abs_lt.1 h1).2])
    have hx : ((shiftMap a A p).2.1 : ℝ) = w.im := by
      show (projIcc (-1 : ℝ) 1 (by norm_num) w.im : ℝ) = w.im
      rw [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1)
        ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩]
    have hr : (shiftMap a A p).2.2 = p.2.2 := rfl
    have hback : A' p.2.2 ⟨w.re, w.im⟩ = z := hA _ p.2.2.2 z
    rw [shiftMap, hT, hx, hr]
    simp only [hback]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show p.1 * Circle.exp (2 * π * (w.re - z.re)) * Circle.exp (2 * π * (z.re - w.re)) = p.1
      rw [mul_assoc, ← Circle.exp_add, show 2 * π * (w.re - z.re) + 2 * π * (z.re - w.re) = 0 by
        ring, Circle.exp_zero, mul_one]
    · show projIcc (-1 : ℝ) 1 (by norm_num) z.im = p.2.1
      exact projIcc_val _ p.2.1
  · have hout : z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| := by
      rw [not_and_or, not_lt, not_lt] at hs
      exact Or.inr hs
    rw [shiftMap_eq_self (hfix _ p.2.2.2 z hout)]
    exact shiftMap_eq_self (hfix' _ p.2.2.2 z hout)

theorem continuous_shiftMap (hR4 : R ≤ 1 / 4) (hA : Continuous fun q : ℝ × ℂ => A q.1 q.2)
    (hfix : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → A τ z = z) :
    Continuous (shiftMap a A) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  set v : CollarDomain → ℂ := fun p => ((p.1 * Circle.exp (-(2 * π * a)) : Circle) : ℂ)
  have hv : Continuous v := by fun_prop
  by_cases hs : v p₀ ∈ Complex.slitPlane
  · have hT : ContinuousAt (fun p : CollarDomain => relAngle a p.1) p₀ :=
      ((Complex.continuousAt_arg hs).comp hv.continuousAt).div_const _
    have hz : ContinuousAt (fun p : CollarDomain => (⟨relAngle a p.1, p.2.1⟩ : ℂ)) p₀ := by
      have : (fun p : CollarDomain => (⟨relAngle a p.1, p.2.1⟩ : ℂ)) =
          fun p => (relAngle a p.1 : ℂ) + ((p.2.1 : ℝ) : ℂ) * Complex.I :=
        funext fun p => Complex.ext (by simp) (by simp)
      rw [this]
      exact (Complex.continuous_ofReal.continuousAt.comp hT).add
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_snd))).mul continuous_const).continuousAt
    have hw : ContinuousAt (fun p : CollarDomain => A p.2.2 ⟨relAngle a p.1, p.2.1⟩) p₀ :=
      hA.continuousAt.comp ((continuous_subtype_val.comp
        (continuous_snd.comp continuous_snd)).continuousAt.prodMk hz)
    exact (continuousAt_fst.mul (Circle.exp.continuous.continuousAt.comp
        (continuousAt_const.mul ((Complex.continuous_re.continuousAt.comp hw).sub hT)))).prodMk
      ((continuous_projIcc.continuousAt.comp (Complex.continuous_im.continuousAt.comp hw)).prodMk
        (continuous_snd.comp continuous_snd).continuousAt)
  · have hneg : (v p₀).re < 0 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine lt_of_le_of_ne hs.1 fun e => ?_
      have h0 : v p₀ = 0 := Complex.ext e hs.2
      exact Circle.coe_ne_zero _ h0
    refine continuousAt_id.congr ?_
    filter_upwards [(isOpen_lt (Complex.continuous_re.comp hv) continuous_const).mem_nhds
      (show p₀ ∈ {p | (v p).re < 0} from hneg)] with p hp
    refine (shiftMap_eq_self (hfix _ p.2.2.2 _ (Or.inr (Or.inl ?_)))).symm
    show R ≤ |relAngle a p.1|
    have : π / 2 < |Complex.arg (v p)| := not_le.1 fun w =>
      (not_le.2 (show (v p).re < 0 from hp)) (Complex.abs_arg_le_pi_div_two_iff.1 w)
    rw [relAngle, abs_div, abs_of_pos Real.two_pi_pos, le_div_iff₀ Real.two_pi_pos]
    nlinarith [Real.pi_pos]

/-- **A plane homeomorphism fixing the line acts on the collar about an angle.**  It dies out
towards the boundary and fixes the middle, the sides and all angles off the band. -/
theorem exists_collarHomeomorph (ψ : ℂ ≃ₜ ℂ) {R : ℝ} (hR4 : R ≤ 1 / 4)
    (hfix : ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → ψ z = z) (a : ℝ) :
    ∃ Ψ : CollarDomain ≃ₜ CollarDomain, (∀ p, (Ψ p).2.2 = p.2.2) ∧
      (∀ p, (p.2.1 : ℝ) = 0 ∨ R ≤ |(p.2.1 : ℝ)| ∨ (p.2.2 : ℝ) = 1 → Ψ p = p) ∧
      (∀ p, R ≤ |relAngle a p.1| → Ψ p = p) ∧
      ∀ z : ℂ, |z.re| < R → |z.im| < R → Ψ (collarPoint a z) = collarPoint a (ψ z) := by
  have hfix' : ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → ψ.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hfix z hz]
  have hnorm : ∀ z : ℂ, R + R ≤ ‖z‖ → R ≤ |z.re| ∨ R ≤ |z.im| := fun z hz => by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    linarith [Complex.norm_le_abs_re_add_abs_im z, hcon.1, hcon.2]
  have hf : ∀ (g : ℂ → ℂ), (∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → g z = z) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| →
        alexander g τ z = z := fun g hg τ hτ z hz => alexander_eq_self_of_fixed hg hτ hz
  have hc := continuous_shiftMap (a := a) hR4
    (continuous_alexander ψ.continuous fun z hz => hfix z (Or.inr (hnorm z hz))) (hf _ hfix)
  set e : CollarDomain ≃ CollarDomain :=
    { toFun := shiftMap a (alexander ψ)
      invFun := shiftMap a (alexander ψ.symm)
      left_inv := shiftMap_shiftMap hR4
        (fun τ _ z => alexander_alexander ψ.symm_apply_apply τ z) (hf _ hfix) (hf _ hfix')
      right_inv := shiftMap_shiftMap hR4
        (fun τ _ z => alexander_alexander ψ.apply_symm_apply τ z) (hf _ hfix') (hf _ hfix) }
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hc, fun p => rfl, fun p hp => ?_,
    fun p hp => shiftMap_eq_self (hf _ hfix _ p.2.2.2 _ (Or.inr (Or.inl hp))), fun z hre him => ?_⟩
  · rcases hp with h | h | h
    · exact shiftMap_eq_self (hf _ hfix _ p.2.2.2 _ (Or.inl h))
    · exact shiftMap_eq_self (hf _ hfix _ p.2.2.2 _ (Or.inr (Or.inr h)))
    · refine shiftMap_eq_self ?_
      rw [h, alexander_one]
  · have hmem : z.im ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(abs_lt.1 him).1], by linarith [(abs_lt.1 him).2]⟩
    show shiftMap a (alexander ψ) (collarPoint a z) = collarPoint a (ψ z)
    have hT : relAngle a (collarPoint a z).1 = z.re :=
      relAngle_exp (by linarith [(abs_lt.1 hre).1]) (by linarith [(abs_lt.1 hre).2])
    have hx : ((collarPoint a z).2.1 : ℝ) = z.im := by
      show (projIcc (-1 : ℝ) 1 (by norm_num) z.im : ℝ) = z.im
      rw [projIcc_of_mem _ hmem]
    rw [shiftMap, hT, hx, Complex.eta]
    simp only [collarPoint, Icc.coe_zero, alexander_zero]
    refine Prod.ext ?_ rfl
    show Circle.exp (2 * π * (a + z.re)) * Circle.exp (2 * π * ((ψ z).re - z.re)) = _
    rw [← Circle.exp_add]
    congr 1
    ring

namespace AnnulusCollar

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {bd C U : Set M} {φ : ℝ × ℝ → M}
  {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}

/-- The collar composed with a homeomorphism that keeps the depth and fixes the middle, the
sides, the boundary and the fibre at the base point. -/
def reparam (W : AnnulusCollar bd φ C U D G w) (Ψ : CollarDomain ≃ₜ CollarDomain)
    (hr : ∀ p, (Ψ p).2.2 = p.2.2)
    (hfix : ∀ p, (p.2.1 : ℝ) = 0 ∨ |(p.2.1 : ℝ)| = 1 ∨ (p.2.2 : ℝ) = 1 ∨ p.1 = 1 → Ψ p = p) :
    AnnulusCollar bd φ C U D G w where
  toFun := W.toFun ∘ Ψ
  isEmbedding := W.isEmbedding.comp Ψ.isEmbedding
  width := W.width
  subset := (range_comp_subset_range _ _).trans W.subset
  mem_U_iff p := by rw [Function.comp_apply, W.mem_U_iff, hr]
  mem_bd_iff p := by rw [Function.comp_apply, W.mem_bd_iff, hr]
  apply_zero u r := by
    rw [Function.comp_apply, hfix _ (Or.inl rfl)]
    exact W.apply_zero u r
  apply_one x t := by
    rw [Function.comp_apply, hfix _ (Or.inr (Or.inr (Or.inl rfl)))]
    exact W.apply_one x t
  exists_isOpen := by
    have hS : ∀ q : CollarDomain, |(q.2.1 : ℝ)| = 1 ↔ (q.2.1 : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun q => by
      obtain ⟨h1, h2⟩ := q.2.1.2
      constructor
      · intro e h
        exact (abs_lt.2 h).ne e
      · intro h
        rcases le_or_gt (q.2.1 : ℝ) (-1) with h' | h'
        · rw [abs_of_nonpos (by linarith)]; linarith
        · have : 1 ≤ (q.2.1 : ℝ) := not_lt.1 fun w' => h ⟨h', w'⟩
          rw [abs_of_nonneg (by linarith)]; linarith
    have hmem : ∀ p, ((Ψ p).2.1 : ℝ) ∈ Ioo (-1 : ℝ) 1 ↔ (p.2.1 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
      intro p
      refine ⟨fun h => by_contra fun w' => ?_, fun h => by_contra fun w' => ?_⟩
      · rw [hfix p (Or.inr (Or.inl ((hS p).2 w')))] at h
        exact w' h
      · have e : Ψ (Ψ p) = Ψ p := hfix _ (Or.inr (Or.inl ((hS _).2 w')))
        rw [Ψ.injective e] at w'
        exact w' h
    obtain ⟨O, hO, hOC⟩ := W.exists_isOpen
    refine ⟨O, hO, hOC.trans (subset_antisymm ?_ ?_)⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨Ψ.symm q, (hmem _).1 (by rwa [Ψ.apply_symm_apply]),
        by rw [Function.comp_apply, Ψ.apply_symm_apply]⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨Ψ q, (hmem _).2 hq, rfl⟩
  disjoint_disc i := (W.disjoint_disc i).mono_left (range_comp_subset_range _ _)
  meet_one u r p := by
    rw [Function.comp_apply, W.meet_one]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have e : Ψ p = p := Ψ.injective (hfix _ (Or.inr (Or.inr (Or.inr h1))))
      rw [e] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · intro h
      rw [hfix p (Or.inr (Or.inr (Or.inr h.1)))]
      exact h

/-- The width scaled. -/
def scaleWidth {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (p : CollarDomain) : CollarDomain :=
  (p.1, ⟨δ * p.2.1, by obtain ⟨h1, h2⟩ := p.2.1.2; constructor <;> nlinarith [hδ.1, hδ.2]⟩, p.2.2)

theorem continuous_scaleWidth {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) : Continuous (scaleWidth hδ) := by
  unfold scaleWidth
  fun_prop

theorem scaleWidth_injective {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    Function.Injective (scaleWidth hδ) := fun p q e => by
  obtain ⟨u, x, r⟩ := p
  obtain ⟨v, y, s⟩ := q
  simp only [scaleWidth, Prod.mk.injEq, Subtype.mk.injEq] at e
  obtain ⟨rfl, h, rfl⟩ := e
  rw [Subtype.ext (mul_left_cancel₀ hδ.1.ne' h)]

variable [T2Space M]

/-- The narrowed collar. -/
def narrow (W : AnnulusCollar bd φ C U D G w) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    AnnulusCollar bd φ C U D G (δ * w) where
  toFun := W.toFun ∘ scaleWidth hδ
  isEmbedding := ((W.isEmbedding.continuous.comp (continuous_scaleWidth hδ)).isClosedEmbedding
    (W.isEmbedding.injective.comp (scaleWidth_injective hδ))).isEmbedding
  width := ⟨mul_pos hδ.1 W.width.1, by nlinarith [hδ.1, hδ.2, W.width.1, W.width.2]⟩
  subset := (range_comp_subset_range _ _).trans W.subset
  mem_U_iff p := W.mem_U_iff _
  mem_bd_iff p := W.mem_bd_iff _
  apply_zero u r := by
    rw [← W.apply_zero u r]
    exact congrArg W.toFun (Prod.ext rfl (Prod.ext (Subtype.ext (mul_zero δ)) rfl))
  apply_one x t := by
    show W.toFun (_, _, 1) = _
    rw [W.apply_one]
    simp only [← mul_assoc, mul_comm δ w]
  exists_isOpen := by
    obtain ⟨O, hO, hOC⟩ := W.exists_isOpen
    obtain ⟨O', hO', hO'e⟩ := W.isEmbedding.isInducing.isOpen_iff.1
      (show IsOpen {q : CollarDomain | (q.2.1 : ℝ) ∈ Ioo (-δ) δ} from
        isOpen_Ioo.preimage (by fun_prop))
    refine ⟨O ∩ O', hO.inter hO', subset_antisymm ?_ ?_⟩
    · rintro y ⟨⟨hy, hy'⟩, hyC⟩
      obtain ⟨q, -, rfl⟩ := hOC.subset ⟨hy, hyC⟩
      have hq : (q.2.1 : ℝ) ∈ Ioo (-δ) δ := hO'e.subset hy'
      have hx : (q.2.1 : ℝ) / δ ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by rw [lt_div_iff₀ hδ.1]; linarith [hq.1], by rw [div_lt_iff₀ hδ.1]; linarith [hq.2]⟩
      refine ⟨(q.1, ⟨_, Ioo_subset_Icc_self hx⟩, q.2.2), hx, congrArg W.toFun ?_⟩
      exact Prod.ext rfl (Prod.ext (Subtype.ext (mul_div_cancel₀ _ hδ.1.ne')) rfl)
    · rintro _ ⟨q, hq, rfl⟩
      have hq' : δ * (q.2.1 : ℝ) ∈ Ioo (-δ) δ :=
        ⟨by nlinarith [hq.1, hδ.1], by nlinarith [hq.2, hδ.1]⟩
      obtain ⟨hy, hyC⟩ : W.toFun (scaleWidth hδ q) ∈ O ∩ C := hOC.symm.subset
        ⟨_, ⟨by show -1 < δ * (q.2.1 : ℝ); linarith [hq'.1, hδ.2],
          by show δ * (q.2.1 : ℝ) < 1; linarith [hq'.2, hδ.2]⟩, rfl⟩
      exact ⟨⟨hy, hO'e.symm.subset hq'⟩, hyC⟩
  disjoint_disc i := (W.disjoint_disc i).mono_left (range_comp_subset_range _ _)
  meet_one u r p := by
    rw [Function.comp_apply, W.meet_one]
    show _ ∧ _ ∧ u = Circle.exp (2 * π * (w * (δ * (p.2.1 : ℝ)))) ↔ _
    rw [← mul_assoc w, mul_comm w δ]
    rfl

end AnnulusCollar

end FloerTheory.BorderedUniqueness
