/-
The fundamental group of the plane less the two projected centres, by based circles.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.CollarCrossLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.Knot.PretzelCover.OuterGroup

/-!
# The plane less the two projected centres

The two centres are `± 1/√3`.  The two circles about them through the origin generate the
fundamental group at the origin, and their product is freely homotopic to a large circle round
both.

## Main results

* `Knot.PretzelCover.closure_pairClass_eq_top`: generation.
* `Knot.PretzelCover.representsLoop_pairClass_mul_inv`: the product.
-/

open Real Metric Set Topology FundamentalGroup
open scoped ComplexConjugate

noncomputable section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two representatives give a representative of the pair of loops. -/
theorem representsLoop_prod {x : X} {y : Y} {a : FundamentalGroup X x} {b : FundamentalGroup Y y}
    {γ : C(Circle, X)} {δ : C(Circle, Y)} (ha : RepresentsLoop a γ) (hb : RepresentsLoop b δ) :
    RepresentsLoop ((prodMulEquiv x y).symm (a, b)) (γ.prodMk δ) := by
  obtain ⟨q₁, hq₁⟩ := ha
  obtain ⟨q₂, hq₂⟩ := hb
  refine ⟨q₁.prod q₂, (prodMulEquiv (γ 1) (δ 1)).injective (Eq.trans ?_
    (prodMulEquiv_mk (circleLoop (γ.prodMk δ))).symm)⟩
  have h1 : (q₁.prod q₂).map (ContinuousMap.fst : C(X × Y, X)).continuous = q₁ := rfl
  have h2 : (q₁.prod q₂).map (ContinuousMap.snd : C(X × Y, Y)).continuous = q₂ := rfl
  refine Prod.ext ?_ ?_
  · exact ((map_fundamentalGroupMulEquivOfPath ContinuousMap.fst (q₁.prod q₂) _).trans
      (congrArg₂ (fun p r => fundamentalGroupMulEquivOfPath p r) h1
        (congrArg Prod.fst ((prodMulEquiv x y).apply_symm_apply (a, b))))).trans hq₁
  · exact ((map_fundamentalGroupMulEquivOfPath ContinuousMap.snd (q₁.prod q₂) _).trans
      (congrArg₂ (fun p r => fundamentalGroupMulEquivOfPath p r) h2
        (congrArg Prod.snd ((prodMulEquiv x y).apply_symm_apply (a, b))))).trans hq₂

end FundamentalGroup

namespace Knot.PretzelCover

/-- The distance of the projected centres from the origin. -/
def pairRadius : ℝ := (√3)⁻¹

theorem pairRadius_pos : 0 < pairRadius := inv_pos.2 (sqrt_pos.2 (by norm_num))

theorem centre_eq (k : Fin 2) : centre k = (((2 * (k : ℕ) - 1 : ℝ) * pairRadius : ℝ) : ℂ) := by
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have hc : ∀ t : ℝ, bandAngle k.castSucc = bandAngle 2 + t → sin (t / 2) ≠ 0 →
      centre k = ↑(-(cos (t / 2) / sin (t / 2))) := fun t ht hs => by
    rw [centre, bandDirection, ht, proj_exp hs]
  fin_cases k
  · have hs : sin (-(4 * π / 3) / 2) = -(√3 / 2) := by
      rw [show -(4 * π / 3) / 2 = -(π - π / 3) by ring, sin_neg, sin_pi_sub, sin_pi_div_three]
    rw [hc (-(4 * π / 3)) (by simp [bandAngle]; ring) (by rw [hs]; simp), hs,
      show -(4 * π / 3) / 2 = -(π - π / 3) by ring, cos_neg, cos_pi_sub, cos_pi_div_three,
      pairRadius]
    congr 1
    norm_num
    field_simp
  · have hs : sin (-(2 * π / 3) / 2) = -(√3 / 2) := by
      rw [show -(2 * π / 3) / 2 = -(π / 3) by ring, sin_neg, sin_pi_div_three]
    rw [hc (-(2 * π / 3)) (by simp [bandAngle]; ring) (by rw [hs]; simp), hs,
      show -(2 * π / 3) / 2 = -(π / 3) by ring, cos_neg, cos_pi_div_three, pairRadius]
    congr 1
    norm_num
    field_simp

theorem centre_re (k : Fin 2) : (centre k).re = (2 * (k : ℕ) - 1 : ℝ) * pairRadius := by
  rw [centre_eq, Complex.ofReal_re]

theorem centre_mul_self (k : Fin 2) : (centre k).re * (centre k).re = pairRadius ^ 2 := by
  fin_cases k <;> simp [centre_re] <;> ring

theorem centre_rev_re (k : Fin 2) : (centre (1 - k)).re = -(centre k).re := by
  fin_cases k <;> simp [centre_re] <;> ring

/-- The plane less the projected centres. -/
def pairSet : Set ℂ := {z | ∀ k, z ≠ centre k}

/-- A point on the side of a projected centre and different from it is no projected centre. -/
theorem mem_pairSet_of_half {z : ℂ} {k : Fin 2} (h : -pairRadius ^ 2 < (centre k).re * z.re)
    (hne : z ≠ centre k) : z ∈ pairSet := fun j e => by
  rcases eq_or_ne j k with rfl | hj
  · exact hne e
  · rw [show j = 1 - k by fin_cases j <;> fin_cases k <;> simp_all] at e
    rw [e, centre_rev_re, mul_neg, centre_mul_self] at h
    exact lt_irrefl _ h

/-- The product of the plane less the projected centres with the circle. -/
def pairProdHomeo : pairSet × Circle ≃ₜ planeSet where
  toFun x := ⟨(x.1.1, x.2), x.1.2⟩
  invFun x := (⟨x.1.1, x.2⟩, x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The origin. -/
def pairBase : pairSet := ⟨0, fun k h => by
  have h1 := centre_mul_self k
  rw [← h] at h1
  simp only [Complex.zero_re, mul_zero] at h1
  nlinarith [pairRadius_pos]⟩

theorem centre_ne_zero (k : Fin 2) : centre k ≠ 0 := fun h => pairBase.2 k h.symm

theorem lollipop_half (k : Fin 2) (u : Circle) :
    -pairRadius ^ 2 < (centre k).re * (centre k * (1 - (u : ℂ))).re := by
  have hu : (u : ℂ).re ≤ 1 := by
    simpa [Circle.norm_coe] using Complex.re_le_norm (u : ℂ)
  have him : (centre k).im = 0 := im_centre k
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, him, zero_mul, sub_zero, ← mul_assoc,
    centre_mul_self]
  nlinarith [pairRadius_pos, mul_nonneg (sq_nonneg pairRadius) (sub_nonneg.2 hu)]

/-- The circle about a projected centre through the origin. -/
def lollipop (k : Fin 2) : C(Circle, pairSet) :=
  ⟨fun u => ⟨centre k * (1 - (u : ℂ)), mem_pairSet_of_half (lollipop_half k u) fun h => by
    have h1 : centre k * (u : ℂ) = 0 := by linear_combination -h
    exact mul_ne_zero (centre_ne_zero k) (Circle.coe_ne_zero u) h1⟩, by fun_prop⟩

/-- The same circle, based at the origin. -/
def pairPath (k : Fin 2) : Path pairBase pairBase where
  toFun t := lollipop k (Circle.exp (2 * π * t))
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [lollipop, pairBase])
  target' := Subtype.ext (by simp [lollipop, pairBase])

/-- Its class. -/
def pairClass (k : Fin 2) : FundamentalGroup pairSet pairBase :=
  fromPath (Path.Homotopic.Quotient.mk (pairPath k))

theorem representsLoop_pairClass (k : Fin 2) : RepresentsLoop (pairClass k) (lollipop k) :=
  representsLoop_fromPath _ _ fun _ => rfl

/-- The side of a projected centre. -/
def pairHalf (k : Fin 2) : Set pairSet := {z | -pairRadius ^ 2 < (centre k).re * (z : ℂ).re}

theorem isOpen_pairHalf (k : Fin 2) : IsOpen (pairHalf k) :=
  isOpen_lt continuous_const (by fun_prop)

theorem pairBase_mem_pairHalf (k : Fin 2) : pairBase ∈ pairHalf k := by
  show _ < (centre k).re * (0 : ℂ).re
  simp
  exact pow_pos pairRadius_pos 2

/-- The direction from a projected centre, normalised at the origin. -/
def halfDirection (k : Fin 2) : C(pairHalf k, Circle) :=
  directionMap ⟨fun z => ((z.1 : ℂ) - centre k) / -centre k, by fun_prop⟩ fun z =>
    div_ne_zero (sub_ne_zero.2 (z.1.2 k)) (neg_ne_zero.2 (centre_ne_zero k))

/-- A side is homotopy equivalent to the circle in it. -/
def halfEquiv (k : Fin 2) : ContinuousMap.HomotopyEquiv (pairHalf k) Circle where
  toFun := halfDirection k
  invFun := ⟨fun u => ⟨lollipop k u, lollipop_half k u⟩,
    (lollipop k).continuous.subtype_mk _⟩
  left_inv := by
    have hmem : ∀ p : unitInterval × pairHalf k,
        (1 - (p.1 : ℝ) : ℂ) * (centre k * (1 - (halfDirection k p.2 : ℂ))) + (p.1 : ℂ) * p.2.1.1 ∈
          pairSet ∧ -pairRadius ^ 2 < (centre k).re * ((1 - (p.1 : ℝ) : ℂ) *
            (centre k * (1 - (halfDirection k p.2 : ℂ))) + (p.1 : ℂ) * p.2.1.1).re := by
      rintro ⟨⟨t, ht0, ht1⟩, z⟩
      have hd : (halfDirection k z : ℂ) = ((z.1 : ℂ) - centre k) / -centre k /
          (‖((z.1 : ℂ) - centre k) / -centre k‖ : ℂ) := rfl
      set w := ((z.1 : ℂ) - centre k) / -centre k with hw
      have hz : (z.1 : ℂ) = centre k + -centre k * w := by
        rw [hw, mul_div_cancel₀ _ (neg_ne_zero.2 (centre_ne_zero k))]
        ring
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (div_ne_zero (sub_ne_zero.2 (z.1.2 k))
        (neg_ne_zero.2 (centre_ne_zero k)))
      have hhalf : -pairRadius ^ 2 < (centre k).re * ((1 - (t : ℝ) : ℂ) *
          (centre k * (1 - (halfDirection k z : ℂ))) + (t : ℂ) * z.1.1).re := by
        have h2 : (centre k).re * ((1 - (t : ℝ) : ℂ) *
            (centre k * (1 - (halfDirection k z : ℂ))) + (t : ℂ) * z.1.1).re =
            (1 - t) * ((centre k).re * (centre k * (1 - (halfDirection k z : ℂ))).re) +
              t * ((centre k).re * (z.1 : ℂ).re) := by
          simp
          ring
        rw [h2]
        have hA := lollipop_half k (halfDirection k z)
        have hB : -pairRadius ^ 2 < (centre k).re * (z.1 : ℂ).re := z.2
        rcases ht0.eq_or_lt with rfl | ht
        · linarith
        · nlinarith [mul_lt_mul_of_pos_left hB ht,
            mul_le_mul_of_nonneg_left hA.le (sub_nonneg.2 ht1)]
      refine ⟨mem_pairSet_of_half hhalf fun h => ?_, hhalf⟩
      have hs : 0 < (1 - t) / ‖w‖ + t := by
        rcases ht1.eq_or_lt with rfl | ht
        · simp
        · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.2 ht) hw0) ht0
      have : (((1 - t) / ‖w‖ + t : ℝ) : ℂ) * (-centre k * w) = 0 := by
        rw [hd, hz] at h
        push_cast
        linear_combination h
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne')
        (mul_ne_zero (neg_ne_zero.2 (centre_ne_zero k)) (norm_pos_iff.1 hw0)) this
    exact ⟨{
      toFun := fun p => ⟨⟨_, (hmem p).1⟩, (hmem p).2⟩
      continuous_toFun := by
        have hD : Continuous fun p : unitInterval × pairHalf k => (halfDirection k p.2 : ℂ) :=
          continuous_subtype_val.comp ((halfDirection k).continuous.comp continuous_snd)
        have hT : Continuous fun p : unitInterval × pairHalf k => ((p.1 : ℝ) : ℂ) := by fun_prop
        have hZ : Continuous fun p : unitInterval × pairHalf k => (p.2.1.1 : ℂ) := by fun_prop
        exact (((continuous_const.sub hT).mul (continuous_const.mul (continuous_const.sub hD))).add
          (hT.mul hZ)).subtype_mk _ |>.subtype_mk _
      map_zero_left := fun z => Subtype.ext (Subtype.ext (by simp; rfl))
      map_one_left := fun z => Subtype.ext (Subtype.ext (by simp)) }⟩
  right_inv := by
    suffices h : (halfDirection k).comp ⟨fun u => ⟨lollipop k u, lollipop_half k u⟩,
        (lollipop k).continuous.subtype_mk _⟩ = ContinuousMap.id Circle by
      exact h ▸ ContinuousMap.Homotopic.refl _
    refine ContinuousMap.ext fun u => Circle.ext ?_
    show (centre k * (1 - (u : ℂ)) - centre k) / -centre k /
      (‖(centre k * (1 - (u : ℂ)) - centre k) / -centre k‖ : ℂ) = u
    rw [show (centre k * (1 - (u : ℂ)) - centre k) / -centre k = u by
      field_simp [centre_ne_zero k]
      ring, Circle.norm_coe, Complex.ofReal_one, div_one]

theorem isPathConnected_pairHalf (k : Fin 2) : IsPathConnected (pairHalf k) := by
  obtain ⟨H⟩ := (halfEquiv k).left_inv
  let g : C(Circle, pairHalf k) := (halfEquiv k).invFun
  have hj : ∀ z : pairHalf k, Joined (g 1) z := fun z =>
    Joined.trans (⟨(PathConnectedSpace.somePath 1 (halfDirection k z)).map g.continuous⟩ :
      Joined (g 1) (g (halfDirection k z))) ⟨H.evalAt z⟩
  exact isPathConnected_iff_pathConnectedSpace.2
    ⟨⟨g 1⟩, fun z z' => (hj z).symm.trans (hj z')⟩

theorem mem_zpowers_of_half (k : Fin 2) (q : Path pairBase pairBase) (hq : ∀ t, q t ∈ pairHalf k) :
    fromPath (Path.Homotopic.Quotient.mk q) ∈ Subgroup.zpowers (pairClass k) := by
  let b : pairHalf k := ⟨pairBase, pairBase_mem_pairHalf k⟩
  let μ : Path b b :=
    { toFun := fun t => ⟨pairPath k t, lollipop_half k _⟩
      continuous_toFun := (pairPath k).continuous.subtype_mk _
      source' := Subtype.ext (pairPath k).source
      target' := Subtype.ext (pairPath k).target }
  let q' : Path b b :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  have hgen := forall_mem_zpowers_of_homotopyEquiv_circle (halfEquiv k) μ
    ⟨fun t => 2 * π * t, by fun_prop⟩ (fun t => ?_) (by simp)
    (fromPath (Path.Homotopic.Quotient.mk q'))
  · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hgen
    refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
    have h := congrArg (map (⟨Subtype.val, continuous_subtype_val⟩ : C(pairHalf k, pairSet)) b) hn
    rw [map_zpow] at h
    exact h
  · refine Circle.ext ?_
    show _ = (centre k * (1 - ((Circle.exp (2 * π * t) : Circle) : ℂ)) - centre k) / -centre k /
      (‖(centre k * (1 - ((Circle.exp (2 * π * t) : Circle) : ℂ)) - centre k) / -centre k‖ : ℂ)
    rw [show ∀ v : ℂ, (centre k * (1 - v) - centre k) / -centre k = v from fun v => by
      field_simp [centre_ne_zero k]
      ring, Circle.norm_coe, Complex.ofReal_one, div_one]
    rfl

/-- **The two circles generate.** -/
theorem closure_pairClass_eq_top :
    Subgroup.closure {pairClass 0, pairClass 1} = ⊤ := by
  have hr := pairRadius_pos
  have h0 : (centre 0).re = -pairRadius := by rw [centre_re]; simp
  have h1 : (centre 1).re = pairRadius := by rw [centre_re]; simp; ring
  have hU : pairHalf 0 ∪ pairHalf 1 = univ := eq_univ_of_forall fun z => by
    rcases lt_or_ge (z : ℂ).re pairRadius with h | h
    · refine Or.inl ?_
      show _ < (centre 0).re * _
      rw [h0]
      nlinarith
    · refine Or.inr ?_
      show _ < (centre 1).re * _
      rw [h1]
      nlinarith
  have hW : IsPathConnected (pairHalf 0 ∩ pairHalf 1) := by
    have hstrip : (Subtype.val '' (pairHalf 0 ∩ pairHalf 1) : Set ℂ) =
        {z : ℂ | |z.re| < pairRadius} := by
      ext z
      constructor
      · rintro ⟨x, ⟨ha, hb⟩, rfl⟩
        change _ < (centre 0).re * _ at ha
        change _ < (centre 1).re * _ at hb
        rw [h0] at ha
        rw [h1] at hb
        exact abs_lt.2 ⟨lt_of_mul_lt_mul_left (by linarith) hr.le,
          lt_of_mul_lt_mul_left (by linarith) hr.le⟩
      · intro hz
        have hz' := abs_lt.1 (show |z.re| < pairRadius from hz)
        refine ⟨⟨z, fun k e => ?_⟩, ⟨?_, ?_⟩, rfl⟩
        · fin_cases k <;> simp [e, h0, h1, abs_of_pos hr] at hz
        · show _ < (centre 0).re * z.re
          rw [h0]
          nlinarith
        · show _ < (centre 1).re * z.re
          rw [h1]
          nlinarith
    refine IsInducing.subtypeVal.isPathConnected_iff.2 ?_
    rw [hstrip]
    refine Convex.isPathConnected ?_ ⟨0, by simpa using hr⟩
    have h : {z : ℂ | |z.re| < pairRadius} = Complex.reCLM ⁻¹' Ioo (-pairRadius) pairRadius := by
      ext z
      simp [abs_lt]
    rw [h]
    exact (convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap
  refine eq_top_of_isOpen_union (isOpen_pairHalf 0) (isOpen_pairHalf 1) hU
    (isPathConnected_pairHalf 0) (isPathConnected_pairHalf 1) hW
    ⟨pairBase_mem_pairHalf 0, pairBase_mem_pairHalf 1⟩ _ (fun q hq => ?_) (fun q hq => ?_)
  · exact Subgroup.zpowers_le.2 (Subgroup.subset_closure (by simp)) (mem_zpowers_of_half 0 q hq)
  · exact Subgroup.zpowers_le.2 (Subgroup.subset_closure (by simp)) (mem_zpowers_of_half 1 q hq)

/-- A large circle round both projected centres, positive about infinity. -/
def outerCircle : C(Circle, pairSet) :=
  ⟨fun u => ⟨-((2 * pairRadius : ℝ) : ℂ) * conj (u : ℂ), fun k h => by
    have h' := congrArg (‖·‖) h
    simp [centre_eq, Circle.norm_coe, abs_of_pos pairRadius_pos] at h'
    fin_cases k <;> norm_num at h' <;> linarith [pairRadius_pos]⟩, by fun_prop⟩

/-- **The inverse of the product of the two circles is the large circle.** -/
theorem representsLoop_pairClass_mul_inv :
    RepresentsLoop (pairClass 0 * pairClass 1)⁻¹ outerCircle := by
  have hr := pairRadius_pos
  have hmem : ∀ x : unitInterval × Circle, (-(2 * pairRadius * ((1 - (x.1 : ℝ)) * |(x.2 : ℂ).im| +
      x.1) : ℝ) : ℂ) * Complex.I * (x.2 : ℂ) ∈ pairSet := by
    rintro ⟨⟨t, ht0, ht1⟩, u⟩ k h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp [centre_eq] at h0 h1
    set a := (1 - t) * |(u : ℂ).im| + t
    have hne : a ≠ 0 := fun e => by
      rw [e] at h0
      fin_cases k <;> norm_num at h0 <;> linarith
    have hre : (u : ℂ).re = 0 := by simpa [hr.ne', hne] using h1
    have hsq := circle_re_sq_add_im_sq u
    rw [hre] at hsq
    have hb : |(u : ℂ).im| = 1 := by
      rw [← sqrt_sq_eq_abs, show (u : ℂ).im ^ 2 = 1 by linarith, sqrt_one]
    have ha : a = 1 := by simp [a, hb]
    rw [ha] at h0
    have hb' := congrArg abs h0
    fin_cases k <;> norm_num [abs_mul, hb, abs_of_pos hr] at hb' <;> linarith
  let eight : C(Circle, pairSet) := ⟨fun u => ⟨_, hmem (0, u)⟩, by fun_prop⟩
  let big : C(Circle, pairSet) := ⟨fun u => ⟨_, hmem (1, u)⟩, by fun_prop⟩
  have hhom : eight.Homotopic big := ⟨{
    toFun := fun x => ⟨_, hmem x⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun u => rfl
    map_one_left := fun u => rfl }⟩
  have hprod : RepresentsLoop (pairClass 0 * pairClass 1) eight := by
    refine representsLoop_fromPath ((pairPath 1).trans (pairPath 0)) eight fun t => ?_
    refine Subtype.ext ?_
    have key : ∀ s : ℝ, (Circle.exp s : ℂ) ^ 2 - 1 =
        (2 * sin s : ℝ) * Complex.I * (Circle.exp s : ℂ) := fun s => by
      have hsc : (Complex.cos s) ^ 2 + (Complex.sin s) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
      rw [Circle.coe_exp, Complex.exp_mul_I]
      push_cast
      linear_combination hsc - Complex.sin s ^ 2 * Complex.I_sq
    have hdbl : ∀ s : ℝ, (Circle.exp (2 * s) : ℂ) = (Circle.exp s : ℂ) ^ 2 := fun s => by
      rw [two_mul, Circle.exp_add, Circle.coe_mul, sq]
    show (-(2 * pairRadius * ((1 - ((0 : unitInterval) : ℝ)) *
      |((Circle.exp (2 * π * t) : Circle) : ℂ).im| + (0 : unitInterval)) : ℝ) : ℂ) * Complex.I *
      ((Circle.exp (2 * π * t) : Circle) : ℂ) = (((pairPath 1).trans (pairPath 0)) t : ℂ)
    have him : ((Circle.exp (2 * π * t) : Circle) : ℂ).im = sin (2 * π * t) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    simp only [Icc.coe_zero, sub_zero, one_mul, add_zero, him]
    rw [Path.trans_apply]
    split_ifs with ht
    · show _ = centre 1 * (1 - ((Circle.exp (2 * π * (2 * (t : ℝ))) : Circle) : ℂ))
      rw [show 2 * π * (2 * (t : ℝ)) = 2 * (2 * π * t) by ring, hdbl,
        abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by have := t.2.1; positivity)
          (by nlinarith [pi_pos])), centre_eq]
      have hk := key (2 * π * t)
      generalize (Circle.exp (2 * π * t) : ℂ) = E at hk ⊢
      generalize sin (2 * π * t) = S at hk ⊢
      norm_num at hk ⊢
      linear_combination (pairRadius : ℂ) * hk
    · show _ = centre 0 * (1 - ((Circle.exp (2 * π * (2 * (t : ℝ) - 1)) : Circle) : ℂ))
      rw [show 2 * π * (2 * (t : ℝ) - 1) = 2 * (2 * π * t) - 2 * π by ring, Circle.exp_sub,
        Circle.exp_two_pi, div_one, hdbl, abs_of_nonpos (by
          rw [← sin_sub_two_pi]
          exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos, t.2.2])
            (by nlinarith [pi_pos])), centre_eq]
      have hk := key (2 * π * t)
      generalize (Circle.exp (2 * π * t) : ℂ) = E at hk ⊢
      generalize sin (2 * π * t) = S at hk ⊢
      norm_num at hk ⊢
      linear_combination -(pairRadius : ℂ) * hk
  have h := (hprod.of_homotopic hhom).inv
    (γ' := big.comp ⟨fun u : Circle => u⁻¹, continuous_inv⟩) fun _ => rfl
  have h' := h.of_homotopic
    (comp_rotation_homotopic (big.comp ⟨fun u : Circle => u⁻¹, continuous_inv⟩) (π / 2)).symm
  suffices e : (big.comp ⟨fun u : Circle => u⁻¹, continuous_inv⟩).comp
      ⟨fun z => Circle.exp (π / 2) * z, by fun_prop⟩ = outerCircle by
    exact e ▸ h'
  refine ContinuousMap.ext fun u => Subtype.ext ?_
  show (-(2 * pairRadius * ((1 - ((1 : unitInterval) : ℝ)) *
    |(((Circle.exp (π / 2) * u : Circle)⁻¹ : Circle) : ℂ).im| + (1 : unitInterval)) : ℝ) : ℂ) *
    Complex.I * (((Circle.exp (π / 2) * u : Circle)⁻¹ : Circle) : ℂ) = _ * conj (u : ℂ)
  rw [mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj u,
    show (((Circle.exp (π / 2))⁻¹ : Circle) : ℂ) = -Complex.I by
      rw [← Circle.exp_neg, Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]]
  simp only [Icc.coe_one, sub_self, zero_mul, zero_add, mul_one]
  push_cast
  linear_combination (2 * (pairRadius : ℂ) * conj (u : ℂ)) * Complex.I_sq

end Knot.PretzelCover
