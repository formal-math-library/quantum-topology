/-
From the 3-sphere into the small cylinder.
-/
import Canon.Lemmas.LinkHomotopy.Markov.Edges
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Link homotopies in the 3-sphere and in the small cylinder

The image of the small cylinder of a star is an open set of the 3-sphere that misses its antipodal
set.  So a link homotopy in the 3-sphere between curves in it can be made to miss an antipode of
one of its points; stereographic projection from there and a radial squeeze carry it into the small
cylinder, and every family of curves can be carried there.

## Main results

* `LinkHomotopy.Star.linkHomotopic_small_of_toSphere`: homotopies descend to the small cylinder.
* `LinkHomotopy.Star.exists_small_linkHomotopic`: curves are carried into the small cylinder.
-/

open Set Function Real
open DiscStringLink (openDisc centres toSphere)

noncomputable section

namespace LinkHomotopy

/-- The point of the cylinder over a point of the 3-sphere, the height cut at zero. -/
def unfold (x : ThreeSphere) : ℂ × ℝ :=
  (‖(x : SphereSpace) 1‖⁻¹ • (x : SphereSpace) 0,
    1 / 2 + Complex.arg (-(x : SphereSpace) 1) / (2 * π))

/-- At intermediate heights `unfold` inverts the standard map. -/
theorem unfold_toSphere {z : ℂ} {h : ℝ} (h₀ : h ∈ Ioo (0 : ℝ) 1) :
    -(toSphere z h : SphereSpace) 1 ∈ Complex.slitPlane ∧ unfold (toSphere z h) = (z, h) := by
  have k0 : 0 < (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ := by positivity
  have e : -(toSphere z h : SphereSpace) 1 =
      ((Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ : ℝ) * Complex.exp ((2 * π * h - π : ℝ) * Complex.I) := by
    rw [(coe_toSphere z h).2, Circle.coe_exp, Complex.real_smul, Complex.ofReal_sub, sub_mul,
      Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have harg : Complex.arg (-(toSphere z h : SphereSpace) 1) = 2 * π * h - π := by
    rw [e, Complex.arg_real_mul _ k0, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> nlinarith [h₀.1, h₀.2, Real.pi_pos]
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩, Prod.ext ?_ ?_⟩
  · rw [harg]
    nlinarith [h₀.2, Real.pi_pos]
  · rw [e]
    exact mul_ne_zero (by simpa using k0.ne') (Complex.exp_ne_zero _)
  · show ‖(toSphere z h : SphereSpace) 1‖⁻¹ • (toSphere z h : SphereSpace) 0 = z
    rw [(coe_toSphere z h).1, (coe_toSphere z h).2, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg k0.le, smul_smul, inv_mul_cancel₀ k0.ne', one_smul]
  · show 1 / 2 + Complex.arg (-(toSphere z h : SphereSpace) 1) / (2 * π) = h
    rw [harg]
    field_simp
    ring

/-- Off the circle of second coordinate zero the standard map inverts `unfold`. -/
theorem toSphere_unfold {x : ThreeSphere} (hx : (x : SphereSpace) 1 ≠ 0) :
    toSphere (unfold x).1 (unfold x).2 = x := by
  set r := ‖(x : SphereSpace) 1‖
  have hr : 0 < r := norm_pos_iff.2 hx
  have hexp : (Circle.exp (2 * π * (unfold x).2) : ℂ) = r⁻¹ • (x : SphereSpace) 1 := by
    have harg := Complex.norm_mul_exp_arg_mul_I (-(x : SphereSpace) 1)
    rw [norm_neg] at harg
    rw [Circle.coe_exp, show ((2 * π * (unfold x).2 : ℝ) : ℂ) * Complex.I =
        Complex.arg (-(x : SphereSpace) 1) * Complex.I + π * Complex.I by
      simp only [unfold]
      push_cast
      field_simp
      ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.real_smul, Complex.ofReal_inv,
      eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast hr.ne')]
    linear_combination -harg
  have hnorm : ‖(x : SphereSpace) 0‖ ^ 2 + r ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (x : SphereSpace)
    rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_two] at h
    linarith
  have hk : Real.sqrt (‖(unfold x).1‖ ^ 2 + 1) = r⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    simp only [unfold, norm_smul, norm_inv, norm_norm]
    field_simp
    change (‖(x : SphereSpace) 0‖ ^ 2 + r ^ 2) * r ^ 2 = r ^ 2
    rw [hnorm, one_mul]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · show (toSphere (unfold x).1 (unfold x).2 : SphereSpace) 0 = (x : SphereSpace) 0
    rw [(coe_toSphere _ _).1, hk, inv_inv]
    simp only [unfold]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · show (toSphere (unfold x).1 (unfold x).2 : SphereSpace) 1 = (x : SphereSpace) 1
    rw [(coe_toSphere _ _).2, hk, inv_inv, hexp, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

namespace Star

variable {n : ℕ} {p : Fin n ↪ openDisc} (S : Star p)

/-- The image of the small cylinder in the 3-sphere. -/
def pocket : Set ThreeSphere :=
  {x | -(x : SphereSpace) 1 ∈ Complex.slitPlane ∧ unfold x ∈ S.small}

/-- The small cylinder goes into the pocket. -/
theorem toSphere_mem_pocket {y : ℂ × ℝ} (hy : y ∈ S.small) : toSphere y.1 y.2 ∈ S.pocket := by
  obtain ⟨h1, h2⟩ := unfold_toSphere (z := y.1) hy.2
  exact ⟨h1, by rwa [h2]⟩

/-- `unfold` is continuous on the pocket. -/
theorem continuousOn_unfold :
    ContinuousOn unfold {x | -(x : SphereSpace) 1 ∈ Complex.slitPlane} := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have h0 : ContinuousAt (fun x : ThreeSphere => (x : SphereSpace) 0) x := by fun_prop
  have h1 : ContinuousAt (fun x : ThreeSphere => (x : SphereSpace) 1) x := by fun_prop
  have hne : ‖(x : SphereSpace) 1‖ ≠ 0 := norm_ne_zero_iff.2 fun e =>
    Complex.slitPlane_ne_zero hx (by rw [e, neg_zero])
  exact ((h1.norm.inv₀ hne).smul h0).prodMk
    (continuousAt_const.add (((Complex.continuousAt_arg hx).comp
      (f := fun y : ThreeSphere => -(y : SphereSpace) 1) h1.neg).div_const _))

/-- The pocket is open. -/
theorem isOpen_pocket : IsOpen S.pocket :=
  continuousOn_unfold.isOpen_inter_preimage
    (Complex.isOpen_slitPlane.preimage (by fun_prop)) S.isOpen_small

/-- Points of the pocket are images of their unfoldings. -/
theorem toSphere_unfold_of_mem {x : ThreeSphere} (hx : x ∈ S.pocket) :
    toSphere (unfold x).1 (unfold x).2 = x :=
  toSphere_unfold fun e => Complex.slitPlane_ne_zero hx.1 (by rw [e, neg_zero])

/-- The antipode of a point of the pocket is outside it. -/
theorem neg_notMem_pocket {x : ThreeSphere} (hx : x ∈ S.pocket) : -x ∉ S.pocket := by
  intro hx'
  have e : (unfold (-x)).1 = -(unfold x).1 := by simp [unfold]
  have h1 := mem_ball_iff_norm.1 hx.2.1
  have h2 := mem_ball_iff_norm.1 hx'.2.1
  rw [e] at h2
  have h3 : ‖S.center + S.center‖ ≤
      ‖(unfold x).1 - S.center‖ + ‖-(unfold x).1 - S.center‖ := by
    refine le_of_eq_of_le ?_ (norm_add_le _ _)
    rw [← norm_neg]
    congr 1
    ring
  rw [← two_smul ℝ S.center, norm_smul, Real.norm_two] at h3
  linarith [S.radius_lt_norm]

/-- A squeeze of the complement of the antipode of a point of the pocket into it. -/
theorem exists_squeeze {q : ThreeSphere} (hq : -q ∈ S.pocket) :
    ∃ G : ℝ → ↥({q}ᶜ : Set ThreeSphere) → ↥({q}ᶜ : Set ThreeSphere),
      (Continuous fun w : ℝ × ↥({q}ᶜ : Set ThreeSphere) => G w.1 w.2) ∧ (∀ x, G 0 x = x) ∧
      (∀ u, Injective (G u)) ∧ (∀ x, (G 1 x : ThreeSphere) ∈ S.pocket) ∧
      ∃ ρ > 0, ∀ x : ↥({q}ᶜ : Set ThreeSphere), ∀ y ∈ S.small,
        (x : ThreeSphere) = toSphere y.1 y.2 →
        dist y (unfold (-q)) < ρ → ∀ u, (G u x : ThreeSphere) ∈ S.pocket := by
  have hv : ‖(q : SphereSpace)‖ = 1 := norm_eq_of_mem_sphere q
  set f := stereographic hv
  have hsrc : f.source = {q}ᶜ := stereographic_source hv
  have htgt : f.target = univ := stereographic_target hv
  have hneg : f (-q) = 0 := by
    have key : ∀ (v : SphereSpace) (hv' : ‖v‖ = 1), v = q → stereographic hv' (-q) = 0 →
        f (-q) = 0 := by
      rintro _ _ rfl h
      exact h
    exact key _ _ (by simp) (stereographic_neg_apply (-q))
  have hsymm : Continuous f.symm := by
    rw [← continuousOn_univ, ← htgt]
    exact f.continuousOn_symm
  have hmem : ∀ y, f.symm y ∈ ({q}ᶜ : Set ThreeSphere) := fun y =>
    hsrc ▸ f.map_target (htgt ▸ mem_univ y)
  have hnegq : -q ∈ f.source := hsrc ▸ fun e => S.neg_notMem_pocket hq (by
    rw [mem_singleton_iff] at e
    simpa [e] using hq)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.isOpen_pocket.preimage hsymm) 0
    (show f.symm 0 ∈ S.pocket by rwa [← hneg, f.left_inv hnegq])
  set a := min r 1 / 2 with ha
  have ha0 : 0 < a ∧ a < r ∧ a ≤ 1 := by
    have := lt_min hr zero_lt_one
    refine ⟨by positivity, ?_, ?_⟩ <;> linarith [min_le_left r 1, min_le_right r 1]
  let P : ℝ → ℝ := fun u => projIcc 0 1 zero_le_one u
  have hP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hP01 : ∀ u, P u ∈ Icc (0 : ℝ) 1 := fun u => (projIcc 0 1 zero_le_one u).2
  let s : ℝ → ℝ → ℝ := fun u t => ((1 - P u) + P u * a) / (1 + P u * t)
  have hden : ∀ u t, 0 ≤ t → 0 < 1 + P u * t := fun u t ht => by
    have := mul_nonneg (hP01 u).1 ht; linarith
  have hnum : ∀ u, 0 < (1 - P u) + P u * a ∧ (1 - P u) + P u * a ≤ 1 := fun u => by
    have := hP01 u
    constructor <;> nlinarith [this.1, this.2, ha0.1, ha0.2.2]
  have hs : ∀ u t, 0 ≤ t → 0 < s u t ∧ s u t * t ≤ t := fun u t ht => by
    refine ⟨div_pos (hnum u).1 (hden u t ht), mul_le_of_le_one_left ht ?_⟩
    rw [div_le_one (hden u t ht)]
    nlinarith [(hnum u).2, mul_nonneg (hP01 u).1 ht]
  let G : ℝ → ↥({q}ᶜ : Set ThreeSphere) → ↥({q}ᶜ : Set ThreeSphere) := fun u x =>
    ⟨f.symm (s u ‖f x‖ • f x), hmem _⟩
  have hfx : Continuous fun x : ↥({q}ᶜ : Set ThreeSphere) => f x :=
    f.continuousOn.comp_continuous continuous_subtype_val fun x => hsrc.symm ▸ x.2
  have hG : ∀ u (x : ↥({q}ᶜ : Set ThreeSphere)), f (G u x : ThreeSphere) = s u ‖f x‖ • f x :=
    fun u x => f.right_inv (htgt ▸ mem_univ _)
  refine ⟨G, ?_, fun x => ?_, fun u x y e => ?_, fun x => ?_, ?_⟩
  · refine (hsymm.comp ?_).subtype_mk _
    have h1 : Continuous fun w : ℝ × ↥({q}ᶜ : Set ThreeSphere) => f w.2 := hfx.comp continuous_snd
    refine Continuous.smul (f := fun w : ℝ × ↥({q}ᶜ : Set ThreeSphere) => s w.1 ‖f w.2‖) ?_ h1
    exact Continuous.div₀ (f := fun w : ℝ × ↥({q}ᶜ : Set ThreeSphere) => (1 - P w.1) + P w.1 * a)
      (g := fun w => 1 + P w.1 * ‖f w.2‖) (by fun_prop)
      (continuous_const.add ((hP.comp continuous_fst).mul h1.norm))
      fun w => (hden _ _ (norm_nonneg _)).ne'
  · refine Subtype.ext ?_
    show f.symm (s 0 ‖f x‖ • f x) = x
    simp [s, P, f.left_inv (hsrc.symm ▸ x.2 : (x : ThreeSphere) ∈ f.source)]
  · have e' : s u ‖f x‖ • f x = s u ‖f y‖ • f y := by rw [← hG, ← hG, e]
    have hn := congrArg norm e'
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hs u _ (norm_nonneg _)).1.le,
      Real.norm_of_nonneg (hs u _ (norm_nonneg _)).1.le] at hn
    simp only [s, div_mul_eq_mul_div] at hn
    rw [div_eq_div_iff (hden u _ (norm_nonneg _)).ne' (hden u _ (norm_nonneg _)).ne'] at hn
    have hxy : ‖f x‖ = ‖f y‖ := by
      have : ((1 - P u) + P u * a) * (‖f x‖ - ‖f y‖) = 0 := by linear_combination hn
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hnum u).1.ne')
    rw [hxy] at e'
    exact Subtype.ext (f.injOn (hsrc.symm ▸ x.2) (hsrc.symm ▸ y.2)
      (smul_right_injective _ (hs u _ (norm_nonneg _)).1.ne' e'))
  · refine hball (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg (hs 1 _ (norm_nonneg _)).1.le]
    have h1 : P 1 = 1 := by simp [P]
    simp only [s, h1, sub_self, zero_add, one_mul, div_mul_eq_mul_div]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (f x), ha0.1, ha0.2.1]
  · let U : Set (ℂ × ℝ) := (fun y : ℂ × ℝ => toSphere y.1 y.2) ⁻¹' f.source
    have hU : IsOpen U := f.open_source.preimage continuous_toSphere
    have hW : IsOpen (U ∩ (fun y : ℂ × ℝ => f (toSphere y.1 y.2)) ⁻¹' Metric.ball 0 r) :=
      (f.continuousOn.comp continuous_toSphere.continuousOn fun y hy => hy).isOpen_inter_preimage hU
        Metric.isOpen_ball
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW (unfold (-q))
      ⟨by show toSphere _ _ ∈ f.source; rwa [S.toSphere_unfold_of_mem hq], by
        show f (toSphere _ _) ∈ Metric.ball 0 r
        rw [S.toSphere_unfold_of_mem hq, hneg]
        exact Metric.mem_ball_self hr⟩
    refine ⟨ρ, hρ, fun x y _ hxy hd u => hball (mem_ball_zero_iff.2 ?_)⟩
    have h := mem_ball_zero_iff.1 (hρW (Metric.mem_ball.2 hd)).2
    simp only [← hxy] at h
    rw [norm_smul, Real.norm_of_nonneg (hs u _ (norm_nonneg _)).1.le]
    exact ((hs u _ (norm_nonneg _)).2).trans_lt h

/-- The map of the small cylinder into the complement of the antipode of a point of the pocket. -/
def toPunctured {q : ThreeSphere} (hq : -q ∈ S.pocket) (y : S.small) :
    ↥({q}ᶜ : Set ThreeSphere) :=
  ⟨toSphere y.1.1 y.1.2, fun e => S.neg_notMem_pocket (S.toSphere_mem_pocket y.2)
    (by rwa [mem_singleton_iff.1 e])⟩

/-- Curves in the small cylinder that are link-homotopic in the 3-sphere are link-homotopic in
the small cylinder. -/
theorem linkHomotopic_small_of_toSphere {m : ℕ} {L L' : Fin m → ℝ → S.small}
    (hL : Knot.LinkHomotopic L L) (hL' : Knot.LinkHomotopic L' L')
    (h : Knot.LinkHomotopic (fun i θ => toSphere (L i θ : ℂ × ℝ).1 (L i θ : ℂ × ℝ).2)
      fun i θ => toSphere (L' i θ : ℂ × ℝ).1 (L' i θ : ℂ × ℝ).2) :
    Knot.LinkHomotopic L L' := by
  have hV : IsOpen {x : ThreeSphere | -x ∈ S.pocket} := S.isOpen_pocket.preimage continuous_neg
  have hne : {x : ThreeSphere | -x ∈ S.pocket}.Nonempty :=
    ⟨-toSphere S.center (1 / 2), by
      simpa using S.toSphere_mem_pocket (y := (S.center, 1 / 2))
        ⟨Metric.mem_ball_self S.radius_pos, by norm_num, by norm_num⟩⟩
  obtain ⟨q, hq, _, _, hh⟩ := exists_linkHomotopic_avoiding h hV hne
    (fun i θ => fun hx => S.neg_notMem_pocket (S.toSphere_mem_pocket (L i θ).2) hx)
    fun i θ => fun hx => S.neg_notMem_pocket (S.toSphere_mem_pocket (L' i θ).2) hx
  obtain ⟨G, hG, hG0, hGi, hG1, ρ, hρ, hρG⟩ := S.exists_squeeze hq
  set o := unfold (-q)
  have ho : o ∈ S.small := hq.2
  set ε := min 1 (ρ / 3)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hcomb : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : S.small, o + t • ((y : ℂ × ℝ) - o) ∈ S.small :=
    fun t ht y => S.convex_small.add_smul_sub_mem ho y.2 ⟨ht.1.le, ht.2⟩
  let sh : S.small → S.small := fun y =>
    ⟨o + ε • ((y : ℂ × ℝ) - o), hcomb ε ⟨hε, min_le_left _ _⟩ y⟩
  have hsh : ∀ y, dist (sh y : ℂ × ℝ) o < ρ := fun y => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    have hb : ∀ y ∈ S.small, ‖y.1‖ < 1 ∧ |y.2 - 1 / 2| < 1 / 2 := fun y hy => by
      refine ⟨mem_ball_zero_iff.1 (S.small_subset hy).1, ?_⟩
      rw [abs_lt]
      constructor <;> linarith [hy.2.1, hy.2.2]
    have : ‖(y : ℂ × ℝ) - o‖ ≤ 2 := by
      refine max_le ((norm_sub_le _ _).trans (by linarith [(hb _ y.2).1, (hb _ ho).1])) ?_
      rw [Prod.snd_sub, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [(abs_lt.1 (hb _ y.2).2), (abs_lt.1 (hb _ ho).2)]
    nlinarith [min_le_right 1 (ρ / 3)]
  -- the shrinking
  have hshrink : ∀ {K : Fin m → ℝ → S.small}, Knot.LinkHomotopic K K →
      Knot.LinkHomotopic K fun i θ => sh (K i θ) := fun {K} hK => by
    obtain ⟨hc, hp, hd⟩ := hK.left_props
    let t : ℝ → ℝ := fun u => 1 - (projIcc 0 1 zero_le_one u : ℝ) * (1 - ε)
    have ht : ∀ u, t u ∈ Ioc (0 : ℝ) 1 := fun u => by
      have := (projIcc 0 1 zero_le_one u).2
      constructor <;> simp only [t] <;> nlinarith [this.1, this.2, min_le_left 1 (ρ / 3)]
    refine ⟨fun i w => ⟨o + t w.1 • ((K i w.2 : ℂ × ℝ) - o), hcomb _ (ht _) _⟩, fun i => ?_,
      fun i u θ => by simp only [hp i θ], fun i θ => Subtype.ext (by simp [t]),
      fun i θ => Subtype.ext (by simp [t, sh]), fun u _ i j hij s s' e => hd i j hij s s' ?_⟩
    · have := hc i
      refine Continuous.subtype_mk ?_ _
      simp only [t]
      fun_prop
    · have e' := congrArg Subtype.val e
      simp only [add_right_inj] at e'
      exact Subtype.ext (sub_left_injective (smul_right_injective _ (ht u).1.ne' e'))
  let Φ : ↥({q}ᶜ : Set ThreeSphere) → S.small := fun x => ⟨unfold (G 1 x), (hG1 x).2⟩
  have hΦc : Continuous Φ := Continuous.subtype_mk
    (continuousOn_unfold.comp_continuous (continuous_subtype_val.comp
      (hG.comp (Continuous.prodMk_right 1))) fun x => (hG1 x).1) _
  have hΦi : Injective Φ := fun x y e => hGi 1 (Subtype.ext (by
    have e' : unfold (G 1 x) = unfold (G 1 y) := congrArg Subtype.val e
    rw [← S.toSphere_unfold_of_mem (hG1 x), ← S.toSphere_unfold_of_mem (hG1 y), e']))
  have hjc : Continuous (S.toPunctured hq) :=
    (continuous_toSphere.comp continuous_subtype_val).subtype_mk _
  have hji : Injective (S.toPunctured hq) := fun x y e => Subtype.ext (by
    have e' := congrArg (fun w : ↥({q}ᶜ : Set ThreeSphere) => unfold w) e
    simpa [toPunctured, (unfold_toSphere x.2.2).2, (unfold_toSphere y.2.2).2] using e')
  -- shrunk curves and their squeezes
  have hsq : ∀ {K : Fin m → ℝ → S.small}, Knot.LinkHomotopic K K →
      Knot.LinkHomotopic (fun i θ => sh (K i θ)) fun i θ => Φ (S.toPunctured hq (sh (K i θ))) :=
    fun {K} hK => by
    obtain ⟨hc, hp, hd⟩ := (hshrink hK).symm.left_props
    have hin : ∀ u y, (G u (S.toPunctured hq (sh y)) : ThreeSphere) ∈ S.pocket := fun u y =>
      hρG _ _ (sh y).2 rfl (hsh y) u
    refine ⟨fun i w => ⟨unfold (G w.1 (S.toPunctured hq (sh (K i w.2)))), (hin _ _).2⟩, fun i => ?_,
      fun i u θ => ?_, fun i θ => Subtype.ext ?_, fun i θ => rfl, fun u _ i j hij s s' e => ?_⟩
    · refine Continuous.subtype_mk (continuousOn_unfold.comp_continuous ?_ fun w => (hin _ _).1) _
      exact continuous_subtype_val.comp (hG.comp (f := fun w : ℝ × ℝ =>
        (w.1, S.toPunctured hq (sh (K i w.2)))) (continuous_fst.prodMk
          (hjc.comp ((hc i).comp continuous_snd))))
    · exact Subtype.ext (by simp only [hp i θ])
    · show unfold (G 0 _) = _
      rw [hG0]
      exact (unfold_toSphere (sh (K i θ)).2.2).2
    · have e' : unfold (G u (S.toPunctured hq (sh (K i s)))) =
          unfold (G u (S.toPunctured hq (sh (K j s')))) := congrArg Subtype.val e
      exact hd i j hij s s' (hji (hGi u (Subtype.ext (by
        rw [← S.toSphere_unfold_of_mem (hin u (K i s)), ← S.toSphere_unfold_of_mem (hin u (K j s')),
          e']))))
  have hh' : Knot.LinkHomotopic (fun i θ => S.toPunctured hq (sh (L i θ)))
      fun i θ => S.toPunctured hq (sh (L' i θ)) :=
    (((hshrink hL).map hjc hji).symm.trans hh).trans ((hshrink hL').map hjc hji)
  exact ((hshrink hL).trans (hsq hL)).trans
    ((hh'.map hΦc hΦi).trans ((hsq hL').symm.trans (hshrink hL').symm))

/-- Every family of disjoint closed curves in the 3-sphere is link-homotopic to one from the small
cylinder. -/
theorem exists_small_linkHomotopic {m : ℕ} {c : Fin m → ℝ → ThreeSphere}
    (hc : ∀ i, Continuous (c i)) (hp : ∀ i, Periodic (c i) (2 * π))
    (hd : ∀ i j, i ≠ j → ∀ s t, c i s ≠ c j t) :
    ∃ L : Fin m → ℝ → ℂ × ℝ, (∀ i, Continuous (L i)) ∧ (∀ i, Periodic (L i) (2 * π)) ∧
      (∀ i θ, L i θ ∈ S.small) ∧ (∀ i j, i ≠ j → ∀ s t, L i s ≠ L j t) ∧
      Knot.LinkHomotopic c fun i θ => toSphere (L i θ).1 (L i θ).2 := by
  have hV : IsOpen {x : ThreeSphere | -x ∈ S.pocket} := S.isOpen_pocket.preimage continuous_neg
  have hne : {x : ThreeSphere | -x ∈ S.pocket}.Nonempty :=
    ⟨-toSphere S.center (1 / 2), by
      simpa using S.toSphere_mem_pocket (y := (S.center, 1 / 2))
        ⟨Metric.mem_ball_self S.radius_pos, by norm_num, by norm_num⟩⟩
  obtain ⟨q, hq, d, hcd, hdq⟩ := exists_linkHomotopic_missing hc hp hd hV hne
  obtain ⟨hdc, hdp, hdd⟩ := hcd.symm.left_props
  obtain ⟨G, hG, hG0, hGi, hG1, -⟩ := S.exists_squeeze hq
  let d' : Fin m → ℝ → ↥({q}ᶜ : Set ThreeSphere) := fun i θ => ⟨d i θ, hdq i θ⟩
  have hd'c : ∀ i, Continuous (d' i) := fun i => (hdc i).subtype_mk _
  have hback : ∀ i θ, toSphere (unfold (G 1 (d' i θ))).1 (unfold (G 1 (d' i θ))).2 = G 1 (d' i θ) :=
    fun i θ => S.toSphere_unfold_of_mem (hG1 _)
  have hGd : ∀ i, Continuous fun w : ℝ × ℝ => G w.1 (d' i w.2) := fun i =>
    hG.comp (f := fun w : ℝ × ℝ => (w.1, d' i w.2))
      (continuous_fst.prodMk ((hd'c i).comp continuous_snd))
  have hper : ∀ i θ, d' i (θ + 2 * π) = d' i θ := fun i θ => Subtype.ext (hdp i θ)
  have hinj : ∀ u i j, i ≠ j → ∀ s t, (G u (d' i s) : ThreeSphere) ≠ G u (d' j t) :=
    fun u i j hij s t e => hdd i j hij s t (congrArg Subtype.val (hGi u (Subtype.ext e)))
  refine ⟨fun i θ => unfold (G 1 (d' i θ)), fun i => continuousOn_unfold.comp_continuous
      (continuous_subtype_val.comp ((hGd i).comp (Continuous.prodMk_right 1))) fun θ => (hG1 _).1,
    fun i θ => by simp only [hper], fun i θ => (hG1 _).2,
    fun i j hij s t e => hinj 1 i j hij s t ?_,
    hcd.trans ⟨fun i w => (G w.1 (d' i w.2) : ThreeSphere),
      fun i => continuous_subtype_val.comp (hGd i), fun i u θ => by simp only [hper],
      fun i θ => by show (G 0 _ : ThreeSphere) = _; rw [hG0], fun i θ => (hback i θ).symm,
      fun u _ => hinj u⟩⟩
  rw [← hback i s, ← hback j t]
  simp only at e
  rw [e]

end Star

end LinkHomotopy

end
