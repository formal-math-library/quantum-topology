/-
Three-space as the 3-sphere without its pole.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Avoid
import Canon.Lemmas.LinkHomotopy.Decide.Relation

/-!
# Link homotopy in space and in the 3-sphere

Inverse stereographic projection identifies `ℝ³` with the 3-sphere without a pole.  Families of
closed curves of `ℝ³` are link-homotopic there exactly when their images are in the 3-sphere: a
homotopy in the sphere can be moved off a point near the pole, and a short motion of the sphere
carries this point back to the pole.

## Main definitions and results

* `LinkHomotopy.spaceToSphere`: inverse stereographic projection.
* `LinkHomotopy.linkHomotopic_spaceToSphere_iff`.
-/

open Set Real Function
open scoped ComplexConjugate

noncomputable section

namespace LinkHomotopy

/-- The sum of the squares of the coordinates, plus one. -/
def spaceScale (v : ℝ × ℝ × ℝ) : ℝ := 1 + (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)

/-- The scale is positive. -/
theorem spaceScale_pos (v : ℝ × ℝ × ℝ) : 0 < spaceScale v := by
  unfold spaceScale; positivity

/-- Inverse stereographic projection from the pole `(1, 0)`. -/
def spaceToSphere (v : ℝ × ℝ × ℝ) : ThreeSphere :=
  ⟨(spaceScale v)⁻¹ • !₂[(⟨spaceScale v - 2, 2 * v.2.2⟩ : ℂ), ⟨2 * v.1, 2 * v.2.1⟩], by
    have h := spaceScale_pos v
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm,
      Complex.normSq_apply]
    rw [show (spaceScale v - 2) * (spaceScale v - 2) + 2 * v.2.2 * (2 * v.2.2) +
      (2 * v.1 * (2 * v.1) + 2 * v.2.1 * (2 * v.2.1)) = spaceScale v ^ 2 by unfold spaceScale; ring,
      Real.sqrt_sq h.le, inv_mul_cancel₀ h.ne']⟩

/-- The pole. -/
def pole : ThreeSphere := ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq]⟩

/-- The pole is no zero vector. -/
theorem pole_ne_zero : (pole : SphereSpace) ≠ 0 :=
  ne_zero_of_mem_unit_sphere pole

/-- Stereographic projection from the pole. -/
def sphereToSpace (x : ThreeSphere) : ℝ × ℝ × ℝ :=
  (((x : SphereSpace) 1).re / (1 - ((x : SphereSpace) 0).re),
    ((x : SphereSpace) 1).im / (1 - ((x : SphereSpace) 0).re),
    ((x : SphereSpace) 0).im / (1 - ((x : SphereSpace) 0).re))

/-- The coordinates of a point of space in the sphere. -/
theorem coe_spaceToSphere (v : ℝ × ℝ × ℝ) :
    ((spaceToSphere v : SphereSpace) 0 = (spaceScale v)⁻¹ • (⟨spaceScale v - 2, 2 * v.2.2⟩ : ℂ)) ∧
      (spaceToSphere v : SphereSpace) 1 = (spaceScale v)⁻¹ • (⟨2 * v.1, 2 * v.2.1⟩ : ℂ) := by
  simp [spaceToSphere]

/-- Stereographic projection inverts the inverse projection. -/
theorem sphereToSpace_spaceToSphere (v : ℝ × ℝ × ℝ) : sphereToSpace (spaceToSphere v) = v := by
  have h := spaceScale_pos v
  simp only [sphereToSpace, (coe_spaceToSphere v).1, (coe_spaceToSphere v).2, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp <;> ring

/-- The pole is no image. -/
theorem spaceToSphere_ne_pole (v : ℝ × ℝ × ℝ) : spaceToSphere v ≠ pole := fun e => by
  have h := spaceScale_pos v
  have e0 := congrArg (fun x : ThreeSphere => ((x : SphereSpace) 0).re) e
  simp [(coe_spaceToSphere v).1, pole] at e0
  field_simp at e0
  linarith

/-- Off the pole the first coordinate has real part less than one. -/
theorem re_lt_one_of_ne_pole {x : ThreeSphere} (hx : x ≠ pole) :
    ((x : SphereSpace) 0).re < 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply] at h
  by_contra hle
  push Not at hle
  have hre : 1 * 1 ≤ ((x : SphereSpace) 0).re * ((x : SphereSpace) 0).re :=
    mul_le_mul hle hle zero_le_one (zero_le_one.trans hle)
  have h0 := mul_self_nonneg ((x : SphereSpace) 0).im
  have h1 := mul_self_nonneg ((x : SphereSpace) 1).re
  have h2 := mul_self_nonneg ((x : SphereSpace) 1).im
  refine hx (Subtype.ext (PiLp.ext fun i => ?_))
  fin_cases i <;>
    simp only [pole, Complex.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;>
    exact ⟨by nlinarith, by nlinarith⟩

/-- The inverse projection inverts stereographic projection off the pole. -/
theorem spaceToSphere_sphereToSpace {x : ThreeSphere} (hx : x ≠ pole) :
    spaceToSphere (sphereToSpace x) = x := by
  have hd := re_lt_one_of_ne_pole hx
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply] at h
  have hd' : (1 - ((x : SphereSpace) 0).re) ≠ 0 := (sub_pos.2 hd).ne'
  have hS : spaceScale (sphereToSpace x) = 2 / (1 - ((x : SphereSpace) 0).re) := by
    simp only [spaceScale, sphereToSpace]
    field_simp
    linear_combination h
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, (coe_spaceToSphere _).1, (coe_spaceToSphere _).2] <;>
    rw [hS] <;>
    simp only [Complex.ext_iff, Complex.smul_re, Complex.smul_im, smul_eq_mul, sphereToSpace] <;>
    constructor <;> field_simp <;> ring

/-- Inverse stereographic projection is injective. -/
theorem spaceToSphere_injective : Injective spaceToSphere :=
  LeftInverse.injective sphereToSpace_spaceToSphere

/-- Inverse stereographic projection is continuous. -/
theorem continuous_spaceToSphere : Continuous spaceToSphere := by
  have h : ∀ v, spaceScale v ≠ 0 := fun v => (spaceScale_pos v).ne'
  have hs : Continuous spaceScale := by unfold spaceScale; fun_prop
  have hm : Continuous fun w : ℝ × ℝ => (⟨w.1, w.2⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous
  have h0 : Continuous fun v : ℝ × ℝ × ℝ => (⟨spaceScale v - 2, 2 * v.2.2⟩ : ℂ) :=
    hm.comp ((hs.sub continuous_const).prodMk (by fun_prop))
  have h1 : Continuous fun v : ℝ × ℝ × ℝ => (⟨2 * v.1, 2 * v.2.1⟩ : ℂ) :=
    hm.comp (f := fun v : ℝ × ℝ × ℝ => (2 * v.1, 2 * v.2.1)) (by fun_prop)
  refine Continuous.subtype_mk ((hs.inv₀ h).smul ?_) _
  fun_prop

/-- The real scalar product of the space of the 3-sphere. -/
def dot (x y : SphereSpace) : ℝ :=
  (x 0).re * (y 0).re + (x 0).im * (y 0).im + ((x 1).re * (y 1).re + (x 1).im * (y 1).im)

/-- A vector times itself is the square of its norm. -/
theorem dot_self (x : SphereSpace) : dot x x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [dot, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]

/-- The reflection in the hyperplane normal to a vector. -/
def mirror (a x : SphereSpace) : SphereSpace := x - (2 * dot x a / dot a a) • a

/-- A reflection preserves the scalar square. -/
theorem norm_mirror {a : SphereSpace} (ha : a ≠ 0) (x : SphereSpace) : ‖mirror a x‖ = ‖x‖ := by
  have h0 : dot a a ≠ 0 := by rw [dot_self]; exact pow_ne_zero _ (norm_ne_zero_iff.2 ha)
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← dot_self, ← dot_self]
  have key : ∀ c : ℝ, dot (x - c • a) (x - c • a) = dot x x - 2 * c * dot x a + c ^ 2 * dot a a := by
    intro c
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [mirror, key]
  field_simp
  ring

/-- A reflection is an involution. -/
theorem mirror_mirror {a : SphereSpace} (ha : a ≠ 0) (x : SphereSpace) :
    mirror a (mirror a x) = x := by
  have h0 : dot a a ≠ 0 := by rw [dot_self]; exact pow_ne_zero _ (norm_ne_zero_iff.2 ha)
  have key : ∀ c : ℝ, dot (x - c • a) a = dot x a - c * dot a a := by
    intro c
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have e : dot (mirror a x) a = -dot x a := by
    rw [mirror, key, div_mul_cancel₀ _ h0]
    ring
  rw [mirror, e, mul_neg, neg_div, neg_smul, sub_neg_eq_add, mirror, sub_add_cancel]

/-- The motion of the sphere that carries the point `q` to the pole. -/
def towardsPole (q : ThreeSphere) (hq : (pole : SphereSpace) + q ≠ 0) (x : ThreeSphere) :
    ThreeSphere :=
  ⟨mirror pole (mirror ((pole : SphereSpace) + q) x), by
    rw [mem_sphere_zero_iff_norm, norm_mirror pole_ne_zero, norm_mirror hq,
      mem_sphere_zero_iff_norm.1 x.2]⟩

/-- The motion carries exactly `q` to the pole. -/
theorem towardsPole_eq_pole_iff (q : ThreeSphere) (hq : (pole : SphereSpace) + q ≠ 0)
    (x : ThreeSphere) : towardsPole q hq x = pole ↔ x = q := by
  have hP := pole_ne_zero
  have hdP : dot (pole : SphereSpace) pole = 1 := by
    rw [dot_self, mem_sphere_zero_iff_norm.1 pole.2, one_pow]
  have hdq : dot (q : SphereSpace) q = 1 := by
    rw [dot_self, mem_sphere_zero_iff_norm.1 q.2, one_pow]
  have key : mirror ((pole : SphereSpace) + q) q = -(pole : SphereSpace) := by
    have h2 : dot ((pole : SphereSpace) + q) ((pole : SphereSpace) + q) =
        2 * dot (q : SphereSpace) ((pole : SphereSpace) + q) := by
      simp only [dot, PiLp.add_apply, Complex.add_re, Complex.add_im] at hdP hdq ⊢
      linear_combination hdP - hdq
    have h0 : dot ((pole : SphereSpace) + q) ((pole : SphereSpace) + q) ≠ 0 := by
      rw [dot_self]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hq)
    rw [mirror, ← h2, div_self h0, one_smul]
    abel
  have hfix : mirror pole (-(pole : SphereSpace)) = pole := by
    have : dot (-(pole : SphereSpace)) pole = -1 := by
      simp only [dot, PiLp.neg_apply, Complex.neg_re, Complex.neg_im] at hdP ⊢
      linear_combination -hdP
    rw [mirror, this, hdP]
    norm_num [two_smul]
  constructor
  · intro e
    have e' : mirror pole (mirror ((pole : SphereSpace) + q) x) = pole := congrArg Subtype.val e
    have hPP : mirror pole (pole : SphereSpace) = -(pole : SphereSpace) :=
      (congrArg (mirror pole) hfix).symm.trans (mirror_mirror hP _)
    have e'' := congrArg (mirror pole) e'
    rw [mirror_mirror hP, hPP, ← key] at e''
    have e3 := congrArg (mirror ((pole : SphereSpace) + q)) e''
    rw [mirror_mirror hq, mirror_mirror hq] at e3
    exact Subtype.ext e3
  · rintro rfl
    refine Subtype.ext ?_
    show mirror pole (mirror _ _) = _
    rw [key, hfix]

/-- **Link homotopy in space is link homotopy in the 3-sphere.** -/
theorem linkHomotopic_spaceToSphere_iff {m : ℕ} {c c' : Fin m → ℝ → ℝ × ℝ × ℝ}
    (hc : Knot.LinkHomotopic c c) (hc' : Knot.LinkHomotopic c' c') :
    Knot.LinkHomotopic (fun i t => spaceToSphere (c i t)) (fun i t => spaceToSphere (c' i t)) ↔
      Knot.LinkHomotopic c c' := by
  refine ⟨fun h => ?_, fun h => h.map continuous_spaceToSphere spaceToSphere_injective⟩
  obtain ⟨hcc, hcp, hcd⟩ := hc.left_props
  obtain ⟨hcc', hcp', hcd'⟩ := hc'.left_props
  -- a neighbourhood of the pole off both families
  have hclosed : ∀ {g : Fin m → ℝ → ℝ × ℝ × ℝ}, (∀ i, Continuous (g i)) →
      (∀ i, Periodic (g i) (2 * π)) → IsClosed (⋃ i, range fun t => spaceToSphere (g i t)) := by
    intro g hg hgp
    refine isClosed_iUnion_of_finite fun i => ?_
    have hper : Periodic (fun t => spaceToSphere (g i t)) (2 * π) := (hgp i).comp spaceToSphere
    rw [← hper.image_Icc (by positivity) 0]
    exact (isCompact_Icc.image (continuous_spaceToSphere.comp (hg i))).isClosed
  have hopen := ((hclosed hcc hcp).union (hclosed hcc' hcp')).isOpen_compl
  have hPmem : pole ∈ ((⋃ i, range fun t => spaceToSphere (c i t)) ∪
      ⋃ i, range fun t => spaceToSphere (c' i t))ᶜ := by
    rintro (hx | hx) <;> obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx <;>
      exact spaceToSphere_ne_pole _ ht
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen pole hPmem
  set ρ' := min ρ 1 / 4 with hρ'
  have hρ0 : 0 < ρ' := by have := lt_min hρ one_pos; positivity
  have hρle : 4 * ρ' ≤ ρ ∧ 4 * ρ' ≤ 1 := by
    constructor <;> linarith [min_le_left ρ 1, min_le_right ρ 1]
  obtain ⟨q, hq, hq1, hq2, hh⟩ := exists_linkHomotopic_avoiding h
    (V := Metric.ball pole ρ') Metric.isOpen_ball ⟨pole, Metric.mem_ball_self hρ0⟩
    (fun i t hm => hball (Metric.ball_subset_ball (by linarith) hm)
      (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
    fun i t hm => hball (Metric.ball_subset_ball (by linarith) hm)
      (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩))
  -- the motion
  let v : ℝ → SphereSpace := fun u =>
    AffineMap.lineMap (pole : SphereSpace) (q : SphereSpace) (projIcc 0 1 zero_le_one u : ℝ)
  have hv : ∀ u, dist (v u) (pole : SphereSpace) ≤ ρ' := fun u => Metric.mem_closedBall.1
    ((convex_closedBall _ _).lineMap_mem (Metric.mem_closedBall_self hρ0.le)
      (Metric.mem_closedBall.2 (Metric.mem_ball.1 hq).le) (projIcc 0 1 zero_le_one u).2)
  have hv0 : ∀ u, v u ≠ 0 := fun u => ne_zero_of_dist_lt pole ((hv u).trans_lt (by linarith))
  let Q : ℝ → ThreeSphere := fun u => radial (v u) (hv0 u)
  have hQ : ∀ u, dist (Q u) pole ≤ 2 * ρ' := fun u => dist_radial_le _ _ (hv u)
  have hvc : Continuous v := by
    simp only [v, AffineMap.lineMap_apply_module]
    fun_prop
  have hQc : Continuous Q := continuous_radial hvc _
  have hne : ∀ u, (pole : SphereSpace) + Q u ≠ 0 := fun u e => by
    have h1 : dist (-(pole : SphereSpace)) pole ≤ 2 * ρ' := by
      rw [← eq_neg_of_add_eq_zero_right e]; exact hQ u
    rw [dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul,
      mem_sphere_zero_iff_norm.1 pole.2, Real.norm_two] at h1
    linarith
  let R : ℝ → ThreeSphere → ThreeSphere := fun u x => towardsPole (Q u) (hne u) x
  have hP0 := pole_ne_zero
  have hmirror : Continuous fun w : SphereSpace × {a : SphereSpace // a ≠ 0} => mirror w.2.1 w.1 := by
    have h0 : ∀ w : SphereSpace × {a : SphereSpace // a ≠ 0}, dot w.2.1 w.2.1 ≠ 0 := fun w => by
      rw [dot_self]; exact pow_ne_zero _ (norm_ne_zero_iff.2 w.2.2)
    have hd : Continuous fun w : SphereSpace × SphereSpace => dot w.1 w.2 := by
      unfold dot; fun_prop
    refine continuous_fst.sub ((Continuous.div ?_ ?_ h0).smul (by fun_prop))
    · exact continuous_const.mul (hd.comp (f := fun w : SphereSpace × {a : SphereSpace // a ≠ 0} => (w.1, w.2.1)) (by fun_prop))
    · exact hd.comp (f := fun w : SphereSpace × {a : SphereSpace // a ≠ 0} => (w.2.1, w.2.1)) (by fun_prop)
  have hRc : Continuous fun w : ℝ × ThreeSphere => R w.1 w.2 := by
    refine Continuous.subtype_mk ?_ _
    exact hmirror.comp (f := fun w : ℝ × ThreeSphere => ((mirror ((pole : SphereSpace) + Q w.1) w.2,
      ⟨(pole : SphereSpace), hP0⟩) : SphereSpace × {a : SphereSpace // a ≠ 0}))
      ((hmirror.comp (f := fun w : ℝ × ThreeSphere => (((w.2 : SphereSpace),
        ⟨(pole : SphereSpace) + Q w.1, hne w.1⟩) : SphereSpace × {a : SphereSpace // a ≠ 0}))
          ((continuous_subtype_val.comp continuous_snd).prodMk
            (Continuous.subtype_mk (continuous_const.add
              (continuous_subtype_val.comp (hQc.comp continuous_fst))) _))).prodMk continuous_const)
  have hRi : ∀ u, Injective (R u) := fun u x y e => Subtype.ext (by
    have e' : mirror pole (mirror ((pole : SphereSpace) + Q u) x) =
        mirror pole (mirror ((pole : SphereSpace) + Q u) y) := congrArg Subtype.val e
    have := congrArg (fun z => mirror ((pole : SphereSpace) + Q u) (mirror pole z)) e'
    simpa only [mirror_mirror hP0, mirror_mirror (hne u)] using this)
  have hQ0 : Q 0 = pole := by
    refine Subtype.ext ?_
    simp [Q, v, radial, mem_sphere_zero_iff_norm.1 pole.2]
  have hQ1 : Q 1 = q := by
    refine Subtype.ext ?_
    simp [Q, v, radial, mem_sphere_zero_iff_norm.1 q.2]
  have hR0 : ∀ x, R 0 x = x := fun x => Subtype.ext <| by
    show mirror pole (mirror ((pole : SphereSpace) + Q 0) x) = x
    rw [hQ0, ← two_smul ℝ, show ∀ z, mirror ((2 : ℝ) • (pole : SphereSpace)) z = mirror pole z from
      fun z => ?_, mirror_mirror hP0]
    have h1 : dot z ((2 : ℝ) • (pole : SphereSpace)) = 2 * dot z pole := by
      simp only [dot, PiLp.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    have h2 : dot ((2 : ℝ) • (pole : SphereSpace)) ((2 : ℝ) • (pole : SphereSpace)) =
        4 * dot (pole : SphereSpace) pole := by
      simp only [dot, PiLp.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    rw [mirror, mirror, h1, h2, smul_smul, div_mul_eq_mul_div]
    congr 2
    rw [dot_self, mem_sphere_zero_iff_norm.1 pole.2]
    ring
  -- each family moves in space to its image under the end of the motion
  let Φ : ↥({q}ᶜ : Set ThreeSphere) → ℝ × ℝ × ℝ := fun x => sphereToSpace (R 1 x)
  have hΦne : ∀ x : ↥({q}ᶜ : Set ThreeSphere), R 1 x ≠ pole := fun x e =>
    x.2 (((towardsPole_eq_pole_iff _ _ _).1 e).trans hQ1)
  have hsts : ContinuousOn sphereToSpace {pole}ᶜ := by
    have hd : ∀ x ∈ ({pole}ᶜ : Set ThreeSphere), 1 - ((x : SphereSpace) 0).re ≠ 0 := fun x hx =>
      (sub_pos.2 (re_lt_one_of_ne_pole hx)).ne'
    exact ((ContinuousOn.div (by fun_prop) (by fun_prop) hd).prodMk
      ((ContinuousOn.div (by fun_prop) (by fun_prop) hd).prodMk
        (ContinuousOn.div (by fun_prop) (by fun_prop) hd)))
  have hΦc : Continuous Φ := hsts.comp_continuous
    (hRc.comp (f := fun x : ↥({q}ᶜ : Set ThreeSphere) => ((1 : ℝ), (x : ThreeSphere))) (by fun_prop))
    hΦne
  have hΦi : Injective Φ := fun x y e => Subtype.ext (hRi 1 (by
    rw [← spaceToSphere_sphereToSpace (hΦne x), ← spaceToSphere_sphereToSpace (hΦne y)]
    exact congrArg spaceToSphere e))
  have hmove : ∀ {g : Fin m → ℝ → ℝ × ℝ × ℝ} (hgq : ∀ i t, spaceToSphere (g i t) ≠ q),
      Knot.LinkHomotopic g g → (∀ i t, spaceToSphere (g i t) ∉ Metric.ball pole ρ) →
      Knot.LinkHomotopic g fun i t => Φ ⟨spaceToSphere (g i t), hgq i t⟩ := by
    intro g hgq hg hfar
    obtain ⟨hgc, hgp, hgd⟩ := hg.left_props
    have hne' : ∀ u i t, R u (spaceToSphere (g i t)) ≠ pole := fun u i t e => by
      rw [(towardsPole_eq_pole_iff _ _ _)] at e
      exact hfar i t (Metric.mem_ball.2 (e ▸ (hQ u).trans_lt (by linarith)))
    refine ⟨fun i w => sphereToSpace (R w.1 (spaceToSphere (g i w.2))), fun i => ?_,
      fun i u t => by simp only [hgp i t], fun i t => ?_, fun i t => rfl,
      fun u _ i j hij s t e => hgd i j hij s t (spaceToSphere_injective (hRi u ?_))⟩
    · exact hsts.comp_continuous (hRc.comp (f := fun w : ℝ × ℝ => (w.1, spaceToSphere (g i w.2)))
        (continuous_fst.prodMk (continuous_spaceToSphere.comp ((hgc i).comp continuous_snd))))
        fun w => hne' w.1 i w.2
    · simp only [hR0, sphereToSpace_spaceToSphere]
    · rw [← spaceToSphere_sphereToSpace (hne' u i s), ← spaceToSphere_sphereToSpace (hne' u j t)]
      exact congrArg spaceToSphere e
  have hout : ∀ x ∈ (⋃ i, range fun t => spaceToSphere (c i t)) ∪
      ⋃ i, range fun t => spaceToSphere (c' i t), x ∉ Metric.ball pole ρ := fun x hx hm =>
    hball hm hx
  exact ((hmove hq1 hc fun i t => hout _ (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))).trans
    (hh.map hΦc hΦi)).trans
      (hmove hq2 hc' fun i t => hout _ (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩))).symm

end LinkHomotopy

end
