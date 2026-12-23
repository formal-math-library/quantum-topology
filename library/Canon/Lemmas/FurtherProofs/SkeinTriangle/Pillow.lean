/-
The quotient of the three-torus by a half turn.
-/
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel

/-!
# The quotient of the torus by a half turn

The half turn of the flat three-torus about the circles of the first direction has four circles of
fixed points.  Its quotient is the product of a circle and a sphere.

## Main definitions

* `FurtherProofs.SkeinTriangle.CircleSphere`: the product of a circle and a sphere.
* `FurtherProofs.SkeinTriangle.torusTurn`: the half turn.
* `FurtherProofs.SkeinTriangle.torusFold`: the quotient map.

## Main results

* `FurtherProofs.SkeinTriangle.torusFold_eq_iff`: the fibres are the orbits of the half turn.
* `FurtherProofs.SkeinTriangle.surjective_torusFold`
-/

open scoped Manifold ContDiff
open Set Function Manifold Metric

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold

/-- Euclidean space as the model of the products of a circle and a sphere. -/
def productChange : ModelChange ((𝓡 1).prod (𝓡 2)) (𝓡 3) where
  linear := .ofFinrankEq (by simp)
  space := (ContinuousLinearEquiv.ofFinrankEq (by simp) : (EuclideanSpace ℝ (Fin 1) ×
    EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)).toHomeomorph
  apply_space _ := rfl

/-- The circle times the sphere, with charts in Euclidean space. -/
abbrev CircleSphere : Type :=
  Remodel productChange (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

instance : CompactSpace CircleSphere :=
  inferInstanceAs (CompactSpace (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The point of the sphere in the direction of a vector. -/
def direction (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  SphereCone.radial ⟨.single 0 1, by simp⟩ v

theorem coe_direction {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    (direction v : EuclideanSpace ℝ (Fin 3)) = ‖v‖⁻¹ • v :=
  SphereCone.coe_radial _ hv

theorem contMDiffAt_direction {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ direction v :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  (SphereCone.contMDiffOn_radial _).contMDiffAt (isOpen_ne.mem_nhds hv)

theorem sum_sq_eq_one (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq p.1
  rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_three] at h
  simpa using h.symm

/-- Half a turn of the torus about the circles of the first direction. -/
def torusTurn (x : FlatTorus 3) : FlatTorus 3 := ![x 0, -x 1, -x 2]

/-- The vector (cos y, cos z, sin y sin z). -/
def pillowVector (a b : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(a : ℂ).re, (b : ℂ).re, (a : ℂ).im * (b : ℂ).im]

theorem re_sq_add_im_sq (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h
  linarith [h, sq (a : ℂ).re, sq (a : ℂ).im]

theorem pillowVector_ne_zero (a b : Circle) : pillowVector a b ≠ 0 := fun h => by
  have h0 : (a : ℂ).re = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (b : ℂ).re = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (a : ℂ).im * (b : ℂ).im = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have ha := re_sq_add_im_sq a
  have hb := re_sq_add_im_sq b
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rw [h0, h3] at ha
    norm_num at ha
  · rw [h1, h3] at hb
    norm_num at hb

/-- The map of the torus to the sphere which identifies opposite points. -/
def pillow (a b : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  direction (pillowVector a b)

private theorem eq_of_re_im {a b : Circle} (h : (a : ℂ).re = (b : ℂ).re)
    (h' : (a : ℂ).im = (b : ℂ).im) : a = b :=
  Circle.ext (Complex.ext h h')

private theorem eq_inv_of_re_im {a b : Circle} (h : (a : ℂ).re = (b : ℂ).re)
    (h' : (a : ℂ).im = -(b : ℂ).im) : a = b⁻¹ :=
  Circle.ext (by
    rw [Circle.coe_inv_eq_conj]
    exact Complex.ext (by simpa using h) (by simpa using h'))

/-- The map identifies nothing but opposite points. -/
theorem pillow_eq_iff {a b a' b' : Circle} :
    pillow a b = pillow a' b' ↔ a = a' ∧ b = b' ∨ a = a'⁻¹ ∧ b = b'⁻¹ := by
  constructor
  · intro h
    have h0 := congrArg Subtype.val h
    rw [pillow, pillow, coe_direction (pillowVector_ne_zero a b),
      coe_direction (pillowVector_ne_zero a' b')] at h0
    have h1 : pillowVector a b = (‖pillowVector a b‖ * ‖pillowVector a' b'‖⁻¹) •
        pillowVector a' b' := by
      rw [mul_smul, ← h0, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (pillowVector_ne_zero a b)), one_smul]
    have hc : 0 < ‖pillowVector a b‖ * ‖pillowVector a' b'‖⁻¹ :=
      mul_pos (norm_pos_iff.2 (pillowVector_ne_zero a b))
        (inv_pos.2 (norm_pos_iff.2 (pillowVector_ne_zero a' b')))
    generalize ‖pillowVector a b‖ * ‖pillowVector a' b'‖⁻¹ = c at h1 hc
    have e0 : (a : ℂ).re = c * (a' : ℂ).re := congrFun (congrArg WithLp.ofLp h1) 0
    have e1 : (b : ℂ).re = c * (b' : ℂ).re := congrFun (congrArg WithLp.ofLp h1) 1
    have e2 : (a : ℂ).im * (b : ℂ).im = c * ((a' : ℂ).im * (b' : ℂ).im) :=
      congrFun (congrArg WithLp.ofLp h1) 2
    have ha := re_sq_add_im_sq a
    have hb := re_sq_add_im_sq b
    have ha' := re_sq_add_im_sq a'
    have hb' := re_sq_add_im_sq b'
    have h2 : (1 - c ^ 2) * (1 - c ^ 2 * ((a' : ℂ).re ^ 2 * (b' : ℂ).re ^ 2)) = 0 := by
      have h3 := congrArg (· ^ 2) e2
      simp only [mul_pow] at h3
      rw [eq_sub_of_add_eq' ha, eq_sub_of_add_eq' hb, eq_sub_of_add_eq' ha',
        eq_sub_of_add_eq' hb', e0, e1] at h3
      linear_combination h3
    have h3 : c ^ 2 = 1 := by
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · have h4 : (c * (a' : ℂ).re) ^ 2 ≤ 1 := by rw [← e0]; nlinarith
        have h5 : (c * (b' : ℂ).re) ^ 2 ≤ 1 := by rw [← e1]; nlinarith
        have h6 := mul_le_of_le_one_left (sq_nonneg (b' : ℂ).re) h4
        have h7 := mul_le_of_le_one_left (sq_nonneg (a' : ℂ).re) h5
        have h8 : (a' : ℂ).re ^ 2 = 1 := le_antisymm (by nlinarith) (by linarith)
        have h9 : (b' : ℂ).re ^ 2 = 1 := le_antisymm (by nlinarith) (by linarith)
        rw [h8, h9] at h3
        linarith
    obtain rfl : c = 1 := (pow_eq_one_iff_of_nonneg hc.le two_ne_zero).1 h3
    rw [one_mul] at e0 e1 e2
    have h4 : (a : ℂ).im ^ 2 = (a' : ℂ).im ^ 2 := by rw [e0] at ha; linarith
    have h5 : (b : ℂ).im ^ 2 = (b' : ℂ).im ^ 2 := by rw [e1] at hb; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h6 | h6 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h7 | h7
    · exact .inl ⟨eq_of_re_im e0 h6, eq_of_re_im e1 h7⟩
    · have h8 : (a' : ℂ).im * (b' : ℂ).im = 0 := by
        rw [h6, h7] at e2
        linarith
      rcases mul_eq_zero.1 h8 with h9 | h9
      · exact .inr ⟨eq_inv_of_re_im e0 (by rw [h6, h9, neg_zero]), eq_inv_of_re_im e1 h7⟩
      · exact .inl ⟨eq_of_re_im e0 h6, eq_of_re_im e1 (by rw [h7, h9, neg_zero])⟩
    · have h8 : (a' : ℂ).im * (b' : ℂ).im = 0 := by
        rw [h6, h7] at e2
        linarith
      rcases mul_eq_zero.1 h8 with h9 | h9
      · exact .inl ⟨eq_of_re_im e0 (by rw [h6, h9, neg_zero]), eq_of_re_im e1 h7⟩
      · exact .inr ⟨eq_inv_of_re_im e0 h6, eq_inv_of_re_im e1 (by rw [h7, h9, neg_zero])⟩
    · exact .inr ⟨eq_inv_of_re_im e0 h6, eq_inv_of_re_im e1 h7⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · have h : pillowVector a'⁻¹ b'⁻¹ = pillowVector a' b' := by
        rw [pillowVector, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj]
        simp [pillowVector]
      exact congrArg direction h

private theorem exists_circle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ a : Circle, (a : ℂ).re = x ∧ (a : ℂ).im = y :=
  ⟨⟨⟨x, y⟩, mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _)
    two_ne_zero).1 (by rw [Complex.sq_norm, Complex.normSq_mk, ← h, sq, sq]))⟩, rfl, rfl⟩

private theorem exists_eq_smul {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∃ a b : Circle, ∃ s > 0, (a : ℂ).re = s * x ∧ (b : ℂ).re = s * y ∧
      (a : ℂ).im * (b : ℂ).im = s * z := by
  have h4 : 4 * (x ^ 2 * y ^ 2) ≤ 1 := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg z]
  obtain ⟨t, ht, ht0 : 1 - t + t ^ 2 * (x ^ 2 * y ^ 2) = 0⟩ := intermediate_value_Icc'
    (f := fun t : ℝ => 1 - t + t ^ 2 * (x ^ 2 * y ^ 2)) one_le_two (by fun_prop)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by positivity⟩)
  have h5 : (1 - t * x ^ 2) * (1 - t * y ^ 2) = t * z ^ 2 := by
    rw [eq_sub_of_add_eq' h]
    linear_combination ht0
  have ht1 : 0 ≤ t := by linarith [ht.1]
  have hz : 0 ≤ t * z ^ 2 := by positivity
  have h6 : t * x ^ 2 + t * y ^ 2 ≤ 2 := by nlinarith [ht.2, sq_nonneg z]
  have h7 : 0 ≤ 1 - t * x ^ 2 := by
    by_contra h7
    nlinarith
  have h8 : 0 ≤ 1 - t * y ^ 2 := by
    by_contra h8
    nlinarith
  obtain ⟨e, he, hez⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ e * |z| = z := by
    rcases abs_cases z with ⟨h9, -⟩ | ⟨h9, -⟩
    · exact ⟨1, by norm_num, by rw [h9, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h9]; ring⟩
  obtain ⟨a, ha, ha'⟩ := exists_circle (x := √t * x) (y := e * √(1 - t * x ^ 2)) (by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht1, Real.sq_sqrt h7, he]
    ring)
  obtain ⟨b, hb, hb'⟩ := exists_circle (x := √t * y) (y := √(1 - t * y ^ 2)) (by
    rw [mul_pow, Real.sq_sqrt ht1, Real.sq_sqrt h8]
    ring)
  refine ⟨a, b, √t, Real.sqrt_pos.2 (by linarith [ht.1]), ha, hb, ?_⟩
  rw [ha', hb', mul_assoc, ← Real.sqrt_mul h7, h5, Real.sqrt_mul ht1, Real.sqrt_sq_eq_abs]
  linear_combination √t * hez

/-- Every point of the sphere is in the image. -/
theorem exists_pillow_eq (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ a b, pillow a b = p := by
  obtain ⟨a, b, s, hs, h0, h1, h2⟩ := exists_eq_smul (sum_sq_eq_one p)
  have h : pillowVector a b = s • p.1 := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact ⟨a, b, (congrArg direction h).trans (SphereCone.radial_smul _ hs p)⟩

/-- **The quotient of the torus** by the half turn. -/
def torusFold (x : FlatTorus 3) : CircleSphere :=
  (FlatTorus.toPiCircle x 0, pillow (FlatTorus.toPiCircle x 1) (FlatTorus.toPiCircle x 2))

theorem toPiCircle_torusTurn (x : FlatTorus 3) : FlatTorus.toPiCircle (torusTurn x) =
    ![FlatTorus.toPiCircle x 0, (FlatTorus.toPiCircle x 1)⁻¹, (FlatTorus.toPiCircle x 2)⁻¹] := by
  funext i
  fin_cases i
  · rfl
  · exact AddCircle.toCircle_neg _
  · exact AddCircle.toCircle_neg _

/-- **The fibres** of the quotient are the orbits of the half turn. -/
theorem torusFold_eq_iff {x y : FlatTorus 3} :
    torusFold x = torusFold y ↔ x = y ∨ x = torusTurn y := by
  rw [← FlatTorus.bijective_toPiCircle.1.eq_iff,
    ← FlatTorus.bijective_toPiCircle.1.eq_iff (a := x) (b := torusTurn y), toPiCircle_torusTurn]
  refine Prod.mk_inj.trans ((and_congr_right' pillow_eq_iff).trans ?_)
  simp [funext_iff, Fin.forall_fin_succ]
  tauto

theorem surjective_torusFold : Surjective torusFold := fun y => by
  obtain ⟨a, b, h⟩ := exists_pillow_eq y.2
  obtain ⟨x, hx⟩ := FlatTorus.bijective_toPiCircle.2 ![y.1, a, b]
  exact ⟨x, by simp only [torusFold, hx]; exact congrArg (Prod.mk y.1) h⟩

theorem contMDiff_toPiCircle_apply (i : Fin 3) :
    ContMDiff (𝓡 3) (𝓡 1) ∞ fun x => FlatTorus.toPiCircle x i :=
  (contMDiff_pi_apply (M := fun _ : Fin 3 => Circle) (fun _ : Fin 3 => 𝓡 1) i).comp
    FlatTorus.contMDiff_toPiCircle

theorem contMDiff_pillowVector : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    fun x : FlatTorus 3 =>
      pillowVector (FlatTorus.toPiCircle x 1) (FlatTorus.toPiCircle x 2) := by
  have h (i : Fin 3) := contMDiff_circle_coe.comp (contMDiff_toPiCircle_apply i)
  have hr (i : Fin 3) := Complex.reCLM.contMDiff.comp (h i)
  have hi (i : Fin 3) := Complex.imCLM.contMDiff.comp (h i)
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.2 fun i => ?_)
  fin_cases i
  · exact hr 1
  · exact hr 2
  · exact (hi 1).mul (hi 2)

theorem contMDiff_torusFold : ContMDiff (𝓡 3) (𝓡 3) ∞ torusFold :=
  (Remodel.diffeomorph productChange _).symm.contMDiff.comp
    ((contMDiff_toPiCircle_apply 0).prodMk fun x => (contMDiffAt_direction
      (pillowVector_ne_zero _ _)).comp x (contMDiff_pillowVector x))

end FurtherProofs.SkeinTriangle
