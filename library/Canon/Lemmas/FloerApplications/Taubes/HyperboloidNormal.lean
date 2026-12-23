/-
The normal bundle of the plane of the hyperboloid form for the adapted structure.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Adapted
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Plane
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.SaddleCylinder

/-!
# The normal bundle of the hyperboloid plane

Over the point `w` of the plane, with `S = √(1 + |w|²)` and `p` the point of the disc, the normal
bundle is spanned by `(1 / S, -p / 2)` and its image under the structure.  The metric pairs these
with a tangent vector `(a, v)` to `a / S + (J v)₂` and `v₂`, and the structure turns this pair by
a right angle.  The second is the vertical component, so the derivative of the structure enters
through the vertical component of the structure alone, which has a closed form.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.normalPart_eq`: the normal part.
* `FarFloer.Taubes.HyperboloidPlane.fderiv_structure`: the two components of the derivative of
  the structure on a tangent vector of the plane.
-/

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

open SaddleCylinder (toCovector_apply toContraction_apply)

/-- The structure of the symplectisation. -/
theorem complexStructure_apply (p : Space3) (e : ℝ × Space3) :
    (complexStructure form adaptedStructure) p e = (-(form p (fun _ => e.2)), e.1 • reeb p +
        adaptedTurn p e.2) := by
  have hR : reebVector form p = reeb p :=
    eq_reeb (Classical.epsilon_spec (p := fun v : Space3 => Manifold3.IsReebVector form p v)
      ⟨_, isReebVector_reeb p⟩)
  simp only [complexStructure, ContinuousLinearMap.prod_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', hR, contactCovector]
  erw [toCovector_apply]
  rfl

theorem complexStructure_complexStructure (p : Space3) (e : ℝ × Space3) :
    (complexStructure form adaptedStructure) p ((complexStructure form adaptedStructure) p e) = -e
        := by
  rw [complexStructure_apply, complexStructure_apply]
  have hf := form_adaptedTurn p e.2
  have hJ : adaptedTurn p (e.1 • reeb p + adaptedTurn p e.2) =
      -(e.2 - form p (fun _ => e.2) • reeb p) := by
    have hl : ∀ x y : Space3, adaptedTurn p (x + y) = adaptedTurn p x + adaptedTurn p y :=
      fun x y => map_add (show Space3 →L[ℝ] Space3 from adaptedStructure p) x y
    have hs : ∀ (c : ℝ) (x : Space3), adaptedTurn p (c • x) = c • adaptedTurn p x :=
      fun c x => map_smul (show Space3 →L[ℝ] Space3 from adaptedStructure p) c x
    rw [hl, hs, adaptedTurn_reeb, smul_zero, zero_add]
    have e2 : adaptedTurn p e.2 = adaptedTurn p (e.2 - form p (fun _ => e.2) • reeb p) := by
      conv_lhs => rw [← sub_add_cancel e.2 (form p (fun _ => e.2) • reeb p)]
      rw [hl, hs, adaptedTurn_reeb, smul_zero, add_zero]
    rw [e2, adaptedTurn_adaptedTurn]
    rw [form_eq, form_eq]
    have h1 := form_reeb p
    rw [form_eq] at h1
    simp
    linear_combination -(coeff 0 p * e.2 0 + coeff 1 p * e.2 1 + coeff 2 p * e.2 2) * h1
  refine Prod.ext ?_ ?_
  · show -(form p fun _ => e.1 • reeb p + adaptedTurn p e.2) = -e.1
    rw [form_eq] at hf ⊢
    have h1 := form_reeb p
    rw [form_eq] at h1
    simp
    linear_combination -e.1 * h1 - hf
  · show -(form p fun _ => e.2) • reeb p + adaptedTurn p _ = -e.2
    rw [hJ]
    module

/-- The vertical component of the structure. -/
def verticalPart (p : Space3) (e : ℝ × Space3) : ℝ :=
  e.1 * level₃ p + stretch p * (levelDeriv p e.2 - form p (fun _ => e.2) * p 2) -
    2 * p 2 * level₃ p * (e.2 2 - form p (fun _ => e.2) * level₃ p)

theorem complexStructure_two (p : Space3) (e : ℝ × Space3) :
    ((complexStructure form adaptedStructure) p e).2 2 = verticalPart p e := by
  rw [complexStructure_apply, verticalPart]
  have hl : levelDeriv p e.2 = form p (fun _ => e.2) * p 2 +
      frameCoord₁ p e.2 * (zetaRe p - 2 * p 2 * level₃ p * zetaIm p) +
      frameCoord₂ p e.2 * (zetaIm p + 2 * p 2 * level₃ p * zetaRe p) := by
    conv_lhs => rw [eq_frame_sum p e.2]
    simp [levelDeriv_reeb, levelDeriv_adaptedFrame₁, levelDeriv_adaptedFrame₂]
  have h2 : e.2 2 = form p (fun _ => e.2) * level₃ p +
      frameCoord₁ p e.2 * (-zetaIm p * stretch p) + frameCoord₂ p e.2 * (zetaRe p * stretch p) := by
    conv_lhs => rw [eq_frame_sum p e.2]
    simp [adaptedFrame₁_two, adaptedFrame₂_two, reeb_two_eq]
  show (e.1 • reeb p + adaptedTurn p e.2) 2 = _
  rw [hl, h2]
  simp [adaptedTurn, adaptedFrame₁_two, adaptedFrame₂_two, reeb_two_eq, stretch]
  ring

/-! ### Over the disc -/

/-- The pairing with the first normal vector at the point `w`. -/
def normalCoord₁ (w : ℂ) (e : ℝ × Space3) : ℝ :=
  e.1 / size w - (1 + size w) / size w ^ 2 * (w.re * e.2 0 + w.im * e.2 1)

/-- The first normal vector. -/
def normal₁ (w : ℂ) : ℝ × Space3 := ((size w)⁻¹, (-(1 / 2) : ℝ) • discMap w)

/-- The second normal vector. -/
def normal₂ (w : ℂ) : ℝ × Space3 :=
  (0, !₂[-w.im / (2 * size w * (1 + size w)), w.re / (2 * size w * (1 + size w)),
    (size w ^ 2 + 1) / (2 * size w ^ 2)])

/-- The square of the length of the normal vectors. -/
def normalSq (w : ℂ) : ℝ := (size w ^ 2 + 1) / (2 * size w ^ 2)

theorem normalSq_pos (w : ℂ) : 0 < normalSq w := by
  have := size_pos w
  rw [normalSq]
  positivity

theorem level₃_discMap (w : ℂ) : level₃ (discMap w) = 1 / size w := by
  rw [← reeb_two_eq, reeb_discMap_two]

theorem levelDeriv_discMap (w : ℂ) (v : Space3) :
    levelDeriv (discMap w) v = -((1 + size w) / size w ^ 2) * (w.re * v 0 + w.im * v 1) := by
  have hS := size_pos w
  simp [levelDeriv, discMap_two, root_zero, one_add_radiusSq_discMap]
  simp [discMap]
  field_simp
  ring

theorem stretch_discMap (w : ℂ) : stretch (discMap w) = 1 := by simp [stretch, discMap_two]

theorem verticalPart_discMap (w : ℂ) (e : ℝ × Space3) :
    verticalPart (discMap w) e = normalCoord₁ w e := by
  simp [verticalPart, normalCoord₁, stretch_discMap, discMap_two, level₃_discMap,
    levelDeriv_discMap]
  ring

/-- The structure turns the pair of pairings. -/
theorem normalCoord_complexStructure (w : ℂ) (e : ℝ × Space3) :
    normalCoord₁ w ((complexStructure form adaptedStructure) (discMap w) e) = -e.2 2 ∧
        ((complexStructure form adaptedStructure) (discMap w) e).2 2 = normalCoord₁ w e := by
  have h := fun e => (complexStructure_two (discMap w) e).trans (verticalPart_discMap w e)
  refine ⟨?_, h e⟩
  rw [← h, complexStructure_complexStructure]
  rfl

theorem normalCoord_normal (w : ℂ) :
    normalCoord₁ w (normal₁ w) = normalSq w ∧ (normal₁ w).2 2 = 0 ∧
      normalCoord₁ w (normal₂ w) = 0 ∧ (normal₂ w).2 2 = normalSq w := by
  have hS := size_pos w
  have h2 := sq_size w
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [normalCoord₁, normal₁, normal₂, normalSq, discMap]
  · field_simp
    grobner
  · exact Or.inr (by ring)

theorem complexStructure_normal₁ (w : ℂ) : (complexStructure form adaptedStructure) (discMap w)
    (normal₁ w) = normal₂ w := by
  have hS := size_pos w
  rw [complexStructure_apply, adaptedTurn_eq_turn (discMap_two w)]
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · show -(form (discMap w) fun _ => (normal₁ w).2) = 0
    rw [form_discMap]
    simp [normal₁, discMap]
    exact Or.inr (by ring)
  · fin_cases i <;>
      simp [normal₁, normal₂, turn, planar, normal_discMap, normalNorm_discMap, scale_discMap,
        form_discMap, reeb_discMap_two] <;>
      simp [reeb, discMap, root_zero] <;> field_simp <;> ring_nf <;>
      simp only [show size w ^ 4 = (size w ^ 2) ^ 2 by ring,
        show size w ^ 3 = size w ^ 2 * size w by ring, sq_size] <;> ring_nf

/-- The plane is holomorphic. -/
theorem complexStructure_fderiv (w v : ℂ) :
    (complexStructure form adaptedStructure) (discMap w) (fderiv ℝ planeFun w v) = fderiv ℝ planeFun
        w (Complex.I * v) := by
  have hS := size_pos w
  have hform : ∀ x, form (discMap w) (fun _ => (fderiv ℝ planeFun w x).2) =
      (w.re * x.im - w.im * x.re) / size w ^ 2 := fun x => by
    rw [form_discMap, fderiv_planeFun]
    simp
    field_simp
    ring
  rw [complexStructure_apply, adaptedTurn_eq_turn (discMap_two w), turn_fderiv, hform, hform]
  refine Prod.ext ?_ ?_
  · simp [fderiv_planeFun]
    ring
  · have e : (w.re * (Complex.I * v).im - w.im * (Complex.I * v).re) / size w ^ 2 =
        (fderiv ℝ planeFun w v).1 := by simp [fderiv_planeFun]
    rw [e, add_sub_cancel]

theorem normalCoord_fderiv (w v : ℂ) :
    normalCoord₁ w (fderiv ℝ planeFun w v) = 0 ∧ (fderiv ℝ planeFun w v).2 2 = 0 := by
  have hS := size_pos w
  refine ⟨?_, by simp [fderiv_planeFun]⟩
  simp [normalCoord₁, fderiv_planeFun]
  field_simp
  linear_combination -(w.re * v.re + w.im * v.im) * sq_size w

/-- What both pairings kill is tangent to the plane. -/
theorem exists_fderiv_eq {w : ℂ} {e : ℝ × Space3} (h₁ : normalCoord₁ w e = 0) (h₂ : e.2 2 = 0) :
    ∃ v, fderiv ℝ planeFun w v = e := by
  have hS := size_pos w
  refine ⟨⟨(1 + size w) * e.2 0 + size w * e.1 * (w.re / (1 + size w)),
    (1 + size w) * e.2 1 + size w * e.1 * (w.im / (1 + size w))⟩, ?_⟩
  rw [normalCoord₁, sub_eq_zero, div_eq_iff hS.ne'] at h₁
  have h2 := sq_size w
  have hh : w.re * ((1 + size w) * e.2 0 + size w * e.1 * (w.re / (1 + size w))) +
      w.im * ((1 + size w) * e.2 1 + size w * e.1 * (w.im / (1 + size w))) =
      size w ^ 2 * e.1 := by
    field_simp at h₁ ⊢
    grobner
  rw [fderiv_planeFun]
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · simp only
    rw [hh]
    field_simp
  · fin_cases i <;> simp [hh, h₂] <;> field_simp <;> ring

/-! ### The metric -/

/-- The metric in the frame. -/
theorem metricForm_apply (p : Space3) (e e' : ℝ × Space3) :
    metricForm form adaptedStructure p e e' = e.1 * e'.1 +
      (form p (fun _ => e.2) * form p (fun _ => e'.2) + 2 * stretch p *
        (frameCoord₁ p e.2 * frameCoord₁ p e'.2 + frameCoord₂ p e.2 * frameCoord₂ p e'.2)) := by
  simp only [metricForm, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, contactCovector]
  erw [toCovector_apply, toCovector_apply, toContraction_apply]
  refine congrArg (fun z => e.1 * e'.1 + (form p (fun _ => e.2) * form p (fun _ => e'.2) + z)) ?_
  refine (extDeriv_form_frame p e.2 _).trans ?_
  show 2 * stretch p * (frameCoord₁ p e.2 * frameCoord₂ p (adaptedTurn p e'.2) -
    frameCoord₂ p e.2 * frameCoord₁ p (adaptedTurn p e'.2)) = _
  rw [(frameCoord_adaptedTurn p _).1, (frameCoord_adaptedTurn p _).2]
  ring

theorem frameCoord_discMap (w : ℂ) (v : Space3) :
    (w.re / size w) * frameCoord₁ (discMap w) v + (w.im / size w) * frameCoord₂ (discMap w) v =
        -((1 + size w) / size w ^ 2) * (w.re * v 0 + w.im * v 1) ∧
      -(w.im / size w) * frameCoord₁ (discMap w) v + (w.re / size w) * frameCoord₂ (discMap w) v =
        v 2 - form (discMap w) (fun _ => v) / size w := by
  have hS := size_pos w
  have hx : zetaRe (discMap w) = w.re / size w := by
    simp [zetaRe, one_add_radiusSq_discMap, discMap_two, root_zero]
    simp [discMap]
    field_simp
  have hy : zetaIm (discMap w) = w.im / size w := by
    simp [zetaIm, one_add_radiusSq_discMap, discMap_two, root_zero]
    simp [discMap]
    field_simp
  set p := discMap w
  have hl : levelDeriv p v = form p (fun _ => v) * p 2 +
      frameCoord₁ p v * (zetaRe p - 2 * p 2 * level₃ p * zetaIm p) +
      frameCoord₂ p v * (zetaIm p + 2 * p 2 * level₃ p * zetaRe p) := by
    conv_lhs => rw [eq_frame_sum p v]
    simp [levelDeriv_reeb, levelDeriv_adaptedFrame₁, levelDeriv_adaptedFrame₂]
  have h2 : v 2 = form p (fun _ => v) * level₃ p +
      frameCoord₁ p v * (-zetaIm p * stretch p) + frameCoord₂ p v * (zetaRe p * stretch p) := by
    conv_lhs => rw [eq_frame_sum p v]
    simp [adaptedFrame₁_two, adaptedFrame₂_two, reeb_two_eq]
  rw [levelDeriv_discMap, show p 2 = 0 from discMap_two w, hx, hy] at hl
  rw [stretch_discMap, level₃_discMap, hx, hy] at h2
  constructor
  · linear_combination -hl
  · linear_combination -h2

theorem frameCoord_normal (w : ℂ) :
    frameCoord₁ (discMap w) (normal₁ w).2 = w.re / (2 * size w) ∧
      frameCoord₂ (discMap w) (normal₁ w).2 = w.im / (2 * size w) ∧
      frameCoord₁ (discMap w) (normal₂ w).2 = -w.im / (2 * size w) ∧
      frameCoord₂ (discMap w) (normal₂ w).2 = w.re / (2 * size w) := by
  have hS := size_pos w
  have h2 := sq_size w
  have hK := stretch_discMap w
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [frameCoord₁, frameCoord₂, density, triple, hK, normal₁, normal₂, adaptedFrame₁,
      adaptedFrame₂, liftVector, level₃_discMap, discMap_two, root_zero,
      one_add_radiusSq_discMap, reeb, zetaRe, zetaIm, stretch] <;>
    simp [discMap, radiusSq] <;> field_simp <;> grobner

/-- The metric pairs the normal vectors with the two pairings. -/
theorem metricForm_normal (w : ℂ) (e : ℝ × Space3) :
    metricForm form adaptedStructure (discMap w) (normal₁ w) e = normalCoord₁ w e ∧
      metricForm form adaptedStructure (discMap w) (normal₂ w) e = e.2 2 := by
  have hS := size_pos w
  obtain ⟨h11, h12, h21, h22⟩ := frameCoord_normal w
  obtain ⟨k1, k2⟩ := frameCoord_discMap w e.2
  have hα₁ : form (discMap w) (fun _ => (normal₁ w).2) = 0 := by
    rw [form_discMap]
    simp [normal₁, discMap]
    exact Or.inr (by ring)
  have hα₂ : form (discMap w) (fun _ => (normal₂ w).2) = 1 / size w := by
    rw [form_discMap]
    simp [normal₂]
    field_simp
    have := sq_size w
    grobner
  constructor
  · rw [metricForm_apply, h11, h12, hα₁, stretch_discMap, normalCoord₁,
      show (normal₁ w).1 = (size w)⁻¹ from rfl]
    linear_combination k1
  · rw [metricForm_apply, h21, h22, hα₂, stretch_discMap, show (normal₂ w).1 = 0 from rfl]
    linear_combination k2

theorem metricForm_comm (p : Space3) (e e' : ℝ × Space3) :
    metricForm form adaptedStructure p e e' = metricForm form adaptedStructure p e' e := by
  rw [metricForm_apply, metricForm_apply]
  ring

theorem metricForm_self_nonneg (p : Space3) (e : ℝ × Space3) :
    0 ≤ metricForm form adaptedStructure p e e := by
  rw [metricForm_apply]
  have := stretch_pos p
  have h1 := mul_self_nonneg e.1
  have h2 := mul_self_nonneg (form p fun _ => e.2)
  have h3 : 0 ≤ 2 * stretch p * (frameCoord₁ p e.2 * frameCoord₁ p e.2 +
      frameCoord₂ p e.2 * frameCoord₂ p e.2) :=
    mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  linarith

theorem metricForm_self_pos {p : Space3} {e : ℝ × Space3} (he : e ≠ 0) :
    0 < metricForm form adaptedStructure p e e := by
  refine lt_of_le_of_ne (metricForm_self_nonneg p e) fun h => he ?_
  rw [metricForm_apply] at h
  have hK := stretch_pos p
  have h1 := mul_self_nonneg e.1
  have h2 := mul_self_nonneg (form p fun _ => e.2)
  have h3 := mul_nonneg hK.le (mul_self_nonneg (frameCoord₁ p e.2))
  have h4 := mul_nonneg hK.le (mul_self_nonneg (frameCoord₂ p e.2))
  have ha : e.1 = 0 := mul_self_eq_zero.1 (by linarith)
  have hb : form p (fun _ => e.2) = 0 := mul_self_eq_zero.1 (by linarith)
  have hc : frameCoord₁ p e.2 = 0 :=
    mul_self_eq_zero.1 ((mul_eq_zero.1 (show stretch p * _ = 0 by linarith)).resolve_left hK.ne')
  have hd : frameCoord₂ p e.2 = 0 :=
    mul_self_eq_zero.1 ((mul_eq_zero.1 (show stretch p * _ = 0 by linarith)).resolve_left hK.ne')
  refine Prod.ext ha ?_
  rw [eq_frame_sum p e.2, hb, hc, hd]
  simp

/-- A vector is orthogonal to its image under the structure. -/
theorem metricForm_complexStructure (p : Space3) (e : ℝ × Space3) :
    metricForm form adaptedStructure p e ((complexStructure form adaptedStructure) p e) = 0 := by
  have hl : ∀ i : Space3 → ℝ, IsLinearMap ℝ i → i (e.1 • reeb p + adaptedTurn p e.2) =
      e.1 * i (reeb p) + i (adaptedTurn p e.2) := fun i hi => by
    rw [hi.map_add, hi.map_smul, smul_eq_mul]
  have hR₁ : frameCoord₁ p (reeb p) = 0 := by simp [frameCoord₁, triple]; ring_nf; simp
  have hR₂ : frameCoord₂ p (reeb p) = 0 := by simp [frameCoord₂, triple]; ring_nf; simp
  rw [metricForm_apply, complexStructure_apply]
  show e.1 * -_ + _ = _
  have hα : IsLinearMap ℝ fun v : Space3 => form p (fun _ => v) :=
    ⟨fun x y => by simp only [form_eq]; simp; ring, fun c x => by simp only [form_eq]; simp; ring⟩
  have h₁ : IsLinearMap ℝ (frameCoord₁ p) :=
    ⟨fun x y => by simp [frameCoord₁, triple]; ring, fun c x => by
      simp [frameCoord₁, triple]; ring⟩
  have h₂ : IsLinearMap ℝ (frameCoord₂ p) :=
    ⟨fun x y => by simp [frameCoord₂, triple]; ring, fun c x => by
      simp [frameCoord₂, triple]; ring⟩
  rw [hl _ hα, hl _ h₁, hl _ h₂, form_reeb, form_adaptedTurn, hR₁, hR₂,
    (frameCoord_adaptedTurn p _).1, (frameCoord_adaptedTurn p _).2]
  ring

/-- The differential of the plane is injective. -/
theorem fderiv_planeFun_ne_zero (w : ℂ) {v : ℂ} (hv : v ≠ 0) : fderiv ℝ planeFun w v ≠ 0 := by
  intro h
  refine hv ?_
  have hS := size_pos w
  rw [fderiv_planeFun] at h
  have h0 := congrArg (fun q : ℝ × Space3 => q.1) h
  have h1 := congrArg (fun q : ℝ × Space3 => q.2 0) h
  have h2 := congrArg (fun q : ℝ × Space3 => q.2 1) h
  simp at h0 h1 h2
  have hd := h0.resolve_right hS.ne'
  simp [hd, (by linarith : (1 + size w) ≠ 0)] at h1 h2
  exact Complex.ext h1 h2

/-- A tangent and the two normal parts. -/
theorem exists_decomposition (w : ℂ) (e : ℝ × Space3) :
    ∃ v, e = fderiv ℝ planeFun w v + ((normalCoord₁ w e / normalSq w) • normal₁ w +
      (e.2 2 / normalSq w) • normal₂ w) := by
  obtain ⟨n11, n12, n21, n22⟩ := normalCoord_normal w
  have hN := (normalSq_pos w).ne'
  have hlin : ∀ (a b : ℝ) (x y z : ℝ × Space3), normalCoord₁ w (x - (a • y + b • z)) =
      normalCoord₁ w x - (a * normalCoord₁ w y + b * normalCoord₁ w z) := fun a b x y z => by
    simp [normalCoord₁]
    ring
  obtain ⟨v, hv⟩ := exists_fderiv_eq (w := w) (e := e - ((normalCoord₁ w e / normalSq w) •
      normal₁ w + (e.2 2 / normalSq w) • normal₂ w))
    (by rw [hlin, n11, n21, div_mul_cancel₀ _ hN]; ring)
    (by simp [n12, n22, div_mul_cancel₀ _ hN])
  exact ⟨v, by rw [hv, sub_add_cancel]⟩

/-- **The normal part**, for a curve with the differential of the plane up to a complex factor. -/
theorem normalPart_eq {v : EmbeddedContact.Parametrisation Space3} {z : v.Domain} {w c : ℂ}
    (hc : c ≠ 0) (hp : (v.map z).2 = discMap w)
    (hd : ∀ h, curveDeriv v z h = fderiv ℝ planeFun w (c * h)) (e : ℝ × Space3) :
    normalPart form adaptedStructure v z e = (normalCoord₁ w e / normalSq w) • normal₁ w +
      (e.2 2 / normalSq w) • normal₂ w := by
  obtain ⟨x, hx⟩ := exists_decomposition w e
  set A := curveDeriv v z 1 with hA
  set B := curveDeriv v z Complex.I with hB
  set n := (normalCoord₁ w e / normalSq w) • normal₁ w + (e.2 2 / normalSq w) • normal₂ w
  let g := metricForm form adaptedStructure (discMap w)
  have hAB : g A B = 0 := by
    have e2 : B = complexStructure form adaptedStructure (discMap w) A := by
      rw [hA, hB, hd, hd, complexStructure_fderiv]
      ring_nf
    rw [e2]
    exact metricForm_complexStructure _ _
  have hn : ∀ h, g (curveDeriv v z h) n = 0 := fun h => by
    obtain ⟨k1, k2⟩ := normalCoord_fderiv w (c * h)
    simp only [n, g, map_add, map_smul, hd]
    rw [metricForm_comm _ _ (normal₁ w), metricForm_comm _ _ (normal₂ w),
      (metricForm_normal w _).1, (metricForm_normal w _).2, k1, k2]
    simp
  have hne : ∀ {h}, h ≠ 0 → curveDeriv v z h ≠ 0 := fun hh => by
    rw [hd]
    exact fderiv_planeFun_ne_zero w (mul_ne_zero hc hh)
  have hA0 : g A A ≠ 0 := (metricForm_self_pos (hne one_ne_zero)).ne'
  have hB0 : g B B ≠ 0 := (metricForm_self_pos (hne Complex.I_ne_zero)).ne'
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, fderiv ℝ planeFun w x = a • A + b • B := by
    refine ⟨(x / c).re, (x / c).im, ?_⟩
    rw [hA, hB, hd, hd, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [Complex.real_smul, mul_one]
    linear_combination (-1 : ℂ) * mul_div_cancel₀ x hc - c * Complex.re_add_im (x / c)
  have h1I : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.re h
  simp only [normalPart, Finset.sum_pair h1I, sub_apply, ContinuousLinearMap.id_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hp]
  show e - (((g A A)⁻¹ * g A e) • A + ((g B B)⁻¹ * g B e) • B) = n
  have eA : g A e = a * g A A := by
    rw [hx, hab, map_add, map_add, map_smul, map_smul, hn, hAB]
    simp
  have eB : g B e = b * g B B := by
    rw [hx, hab, map_add, map_add, map_smul, map_smul, hn,
      show g B A = 0 from (metricForm_comm _ _ _).trans hAB]
    simp
  rw [eA, eB]
  conv_lhs => rw [hx, hab]
  field_simp
  module

/-! ### The derivative of the structure -/

theorem contDiff_complexStructure :
    ContDiff ℝ ∞ (fun p : Space3 => (complexStructure form adaptedStructure) p) := by
  refine contDiff_clm_apply_iff.2 fun e => ?_
  simp only [complexStructure_apply, form_eq]
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : Space3 => p j := fun j =>
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).contDiff
  have hR : ContDiff ℝ ∞ reeb := by
    rw [contDiff_euclidean]
    intro i
    have hN : ContDiff ℝ ∞ fun p : Space3 => root (p 2) := contDiff_root.comp (hp 2)
    have hu : ContDiff ℝ ∞ radiusSq := ((hp 0).pow 2).add ((hp 1).pow 2)
    fin_cases i
    · exact (hp 1).neg.sub (((hp 0).mul (hp 2)).div hN fun p => (root_pos _).ne')
    · exact (hp 0).sub (((hp 1).mul (hp 2)).div hN fun p => (root_pos _).ne')
    · exact (hN.mul (contDiff_const.sub hu)).div (contDiff_const.add hu) fun p =>
        (one_add_radiusSq_pos p).ne'
  exact (((contDiff_coeff 0).mul contDiff_const).add ((contDiff_coeff 1).mul contDiff_const)
    |>.add ((contDiff_coeff 2).mul contDiff_const)).neg.prodMk
      ((hR.const_smul e.1).add (contDiff_adaptedTurn e.2))

theorem structureInChart_eq (x₀ : Space3) :
    structureInChart form adaptedStructure x₀ = fun p => (complexStructure form adaptedStructure) p
        := by
  funext p
  refine ContinuousLinearMap.ext fun e => ?_
  simp [structureInChart, tangentCoordChange]
  rfl

/-- The derivative of the vertical component of the structure on a tangent vector. -/
theorem hasDerivAt_verticalPart (w v : ℂ) (V : Space3) :
    HasDerivAt (fun r : ℝ => verticalPart (discMap w + r • V) (fderiv ℝ planeFun w v))
      ((w.re * v.re + w.im * v.im) / size w ^ 2 * levelDeriv (discMap w) V +
        (-((1 + size w) ^ 2 / size w ^ 2) * ((fderiv ℝ planeFun w v).2 0 * V 0 +
            (fderiv ℝ planeFun w v).2 1 * V 1) +
          2 * (1 + size w) ^ 3 / size w ^ 3 * ((w.re * v.re + w.im * v.im) /
            (size w * (1 + size w) ^ 2)) * ((w.re * V 0 + w.im * V 1) / (1 + size w))) +
        (w.re * v.im - w.im * v.re) / size w ^ 2 * (2 / size w ^ 2 - 1) * V 2) 0 := by
  have hS := size_pos w
  set p := discMap w
  set e := fderiv ℝ planeFun w v with he
  have he2 : e.2 2 = 0 := (normalCoord_fderiv w v).2
  have hl : HasDerivAt (fun r : ℝ => p + r • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add p
  have hc : ∀ j : Fin 3, HasDerivAt (fun r : ℝ => (p + r • V) j) (V j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V j)).const_add (p j)
  have hξ : HasDerivAt (fun r : ℝ => level₃ (p + r • V)) (levelDeriv p V) 0 :=
    (hasFDerivAt_level₃ p).comp_hasDerivAt_of_eq 0 hl (by simp)
  have hα : DifferentiableAt ℝ (fun r : ℝ => form (p + r • V) fun _ => e.2) 0 := by
    simp only [form_eq]
    have hd : ∀ i, DifferentiableAt ℝ (fun r : ℝ => coeff i (p + r • V)) 0 := fun i =>
      ((contDiff_coeff i).differentiable (by simp) _).comp 0 hl.differentiableAt
    exact (((hd 0).mul_const _).fun_add ((hd 1).mul_const _)).fun_add ((hd 2).mul_const _)
  have hα0 : form p (fun _ => e.2) = (w.re * v.im - w.im * v.re) / size w ^ 2 := by
    rw [form_discMap, he, fderiv_planeFun]
    simp
    field_simp
    ring
  -- the second derivative of `ξ` on horizontal vectors
  have hN : HasDerivAt (fun r : ℝ => root ((p + r • V) 2)) 0 0 := by
    refine ((hasDerivAt_root _).comp (0 : ℝ) (hc 2)).congr_deriv ?_
    simp [p, discMap_two]
  have hu := (((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2)).const_add 1
  have hpl := (((hc 0).mul_const (e.2 0)).fun_add ((hc 1).mul_const (e.2 1)))
  have hD2 := ((hN.fun_mul hpl).const_mul (-4)).fun_div (hu.fun_pow 2) (by
    have := one_add_radiusSq_pos p
    simp only [radiusSq] at this
    simpa using pow_ne_zero 2 this.ne')
  have hlev : HasDerivAt (fun r : ℝ => levelDeriv (p + r • V) e.2)
      (-((1 + size w) ^ 2 / size w ^ 2) * (e.2 0 * V 0 + e.2 1 * V 1) +
        2 * (1 + size w) ^ 3 / size w ^ 3 * ((w.re * v.re + w.im * v.im) /
          (size w * (1 + size w) ^ 2)) * ((w.re * V 0 + w.im * V 1) / (1 + size w))) 0 := by
    refine (hD2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
    · simp [levelDeriv, he2, radiusSq]
      ring
    · have h1 : 1 + (p 0 ^ 2 + p 1 ^ 2) = 2 * size w / (1 + size w) := one_add_radiusSq_discMap w
      have h2 : p 0 * e.2 0 + p 1 * e.2 1 =
          (w.re * v.re + w.im * v.im) / (size w * (1 + size w) ^ 2) := by
        simp only [p, he, fderiv_planeFun, discMap]
        simp
        field_simp
        linear_combination (w.re * v.re + w.im * v.im) * sq_size w
      have h3 : p 0 * V 0 + p 1 * V 1 = (w.re * V 0 + w.im * V 1) / (1 + size w) := by
        simp [p, discMap]
        field_simp
      simp [p, discMap_two, root_zero]
      rw [h1, ← h3, ← h2]
      field_simp
      ring
  have hK : HasDerivAt (fun r : ℝ => stretch (p + r • V)) 0 0 := by
    refine ((((hc 2).fun_pow 2).const_mul 2).const_add 1).congr_deriv ?_
    simp [p, discMap_two]
  have h := ((hξ.const_mul e.1).fun_add
    (hK.fun_mul (hlev.fun_sub (hα.hasDerivAt.fun_mul (hc 2))))).fun_sub
    ((((hc 2).const_mul 2).fun_mul hξ).fun_mul
      ((hα.hasDerivAt.fun_mul hξ).const_sub (e.2 2)))
  refine h.congr_deriv ?_
  have h00 : p 2 = 0 := discMap_two w
  have hφ : form (p + (0 : ℝ) • V) (fun _ => e.2) =
      (w.re * v.im - w.im * v.re) / size w ^ 2 := by
    rw [form_eq, zero_smul, add_zero, ← form_eq p]
    exact hα0
  simp only [hφ]
  simp [h00, he2, stretch_discMap, p, level₃_discMap]
  rw [show e.1 = (w.re * v.re + w.im * v.im) / size w ^ 2 by rw [he, fderiv_planeFun]]
  field_simp
  ring

/-- **The derivative of the structure on a tangent vector**, in the two pairings. -/
theorem fderiv_structure (w v : ℂ) (V : Space3) :
    (fderiv ℝ (fun p : Space3 => (complexStructure form adaptedStructure) p) (discMap w) V
        (fderiv ℝ planeFun w v)).2 2 =
      deriv (fun r : ℝ => verticalPart (discMap w + r • V) (fderiv ℝ planeFun w v)) 0 ∧
    normalCoord₁ w (fderiv ℝ (fun p : Space3 => (complexStructure form adaptedStructure) p)
        (discMap w) V
        (fderiv ℝ planeFun w (Complex.I * v))) =
      deriv (fun r : ℝ => verticalPart (discMap w + r • V) (fderiv ℝ planeFun w v)) 0 := by
  have hF : DifferentiableAt ℝ (fun p : Space3 => (complexStructure form adaptedStructure) p)
      (discMap w) :=
    contDiff_complexStructure.differentiable (by simp) _
  have key : ∀ x, (fderiv ℝ (fun p : Space3 => (complexStructure form adaptedStructure) p)
      (discMap w) V
      (fderiv ℝ planeFun w x)).2 2 =
      deriv (fun r : ℝ => verticalPart (discMap w + r • V) (fderiv ℝ planeFun w x)) 0 := fun x => by
    have hl : HasDerivAt (fun r : ℝ => discMap w + r • V) V 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add (discMap w)
    have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h2 := ((EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (h.clm_apply (hasDerivAt_const (0 : ℝ) (fderiv ℝ planeFun w x)))
    refine Eq.trans ?_ ((h2.congr_of_eventuallyEq (Eventually.of_forall fun r => by
      simp [complexStructure_two])).deriv).symm
    simp
  refine ⟨key v, ?_⟩
  have hz : fderiv ℝ (fun p : Space3 => (complexStructure form adaptedStructure) p
      ((complexStructure form adaptedStructure) p (fderiv ℝ planeFun w v))) (discMap w) = 0 := by
    simp only [complexStructure_complexStructure]
    exact (hasFDerivAt_const _ _).fderiv
  have he := hF.hasFDerivAt.clm_apply (hasFDerivAt_const (fderiv ℝ planeFun w v) (discMap w))
  have h2 := (hF.hasFDerivAt.clm_apply he).fderiv
  rw [hz] at h2
  have h3 := congrArg (fun T : Space3 →L[ℝ] ℝ × Space3 => T V) h2
  simp [complexStructure_fderiv] at h3
  have h4 := congrArg (fun q : ℝ × Space3 => q.2 2) h3
  simp [(normalCoord_complexStructure w _).2] at h4
  rw [← key v]
  refine Eq.trans ?_ (neg_neg _)
  rw [← (normalCoord_complexStructure w _).1]
  have hI : fderiv ℝ planeFun w (Complex.I * v) = (complexStructure form adaptedStructure)
      (discMap w) (fderiv ℝ planeFun w v) :=
    (complexStructure_fderiv w v).symm
  have h5 : fderiv ℝ (fun p : Space3 => (complexStructure form adaptedStructure) p) (discMap w) V
      (fderiv ℝ planeFun w (Complex.I * v)) =
      -(complexStructure form adaptedStructure) (discMap w)
          (fderiv ℝ (fun p : Space3 => (complexStructure form adaptedStructure) p) (discMap w) V
        (fderiv ℝ planeFun w v)) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [hI]
    have h6 := congrArg (fun T : Space3 →L[ℝ] ℝ × Space3 => T V) h2
    simpa [add_comm] using h6.symm
  rw [h5]
  simp [normalCoord₁]
  ring

end FarFloer.Taubes.HyperboloidPlane

end
