/-
A section of the flat `SO(3)` bundle over the three-torus off a circle, around which it turns once.
-/
import Canon.Lemmas.InstantonFloer.ClutchingSection
import Canon.Lemmas.InstantonFloer.TorusBundleObject

/-!
# A twisting section of the flat bundle over the three-torus

The flat `SO(3)` bundle over `ℝ³ / ℤ³` whose holonomy is the Klein four-group has a section off the
circle on which the first two coordinates are `1/2`.  On a disc normal to the circle it is a section
over the whole disc moved by the clutching map, so it turns once around the circle.

## Main definitions

* `InstantonFloer.TorusBundle.twistCircle`: the circle.
* `InstantonFloer.TorusBundle.twistSection`: the section.
* `InstantonFloer.TorusBundle.twistChart`: a product of the circle with the plane in the torus.

## Main results

* `InstantonFloer.TorusBundle.continuousOn_twistSection`: the section is continuous off the circle.
* `InstantonFloer.TorusBundle.not_exists_section_twistChart`: it extends over no disc of the chart.
-/

open Set Metric MulOpposite
open Manifold (FlatTorus)
open scoped Real

noncomputable section

namespace InstantonFloer.TorusBundle

/-- The circle of the torus on which the first two coordinates are `1/2`. -/
def twistCircle : Set (FlatTorus 3) :=
  {q | q 0 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧ q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))}

/-- The rotation about the second coordinate axis by the angle `πy`. -/
def secondTurn (y : ℝ) : SO3 :=
  ⟨!![Real.cos (π * y), 0, Real.sin (π * y); 0, 1, 0; -Real.sin (π * y), 0, Real.cos (π * y)],
    Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 (by
      have h := Real.sin_sq_add_cos_sq (π * y)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith),
      by
      have h := Real.sin_sq_add_cos_sq (π * y)
      simp [Matrix.det_fin_three]
      linarith⟩⟩

/-- The rotation depends continuously on the angle. -/
theorem continuous_secondTurn : Continuous secondTurn := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The point of the plane whose argument is the angle of the section at `(x, y)`. -/
def twistArg (x y : ℝ) : ℂ :=
  ⟨Real.arcsin (Real.cos (π * x)), Real.arcsin (Real.sin (π * (x + y)))⟩

/-- The angle of the section depends continuously on the point. -/
theorem continuous_twistArg : Continuous fun p : ℝ × ℝ => twistArg p.1 p.2 :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((Real.continuous_arcsin.comp (by fun_prop)).prodMk (Real.continuous_arcsin.comp (by fun_prop)))

/-- The angle of the section is defined off the circle. -/
theorem twistArg_ne_zero {q : FlatTorus 3} (hq : q ∉ twistCircle) {x y : ℝ}
    (hx : (x : AddCircle (1 : ℝ)) = q 0) (hy : (y : AddCircle (1 : ℝ)) = q 1) :
    twistArg x y ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 (Real.arcsin_eq_zero_iff.1 (congrArg Complex.re h))
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (Real.arcsin_eq_zero_iff.1 (congrArg Complex.im h))
  have h1 : x = 1 / 2 + k := by
    have := Real.pi_pos
    field_simp at hk ⊢
    linarith
  have h2 : x + y = n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  refine hq ⟨?_, ?_⟩
  · rw [← hx, h1, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp⟩
  · rw [← hy, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨n - k - 1, by push_cast [zsmul_eq_mul]; linarith⟩

/-- The clutching map at the opposite point is moved by the half-turn about the first axis. -/
theorem clutchingMap_neg {z : ℂ} (hz : z ≠ 0) :
    clutchingMap (-z) = rotationPi * clutchingMap z := by
  have hc : Real.cos (-z).arg = -Real.cos z.arg := by
    rw [Complex.cos_arg (neg_ne_zero.2 hz), Complex.cos_arg hz, norm_neg, Complex.neg_re, neg_div]
  have hs : Real.sin (-z).arg = -Real.sin z.arg := by
    rw [Complex.sin_arg, Complex.sin_arg, norm_neg, Complex.neg_im, neg_div]
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, coe_rotationPi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clutchingMap, hc, hs]

/-- The clutching map at the conjugate point is conjugated by the half-turn about the second
axis. -/
theorem clutchingMap_conj {z : ℂ} (hz : z ≠ 0) :
    clutchingMap (starRingEnd ℂ z) = halfTurn * clutchingMap z * halfTurn := by
  have hc : Real.cos (starRingEnd ℂ z).arg = Real.cos z.arg := by
    rw [Complex.cos_arg ((map_ne_zero _).2 hz), Complex.cos_arg hz, Complex.norm_conj,
      Complex.conj_re]
  have hs : Real.sin (starRingEnd ℂ z).arg = -Real.sin z.arg := by
    rw [Complex.sin_arg, Complex.sin_arg, Complex.norm_conj, Complex.conj_im, neg_div]
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_halfTurn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clutchingMap, hc, hs]

/-- The frame of the section at `(x, y)`. On the circle, where `twistArg x y = 0`, there is no
section and the value has no meaning. -/
def twistFrame (x y : ℝ) : SO3 :=
  clutchingMap (twistArg x y) * secondTurn y

/-- Raising `x` by one multiplies the frame by the half-turn about the first axis. -/
theorem twistFrame_add_one_left {x y : ℝ} (h : twistArg x y ≠ 0) :
    twistFrame (x + 1) y = rotationPi * twistFrame x y := by
  have hw : twistArg (x + 1) y = -twistArg x y := by
    refine Complex.ext ?_ ?_
    · simp [twistArg, mul_add, Real.cos_add_pi, Real.arcsin_neg]
    · have h1 : π * (x + 1 + y) = π * (x + y) + π := by ring
      simp [twistArg, h1, Real.sin_add_pi, Real.arcsin_neg]
  rw [twistFrame, hw, clutchingMap_neg h, mul_assoc, twistFrame]

/-- Raising `y` by one multiplies the frame by the half-turn about the second axis. -/
theorem twistFrame_add_one_right {x y : ℝ} (h : twistArg x y ≠ 0) :
    twistFrame x (y + 1) = halfTurn * twistFrame x y := by
  have hw : twistArg x (y + 1) = starRingEnd ℂ (twistArg x y) := by
    refine Complex.ext rfl ?_
    simp [twistArg, ← add_assoc, mul_add, Real.sin_add_pi, Real.arcsin_neg]
  have hr : secondTurn (y + 1) = halfTurn * secondTurn y := by
    refine Subtype.ext ?_
    rw [Submonoid.coe_mul, coe_halfTurn]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [secondTurn, mul_add, Real.sin_add_pi, Real.cos_add_pi]
  have hh : halfTurn * halfTurn = 1 := complexify_injective (by
    rw [complexify_mul, complexify_halfTurn_mul_self, complexify_one])
  rw [twistFrame, hw, clutchingMap_conj h, hr, twistFrame, mul_assoc (_ * _), ← mul_assoc halfTurn,
    hh, one_mul, mul_assoc]

/-- The matrix of the section at `(x, y)` does not change when `x` is raised by an integer. -/
theorem phase_mul_twistFrame_add_intCast_left {q : FlatTorus 3} (hq : q ∉ twistCircle) {x y : ℝ}
    (hx : (x : AddCircle (1 : ℝ)) = q 0) (hy : (y : AddCircle (1 : ℝ)) = q 1) (m : ℤ) :
    phase (x + m) y * complexify (twistFrame (x + m) y) =
      phase x y * complexify (twistFrame x y) := by
  have h1 : ∀ z : ℝ, (z : AddCircle (1 : ℝ)) = q 0 →
      phase (z + 1) y * complexify (twistFrame (z + 1) y) =
        phase z y * complexify (twistFrame z y) := fun z hz => by
    rw [phase_add_one_left, twistFrame_add_one_left (twistArg_ne_zero hq hz hy), complexify_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc (phase z y), complexify_rotationPi_mul_self,
      Matrix.mul_one]
  have h2 : ∀ m : ℤ, ((x + m : ℝ) : AddCircle (1 : ℝ)) = q 0 := fun m => by
    rw [← hx, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp⟩
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← h1 _ (h2 n)]
    push_cast
    rw [add_assoc]
  | pred n ih =>
    rw [← ih, ← h1 _ (h2 (-n - 1))]
    push_cast
    rw [add_assoc, sub_add_cancel]

/-- The matrix of the section at `(x, y)` does not change when `y` is raised by an integer. -/
theorem phase_mul_twistFrame_add_intCast_right {q : FlatTorus 3} (hq : q ∉ twistCircle) {x y : ℝ}
    (hx : (x : AddCircle (1 : ℝ)) = q 0) (hy : (y : AddCircle (1 : ℝ)) = q 1) (m : ℤ) :
    phase x (y + m) * complexify (twistFrame x (y + m)) =
      phase x y * complexify (twistFrame x y) := by
  have h1 : ∀ z : ℝ, (z : AddCircle (1 : ℝ)) = q 1 →
      phase x (z + 1) * complexify (twistFrame x (z + 1)) =
        phase x z * complexify (twistFrame x z) := fun z hz => by
    rw [phase_add_one_right, twistFrame_add_one_right (twistArg_ne_zero hq hx hz), complexify_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc (phase x z), complexify_halfTurn_mul_self,
      Matrix.mul_one]
  have h2 : ∀ m : ℤ, ((y + m : ℝ) : AddCircle (1 : ℝ)) = q 1 := fun m => by
    rw [← hy, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp⟩
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← h1 _ (h2 n)]
    push_cast
    rw [add_assoc]
  | pred n ih =>
    rw [← ih, ← h1 _ (h2 (-n - 1))]
    push_cast
    rw [add_assoc, sub_add_cancel]

/-- The section of the flat bundle off the circle. -/
def twistSection (q : FlatTorus 3) : Total :=
  ofFrame 0 0 (q, twistFrame (coordLift 0 0 q) (coordLift 0 1 q))

/-- The section lies over the identity. -/
theorem proj_twistSection (q : FlatTorus 3) : proj (twistSection q) = q :=
  rfl

/-- The matrix of the section in terms of any representatives of the first two coordinates. -/
theorem snd_twistSection {q : FlatTorus 3} (hq : q ∉ twistCircle) {x y : ℝ}
    (hx : (x : AddCircle (1 : ℝ)) = q 0) (hy : (y : AddCircle (1 : ℝ)) = q 1) :
    (twistSection q : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 =
      phase x y * complexify (twistFrame x y) := by
  obtain ⟨m, hm⟩ := exists_eq_add_intCast ((coe_coordLift 0 0 q).trans hx.symm)
  obtain ⟨n, hn⟩ := exists_eq_add_intCast ((coe_coordLift 0 1 q).trans hy.symm)
  change phase (coordLift 0 0 q) (coordLift 0 1 q) *
    complexify (twistFrame (coordLift 0 0 q) (coordLift 0 1 q)) = _
  rw [hm, phase_mul_twistFrame_add_intCast_left hq hx (coe_coordLift 0 1 q), hn,
    phase_mul_twistFrame_add_intCast_right hq hx hy]

/-- The circle is closed. -/
theorem isClosed_twistCircle : IsClosed twistCircle :=
  (isClosed_singleton.preimage (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 0)).inter
    (isClosed_singleton.preimage (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 1))

/-- The frame is continuous where the angle of the section is defined. -/
theorem continuousAt_twistFrame {x y : ℝ} (h : twistArg x y ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => twistFrame p.1 p.2) (x, y) := by
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  exact (ContinuousAt.comp (f := fun p : ℝ × ℝ => twistArg p.1 p.2) (x := (x, y))
    (continuousOn_clutchingMap.continuousAt (isOpen_ne.mem_nhds h))
    continuous_twistArg.continuousAt).mul (continuous_secondTurn.comp continuous_snd).continuousAt

/-- The section is continuous off the circle. -/
theorem continuousOn_twistSection : ContinuousOn twistSection twistCircleᶜ := by
  refine fun q hq => ContinuousAt.continuousWithinAt
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_)
  have hx : ContinuousAt (coordLift (coordLift 0 0 q - 1 / 2) 0) q := continuousAt_coordLift (by
    rw [← coe_coordLift 0 0 q]; exact coe_ne_coe_sub_half _)
  have hy : ContinuousAt (coordLift (coordLift 0 1 q - 1 / 2) 1) q := continuousAt_coordLift (by
    rw [← coe_coordLift 0 1 q]; exact coe_ne_coe_sub_half _)
  have hg := continuous_complexify.continuousAt.comp (ContinuousAt.comp
    (f := fun q => (coordLift _ 0 q, coordLift _ 1 q)) (continuousAt_twistFrame
      (twistArg_ne_zero hq (coe_coordLift _ 0 q) (coe_coordLift _ 1 q))) (hx.prodMk hy))
  refine (continuousAt_id.prodMk (continuousAt_phase_mul hx hy hg)).congr ?_
  filter_upwards [isClosed_twistCircle.isOpen_compl.mem_nhds hq] with q' hq'
  exact Prod.ext rfl (snd_twistSection hq' (coe_coordLift _ 0 q') (coe_coordLift _ 1 q')).symm

/-- The representative in `[0, 1)` of a coordinate is the only representative there. -/
theorem coordLift_eq {q : FlatTorus 3} {i : Fin 3} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (h : (x : AddCircle (1 : ℝ)) = q i) : coordLift 0 i q = x := by
  rw [coordLift, ← h, AddCircle.equivIco_coe_eq (by simpa using hx)]

/-- A coordinate is not zero exactly when its representative in `[0, 1)` is positive. -/
theorem ne_zero_iff_coordLift_mem {q : FlatTorus 3} {i : Fin 3} :
    q i ≠ ((0 : ℝ) : AddCircle (1 : ℝ)) ↔ coordLift 0 i q ∈ Ioo (0 : ℝ) 1 := by
  have h0 : coordLift 0 i q ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 (q i)).2
  rw [zero_add] at h0
  refine ⟨fun h => ⟨h0.1.lt_of_ne fun h1 => h ?_, h0.2⟩, fun h h1 => h.1.ne' ?_⟩
  · rw [← coe_coordLift 0 i q, ← h1]
  · exact coordLift_eq (by simp) h1.symm

/-- The first two coordinates of the point with a given normal coordinate. -/
def twistCoord : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (1 / 2 - z.re / 8, 1 / 2 - (z.im - z.re) / 8)
  invFun p := ⟨8 * (1 / 2 - p.1), 8 * (1 - p.1 - p.2)⟩
  left_inv z := Complex.ext (by ring) (by ring)
  right_inv p := Prod.ext (by ring) (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun p : ℝ × ℝ => (8 * (1 / 2 - p.1), 8 * (1 - p.1 - p.2))) (by fun_prop)

/-- The formula for the first two coordinates. -/
theorem twistCoord_apply (z : ℂ) :
    twistCoord z = (1 / 2 - z.re / 8, 1 / 2 - (z.im - z.re) / 8) :=
  rfl

/-- At a point with the normal coordinate `z` the angle of the section is the argument of `z`. -/
theorem clutchingMap_twistArg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    clutchingMap (twistArg (twistCoord z).1 (twistCoord z).2) = clutchingMap z := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have hp := Real.pi_pos
  have h : twistArg (twistCoord z).1 (twistCoord z).2 = ((π / 8 : ℝ) : ℂ) * z := by
    rw [twistCoord_apply]
    refine Complex.ext ?_ ?_
    · rw [twistArg, show π * (1 / 2 - z.re / 8) = π / 2 - π / 8 * z.re by ring,
        Real.cos_pi_div_two_sub, Real.arcsin_sin (by nlinarith) (by nlinarith)]
      simp
    · rw [twistArg, show π * (1 / 2 - z.re / 8 + (1 / 2 - (z.im - z.re) / 8)) = π - π / 8 * z.im by
        ring, Real.sin_pi_sub, Real.arcsin_sin (by nlinarith) (by nlinarith)]
      simp
  simp only [h, clutchingMap, Complex.arg_real_mul _ (show 0 < π / 8 by positivity)]

/-- The point of the torus with the normal coordinate `z` and the third coordinate `t`. -/
def twistPoint (t : AddCircle (1 : ℝ)) (z : ℂ) : FlatTorus 3 :=
  ![((twistCoord z).1 : AddCircle (1 : ℝ)), ((twistCoord z).2 : AddCircle (1 : ℝ)), t]

/-- The point depends continuously on its coordinates. -/
theorem continuous_twistPoint :
    Continuous fun p : AddCircle (1 : ℝ) × ℂ => twistPoint p.1 p.2 := by
  have hc : Continuous fun p : AddCircle (1 : ℝ) × ℂ => twistCoord p.2 :=
    twistCoord.continuous.comp continuous_snd
  refine continuous_pi (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) fun i => ?_
  fin_cases i
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_fst.comp hc)
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_snd.comp hc)
  · exact continuous_fst

/-- The points with normal coordinate zero form the circle. -/
theorem twistPoint_zero_mem (t : AddCircle (1 : ℝ)) : twistPoint t 0 ∈ twistCircle := by
  constructor <;> simp [twistPoint, twistCoord]

/-- A point of the circle is determined by its third coordinate. -/
theorem twistPoint_zero_eq (q : twistCircle) : twistPoint (q.1 2) 0 = q := by
  funext i
  fin_cases i
  · exact (twistPoint_zero_mem (q.1 2)).1.trans q.2.1.symm
  · exact (twistPoint_zero_mem (q.1 2)).2.trans q.2.2.symm
  · rfl

/-- The product of the circle with the plane in the torus. -/
def twistChart : OpenPartialHomeomorph (twistCircle × ℂ) (FlatTorus 3) where
  toFun p := twistPoint (p.1.1 2) p.2
  invFun q := (⟨twistPoint (q 2) 0, twistPoint_zero_mem _⟩,
    twistCoord.symm (coordLift 0 0 q, coordLift 0 1 q))
  source := univ ×ˢ (twistCoord ⁻¹' Ioo 0 1 ×ˢ Ioo 0 1)
  target := cutComplement 0 0
  map_source' := by
    rintro p ⟨-, h1, h2⟩
    exact ⟨ne_zero_iff_coordLift_mem.2 (by rwa [coordLift_eq (Ioo_subset_Ico_self h1) rfl]),
      ne_zero_iff_coordLift_mem.2 (by rwa [coordLift_eq (Ioo_subset_Ico_self h2) rfl])⟩
  map_target' := by
    rintro q ⟨h1, h2⟩
    exact ⟨mem_univ _, by simpa only [mem_preimage, Homeomorph.apply_symm_apply] using
      ⟨ne_zero_iff_coordLift_mem.1 h1, ne_zero_iff_coordLift_mem.1 h2⟩⟩
  left_inv' := by
    rintro ⟨q, z⟩ ⟨-, h1, h2⟩
    refine Prod.ext (Subtype.ext (twistPoint_zero_eq q)) ?_
    rw [coordLift_eq (Ioo_subset_Ico_self h1) rfl, coordLift_eq (Ioo_subset_Ico_self h2) rfl]
    exact twistCoord.symm_apply_apply z
  right_inv' := by
    rintro q -
    funext i
    fin_cases i
    · exact (congrArg (fun p : ℝ × ℝ => (p.1 : AddCircle (1 : ℝ)))
        (twistCoord.apply_symm_apply _)).trans (coe_coordLift 0 0 q)
    · exact (congrArg (fun p : ℝ × ℝ => (p.2 : AddCircle (1 : ℝ)))
        (twistCoord.apply_symm_apply _)).trans (coe_coordLift 0 1 q)
    · rfl
  open_source := isOpen_univ.prod ((isOpen_Ioo.prod isOpen_Ioo).preimage twistCoord.continuous)
  open_target := isOpen_cutComplement 0 0
  continuousOn_toFun := by
    have h : Continuous fun q : FlatTorus 3 => q 2 :=
      continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 2
    exact (continuous_twistPoint.comp ((h.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk continuous_snd)).continuousOn
  continuousOn_invFun := by
    have h : Continuous fun q : FlatTorus 3 =>
        (⟨twistPoint (q 2) 0, twistPoint_zero_mem _⟩ : twistCircle) :=
      (continuous_twistPoint.comp ((continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ))
        2).prodMk continuous_const)).subtype_mk _
    refine h.continuousOn.prodMk (twistCoord.symm.continuous.comp_continuousOn fun q hq => ?_)
    exact ((continuousAt_coordLift hq.1).prodMk (continuousAt_coordLift hq.2)).continuousWithinAt

/-- The points of the circle have the normal coordinate zero. -/
theorem twistChart_mem_iff {p : twistCircle × ℂ} (hp : p ∈ twistChart.source) :
    twistChart p ∈ twistCircle ↔ p.2 = 0 := by
  refine ⟨fun h => twistCoord.injective (Prod.ext ?_ ?_), fun h => ?_⟩
  · rw [← coordLift_eq (q := twistChart p) (i := 0) (Ioo_subset_Ico_self hp.2.1) rfl,
      coordLift_eq (by norm_num) h.1.symm]
    simp [twistCoord_apply]
  · rw [← coordLift_eq (q := twistChart p) (i := 1) (Ioo_subset_Ico_self hp.2.2) rfl,
      coordLift_eq (by norm_num) h.2.symm]
    simp [twistCoord_apply]
  · change twistPoint (p.1.1 2) p.2 ∈ _
    rw [h]
    exact twistPoint_zero_mem _

/-- The chart contains the closed unit discs. -/
theorem mem_twistChart_source (t : twistCircle) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (t, z) ∈ twistChart.source := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [twistCoord_apply] <;> linarith

/-- The section does not extend over the discs of the chart. -/
theorem not_exists_section_twistChart (t : twistCircle) :
    ¬ ∃ s : ℂ → Total, ContinuousOn s (closedBall 0 1) ∧
      (∀ z, ‖z‖ ≤ 1 → proj (s z) = twistChart (t, z)) ∧
      ∀ z, ‖z‖ = 1 → s z = twistSection (twistChart (t, z)) := by
  rintro ⟨s, hs, hp, h1⟩
  let τ : ℂ → Total := fun z => ⟨(twistPoint (t.1 2) z, phase (twistCoord z).1 (twistCoord z).2 *
    complexify 1), (twistCoord z).1, (twistCoord z).2, 1, rfl, rfl, rfl⟩
  refine not_exists_section_of_eq_clutchingMap_smul bundle (τ := τ)
    (f := fun z => op (secondTurn (twistCoord z).2)⁻¹ • s z) ?_ (fun z hz => ?_)
    ⟨fun z => op (secondTurn (twistCoord z).2)⁻¹ • s z, ?_, fun z hz => ?_, fun z _ => rfl⟩
  · refine (Continuous.subtype_mk (Continuous.prodMk (continuous_twistPoint.comp
      (continuous_const.prodMk continuous_id)) ?_) _).continuousOn
    exact (continuous_phase.comp twistCoord.continuous).matrix_mul continuous_const
  · have hq : twistChart (t, z) ∉ twistCircle := fun h => by
      rw [twistChart_mem_iff (mem_twistChart_source t hz.le)] at h
      simp [show z = 0 from h] at hz
    refine Subtype.ext (Prod.ext (hp z hz.le) ?_)
    have h2 := snd_twistSection hq (x := (twistCoord z).1) (y := (twistCoord z).2) rfl rfl
    rw [twistFrame, clutchingMap_twistArg hz.le] at h2
    change (s z).1.2 * complexify _ = phase _ _ * complexify 1 * complexify (clutchingMap z)
    rw [h1 z hz, h2, Matrix.mul_assoc, ← complexify_mul, MulOpposite.unop_op, mul_inv_cancel_right,
      complexify_one, Matrix.mul_one]
  · have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
    have := continuousSMul
    exact ((continuous_op.comp (continuous_secondTurn.comp
      (continuous_snd.comp twistCoord.continuous)).inv).continuousOn).smul hs
  · exact hp z hz

end InstantonFloer.TorusBundle
