/-
The area of the polygon of the relator of a surface group in the upper half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.SurfaceGroup
import Canon.QuantumRep.SUn.Teichmuller
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The area of the relator polygon

A homomorphism from the extended surface group to `SL(2, ℝ)` gives a polygon in the upper half-plane
with the prefixes of the relator as corners.  Where the central generator goes to the identity its
area is a multiple of `2π`, so it does not depend on the base point.  Isometries keep it and
reflections negate it.

## Main results

* `FurtherTheory.Faithful.Marking.relatorArea_eq_of_point`
* `FurtherTheory.Faithful.Marking.relatorArea_conj`
* `FurtherTheory.Faithful.Marking.relatorArea_reflect`
-/

open FlatConnection QuantumRep.SUn Surface.PunctureMarking UpperHalfPlane
open scoped MatrixGroups ComplexConjugate Real

noncomputable section

namespace FurtherTheory.Faithful.Marking

variable {g : ℕ}

/-! ### The integral of `dx / y` along a geodesic -/

/-- Along a vertical geodesic the integral of `dx / y` vanishes. -/
theorem geodesicAreaIntegral_of_re_eq {z w : ℍ} (h : w.re = z.re) :
    geodesicAreaIntegral z w = 0 := by
  simp [geodesicAreaIntegral, h]

/-- Run backwards, a side has the opposite integral. -/
theorem geodesicAreaIntegral_swap (z w : ℍ) :
    geodesicAreaIntegral w z = -geodesicAreaIntegral z w := by
  rw [geodesicAreaIntegral, geodesicAreaIntegral, ← neg_sub w.re, add_comm w.im, neg_div,
    Real.arctan_neg, mul_neg]

/-- Orientation-reversing reflection negates the integral. -/
theorem geodesicAreaIntegral_reflect (z w : ℍ) :
    geodesicAreaIntegral (UpperHalfPlane.J • z) (UpperHalfPlane.J • w) =
      -geodesicAreaIntegral z w := by
  have hre : ∀ u : ℍ, (UpperHalfPlane.J • u).re = -u.re ∧ (UpperHalfPlane.J • u).im = u.im :=
    fun u => by simp [← coe_re, ← coe_im, coe_J_smul]
  simp only [geodesicAreaIntegral, (hre z).1, (hre z).2, (hre w).1, (hre w).2]
  rw [show -w.re - -z.re = -(w.re - z.re) by ring, neg_div, Real.arctan_neg, mul_neg]

/-- The integral depends continuously on both ends. -/
theorem continuous_geodesicAreaIntegral {X : Type*} [TopologicalSpace X] {f f' : X → ℍ}
    (hf : Continuous f) (hf' : Continuous f') :
    Continuous fun x => geodesicAreaIntegral (f x) (f' x) := by
  refine continuous_const.mul (Real.continuous_arctan.comp (Continuous.div ?_ ?_ fun x => ?_))
  · exact (continuous_re.comp hf').sub (continuous_re.comp hf)
  · exact (continuous_im.comp hf).add (continuous_im.comp hf')
  · exact (add_pos (f x).im_pos (f' x).im_pos).ne'

/-- Modulo `2π`, twice the argument of the automorphy factor measures the failure of the
integral to be invariant. -/
theorem geodesicAreaIntegral_smul_angle (a : SL(2, ℝ)) (z w : ℍ) :
    (geodesicAreaIntegral (a • z) (a • w) : Real.Angle) = geodesicAreaIntegral z w +
      (2 * (automorphyFactor a w).arg : ℝ) - (2 * (automorphyFactor a z).arg : ℝ) := by
  have hexp : ∀ z w : ℍ, (geodesicAreaIntegral z w : Real.Angle) =
      -((2 : ℕ) • ((-Complex.I * ((w : ℂ) - conj (z : ℂ))).arg : Real.Angle)) := by
    intro z w
    set u := -Complex.I * ((w : ℂ) - conj (z : ℂ)) with hu
    have h1 : u.re = z.im + w.im := by simp [hu]; ring
    have h2 : u.im = -(w.re - z.re) := by simp [hu]
    have h3 : u.arg = -Real.arctan ((w.re - z.re) / (z.im + w.im)) := by
      rw [← Real.arctan_neg, ← neg_div, ← h1, ← h2, ← Complex.tan_arg, Real.arctan_tan]
      · exact (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
          (Or.inl (h1 ▸ add_pos z.im_pos w.im_pos)))).1
      · exact (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
          (Or.inl (h1 ▸ add_pos z.im_pos w.im_pos)))).2
    rw [h3, geodesicAreaIntegral, Real.Angle.coe_neg, smul_neg, two_nsmul, ← Real.Angle.coe_add,
      two_mul]
    simp
  have hJ : ∀ u : ℍ, automorphyFactor a u ≠ 0 := fun u => by
    simpa [automorphyFactor, denom] using denom_ne_zero (Matrix.SpecialLinearGroup.toGL a) u
  have hdet : (a.1 0 0 : ℂ) * a.1 1 1 - (a.1 0 1 : ℂ) * a.1 1 0 = 1 := by
    exact_mod_cast (Matrix.det_fin_two a.1).symm.trans a.2
  have hu : -Complex.I * ((w : ℂ) - conj (z : ℂ)) ≠ 0 := by
    refine mul_ne_zero (by simp) (sub_ne_zero.2 fun h => ?_)
    have := congrArg Complex.im h
    simp at this
    linarith [z.im_pos, w.im_pos]
  have key : -Complex.I * (((a • w : ℍ) : ℂ) - conj ((a • z : ℍ) : ℂ)) =
      -Complex.I * ((w : ℂ) - conj (z : ℂ)) /
        (automorphyFactor a w * conj (automorphyFactor a z)) := by
    have aux : ∀ A B C D W Z : ℂ, C * W + D ≠ 0 → C * Z + D ≠ 0 → A * D - B * C = 1 →
        -Complex.I * ((A * W + B) / (C * W + D) - (A * Z + B) / (C * Z + D)) =
          -Complex.I * (W - Z) / ((C * W + D) * (C * Z + D)) := by
      intro A B C D W Z h1 h2 h3
      rw [div_sub_div _ _ h1 h2, mul_div_assoc]
      congr 2
      linear_combination (W - Z) * h3
    have h1 := hJ w
    have h2 : conj (automorphyFactor a z) ≠ 0 := (map_ne_zero _).2 (hJ z)
    simp only [automorphyFactor, map_add, map_mul, Complex.conj_ofReal] at h1 h2
    simp only [coe_specialLinearGroup_apply, automorphyFactor, map_div₀, map_add, map_mul,
      Complex.conj_ofReal, Algebra.algebraMap_self, RingHom.id_apply]
    exact aux _ _ _ _ _ _ h1 h2 hdet
  rw [hexp, hexp, key, Complex.arg_div_coe_angle hu (mul_ne_zero (hJ w) ((map_ne_zero _).2 (hJ z))),
    Complex.arg_mul_coe_angle (hJ w) ((map_ne_zero _).2 (hJ z)), Complex.arg_conj_coe_angle,
    two_mul, two_mul, Real.Angle.coe_add, Real.Angle.coe_add]
  simp only [two_nsmul]
  abel

/-- A continuous angle that is `0` modulo `2π` and vanishes somewhere on a connected space
vanishes everywhere. -/
theorem eq_zero_of_angle_eq_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℝ}
    (hf : Continuous f) (h : ∀ x, (f x : Real.Angle) = 0) {x₀ : X} (h₀ : f x₀ = 0) (x : X) :
    f x = 0 := by
  by_contra hx
  have hne : ∀ y, f y ≠ π ∧ f y ≠ -π := fun y => by
    obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.1 (h y)
    rw [zsmul_eq_mul] at hm
    constructor <;> intro e <;> rw [e] at hm
    · have : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have := Int.cast_injective this
      omega
    · have : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
        push_cast
        exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have := Int.cast_injective this
      omega
  obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.1 (h x)
  rw [zsmul_eq_mul] at hm
  rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    obtain ⟨y, hy⟩ := intermediate_value_univ x x₀ hf
      (show (-π) ∈ Set.Icc (f x) (f x₀) from
        ⟨by nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    exact (hne y).2 hy
  · exact hx (by rw [← hm, hm0]; simp)
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    obtain ⟨y, hy⟩ := intermediate_value_univ x₀ x hf
      (show π ∈ Set.Icc (f x₀) (f x) from
        ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
    exact (hne y).1 hy

/-- The argument of the automorphy factor is continuous on the upper half-plane. -/
theorem continuous_arg_automorphyFactor (a : SL(2, ℝ)) :
    Continuous fun z : ℍ => (automorphyFactor a z).arg := by
  rcases eq_or_ne (a.1 1 0) 0 with hc | hc
  · simp only [automorphyFactor, hc, Complex.ofReal_zero, zero_mul, zero_add]
    exact continuous_const
  · refine continuous_iff_continuousAt.2 fun z => (Complex.continuousAt_arg ?_).comp
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).continuousAt
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    simp [automorphyFactor, hc, z.im_pos.ne']

/-- An orientation-preserving isometry changes the integral by an exact difference. -/
theorem geodesicAreaIntegral_smul (a : SL(2, ℝ)) (z w : ℍ) :
    geodesicAreaIntegral (a • z) (a • w) = geodesicAreaIntegral z w +
      2 * (automorphyFactor a w).arg - 2 * (automorphyFactor a z).arg := by
  have hsmul : Continuous fun u : ℍ => a • u := continuous_const_smul a
  have key := eq_zero_of_angle_eq_zero (x₀ := z) (f := fun u : ℍ =>
      geodesicAreaIntegral (a • z) (a • u) - (geodesicAreaIntegral z u +
        2 * (automorphyFactor a u).arg - 2 * (automorphyFactor a z).arg))
    ((continuous_geodesicAreaIntegral continuous_const hsmul).sub
      (((continuous_geodesicAreaIntegral continuous_const continuous_id).add
        (continuous_const.mul (continuous_arg_automorphyFactor a))).sub continuous_const))
    (fun u => by
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub, Real.Angle.coe_add,
        geodesicAreaIntegral_smul_angle, sub_self])
    (by simp [geodesicAreaIntegral]) w
  exact sub_eq_zero.1 key

/-! ### The area of the relator polygon -/

/-- The corner `j` is the translate by the product of the first `j` letters. -/
theorem relatorVertex_eq (h : SurfaceGroupExtension g →* SL(2, ℝ)) (p : ℍ) (j : ℕ) :
    relatorVertex h p j = (((surfaceWord g).map fun y =>
      cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹).take j).prod • p := by
  have e : (h.comp (PresentedGroup.mk (surfaceExtensionRels g))).comp (FreeGroup.map some) =
      FreeGroup.lift (markedGenerator h) :=
    FreeGroup.ext_hom _ _ fun x => by
      simp [markedGenerator, PresentedGroup.of]
  rw [relatorVertex, ← List.map_take, ← FreeGroup.lift_mk, ← e]
  rfl

/-- The product of all the letters of the relator is the value at the central generator. -/
theorem prod_relator (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    ((surfaceWord g).map fun y =>
      cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹).prod =
      h (SurfaceGroupExtension.centre g) := by
  rw [← FreeGroup.lift_mk, ← freeToExtension_word, ← MonoidHom.comp_apply]
  exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun x => by
    simp [markedGenerator, freeToExtension]) _

/-- The integral from `p` to `l • p`, corrected by twice the argument of the automorphy factor
of `l`. -/
def correctedSide (p : ℍ) (l : SL(2, ℝ)) : Real.Angle :=
  (geodesicAreaIntegral p (l • p) - 2 * (automorphyFactor l p).arg : ℝ)

/-- The automorphy factor of a product. -/
theorem automorphyFactor_mul (a b : SL(2, ℝ)) (p : ℍ) :
    automorphyFactor (a * b) p =
      automorphyFactor a (b • p : ℍ) * automorphyFactor b p := by
  have hb : automorphyFactor b p ≠ 0 := by
    simpa [automorphyFactor, denom] using denom_ne_zero (Matrix.SpecialLinearGroup.toGL b) p
  simp only [automorphyFactor] at hb ⊢
  simp [coe_specialLinearGroup_apply, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- The argument of the automorphy factor of a product, modulo `2π`. -/
theorem arg_automorphyFactor_mul (a b : SL(2, ℝ)) (p : ℍ) :
    ((2 * (automorphyFactor (a * b) p).arg : ℝ) : Real.Angle) =
      (2 * (automorphyFactor a (b • p : ℍ)).arg : ℝ) + (2 * (automorphyFactor b p).arg : ℝ) := by
  have hne : ∀ (c : SL(2, ℝ)) (u : ℍ), automorphyFactor c u ≠ 0 := fun c u => by
    simpa [automorphyFactor, denom] using denom_ne_zero (Matrix.SpecialLinearGroup.toGL c) u
  rw [two_mul, two_mul, two_mul, Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_add,
    automorphyFactor_mul, Complex.arg_mul_coe_angle (hne a _) (hne b p)]
  abel

/-- A letter and its inverse have opposite corrected sides. -/
theorem correctedSide_inv (p : ℍ) (l : SL(2, ℝ)) :
    correctedSide p l⁻¹ = -correctedSide p l := by
  have h1 := arg_automorphyFactor_mul l l⁻¹ p
  rw [mul_inv_cancel] at h1
  have h0 : automorphyFactor 1 p = 1 := by simp [automorphyFactor]
  rw [h0, Complex.arg_one, mul_zero, Real.Angle.coe_zero] at h1
  have h2 := geodesicAreaIntegral_smul l p (l⁻¹ • p)
  rw [smul_inv_smul, geodesicAreaIntegral_swap p (l • p)] at h2
  have h3 := congrArg (fun t : ℝ => (t : Real.Angle)) h2
  simp only [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_neg] at h3
  rw [eq_neg_of_add_eq_zero_left h1.symm] at h3
  simp only [correctedSide, Real.Angle.coe_sub]
  rw [neg_sub, sub_eq_iff_eq_add, ← sub_eq_zero]
  rw [← sub_eq_zero] at h3
  rw [← neg_eq_zero, ← h3]
  abel

/-- Modulo `2π` a polygon of translates is the sum of the corrected sides of its letters and
the argument of the product. -/
theorem sum_geodesicAreaIntegral (p : ℍ) (L : List SL(2, ℝ)) :
    ((∑ j ∈ Finset.range L.length, geodesicAreaIntegral ((L.take j).prod • p)
        ((L.take (j + 1)).prod • p) : ℝ) : Real.Angle) =
      (L.map (correctedSide p)).sum + (2 * (automorphyFactor L.prod p).arg : ℝ) := by
  induction L using List.reverseRecOn with
  | nil => simp [automorphyFactor]
  | append_singleton L l ih =>
    have htake : ∀ j ≤ L.length, (L ++ [l]).take j = L.take j := fun j hj =>
      List.take_append_of_le_length hj
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ,
      Finset.sum_congr rfl (g := fun j => geodesicAreaIntegral ((L.take j).prod • p)
        ((L.take (j + 1)).prod • p)) fun j hj => by
          rw [htake j (Finset.mem_range.1 hj).le, htake (j + 1) (Finset.mem_range.1 hj)],
      htake _ le_rfl, List.take_length, List.take_of_length_le (by simp), List.prod_append,
      List.prod_singleton, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Real.Angle.coe_add, ih, mul_smul,
      geodesicAreaIntegral_smul_angle, arg_automorphyFactor_mul, correctedSide, Real.Angle.coe_sub]
    abel

/-- The area is a multiple of `2π` when the relation holds. -/
theorem relatorArea_angle {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (p : ℍ) :
    (relatorArea h p : Real.Angle) = 0 := by
  have hl := sum_geodesicAreaIntegral p ((surfaceWord g).map fun y =>
    cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹)
  rw [List.length_map, prod_relator, hc, List.map_map] at hl
  simp only [← relatorVertex_eq] at hl
  rw [← relatorArea] at hl
  have hsum : ∀ L : List (Fin g), ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map
        (correctedSide p ∘ fun y : (Fin g × Fin 2) × Bool =>
          cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹)).sum = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, add_zero]
      simp [correctedSide_inv]
  rw [hl, surfaceWord, hsum]
  simp [automorphyFactor]

/-- The area does not depend on the base point. -/
theorem relatorArea_eq_of_point {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (p q : ℍ) :
    relatorArea h q = relatorArea h p := by
  have hcont : Continuous fun u : ℍ => relatorArea h u :=
    continuous_finsetSum _ fun j _ =>
      continuous_geodesicAreaIntegral (continuous_const_smul _) (continuous_const_smul _)
  have key := eq_zero_of_angle_eq_zero (x₀ := p) (f := fun u => relatorArea h u - relatorArea h p)
    (hcont.sub continuous_const)
    (fun u => by rw [Real.Angle.coe_sub, relatorArea_angle hc, relatorArea_angle hc, sub_zero])
    (sub_self _) q
  exact sub_eq_zero.1 key

/-- The polygon begins and ends at the base point. -/
theorem relatorVertex_zero_length {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (p : ℍ) :
    relatorVertex h p 0 = p ∧ relatorVertex h p (surfaceWord g).length = p := by
  constructor
  · simp [relatorVertex_eq]
  · rw [relatorVertex_eq, List.take_of_length_le (by simp), prod_relator, hc, one_smul]

/-- An orientation-preserving isometry that carries one action to another keeps the
area. -/
theorem relatorArea_conj {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (a : SL(2, ℝ))
    (e : ∀ y (p : ℍ), h' y • a • p = a • h y • p) (p : ℍ) :
    relatorArea h' (a • p) = relatorArea h p := by
  have hv : ∀ j, relatorVertex h' (a • p) j = a • relatorVertex h p j := fun j => e _ p
  simp only [relatorArea, hv, geodesicAreaIntegral_smul, add_sub_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub
    fun j => 2 * (automorphyFactor a (relatorVertex h p j : ℍ)).arg]
  simp [relatorVertex_zero_length hc p]

/-- The reflection `z ↦ -z̄` negates the area. -/
theorem relatorArea_reflect {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (e : ∀ y (p : ℍ), h' y • UpperHalfPlane.J • p = UpperHalfPlane.J • h y • p) (p : ℍ) :
    relatorArea h' (UpperHalfPlane.J • p) = -relatorArea h p := by
  have hv : ∀ j, relatorVertex h' (UpperHalfPlane.J • p) j =
      UpperHalfPlane.J • relatorVertex h p j := fun j => e _ p
  simp only [relatorArea, hv, geodesicAreaIntegral_reflect, Finset.sum_neg_distrib]

end FurtherTheory.Faithful.Marking

end
