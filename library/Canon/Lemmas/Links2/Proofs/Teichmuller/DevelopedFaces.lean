import Canon.Lemmas.Links2.Proofs.Teichmuller.StandardFace
import Canon.Lemmas.Links2.ShearedTriangles
import Canon.Lemmas.Teichmuller.DevelopedFaces
import Canon.Lemmas.Teichmuller.SquareShear
import Canon.Published2.ShearedTriangles

/-!
# Developing maps glued from developed faces

The proofs on the shear parameters of a hyperbolic surface develop the faces of an ideal
triangulation one by one, together with an isometry into normal position for every side of a face,
and glue the developed faces. The official notion speaks of the glued map alone.

## Main statements

* `Published2.Links.Teichmuller.isDevelopedFamily_iff`: such a family is an official development
  with chosen isometries into normal position.
* `Published2.Links.Teichmuller.isShearDevelopment_iff`: the glued maps of the proofs are the
  official developments.
-/

open UpperHalfPlane Topology Surface Set Teichmuller Published2.ShearedTriangles
open scoped MatrixGroups

namespace Published2.Links.Teichmuller

variable {F E : Type*} {side : F → Fin 3 → E} {face : F → idealTriangle → ℍ}
  {nrm : F → Fin 3 → SL(2, ℝ)} {x : E → ℝ}

/-- The map glued from the developed faces of the proofs is an official development. -/
theorem isShearDevelopment_dev (h : IsDevelopedFamily side face nrm x) (hs : SideLeTwo side) :
    IsShearDevelopment side x h.dev where
  continuous := h.continuous_dev
  injOn := h.exists_injOn_dev hs
  exists_isStandardFace p k := ⟨nrm p k, h.isStandardFace_dev p k⟩
  range_eq p q k l hpq hs g hg := by
    rw [← h.range_dev_adjacent hpq hs]
    exact congrArg range (funext fun y => hg.smul_eq_smul (h.isStandardFace_dev p k) _)

/-- An isometry that moves the standard ideal triangle to its neighbour and keeps the common side is
determined by the shear parameter. -/
theorem smul_coe_of_range_eq {c : idealTriangle → ℍ} {k : Fin 3} (hc : Continuous c)
    (h : IsStandardFace c k) {A : SL(2, ℝ)} {t : ℝ} (ht : 0 < t)
    (hr : range (fun y => A • c y) = shearedTriangle t)
    (hA : ∀ y : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (A • c y).re = 0) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = -(t : ℂ) / z := by
  have key (v : ℝ) (hv : 0 < v) : A 0 1 * A 1 1 + A 0 0 * A 1 0 * v ^ 2 = 0 := by
    obtain ⟨τ, hτ⟩ := h.exists_sidePoint_eq hc (re_eq_zero_of_isStandardFace hc h) hv
    have h1 := hA _ (sidePoint_add_two k τ)
    have h2 := sl2_denom_ne_zero A (c (sidePoint k τ))
    rw [← coe_re, sl2_smul_coe, hτ, Complex.div_re, ← add_div, div_eq_zero_iff] at h1
    rw [hτ, ← Complex.normSq_pos] at h2
    have h3 := h1.resolve_right h2.ne'
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at h3
    linear_combination h3
  have hdet := sl2_det A
  have k1 := key 1 one_pos
  have k2 := key 2 two_pos
  have h00 : A 0 0 = 0 := by
    by_contra h00
    have h10 : A 1 0 = 0 := (mul_eq_zero.1 (by linarith : A 0 0 * A 1 0 = 0)).resolve_left h00
    rw [h10, mul_zero, sub_zero] at hdet
    have h11 : A 1 1 ≠ 0 := fun h11 => by simp [h11] at hdet
    have h01 : A 0 1 = 0 := by
      rw [h10, mul_zero, zero_mul, add_zero, mul_eq_zero] at k1
      exact k1.resolve_right h11
    let p : ℍ := ⟨⟨-1 / 2, 1⟩, one_pos⟩
    obtain ⟨y, hy⟩ : p ∈ range c := by
      rw [h.2.1]
      refine ⟨?_, ?_, ?_⟩ <;> norm_num [p, UpperHalfPlane.re, Complex.normSq_mk]
    have e : ((A • p : ℍ) : ℂ) = ((A 0 0 ^ 2 : ℝ) : ℂ) * p := by
      have hdet' : ((A 0 0 : ℝ) : ℂ) * ((A 1 1 : ℝ) : ℂ) = 1 := by exact_mod_cast hdet
      have h11' : ((A 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h11
      rw [sl2_smul_coe, h10, h01, Complex.ofReal_zero, zero_mul, zero_add, add_zero,
        div_eq_iff h11']
      push_cast
      linear_combination (-((A 0 0 : ℝ) : ℂ) * p) * hdet'
    have h1 : 0 ≤ (A • p).re := ((mem_shearedTriangle_iff ht).1 (hr ▸ ⟨y, congrArg (A • ·) hy⟩)).1
    rw [← coe_re, e, Complex.re_ofReal_mul] at h1
    have h2 : (p : ℂ).re = -1 / 2 := rfl
    have h3 : 0 < A 0 0 ^ 2 := by positivity
    rw [h2] at h1
    linarith
  have h11 : A 1 1 = 0 := by
    rw [h00, zero_mul, zero_sub] at hdet
    rw [h00, zero_mul, zero_mul, add_zero, mul_eq_zero] at k1
    exact k1.resolve_left fun h01 => by simp [h01] at hdet
  have h01 : 0 < A 0 1 ^ 2 := by
    refine pow_two_pos_of_ne_zero fun h01 => ?_
    simp [h00, h01] at hdet
  have hA' (z : ℍ) : A • z = shearInversion (A 0 1 ^ 2) • z := UpperHalfPlane.ext <|
    (sl2_smul_coe_of_antidiag A h00 h11 z).trans (shearInversion_smul_coe h01 z).symm
  have ht' : A 0 1 ^ 2 = t := by
    refine shearedTriangle_injective h01 ht ((range_shearInversion_smul h01 h.2.1).symm.trans ?_)
    rw [← hr]
    simp only [hA']
  rw [sl2_smul_coe_of_antidiag A h00 h11, ht']

/-- **Families of developed faces.** Let no edge be a side of three triangles. The maps `face p` of
the triangles and the isometries `nrm p k` form a family of developed faces with the shear
parameters `x` in the sense of the proofs if and only if the maps are the restrictions of an
official development with these parameters and each isometry puts the triangle in normal position.
-/
theorem isDevelopedFamily_iff (hs : SideLeTwo side) : IsDevelopedFamily side face nrm x ↔
    (∀ p k, IsStandardFace (fun y => nrm p k • face p y) k) ∧ ∃ dev,
      IsShearDevelopment side x dev ∧ ∀ p y, dev (IdealRealization.mk side p y) = face p y := by
  refine ⟨fun h => ⟨h.standard, h.dev, isShearDevelopment_dev h hs, h.dev_mk⟩, ?_⟩
  rintro ⟨hst, dev, h, hdev⟩
  obtain rfl : (fun p y => dev (IdealRealization.mk side p y)) = face :=
    funext fun p => funext fun y => hdev p y
  have hc (p) : Continuous fun y => dev (IdealRealization.mk side p y) :=
    h.continuous.comp (IdealRealization.continuous_mk side p)
  have hc' (p k) : Continuous fun y => nrm p k • dev (IdealRealization.mk side p y) :=
    (continuous_const_smul _).comp (hc p)
  have hre (p k) := re_eq_zero_of_isStandardFace (hc' p k) (hst p k)
  refine ⟨hc, hst, fun p k y hy => ((hst p k).re_eq_zero_iff (hc' p k) (hre p k) y).1 hy,
    fun p k q l hpq hsd => ?_,
    fun p q hpq => congrArg dev (IdealRealization.mk_eq_mk_of_glued hpq)⟩
  have hr := h.range_eq p q k l hpq hsd _ (hst p k)
  have ht := pos_of_range_eq_shearedTriangle hr IdealRealization.centre
  refine ⟨ht, fun z => ?_⟩
  have hA (z : ℍ) : (nrm p k * (nrm q l)⁻¹) • nrm q l • z = nrm p k • z := by
    rw [mul_smul, inv_smul_smul]
  rw [← hA]
  refine smul_coe_of_range_eq (hc' q l) (hst q l) ht (by simpa only [hA] using hr)
    (fun y hy => ?_) _
  rw [hA]
  obtain ⟨τ, -, rfl⟩ := exists_eq_sidePoint hy
  have e : IdealRealization.mk side q (Teichmuller.sidePoint l τ) =
      IdealRealization.mk side p (Teichmuller.sidePoint k (flipParam τ)) :=
    IdealRealization.mk_eq_mk_of_glued ⟨l, k, hpq.symm, hsd.symm, hy,
      Teichmuller.sidePoint_add_two k _,
      (sideAt_self k _).trans ((sub_sub_cancel _ _).trans (sideAt_add_one l _).symm),
      (sideAt_add_one k _).trans (sideAt_self l _).symm⟩
  rw [e]
  exact hre p k _ (Teichmuller.sidePoint_add_two k _)

/-- **Glued maps.** The official developments with the shear parameters `x` are the maps that the
proofs glue from families of developed faces with these parameters, for surfaces in which no edge is
a side of three triangles. -/
theorem isShearDevelopment_iff {dev : IdealRealization side → ℍ} : IsShearDevelopment side x dev ↔
    SideLeTwo side ∧ ∃ (face : F → idealTriangle → ℍ) (nrm : F → Fin 3 → SL(2, ℝ))
      (h : IsDevelopedFamily side face nrm x), h.dev = dev := by
  refine ⟨fun h => ?_, fun ⟨hs, face, nrm, h, hdev⟩ => hdev ▸ isShearDevelopment_dev h hs⟩
  have hs := sideLeTwo_of_range_eq h.exists_isStandardFace h.range_eq
  choose nrm hnrm using h.exists_isStandardFace
  refine ⟨hs, fun p y => dev (IdealRealization.mk side p y), nrm,
    (isDevelopedFamily_iff hs).2 ⟨hnrm, dev, h, fun _ _ => rfl⟩, funext fun a => ?_⟩
  obtain ⟨p, y, rfl⟩ := IdealRealization.exists_rep a
  rfl

end Published2.Links.Teichmuller
