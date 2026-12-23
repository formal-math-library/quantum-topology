/-
Seam curves of the once-punctured torus cut along its meridian.
-/
import Canon.Lemmas.FurtherTheory.TorusTwist.Longitudes
import Canon.Teichmuller.TwistCoordinate

/-!
# Seam curves of the once-punctured torus

The two circles at right angles to the meridian, at the angles `0` and `π`, cut the pair of pants
that is left of the torus into two hexagons.  A homeomorphism that keeps the meridian turns them
into seam curves that meet it at the same points, where now the first one does not run into the puncture.

## Main statements

* `FurtherTheory.isSeamSystem_image`: homeomorphisms carry seam systems to seam systems.
* `FurtherTheory.TorusTwist.isSeamSystem_longitudes`: the two circles.
* `FurtherTheory.TorusTwist.isSeamSystem_foldedSeams`: the curves past the puncture.
-/

open Set Topology Teichmuller Teichmuller.FurtherTheory

noncomputable section

namespace FurtherTheory

/-- Homeomorphisms carry seam systems to seam systems. -/
theorem isSeamSystem_image {S S' κ : Type*} [TopologicalSpace S] [TopologicalSpace S'] (h : S ≃ₜ S')
    {c : κ → C(Circle, S)} {c' : κ → C(Circle, S')} (hc : ∀ i, range (c' i) = h '' range (c i))
    {A : Set S} (hA : IsSeamSystem c A) : IsSeamSystem c' (h '' A) := by
  have hU : (⋃ i, range (c' i))ᶜ = h '' (⋃ i, range (c i))ᶜ := by
    rw [image_compl_eq h.bijective, image_iUnion]
    simp only [hc]
  refine ⟨h.isClosedMap _ hA.1, ?_, ?_⟩
  · rintro i _ ⟨⟨x, hx, rfl⟩, hxc⟩
    rw [hc, h.injective.mem_set_image] at hxc
    obtain ⟨φ, hφ, h0, h1, h2⟩ := hA.2.1 i x ⟨hx, hxc⟩
    refine ⟨h ∘ φ, h.isOpenEmbedding.comp hφ, congrArg h h0, ?_, ?_⟩
    · rw [preimage_comp, preimage_image_eq _ h.injective, h1]
    · rw [hc, preimage_comp, preimage_image_eq _ h.injective, h2]
  · intro y hy
    rw [hU] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨e, he⟩ := hA.2.2 x hx
    refine ⟨(e.trans (h.image _)).trans
      (Homeomorph.setCongr (h.image_connectedComponentIn hx)), fun z => ?_⟩
    rw [← he]
    exact h.injective.mem_set_image

end FurtherTheory

namespace FurtherTheory.TorusTwist

open Surface (puncturedTorus)

/-- The circle folded onto its upper half, with `1` and `-1` exchanged. -/
def fold (z : Circle) : Circle :=
  ⟨-(z : ℂ).re + |(z : ℂ).im| * Complex.I, mem_sphere_zero_iff_norm.2 (by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.neg_im, Complex.mul_im]
    simp only [mul_zero, sub_zero, add_zero, neg_zero, zero_add, mul_one, neg_mul_neg,
      abs_mul_abs_self, h, one_pow])⟩

theorem continuous_fold : Continuous fold :=
  Continuous.subtype_mk (by fun_prop) _

/-- The folding in the coordinate of the square. -/
theorem fold_exp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fold (Circle.exp (2 * Real.pi * t)) = Circle.exp (2 * Real.pi * |t - 1 / 2|) := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ Real.sin (2 * Real.pi * |t - 1 / 2|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      have : |t - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      nlinarith)
  have h1 : 2 * Real.pi * (t - 1 / 2) = 2 * Real.pi * t - Real.pi := by ring
  have h2 : Real.cos (2 * Real.pi * |t - 1 / 2|) = -Real.cos (2 * Real.pi * t) := by
    rw [← Real.cos_sub_pi, ← h1]
    rcases abs_choice (t - 1 / 2) with h | h <;> rw [h]
    rw [mul_neg, Real.cos_neg]
  have h3 : Real.sin (2 * Real.pi * |t - 1 / 2|) = |Real.sin (2 * Real.pi * t)| := by
    rw [← abs_of_nonneg h0, ← abs_neg (Real.sin (2 * Real.pi * t)), ← Real.sin_sub_pi, ← h1]
    rcases abs_choice (t - 1 / 2) with h | h <;> rw [h]
    rw [mul_neg, Real.sin_neg, abs_neg]
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp (2 * Real.pi * |t - 1 / 2|), Complex.exp_ofReal_mul_I_re, h2,
      ← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp]
    simp [fold]
  · rw [Circle.coe_exp (2 * Real.pi * |t - 1 / 2|), Complex.exp_ofReal_mul_I_im, h3,
      ← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp]
    simp [fold]

/-- Two curves at right angles to the meridian: the one at the angle `0` passes the puncture on one
side, the one at the angle `π` runs into it. -/
def foldedSeams : Set puncturedTorus :=
  {w | (((w : Circle × Circle).1 * (fold (w : Circle × Circle).2)⁻¹ : Circle) : ℂ).im = 0}

variable {c : Unit → C(Circle, puncturedTorus)}
  (hmer : ∀ z, (c () z : Circle × Circle) = (z, Circle.exp Real.pi))

include hmer

/-- **The seam curves of the torus**: the circles at right angles to the meridian at the angles `0`
and `π`, the first of them through the puncture. -/
theorem isSeamSystem_longitudes :
    IsSeamSystem c {w : puncturedTorus | ((w : Circle × Circle).1 : ℂ).im = 0} :=
  ⟨isClosed_eq (by fun_prop) continuous_const, fun _ _ hx => exists_crossing hmer hx.1 hx.2,
    fun _ hy => exists_hexagons hmer hy⟩

/-- **The seam curves past the puncture.** -/
theorem isSeamSystem_foldedSeams : IsSeamSystem c foldedSeams := by
  have hpp : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hf1 : fold 1 = Circle.exp Real.pi := by
    have := fold_exp (t := 0) (by simp)
    simpa [show 2 * Real.pi * 2⁻¹ = Real.pi by ring] using this
  have hfp : fold (Circle.exp Real.pi) = 1 := by
    have := fold_exp (t := 1 / 2) (by norm_num)
    rwa [sub_self, abs_zero, mul_zero, Circle.exp_zero,
      show 2 * Real.pi * (1 / 2) = Real.pi by ring] at this
  let H : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := fun w => (Circle.exp Real.pi * fold w.2 * w.1, w.2)
      invFun := fun w => ((Circle.exp Real.pi * fold w.2)⁻¹ * w.1, w.2)
      left_inv := fun w => Prod.ext (inv_mul_cancel_left _ _) rfl
      right_inv := fun w => Prod.ext (mul_inv_cancel_left _ _) rfl
      continuous_toFun := by
        have := continuous_fold
        fun_prop
      continuous_invFun := by
        have := continuous_fold
        fun_prop }
  have hH1 : H 1 = 1 := Prod.ext (by simp [H, hf1, hpp]) rfl
  let h : puncturedTorus ≃ₜ puncturedTorus := H.subtype fun w => by
    show w ≠ 1 ↔ H w ≠ 1
    rw [← hH1, H.injective.ne_iff, hH1]
  have hhc : ∀ z, h (c () z) = c () (Circle.exp Real.pi * z) := fun z => Subtype.ext (by
    show (Circle.exp Real.pi * fold (c () z : Circle × Circle).2 * (c () z : Circle × Circle).1,
      (c () z : Circle × Circle).2) = _
    rw [hmer, hmer, hfp, mul_one])
  have hrange : ∀ i, range (c i) = h '' range (c i) := by
    rintro ⟨⟩
    rw [← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨Circle.exp Real.pi * z, by
        rw [Function.comp_apply, hhc, ← mul_assoc, hpp, one_mul]⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, (hhc z).symm⟩
  convert isSeamSystem_image h hrange (isSeamSystem_longitudes hmer) using 1
  ext w
  rw [h.image_eq_preimage_symm]
  show _ ↔ (((Circle.exp Real.pi * fold (w : Circle × Circle).2)⁻¹ * (w : Circle × Circle).1 :
    Circle) : ℂ).im = 0
  rw [_root_.mul_inv_rev, mul_comm _ (Circle.exp Real.pi)⁻¹, mul_assoc, mul_comm (fold _)⁻¹,
    inv_eq_of_mul_eq_one_left hpp]
  simp [foldedSeams]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

end FurtherTheory.TorusTwist
