/-
Drawings under similarities of the plane.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Drawing

/-!
# Drawings under similarities

The image of a drawing under a map `z ↦ b + l z` with `l > 0` is a drawing of the same list of
slices, between the images of its heights.

## Main results

* `FurtherNotions.PlanarIsotopy.IsDrawing.affine`: the image of a drawing under a similarity is a
  drawing.
-/

open Set Filter Topology ShadedPlanar
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {S : Set ℂ} {z : ℂ} {g : Slice ι} {l : ℝ}

/-- A point lies in a set exactly when its image under a similarity lies in the image of the set. -/
theorem affine_mem_image (hl : 0 < l) (b : ℂ) :
    b + l * z ∈ (fun z : ℂ => b + l * z) '' S ↔ z ∈ S := by
  refine Function.Injective.mem_set_image fun z w h => ?_
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hl.ne') (add_left_cancel h)

/-- What holds at the images of all points near `z` holds at all points near the image of `z`. -/
theorem eventually_affine (hl : 0 < l) (b : ℂ) {P : ℂ → Prop} (h : ∀ᶠ w in 𝓝 z, P (b + l * w)) :
    ∀ᶠ w in 𝓝 (b + l * z), P w := by
  have h₁ (w : ℂ) : PlaneDiffeo.affineHomeomorph (0 : ℂ) b l hl.ne' w = b + l * w := by
    rw [PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
  rw [← h₁, ← Homeomorph.map_nhds_eq, eventually_map]
  simpa only [h₁] using h

/-- A function whose graph is scaled by `l` and moved has the derivative of the given function at
the corresponding point. -/
theorem deriv_affine {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hl : 0 < l) (a c : ℝ) :
    deriv (fun x => a + l * f (l⁻¹ * (x - c))) = fun x => deriv f (l⁻¹ * (x - c)) := by
  funext x
  have h₁ : HasDerivAt (fun x : ℝ => l⁻¹ * (x - c)) (l⁻¹ * 1) x :=
    ((hasDerivAt_id x).sub_const c).const_mul l⁻¹
  have h₂ := (((hf (l⁻¹ * (x - c))).hasDerivAt.comp x h₁).const_mul l).const_add a
  rw [mul_one, mul_comm (deriv f _), mul_inv_cancel_left₀ hl.ne'] at h₂
  exact h₂.deriv

/-- If the graph of a function is scaled by `l` and moved, then its second derivative is divided by
`l`. -/
theorem deriv_deriv_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hl : 0 < l) (a c x : ℝ) :
    deriv (deriv fun x => a + l * f (l⁻¹ * (x - c))) x =
      deriv (deriv f) (l⁻¹ * (x - c)) * l⁻¹ := by
  rw [deriv_affine (hf.differentiable (by simp)) hl]
  have h₁ : HasDerivAt (fun x : ℝ => l⁻¹ * (x - c)) (l⁻¹ * 1) x :=
    ((hasDerivAt_id x).sub_const c).const_mul l⁻¹
  have h₂ : Differentiable ℝ (deriv f) :=
    ((contDiff_infty_iff_deriv.1 hf).2).differentiable (by simp)
  rw [mul_one] at h₁
  exact ((h₂ (l⁻¹ * (x - c))).hasDerivAt.comp x h₁).deriv

/-- A similarity carries regular points to regular points. -/
theorem IsRegularAt.affine (h : IsRegularAt S z) (hl : 0 < l) (b : ℂ) :
    IsRegularAt ((fun z : ℂ => b + l * z) '' S) (b + l * z) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨fun y => b.re + l * f (l⁻¹ * (y - b.im)), by fun_prop, eventually_affine hl b ?_⟩
  filter_upwards [h] with w hw
  rw [affine_mem_image hl, hw, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, add_sub_cancel_left, inv_mul_cancel_left₀ hl.ne', add_right_inj,
    mul_right_inj' hl.ne']

/-- A similarity carries events to events with the same slice. -/
theorem IsEvent.affine (h : IsEvent X v S g z) (hl : 0 < l) (b : ℂ) :
    IsEvent X (fun i => b + l * v i) ((fun z : ℂ => b + l * z) '' S) g (b + l * z) := by
  obtain ⟨hz, hp, h⟩ := h
  have hre (w : ℂ) : (b + l * w).re = b.re + l * w.re := by
    rw [Complex.add_re, Complex.re_ofReal_mul]
  have him (w : ℂ) : (b + l * w).im = b.im + l * w.im := by
    rw [Complex.add_im, Complex.im_ofReal_mul]
  have hgraph {f : ℝ → ℝ} (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = f w.re) :
      ∀ᶠ w in 𝓝 (b + l * z), w ∈ (fun z : ℂ => b + l * z) '' S ↔
        w.im = b.im + l * f (l⁻¹ * (w.re - b.re)) := by
    refine eventually_affine hl b ?_
    filter_upwards [h] with w hw
    rw [affine_mem_image hl, hw, hre, him, add_sub_cancel_left, inv_mul_cancel_left₀ hl.ne',
      add_right_inj, mul_right_inj' hl.ne']
  have hz' : l⁻¹ * ((b + l * z).re - b.re) = z.re := by
    rw [hre, add_sub_cancel_left, inv_mul_cancel_left₀ hl.ne']
  refine ⟨(affine_mem_image hl b).2 hz, ?_, ?_⟩
  · rw [← hp, leftCount, leftCount, ← ncard_image_of_injective {w ∈ S | w.im = z.im ∧ w.re < z.re}
      (f := fun z : ℂ => b + l * z) fun z w h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hl.ne')
        (add_left_cancel h)]
    congr 1
    ext w
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h₁, h₂⟩
      simp only [hre, him, add_right_inj, add_lt_add_iff_left, mul_right_inj' hl.ne',
        mul_lt_mul_iff_right₀ hl] at h₁ h₂
      exact ⟨w, ⟨hw, h₁, h₂⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h₁, h₂⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      simp only [hre, him, add_right_inj, add_lt_add_iff_left, mul_right_inj' hl.ne',
        mul_lt_mul_iff_right₀ hl]
      exact ⟨h₁, h₂⟩
  · cases g with
    | min p =>
      obtain ⟨f, hf, h₁, h₂, h⟩ := h
      refine ⟨fun x => b.im + l * f (l⁻¹ * (x - b.re)), by fun_prop, ?_, ?_, hgraph h⟩
      · rw [deriv_affine (hf.differentiable (by simp)) hl]
        simp only [hz', h₁]
      · rw [deriv_deriv_affine hf hl, hz']
        positivity
    | max p =>
      obtain ⟨f, hf, h₁, h₂, h⟩ := h
      refine ⟨fun x => b.im + l * f (l⁻¹ * (x - b.re)), by fun_prop, ?_, ?_, hgraph h⟩
      · rw [deriv_affine (hf.differentiable (by simp)) hl]
        simp only [hz', h₁]
      · rw [deriv_deriv_affine hf hl, hz']
        exact mul_neg_of_neg_of_pos h₂ (inv_pos.2 hl)
    | disc p i =>
      refine ⟨by simp only [h.1], eventually_affine hl b ?_⟩
      filter_upwards [h.2] with w hw
      rw [affine_mem_image hl, hw, add_sub_add_left_eq_sub, ← mul_sub]
      refine or_congr ?_ (exists_congr fun j => and_congr_right fun _ => ⟨?_, ?_⟩)
      · simp [hl.ne']
      · rintro ⟨a, ha, h₁⟩
        exact ⟨l * a, by positivity, by rw [h₁]; push_cast; ring⟩
      · rintro ⟨a, ha, h₁⟩
        refine ⟨l⁻¹ * a, by positivity, ?_⟩
        rw [Complex.ofReal_mul, mul_assoc, ← h₁, Complex.ofReal_inv,
          inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hl.ne')]

/-- **The image of a drawing under a similarity `z ↦ b + l z`.** -/
theorem IsDrawing.affine {s t r : ℝ} {A B : Set ℝ} {w : List (Slice ι)}
    (h : IsDrawing X v s t r A w B S) (hl : 0 < l) (b : ℂ) :
    IsDrawing X (fun i => b + l * v i) (b.im + l * s) (b.im + l * t) (|b.re| + l * r)
      ((fun x => b.re + l * x) '' A) w ((fun x => b.re + l * x) '' B)
      ((fun z : ℂ => b + l * z) '' S) := by
  have hsurj (z : ℂ) : ∃ w, b + l * w = z :=
    ⟨(l : ℂ)⁻¹ * (z - b), by rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hl.ne')]; ring⟩
  have hinj : Function.Injective fun x : ℝ => b.re + l * x := fun x y h =>
    mul_left_cancel₀ hl.ne' (add_left_cancel h)
  have hre (w : ℂ) : (b + l * w).re = b.re + l * w.re := by
    rw [Complex.add_re, Complex.re_ofReal_mul]
  have him (w : ℂ) : (b + l * w).im = b.im + l * w.im := by
    rw [Complex.add_im, Complex.im_ofReal_mul]
  obtain ⟨e, h₁, h₂, h₃⟩ := h.events
  refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_, e.map fun z => b + l * z, ?_, ?_, ?_⟩
  · have h₁ : (fun z : ℂ => b + l * z) = PlaneDiffeo.affineHomeomorph (0 : ℂ) b l hl.ne' := by
      funext w
      rw [PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
    rw [h₁]
    exact (Homeomorph.isClosed_image _).2 h.isClosed
  · rintro _ ⟨z, hz, rfl⟩
    simp only [hre]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos hl]
    have := mul_lt_mul_of_pos_left (h.abs_re_lt z hz) hl
    linarith
  · obtain ⟨w, rfl⟩ := hsurj z
    rw [him, add_le_add_iff_left, mul_le_mul_iff_right₀ hl] at hz
    rw [affine_mem_image hl, h.below w hz, hre, hinj.mem_set_image (a := w.re)]
  · obtain ⟨w, rfl⟩ := hsurj z
    rw [him, add_le_add_iff_left, mul_le_mul_iff_right₀ hl] at hz
    rw [affine_mem_image hl, h.above w hz, hre, hinj.mem_set_image (a := w.re)]
  · refine List.pairwise_map.2 (h₁.imp fun {a c} hac => ?_)
    rw [him, him]
    gcongr
  · exact List.forall₂_map_right_iff.2 (h₂.imp fun _ _ hg => hg.affine hl b)
  · rintro _ ⟨z, hz, rfl⟩
    exact (h₃ z hz).imp (fun h => List.mem_map_of_mem h) fun h => h.affine hl b

end FurtherNotions.PlanarIsotopy
