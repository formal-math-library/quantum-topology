/-
The open book of a function whose turning form has a positive cross term with a contact form.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.ContactField
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedBook
import Canon.Lemmas.FurtherProofs.ContactClass.TurningForm

/-!
# The open book of a turning function

Let `α` be a positive contact form on a closed three-manifold and `F` a smooth complex function with
a zero.  If the cross term of `α` with the turning form `Im (conj F dF)` is positive, then the zeros
of `F` are the binding and `F / ‖F‖` is the angle of an open book that supports `α`.

* `ContactClass.exists_supportingOpenBook_of_crossTerm`: the open book.
-/

open Set Filter Module GaugeAnalysis.ContactExistence Manifold3 ContactOpenBook
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace ContactClass

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : V →ₗ[ℝ] ℝ} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
  (hB : ∀ u v, B v u = -B u v) {s : Fin 3 → V}

include hB in
/-- The square of an alternating form is zero on a space spanned by three vectors. -/
theorem alternating_mul_eq (hs : Submodule.span ℝ (range s) = ⊤) (p q v w : V) :
    B p q * B v w = B p v * B q w - B p w * B q v := by
  have h : ∀ x : V, ∃ c : Fin 3 → ℝ, c 0 • s 0 + c 1 • s 1 + c 2 • s 2 = x := fun x => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (show x ∈ Submodule.span ℝ (range s) from hs ▸ Submodule.mem_top)
    exact ⟨c, by rw [← hc, Fin.sum_univ_three]⟩
  obtain ⟨a, rfl⟩ := h p
  obtain ⟨b, rfl⟩ := h q
  obtain ⟨c, rfl⟩ := h v
  obtain ⟨d, rfl⟩ := h w
  have h0 : ∀ u, B u u = 0 := fun u => by linarith [hB u u]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0,
    hB (s 0) (s 1), hB (s 0) (s 2), hB (s 1) (s 2)]
  ring

include hB in
/-- The cross term of a contact form with the turning form of a function with the differentials `l`
and `m` is a multiple of the volume; `S` and `T` are the contact vectors of the two real parts `f`
and `g` of the function. -/
theorem crossTerm_eq_mul_volume (hs : Submodule.span ℝ (range s) = ⊤) {R S T : V}
    {l m : V →ₗ[ℝ] ℝ} (hS : ∀ v, B S v + l v = l R * A v) (hT : ∀ v, B T v + m v = m R * A v)
    (f g : ℝ) :
    2 * (A (s 0) * (l (s 1) * m (s 2) - m (s 1) * l (s 2)) -
        A (s 1) * (l (s 0) * m (s 2) - m (s 0) * l (s 2)) +
        A (s 2) * (l (s 0) * m (s 1) - m (s 0) * l (s 1))) +
      ((f * m (s 0) - g * l (s 0)) * B (s 1) (s 2) - (f * m (s 1) - g * l (s 1)) * B (s 0) (s 2) +
        (f * m (s 2) - g * l (s 2)) * B (s 0) (s 1)) =
      (2 * B S T + (f * m R - g * l R)) *
        (A (s 0) * B (s 1) (s 2) - A (s 1) * B (s 0) (s 2) + A (s 2) * B (s 0) (s 1)) := by
  have hl : ∀ v, l v = l R * A v - B S v := fun v => by linarith [hS v]
  have hm : ∀ v, m v = m R * A v - B T v := fun v => by linarith [hT v]
  rw [hl (s 0), hl (s 1), hl (s 2), hm (s 0), hm (s 1), hm (s 2)]
  have h12 := alternating_mul_eq hB hs S T (s 1) (s 2)
  have h02 := alternating_mul_eq hB hs S T (s 0) (s 2)
  have h01 := alternating_mul_eq hB hs S T (s 0) (s 1)
  have hS' := alternating_mul_eq hB hs S (s 0) (s 1) (s 2)
  have hT' := alternating_mul_eq hB hs T (s 0) (s 1) (s 2)
  linear_combination -2 * A (s 0) * h12 + 2 * A (s 1) * h02 - 2 * A (s 2) * h01 + g * hS' - f * hT'

end Linear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {m₀ h m k n : M → ℝ}
  {R e d : (x : M) → TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The three vectors of a frame span the tangent space. -/
theorem span_range_frame {x : M} (b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)) :
    Submodule.span ℝ (range (frame b)) = ⊤ := by
  have h := (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))).span_eq
  rwa [show ⇑(b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))) = frame b
    from funext fun i => b.reindex_apply _ i] at h

/-- The contact field of the constant function one lies in the kernel of the exterior derivative. -/
theorem IsContactField.extDeriv_one (hR : IsContactField α (fun _ => 1) m₀ R) (x : M)
    (v : TangentSpace (𝓡 3) x) : Manifold.extDeriv (𝓡 3) α x ![R x, v] = 0 := by
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  have h : ∀ v, B (R x) v = m₀ x * A v := fun v => by
    have h := hR.extDeriv_add x v
    rw [mfderiv_const] at h
    rw [← hA, ← hB, ← h]
    exact (add_zero _).symm
  have h1 := h (R x)
  rw [← hA, hR.apply_eq] at h1
  rw [hB, h, show m₀ x = 0 by linarith [hBs (R x) (R x)], zero_mul]

/-- The multiplier of a contact field is the derivative of its function along the Reeb field. -/
theorem IsContactField.extDeriv_add_eq (hR : IsContactField α (fun _ => 1) m₀ R)
    (he : IsContactField α h m e) (x : M) (v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) α x ![e x, v] + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (R x)) * α x ![v] := by
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  have h1 := he.extDeriv_add x (R x)
  have h2 := hR.extDeriv_one x (e x)
  rw [hB] at h1 h2
  rw [hBs, h2, neg_zero, zero_add, hR.apply_eq, mul_one] at h1
  rw [h1, he.extDeriv_add]

/-- The derivatives of two functions along the contact fields of each other. -/
theorem IsContactField.mfderiv_add (hR : IsContactField α (fun _ => 1) m₀ R)
    (he : IsContactField α h m e) (hd : IsContactField α k n d) (x : M) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x (e x)) + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (d x)) =
      h x * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x (R x)) +
        k x * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (R x)) := by
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  have h1 := hR.extDeriv_add_eq he x (d x)
  have h2 := hR.extDeriv_add_eq hd x (e x)
  rw [hB, hd.apply_eq] at h1
  rw [hB, hBs, he.apply_eq] at h2
  linarith

/-- The contact field of a function without zeros is the Reeb field of the form divided by it. -/
theorem IsContactField.extDeriv_inv_smul (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (he : IsContactField α h m e) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ x, h x ≠ 0) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) (fun y => (h y)⁻¹ • α y) x ![e x, v] = 0 := by
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (h y)⁻¹ := hh.inv₀ h0
  have hd := (hh.mdifferentiable (by simp) x).hasMFDerivAt
  have hd' := (hi.mdifferentiable (by simp) x).hasMFDerivAt
  have hinv : ∀ v : TangentSpace (𝓡 3) x,
      h x * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (h y)⁻¹) x v) +
        (h x)⁻¹ * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v) = 0 := fun v => by
    have h1 := (hd.mul hd').mfderiv
    rw [show h * (fun y => (h y)⁻¹) = fun _ => (1 : ℝ) from
      funext fun y => mul_inv_cancel₀ (h0 y), mfderiv_const] at h1
    exact (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L v) h1).symm
  have h1 := he.extDeriv_add x
  have h2 := h1 (e x)
  rw [he.apply_eq, hB, show B (e x) (e x) = 0 by linarith [hBs (e x) (e x)], zero_add] at h2
  have h3 := hinv (e x)
  have h4 := hinv v
  have h5 := h1 v
  rw [Manifold.extDeriv_fun_smul hi hα]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    Manifold.wedgeOne_apply_one, smul_eq_mul, he.apply_eq,
    Manifold.differential_apply (hi.mdifferentiable (by simp) x)]
  change (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (h y)⁻¹) x (e x)) * α x ![v] -
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (h y)⁻¹) x v) * h x +
      (h x)⁻¹ * Manifold.extDeriv (𝓡 3) α x ![e x, v] = 0
  linear_combination ((h x)⁻¹ * α x ![v]) * h3 - h4 + (h x)⁻¹ * h5 -
    (h x)⁻¹ ^ 2 * α x ![v] * h2 - ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (h y)⁻¹) x (e x)) +
      (h x)⁻¹ * m x) * α x ![v] * mul_inv_cancel₀ (h0 x)

section Turning

variable {F : M → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) {S T : (x : M) → TangentSpace (𝓡 3) x}
  {k' n' : M → ℝ} (hR : IsContactField α (fun _ => 1) m₀ R)
  (hS : IsContactField α (fun x => (F x).re) k' S) (hT : IsContactField α (fun x => (F x).im) n' T)

include hF in
/-- The derivative of the real part of a function. -/
theorem mfderiv_re_apply (x : M) (v : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).re) x v) = (dC F x v).re := by
  rw [← differential_re_apply hF,
    Manifold.differential_apply ((contMDiff_re hF).mdifferentiable (by simp) x)]

include hF in
/-- The derivative of the imaginary part of a function. -/
theorem mfderiv_im_apply (x : M) (v : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).im) x v) = (dC F x v).im := by
  rw [← differential_im_apply hF,
    Manifold.differential_apply ((contMDiff_im hF).mdifferentiable (by simp) x)]

include hF hR hS in
/-- The contact field of the real part of a function, inserted into the differential of the form. -/
theorem extDeriv_contactField_re (x : M) (v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) α x ![S x, v] = (dC F x (R x)).re * α x ![v] - (dC F x v).re := by
  rw [← mfderiv_re_apply hF, ← mfderiv_re_apply hF, ← hR.extDeriv_add_eq hS]
  exact (add_sub_cancel_right _ _).symm

include hF hR hT in
/-- The contact field of the imaginary part of a function, inserted into the differential of the
form. -/
theorem extDeriv_contactField_im (x : M) (v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) α x ![T x, v] = (dC F x (R x)).im * α x ![v] - (dC F x v).im := by
  rw [← mfderiv_im_apply hF, ← mfderiv_im_apply hF, ← hR.extDeriv_add_eq hT]
  exact (add_sub_cancel_right _ _).symm

include hF hR hS hT in
/-- The cross term of a contact form with a turning form is positive where this expression in the
contact fields of the real parts is. -/
theorem pos_of_isPositiveAt_crossTerm {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α)
    {x : M} (h : IsPositiveAt o (crossTerm α (turningForm F)) x) :
    0 < 2 * Manifold.extDeriv (𝓡 3) α x ![S x, T x] + (conj (F x) * dC F x (R x)).im := by
  obtain ⟨b, hb⟩ := exists_positive_basis o x
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  have hv := volume_pos_of_isContactForm hα hb (e := frame b) (fun _ => rfl) hA hB
  have h1 := h b hb
  rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
    crossTerm_turningForm_apply hF] at h1
  let l : TangentSpace (𝓡 3) x →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F x
  have h2 := crossTerm_eq_mul_volume hBs (span_range_frame b) (A := A) (R := R x) (S := S x)
    (T := T x) (l := Complex.reLm.comp l.toLinearMap) (m := Complex.imLm.comp l.toLinearMap)
    (fun v => by
      rw [← hA, ← hB, extDeriv_contactField_re hF hR hS]
      exact sub_add_cancel _ _)
    (fun v => by
      rw [← hA, ← hB, extDeriv_contactField_im hF hR hT]
      exact sub_add_cancel _ _) (F x).re (F x).im
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hA, hB] at h1
  rw [hB, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  refine (mul_pos_iff_of_pos_right hv).1 (h1.trans_eq (Eq.trans ?_ (h2.trans ?_)))
  · change _ = 2 * (A (frame b 0) * ((dC F x (frame b 1)).re * (dC F x (frame b 2)).im -
      (dC F x (frame b 1)).im * (dC F x (frame b 2)).re) -
        A (frame b 1) * ((dC F x (frame b 0)).re * (dC F x (frame b 2)).im -
          (dC F x (frame b 0)).im * (dC F x (frame b 2)).re) +
        A (frame b 2) * ((dC F x (frame b 0)).re * (dC F x (frame b 1)).im -
          (dC F x (frame b 0)).im * (dC F x (frame b 1)).re)) +
      (((F x).re * (dC F x (frame b 0)).im - (F x).im * (dC F x (frame b 0)).re) *
          B (frame b 1) (frame b 2) -
        ((F x).re * (dC F x (frame b 1)).im - (F x).im * (dC F x (frame b 1)).re) *
          B (frame b 0) (frame b 2) +
        ((F x).re * (dC F x (frame b 2)).im - (F x).im * (dC F x (frame b 2)).re) *
          B (frame b 0) (frame b 1))
    ring
  · change (2 * B (S x) (T x) +
      ((F x).re * (dC F x (R x)).im - (F x).im * (dC F x (R x)).re)) * _ = _
    ring

include hF hR hS hT in
/-- The derivatives of a function along the contact field of its real part. -/
theorem dC_contactField_re (x : M) :
    (dC F x (S x)).re = (F x).re * (dC F x (R x)).re ∧
      (dC F x (S x)).im = (F x).re * (dC F x (R x)).im +
        Manifold.extDeriv (𝓡 3) α x ![S x, T x] := by
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  have h1 := extDeriv_contactField_re hF hR hS x (S x)
  have h2 := extDeriv_contactField_im hF hR hT x (S x)
  rw [hB, hS.apply_eq] at h1 h2
  rw [hB]
  constructor <;> linarith [hBs (S x) (S x), hBs (S x) (T x)]

include hF hR hS hT in
/-- The derivatives of a function along the contact field of its imaginary part. -/
theorem dC_contactField_im (x : M) :
    (dC F x (T x)).re = (F x).im * (dC F x (R x)).re - Manifold.extDeriv (𝓡 3) α x ![S x, T x] ∧
      (dC F x (T x)).im = (F x).im * (dC F x (R x)).im := by
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  have h1 := extDeriv_contactField_re hF hR hS x (T x)
  have h2 := extDeriv_contactField_im hF hR hT x (T x)
  rw [hB, hT.apply_eq] at h1 h2
  rw [hB]
  constructor <;> linarith [hBs (T x) (T x)]

include hF hR hS hT in
/-- The turning of a function along a contact field. -/
theorem im_conj_dC_contactField (he : IsContactField α h m e) (x : M) :
    (conj (F x) * dC F x (e x)).im = h x * (conj (F x) * dC F x (R x)).im +
      (F x).im * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (S x)) -
        (F x).re * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (T x)) := by
  have h1 := hR.mfderiv_add he hS x
  have h2 := hR.mfderiv_add he hT x
  rw [mfderiv_re_apply hF, mfderiv_re_apply hF] at h1
  rw [mfderiv_im_apply hF, mfderiv_im_apply hF] at h2
  rw [Complex.mul_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linear_combination (F x).re * h2 - (F x).im * h1

end Turning

/-- A quadratic form is bounded by the sum of its coefficients. -/
theorem neg_le_quadratic {a b c K s t : ℝ} (h : |a| + |b| + |c| ≤ K) :
    -(K * (s ^ 2 + t ^ 2)) ≤ a * s ^ 2 + b * (s * t) + c * t ^ 2 := by
  have hst : |s * t| ≤ s ^ 2 + t ^ 2 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg (s + t)], by nlinarith [sq_nonneg (s - t)]⟩
  have h1 := neg_abs_le (b * (s * t))
  rw [abs_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left hst (abs_nonneg b),
    mul_le_mul_of_nonneg_right (neg_abs_le a) (sq_nonneg s),
    mul_le_mul_of_nonneg_right (neg_abs_le c) (sq_nonneg t),
    mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg s) (sq_nonneg t)),
    mul_nonneg (abs_nonneg a) (sq_nonneg t), mul_nonneg (abs_nonneg c) (sq_nonneg s)]

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The open book of a turning function.**  If a function has a zero and its turning form has a
positive cross term with a contact form, then its zeros are the binding and its argument is the
angle of an open book that supports the contact form. -/
theorem exists_supportingOpenBook_of_crossTerm (hα : IsContactForm o α) {F : M → ℂ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
    (hpos : ∀ x, IsPositiveAt o (crossTerm α (turningForm F)) x) (hzero : ∃ x, F x = 0) :
    ∃ B : OpenBook o, IsSupportingOpenBook o α B.binding B.proj ∧
      B.binding.carrier = {x | F x = 0} ∧ B.proj = fun x => F x / (‖F x‖ : ℂ) := by
  let f : M → ℝ := fun x => (F x).re
  let g : M → ℝ := fun x => (F x).im
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := contMDiff_re hF
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := contMDiff_im hF
  obtain ⟨m₀, R, hR⟩ := exists_isContactField hα (contMDiff_const (c := (1 : ℝ)))
  obtain ⟨mf, S, hS⟩ := exists_isContactField hα hf
  obtain ⟨mg, T, hT⟩ := exists_isContactField hα hg
  let D : (M → ℝ) → (x : M) → TangentSpace (𝓡 3) x → ℝ := fun k x v => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v
  have hD : ∀ {k : M → ℝ} {Y : (x : M) → TangentSpace (𝓡 3) x}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => D k x (Y x) :=
    fun hk hY x => Manifold.contMDiffAt_mfderiv_apply (hk x) (hY x)
  let P : M → ℝ := fun x => Manifold.extDeriv (𝓡 3) α x ![S x, T x]
  let r : M → ℝ := fun x => D f x (R x)
  let s : M → ℝ := fun x => D g x (R x)
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P :=
    hα.1.extDeriv.contMDiff_apply_vectorFields hS.contMDiff_field hT.contMDiff_field
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r := hD hf hR.contMDiff_field
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s := hD hg hR.contMDiff_field
  have hrs : ∀ x, (conj (F x) * dC F x (R x)).im = f x * s x - g x * r x := fun x => by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, ← mfderiv_re_apply hF,
      ← mfderiv_im_apply hF, neg_mul, ← sub_eq_add_neg]
  have hC : ∀ x, 0 < 2 * P x + (f x * s x - g x * r x) := fun x => by
    rw [← hrs]
    exact pos_of_isPositiveAt_crossTerm hF hR hS hT hα (hpos x)
  have hden : ∀ x, P x ^ 2 + (f x ^ 2 + g x ^ 2) ≠ 0 := fun x h => by
    have h1 : P x = 0 := by nlinarith [sq_nonneg (P x), sq_nonneg (f x), sq_nonneg (g x)]
    have h2 : f x = 0 := by nlinarith [sq_nonneg (P x), sq_nonneg (f x), sq_nonneg (g x)]
    have h3 : g x = 0 := by nlinarith [sq_nonneg (P x), sq_nonneg (f x), sq_nonneg (g x)]
    have h4 := hC x
    rw [h1, h2, h3] at h4
    simp at h4
  let a : M → ℝ := fun x => -(s x * P x) / (P x ^ 2 + (f x ^ 2 + g x ^ 2))
  let b : M → ℝ := fun x => r x * P x / (P x ^ 2 + (f x ^ 2 + g x ^ 2))
  let q : M → ℝ := fun x => (f x * s x - g x * r x) / (P x ^ 2 + (f x ^ 2 + g x ^ 2))
  have h0 : ∀ x, f x * (s x + a x * P x) - g x * (r x - b x * P x) =
      q x * (f x ^ 2 + g x ^ 2) := fun x => by
    have := hden x
    simp only [a, b, q]
    field_simp
    ring
  have hden' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => P x ^ 2 + (f x ^ 2 + g x ^ 2) :=
    (hP.pow 2).add ((hf.pow 2).add (hg.pow 2))
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a := (hs.mul hP).neg.div₀ hden' hden
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b := (hr.mul hP).div₀ hden' hden
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := ((hf.mul hs).sub (hg.mul hr)).div₀ hden' hden
  clear_value a b q
  -- the derivative of the function
  have hdiff : ∀ {k : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k → ∀ x,
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) k x (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x) := fun hk x =>
    (hk.mdifferentiable (by simp) x).hasMFDerivAt
  have hDH : ∀ (ε : ℝ) (x : M) (v : TangentSpace (𝓡 3) x),
      D (f * f + g * g + ε • (a * f + b * g) + fun _ => ε) x v =
        2 * f x * D f x v + 2 * g x * D g x v +
          ε * (a x * D f x v + f x * D a x v + b x * D g x v + g x * D b x v) := by
    intro ε x v
    have h := ((((hdiff hf x).mul (hdiff hf x)).add ((hdiff hg x).mul (hdiff hg x))).add
      ((((hdiff ha x).mul (hdiff hf x)).add ((hdiff hb x).mul (hdiff hg x))).const_smul ε)).add
        (hasMFDerivAt_const ε x)
    have h' := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L v) h.mfderiv
    refine h'.trans ?_
    change (f x * D f x v + f x * D f x v) + (g x * D g x v + g x * D g x v) +
      ε * ((a x * D f x v + f x * D a x v) + (b x * D g x v + g x * D b x v)) + 0 = _
    ring
  -- bounds
  obtain ⟨x₀, hx₀⟩ := hzero
  let A₁ : M → ℝ := fun x => q x + a x * s x - D a x (T x)
  let A₂ : M → ℝ := fun x => b x * s x - a x * r x + D a x (S x) - D b x (T x)
  let A₃ : M → ℝ := fun x => q x - b x * r x + D b x (S x)
  have hA₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A₁ := (hq.add (ha.mul hs)).sub (hD ha hT.contMDiff_field)
  have hA₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A₂ := (((hb.mul hs).sub (ha.mul hr)).add
    (hD ha hS.contMDiff_field)).sub (hD hb hT.contMDiff_field)
  have hA₃ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A₃ := (hq.sub (hb.mul hr)).add (hD hb hS.contMDiff_field)
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMinOn ⟨x₀, mem_univ _⟩
    ((contMDiff_const.mul hP).add ((hf.mul hs).sub (hg.mul hr)) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => 2 * P x +
        (f x * s x - g x * r x)).continuous.continuousOn
  have hc := hC x₁
  have hcx : ∀ x, 2 * P x₁ + (f x₁ * s x₁ - g x₁ * r x₁) ≤ 2 * P x + (f x * s x - g x * r x) :=
    fun x => hx₁ (mem_univ x)
  generalize 2 * P x₁ + (f x₁ * s x₁ - g x₁ * r x₁) = c at hcx hc
  obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image
    (((hA₁.continuous.abs.add hA₂.continuous.abs).add hA₃.continuous.abs).add
      ((ha.continuous.abs.add hb.continuous.abs).add
        (continuous_const (y := (1 : ℝ))))).continuousOn
  have hK' : ∀ x, |A₁ x| + |A₂ x| + |A₃ x| + (|a x| + |b x| + 1) ≤ K := fun x =>
    hK (mem_image_of_mem _ (mem_univ x))
  have hK1 : 1 ≤ K := by
    linarith [hK' x₀, abs_nonneg (A₁ x₀), abs_nonneg (A₂ x₀), abs_nonneg (A₃ x₀), abs_nonneg (a x₀),
      abs_nonneg (b x₀)]
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * K ≤ c / 2 ∧ ε * K ^ 2 ≤ 1 := by
    refine ⟨min (c / 2 / K) (1 / K ^ 2), by positivity, ?_, ?_⟩
    · exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    · exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  -- the function and its contact field
  have hHe : ∀ x, (f * f + g * g + ε • (a * f + b * g) + fun _ => ε : M → ℝ) x =
    f x * f x + g x * g x + ε * (a x * f x + b x * g x) + ε := fun _ => rfl
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f * f + g * g + ε • (a * f + b * g) + fun _ => ε) :=
    (((hf.mul hf).add (hg.mul hg)).add ((contMDiff_const (c := ε) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : M => ε).mul ((ha.mul hf).add (hb.mul hg)))).add
      contMDiff_const
  specialize hDH ε
  generalize (f * f + g * g + ε • (a * f + b * g) + fun _ => ε : M → ℝ) = H at hHe hH hDH
  have hHpos : ∀ x, 0 < H x := fun x => by
    have h2 : a x ^ 2 + b x ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs (a x), ← sq_abs (b x)]
      nlinarith [abs_nonneg (A₁ x), abs_nonneg (A₂ x), abs_nonneg (A₃ x), abs_nonneg (a x),
        abs_nonneg (b x), hK' x]
    rw [hHe]
    nlinarith [sq_nonneg (f x + ε * a x / 2), sq_nonneg (g x + ε * b x / 2),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg ε), mul_le_mul_of_nonneg_left hε2 hε0.le]
  obtain ⟨m, X, hX⟩ := exists_isContactField hα hH
  refine exists_supportingOpenBook_of_turning hα hF hH hHpos hX.contMDiff_field hX.apply_eq
    (hX.extDeriv_inv_smul hα.1 hH fun x => (hHpos x).ne') (half_pos hc) (fun x => ?_)
    (fun x hx u v hu hv huv => ?_) ⟨x₀, hx₀⟩
  · have h1 : (conj (F x) * dC F x (X x)).im = (f x ^ 2 + g x ^ 2) *
        (2 * P x + (f x * s x - g x * r x)) +
          ε * (A₁ x * f x ^ 2 + A₂ x * (f x * g x) + A₃ x * g x ^ 2) := by
      obtain ⟨e1, e2⟩ := dC_contactField_re hF hR hS hT x
      obtain ⟨e3, e4⟩ := dC_contactField_im hF hR hS hT x
      rw [← mfderiv_re_apply hF, ← mfderiv_re_apply hF] at e1 e3
      rw [← mfderiv_im_apply hF, ← mfderiv_im_apply hF] at e2 e4
      have hHS := hDH x (S x)
      have hHT := hDH x (T x)
      rw [show D f x (S x) = f x * r x from e1, show D g x (S x) = f x * s x + P x from e2] at hHS
      rw [show D f x (T x) = g x * r x - P x from e3, show D g x (T x) = g x * s x from e4] at hHT
      have h := im_conj_dC_contactField hF hR hS hT hX x
      rw [hrs] at h
      refine h.trans ?_
      change H x * (f x * s x - g x * r x) + g x * D H x (S x) - f x * D H x (T x) = _
      rw [hHS, hHT, hHe]
      simp only [A₁, A₂, A₃]
      linear_combination ε * h0 x
    have h3 := neg_le_quadratic (a := A₁ x) (b := A₂ x) (c := A₃ x) (K := K) (s := f x) (t := g x)
      (by linarith [hK' x, abs_nonneg (a x), abs_nonneg (b x)])
    have hu : 0 ≤ f x ^ 2 + g x ^ 2 := by positivity
    refine le_trans ?_ h1.ge
    rw [Complex.sq_norm, Complex.normSq_apply]
    change c / 2 * (f x * f x + g x * g x) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (hcx x) hu, mul_le_mul_of_nonneg_left h3 hε0.le,
      mul_le_mul_of_nonneg_right hε1 hu]
  · obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
    obtain ⟨b', -⟩ := exists_positive_basis o x
    have hP0 := hC x
    rw [show f x = 0 by simp [f, hx], show g x = 0 by simp [g, hx], zero_mul, zero_mul, sub_zero,
      add_zero] at hP0
    have h1 : (conj (dC F x u) * dC F x v).im = P x * Manifold.extDeriv (𝓡 3) α x ![u, v] := by
      have e1 := extDeriv_contactField_re hF hR hS x
      have e2 := extDeriv_contactField_im hF hR hT x
      have e3 := e1 u
      have e4 := e1 v
      have e5 := e2 u
      have e6 := e2 v
      rw [hu, mul_zero, zero_sub, hB] at e3 e5
      rw [hv, mul_zero, zero_sub, hB] at e4 e6
      rw [hB, show P x = B (S x) (T x) from hB _ _, alternating_mul_eq hBs (span_range_frame b'),
        e3, e4, e5, e6, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    exact (mul_pos (by linarith) huv).trans_eq h1.symm

end ContactClass
