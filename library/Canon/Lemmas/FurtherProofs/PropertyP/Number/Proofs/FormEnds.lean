/-
Both ends of elements of the cokernel on the covering of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CoverLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Number.GaugedField

/-!
# The ends of elements of the cokernel

On the covering of the cylinder let the connection be flat at both ends, and let `w` be an element
of the cokernel which grows slowly.  This file puts the limits of `w` at the two ends together: the
quotient of `w` by one of the twisted holomorphic forms has a constant square, and it tends to the
same unit quaternion at both ends, up to a sign.

## Main result

* `FurtherProofs.PropertyP.IsCoverField.exists_ends`
-/

open scoped Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {a : Fin 2 → ℤˣ} {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]} {w : ℂ × curveRoots.Cover → FormSpace}
  {κ : ℂ} {l : Fin 3} {q : ℂ × curveRoots.Cover}

/-- The parts of a quotient near a limit with a single component. -/
theorem norm_formRe_sub_le {c : Fin 3 → ℂ} {s : ℝ} (hc : ∀ j, j ≠ l → c j = 0) (hs : κ * c l = s)
    (hq : curveRoots.proj q.2 ∈ ordinary 2) {B η : ℝ}
    (hB : ∀ j, ‖sheetForm j q.2‖ ≤ B ∧ ‖(sheetForm j q.2)⁻¹‖ ≤ B)
    (hη : ∀ j, ‖sheetMap u q.2 j (w q) - c j‖ ≤ η) :
    ‖formRe u κ l w q - s • partUnit l‖ ≤ 3 * (‖κ‖ * (B * B * η)) ∧
      ‖formIm u κ l w q‖ ≤ 3 * (‖κ‖ * (B * B * η)) := by
  set G : Fin 3 → ℂ := fun j =>
    κ * (sheetForm l q.2 * (sheetForm j q.2)⁻¹ * (sheetMap u q.2 j (w q) - c j))
  have h1 : ∀ j, κ * sheetForm l q.2 * coordCoeff u (fun k => w q k.succ) q.2 j =
      G j + if j = l then (s : ℂ) else 0 := fun j => by
    have h2 := sheetForm_ne_zero hq j
    simp only [G, sheetMap_apply]
    split_ifs with hj
    · subst hj
      rw [← hs]
      field_simp
      ring
    · rw [hc j hj]
      field_simp
      ring
  have h2 : ∀ j, ‖G j‖ ≤ ‖κ‖ * (B * B * η) := fun j => by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB j).1
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (hB l).1 (hB j).2 (norm_nonneg _) hB0)
      (hη j) (norm_nonneg _) (mul_nonneg hB0 hB0)) (norm_nonneg κ)
  have h3 : ∀ f : ℂ → ℝ, (∀ z, |f z| ≤ ‖z‖) →
      ‖∑ j, f (G j) • partUnit j‖ ≤ 3 * (‖κ‖ * (B * B * η)) := fun f hf => by
    refine (norm_sum_le_of_le (n := fun _ => ‖κ‖ * (B * B * η)) _ fun j _ => ?_).trans_eq (by simp)
    rw [norm_smul, norm_partUnit, mul_one]
    exact (hf _).trans (h2 j)
  constructor
  · refine (congrArg norm ?_).trans_le (h3 _ Complex.abs_re_le_norm)
    rw [formRe_eq_sum, sub_eq_iff_eq_add]
    simp only [h1, Complex.add_re, add_smul, Finset.sum_add_distrib]
    congr 1
    simp [apply_ite Complex.re]
  · refine (congrArg norm ?_).trans_le (h3 _ Complex.abs_im_le_norm)
    rw [formIm_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1]
    split_ifs <;> simp

/-- Gauge transformations of the quotient. -/
theorem formRe_twistForm {g : ℂ × curveRoots.Cover → ℍ[ℝ]} (hw : w q ∈ imaginaryForms)
    (hg : twistForm g q (w q) ∈ imaginaryForms) :
    formRe u κ l (fun z => twistForm g z (w z)) q = g q * formRe u κ l w q * (g q)⁻¹ ∧
      formIm u κ l (fun z => twistForm g z (w z)) q = g q * formIm u κ l w q * (g q)⁻¹ := by
  have h1 : coordRe u (fun k => twistForm g q (w q) k.succ) q.2 =
      g q * coordRe u (fun k => w q k.succ) q.2 * (g q)⁻¹ := by
    rw [coordRe_eq_sum fun k => hg k.succ, coordRe_eq_sum fun k => hw k.succ]
    simp [Finset.mul_sum, Finset.sum_mul]
  have h2 : coordIm u (fun k => twistForm g q (w q) k.succ) q.2 =
      g q * coordIm u (fun k => w q k.succ) q.2 * (g q)⁻¹ := by
    rw [← neg_inj, neg_coordIm_eq_sum fun k => hg k.succ, ← neg_mul, ← mul_neg,
      neg_coordIm_eq_sum fun k => hw k.succ]
    simp [Finset.mul_sum, Finset.sum_mul]
  simp only [formRe, formIm, h1, h2]
  constructor <;> simp [mul_add, add_mul, mul_sub, sub_mul]

/-- **The ends** of an element of the cokernel.  The quotient by one of the twisted holomorphic
forms tends to a unit quaternion on the left.  On the right, after the gauge transformation, it
tends to the same one up to a sign. -/
theorem IsCoverField.exists_ends {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} (h : IsCoverField hn a A w)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) (ha : a ≠ 1) {K δ : ℝ}
    (hA : HasFlatEnds n u a K δ A) (hδ : 0 < δ) (hw : w ≠ 0) {C b : ℝ} (hb : b < Real.pi)
    (hC : ∀ z, ‖w z‖ ≤ C * Real.exp (b * |z.1.re|)) :
    ∃ (l : Fin 3) (σ : ℤˣ) (κ : ℂ) (ε : ℝ), 0 < ε ∧ quaternionSign a l = 1 ∧
      ∀ p₀, curveRoots.proj p₀ ∈ ordinary 2 → ∃ C, ∀ᶠ p in 𝓝 p₀,
        (∀ z, ∑ j, (κ * sheetForm l p * coordCoeff u (fun k => w (z, p) k.succ) p j) ^ 2 = 1) ∧
        (∀ z : ℂ, z.re ≤ 2 → ‖formRe u κ l w (z, p) - partUnit l‖ ≤ C * Real.exp (-(ε * |z.re|)) ∧
          ‖formIm u κ l w (z, p)‖ ≤ C * Real.exp (-(ε * |z.re|))) ∧
        ∀ z : ℂ, 2 ≤ z.re → ‖rightGauge a z.im p * formRe u κ l w (z, p) -
            (σ : ℤ) • partUnit l * rightGauge a z.im p‖ ≤ C * Real.exp (-(ε * |z.re|)) ∧
          ‖formIm u κ l w (z, p)‖ ≤ C * Real.exp (-(ε * |z.re|)) := by
  obtain ⟨l, hl⟩ := exists_quaternionSign_eq ha
  set g : ℂ × curveRoots.Cover → ℍ[ℝ] := fun z => rightGauge a z.1.im z.2
  have hg : ∀ z, ‖g z‖ = 1 := fun z => norm_rightGauge a z.1.im z.2
  have h' := h.gaugeTransform
  have hw' : (fun z => twistForm g z (w z)) ≠ 0 := fun h0 => hw (funext fun z => norm_eq_zero.1 (by
    rw [← norm_twistForm_apply (hg z), congrFun h0 z]
    exact norm_zero))
  have hC' : ∀ z, ‖twistForm g z (w z)‖ ≤ C * Real.exp (b * |z.1.re|) := fun z =>
    (norm_twistForm_apply (hg z) _).trans_le (hC z)
  obtain ⟨c, hc, hc0, hlim⟩ := h.exists_sheetMap_limit hu hw (σ := -1) (T := -2) (by simp) hδ
    (fun k z hz => hA.left k (by linarith)) hb hC
  obtain ⟨c', hc', hc0', hlim'⟩ := h'.exists_sheetMap_limit hu hw' (σ := 1) (T := 2) (by simp) hδ
    (fun k z hz => hA.norm_gaugeTransform_le k (by linarith)) hb hC'
  have h1 : ∀ {c : Fin 3 → ℂ}, c ≠ 0 → (∀ j, quaternionSign a j = -1 → c j = 0) →
      c l ≠ 0 ∧ ∀ j, j ≠ l → c j = 0 := fun {c} hc hc0 =>
    ⟨fun h0 => hc (funext fun j => (eq_or_ne j l).elim (fun hj => hj ▸ h0) fun hj =>
      hc0 j (hl j hj)), fun j hj => hc0 j (hl j hj)⟩
  obtain ⟨hcl, hcj⟩ := h1 hc hc0
  obtain ⟨hcl', hcj'⟩ := h1 hc' hc0'
  -- the squares
  have h2 : ∀ {c : Fin 3 → ℂ} {p}, (∀ j, j ≠ l → c j = 0) →
      ∑ j, (c j / sheetForm j p) ^ 2 = (c l / sheetForm l p) ^ 2 := fun hc =>
    Finset.sum_eq_single l (fun j _ hj => by rw [hc j hj, zero_div, zero_pow two_ne_zero]) (by simp)
  have h3 : ∀ p, curveRoots.proj p ∈ ordinary 2 → ∀ z,
      ∑ j, coordCoeff u (fun k => w (z, p) k.succ) p j ^ 2 = (c l / sheetForm l p) ^ 2 :=
    fun p hp z => by
      obtain ⟨B, hB⟩ := hlim p hp
      rw [h.sum_coordCoeff_sq_eq hu (by simp) (half_pos hδ) hb hC hp hB.self_of_nhds z, h2 hcj]
  have h4 : c' l ^ 2 = c l ^ 2 := by
    obtain ⟨r, hr⟩ := (dense_ordinary 2).nonempty
    obtain ⟨p, rfl⟩ := surjective_proj_curveRoots r
    obtain ⟨B, hB⟩ := hlim' p hr
    obtain ⟨v, hv⟩ := exists_sum_coordCoeff_sq hn hu hr
    have h5 := h'.sum_coordCoeff_sq_eq hu (by simp) (half_pos hδ) hb hC' hr hB.self_of_nhds 0
    rw [h2 hcj', hv _ (h'.mem _) (h'.isNormalFree.sum_smul (0, p)), formSquare_twistForm (hg _),
      ← hv _ (h.mem _) (h.isNormalFree.sum_smul (0, p)), h3 p hr, div_pow, div_pow] at h5
    exact ((div_left_inj' (pow_ne_zero 2 (sheetForm_ne_zero hr l))).1 h5).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, c' l = (σ : ℤ) * c l := (sq_eq_sq_iff_eq_or_eq_neg.1 h4).elim
    (fun h => ⟨1, by simp [h]⟩) fun h => ⟨-1, by simp [h]⟩
  refine ⟨l, σ, (c l)⁻¹, δ / 2, half_pos hδ, (Int.units_eq_one_or _).resolve_right fun h0 =>
    hcl (hc0 l h0), fun p₁ hp₁ => ?_⟩
  obtain ⟨B, hB⟩ := hlim p₁ hp₁
  obtain ⟨B', hB'⟩ := hlim' p₁ hp₁
  obtain ⟨D, hD⟩ := exists_norm_sheetForm_le hp₁
  refine ⟨3 * (‖(c l)⁻¹‖ * (D * D * (|B| + |B'|))), ?_⟩
  filter_upwards [hB, hB', hD, RootData.continuous_proj.continuousAt.eventually
    ((isOpen_ordinary 2).mem_nhds hp₁)] with p hB hB' hD hp
  refine ⟨fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · simp only [mul_pow _ (coordCoeff _ _ _ _), ← Finset.mul_sum, h3 p hp]
    have := sheetForm_ne_zero hp l
    field_simp
  · have h5 := norm_formRe_sub_le (u := u) (w := w) (κ := (c l)⁻¹) (s := 1) (q := (z, p)) hcj
      (by simp [hcl]) hp hD fun j => (hB j z (by linarith)).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self B).trans (le_add_of_nonneg_right (abs_nonneg B'))) (Real.exp_nonneg _))
    rw [one_smul] at h5
    exact ⟨h5.1.trans_eq (by ring), h5.2.trans_eq (by ring)⟩
  · have h5 := norm_formRe_sub_le (u := u) (w := fun z => twistForm g z (w z)) (κ := (c l)⁻¹)
      (s := (σ : ℤ)) (q := (z, p)) hcj' (by rw [hσ]; field_simp; simp) hp hD fun j =>
        (hB' j z (by linarith)).trans (mul_le_mul_of_nonneg_right ((le_abs_self B').trans
          (le_add_of_nonneg_left (abs_nonneg B))) (Real.exp_nonneg _))
    obtain ⟨h6, h7⟩ := formRe_twistForm (u := u) (κ := (c l)⁻¹) (l := l) (h.mem (z, p))
      (h'.mem (z, p))
    rw [h6, h7] at h5
    have h8 : rightGauge a z.im p * formRe u (c l)⁻¹ l w (z, p) -
        (σ : ℤ) • partUnit l * rightGauge a z.im p = (g (z, p) * formRe u (c l)⁻¹ l w (z, p) *
          (g (z, p))⁻¹ - ((σ : ℤ) : ℝ) • partUnit l) * g (z, p) := by
      rw [sub_mul, inv_mul_cancel_right₀ (norm_ne_zero_iff.1 (by rw [hg]; exact one_ne_zero)),
        Int.cast_smul_eq_zsmul]
    have h9 : ∀ x, ‖g (z, p) * x * (g (z, p))⁻¹‖ = ‖x‖ := fun x => by simp [hg]
    rw [h8, norm_mul, hg, mul_one]
    exact ⟨h5.1.trans_eq (by ring), (h9 _).symm.trans_le (h5.2.trans_eq (by ring))⟩

end FurtherProofs.PropertyP
