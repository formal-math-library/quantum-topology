/-
A path of contact forms from a form against which one function turns to one for another function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms

/-!
# From one turning form to another

* `ContactClass.isContactIsotopic_of_segment`: forms joined by a segment of contact forms are
  isotopic.
* `ContactClass.exists_isContactIsotopic_crossTerm_pos`: a contact form whose cross term with a form
  `η₀` is positive is isotopic to one whose cross term with `η₁` is, if `η₀` and `η₁` are close
  enough.
-/

open Set Filter Module GaugeAnalysis.ContactExistence Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The cross term is symmetric. -/
theorem crossTerm_comm (α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    crossTerm α β = crossTerm β α := add_comm _ _

/-- The cross term of a form with itself is twice its contact volume. -/
theorem crossTerm_self (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M)
    (v : Fin 3 → TangentSpace (𝓡 3) x) : crossTerm α α x v = 2 * contactVolume α x v := by
  rw [two_mul]
  rfl

/-- The cross term with a multiple of a form. -/
theorem crossTerm_smul (c : ℝ) (x : M) (v : Fin 3 → TangentSpace (𝓡 3) x) :
    crossTerm α (c • β) x v = c * crossTerm α β x v := by
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [hv, crossTerm, crossTerm, Manifold.extDeriv_smul]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_two,
    ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

variable [CompactSpace M]

/-- On a compact manifold a large multiple of a non-negative three-form outweighs another that is
positive at its zeros. -/
theorem exists_isPositiveAt_add_smul_of_nonneg
    {Ω Ω' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hΩ : Manifold.IsSmoothForm (𝓡 3) Ω) (hΩ' : Manifold.IsSmoothForm (𝓡 3) Ω')
    (h0 : ∀ x, IsNonnegAt o Ω' x) (h : ∀ x, IsPositiveAt o Ω x ∨ IsPositiveAt o Ω' x) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x, IsPositiveAt o (Ω + N • Ω') x := by
  have hmono : ∀ {N N' : ℝ}, N ≤ N' → ∀ x, IsPositiveAt o (Ω + N • Ω') x →
      IsPositiveAt o (Ω + N' • Ω') x := fun {N N'} hN x hx b hb => by
    have h1 := hx b hb
    have h2 := mul_le_mul_of_nonneg_right hN (h0 x b hb)
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 ⊢
    linarith
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover
    (fun k : ℕ => {x | IsPositiveAt o (Ω + (k : ℝ) • Ω') x})
    (fun k => isOpen_setOf_isPositiveAt (hΩ.add (hΩ'.const_smul k)))
    (fun x _ => by
      obtain ⟨b, hb⟩ := exists_positive_basis o x
      rcases h x with h1 | h1
      · refine mem_iUnion.2 ⟨0, ?_⟩
        simpa using h1
      · obtain ⟨k, hk⟩ := exists_nat_gt (-Ω x (frame b) / Ω' x (frame b))
        refine mem_iUnion.2 ⟨k, (isPositiveAt_iff _ hb).2 ?_⟩
        have h1 := (div_lt_iff₀ (h1 b hb)).1 hk
        simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        linarith)
    (directed_of_isDirected_le fun i j hij x hx => hmono (by exact_mod_cast hij) x hx)
  exact ⟨k, k.cast_nonneg, fun x => hk (mem_univ x)⟩

variable [T2Space M]

/-- Forms that are joined by a segment of contact forms are isotopic. -/
theorem isContactIsotopic_of_segment (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hβ : Manifold.IsSmoothForm (𝓡 3) β)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsPositiveAt o (contactVolume ((1 - s) • α + s • β)) x) :
    IsContactIsotopic o α β := by
  let s : ℝ → ℝ := Real.smoothTransition
  refine ⟨inferInstance, inferInstance, fun t => (1 - s t) • α + s t • β, fun x₀ => ?_, fun t => ?_,
    by simp [s], by simp [s]⟩
  · have hs : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => s p.1)
        (univ ×ˢ (extChartAt (𝓡 3) x₀).target) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    have hf : ∀ {γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
        Manifold.IsSmoothForm (𝓡 3) γ → ContDiffOn ℝ ∞
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Manifold.formInChartB (𝓡 3) x₀ γ p.2)
          (univ ×ˢ (extChartAt (𝓡 3) x₀).target) := fun hγ =>
      (hγ x₀).comp contDiffOn_snd fun p hp => hp.2
    refine ((((contDiffOn_const (c := (1 : ℝ))).sub hs).smul (hf hα)).add
      (hs.smul (hf hβ))).congr fun p _ => ?_
    simp only [Manifold.formInChart_add, Manifold.formInChart_smul]
    rfl
  · exact isContactForm_iff.2 ⟨(hα.const_smul _).add (hβ.const_smul _),
      h (s t) ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩⟩

/-- **From one turning form to another.**  Let `μ` be a contact form whose cross term with `η₀` is
positive, and let the cross term of `η₀` and `η₁` be non-negative.  If a form `ρ` has no negative
cross term with either, and one of `μ` and `ρ` has a positive one with `η₁` at every point, then `μ`
is isotopic to a contact form whose cross term with `η₁` is positive. -/
theorem exists_isContactIsotopic_crossTerm_pos
    {μ ρ η₀ η₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hμ : IsContactForm o μ)
    (hρ : Manifold.IsSmoothForm (𝓡 3) ρ) (hη₀ : Manifold.IsSmoothForm (𝓡 3) η₀)
    (hη₁ : Manifold.IsSmoothForm (𝓡 3) η₁) (hρ0 : ∀ x v, contactVolume ρ x v = 0)
    (hη₀0 : ∀ x v, contactVolume η₀ x v = 0) (hη₁0 : ∀ x v, contactVolume η₁ x v = 0)
    (h₀ : ∀ x, IsPositiveAt o (crossTerm μ η₀) x) (hρ₀ : ∀ x, IsNonnegAt o (crossTerm ρ η₀) x)
    (hρ₁ : ∀ x, IsNonnegAt o (crossTerm ρ η₁) x)
    (h₁ : ∀ x, IsPositiveAt o (crossTerm μ η₁) x ∨ IsPositiveAt o (crossTerm ρ η₁) x)
    (h₀₁ : ∀ x, IsNonnegAt o (crossTerm η₀ η₁) x) :
    ∃ β, IsContactIsotopic o μ β ∧ ∀ x, IsPositiveAt o (crossTerm β η₁) x := by
  obtain ⟨N, hN0, hN⟩ := exists_isPositiveAt_add_smul_of_nonneg
    (isSmoothForm_crossTerm hμ.1 hη₁) (isSmoothForm_crossTerm hρ hη₁) hρ₁ h₁
  let ν := μ + N • ρ
  have hν : Manifold.IsSmoothForm (𝓡 3) ν := hμ.1.add (hρ.const_smul N)
  have hνη : ∀ {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} x v,
      crossTerm ν η x v = crossTerm μ η x v + N * crossTerm ρ η x v := fun {η} x v => by
    rw [crossTerm_comm, crossTerm_add η hμ.1 (hρ.const_smul N), crossTerm_smul, crossTerm_comm,
      crossTerm_comm η ρ]
  have hν₀ : ∀ x, IsPositiveAt o (crossTerm ν η₀) x := fun x b hb => by
    rw [hνη]
    exact add_pos_of_pos_of_nonneg (h₀ x b hb) (mul_nonneg hN0 (hρ₀ x b hb))
  have hν₁ : ∀ x, IsPositiveAt o (crossTerm ν η₁) x := fun x b hb => by
    rw [hνη]
    exact hN x b hb
  obtain ⟨C₁, hC₁⟩ := exists_isPositiveAt_add_smul (o := o)
    ((isSmoothForm_crossTerm hμ.1 hρ).const_smul N) (isSmoothForm_crossTerm hμ.1 hη₀) h₀
  obtain ⟨C₂, hC₂⟩ := exists_isPositiveAt_add_smul (o := o) (isSmoothForm_contactVolume hν)
    (isSmoothForm_crossTerm hν hη₀) hν₀
  obtain ⟨C₃, hC₃⟩ := exists_isPositiveAt_add_smul (o := o) (isSmoothForm_contactVolume hν)
    (isSmoothForm_crossTerm hν hη₁) hν₁
  let C := max (max C₁ C₂) (max C₃ 0)
  have hC0 : 0 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC1 := hC₁ C ((le_max_left _ _).trans (le_max_left _ _))
  have hC2 := hC₂ C ((le_max_right _ _).trans (le_max_left _ _))
  have hC3 := hC₃ C ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨ν + C • η₁, FloerTheory.ContactIsotopy.isContactIsotopic_trans (β := ν + C • η₀)
    (isContactIsotopic_of_segment hμ.1 (hν.add (hη₀.const_smul C)) fun s hs x b hb => ?_)
    (isContactIsotopic_of_segment (hν.add (hη₀.const_smul C)) (hν.add (hη₁.const_smul C))
      fun s hs x b hb => ?_), fun x b hb => ?_⟩
  · rw [show (1 - s) • μ + s • (ν + C • η₀) = (1 : ℝ) • μ + (s * N) • ρ + (s * C) • η₀ by
      simp only [ν]; module, contactVolume_combination hμ.1 hρ hη₀, hρ0, hη₀0]
    have h1 := (isContactForm_iff.1 hμ).2 x b hb
    have h2 := hC1 x b hb
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h2
    nlinarith [mul_nonneg hs.1 h2.le, mul_nonneg (mul_nonneg (mul_nonneg hs.1 hN0)
      (mul_nonneg hs.1 hC0)) (hρ₀ x b hb)]
  · rw [show (1 - s) • (ν + C • η₀) + s • (ν + C • η₁) =
      (1 : ℝ) • ν + ((1 - s) * C) • η₀ + (s * C) • η₁ by module,
      contactVolume_combination hν hη₀ hη₁, hη₀0, hη₁0]
    have h2 := hC2 x b hb
    have h3 := hC3 x b hb
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h2 h3
    have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg hs1 hC0) (mul_nonneg hs.1 hC0)) (h₀₁ x b hb)
    have h5 : 0 < (1 - s) * (contactVolume ν x (frame b) + C * crossTerm ν η₀ x (frame b)) +
        s * (contactVolume ν x (frame b) + C * crossTerm ν η₁ x (frame b)) := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 h2.le) (mul_pos h h3)
    linarith
  · rw [crossTerm_comm, crossTerm_add η₁ hν (hη₁.const_smul C), crossTerm_smul, crossTerm_self,
      hη₁0, mul_zero, mul_zero, add_zero, crossTerm_comm]
    exact hν₁ x b hb

end ContactClass
