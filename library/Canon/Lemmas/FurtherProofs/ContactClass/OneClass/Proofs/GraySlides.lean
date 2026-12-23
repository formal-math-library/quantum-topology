/-
Gray stability keeps the common Legendrian curves of the pages.
-/
import Canon.Lemmas.Manifold.GrayStability.Kernel
import Canon.Lemmas.Manifold3.GrayStability
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CurveSlide
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.CoreForm

/-!
# Gray stability and the Legendrian curves of the pages

Two contact forms adapted to one open book are joined by contact forms that vanish on every vector
of a page on which both do.  So the field of Gray's trick is tangent to the curves in the pages that
are Legendrian for both forms, and its flow slides them along themselves.

## Main definitions

* `ContactClass.SlidesAlong ψ γ a b`: the isotopy slides an arc of the curve along itself.

## Main results

* `ContactClass.exists_isotopy_slidesAlong`: one isotopy for all common Legendrian curves.
-/

open Set Function Filter Topology Module Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ContactClass

/-- A one-form that vanishes on the kernel of a covector with values in a line, and is not zero, has
the same kernel. -/
theorem eq_zero_of_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E [⋀^Fin 1]→L[ℝ] ℝ} {D : E →L[ℝ] ℂ} {c : ℂ} (hD : ∀ v, ∃ r : ℝ, D v = r * c)
    (ha : ∃ w, a ![w] ≠ 0) (h : ∀ v, D v = 0 → a ![v] = 0) {v : E} (hv : a ![v] = 0) : D v = 0 := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨r, hr⟩ := hD v
  obtain ⟨s, hs⟩ := hD w
  have h1 := h (s • v - r • w) (by
    rw [map_sub, map_smul, map_smul, hr, hs, Complex.real_smul, Complex.real_smul]
    ring)
  rw [← GrayTrick.toLinear_apply, map_sub, map_smul, map_smul, GrayTrick.toLinear_apply,
    GrayTrick.toLinear_apply, hv, smul_zero, zero_sub, neg_eq_zero, smul_eq_mul] at h1
  rw [hr, (mul_eq_zero.1 h1).resolve_right hw, Complex.ofReal_zero, zero_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The isotopy `ψ` *slides the curve `γ` along itself* over the interval from `a` to `b`, whose
ends it fixes. -/
def SlidesAlong (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∀ t, ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ u, 0 < deriv ρ u) ∧ ρ a = a ∧ ρ b = b ∧
    ∀ u ∈ Icc a b, ψ t (γ u) = γ (ρ u)

/-- **Gray stability keeps the common Legendrian curves of the pages.**  Two contact forms are
adapted to one open book.  Then one isotopy carries the first contact structure to the second one
and slides along itself every regular curve in a page on which both forms vanish, if at its ends
both planes are tangent to the page. -/
theorem exists_isotopy_slidesAlong [T2Space M] [CompactSpace M]
    (hB : IsSupportingOpenBook.IsOpenBook o L π) (hα : IsContactForm o α)
    (hα' : IsSupportingOpenBook.IsAdapted o L π α) (hβ : IsContactForm o β)
    (hβ' : IsSupportingOpenBook.IsAdapted o L π β) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
        β (ψ 1 x) ![mfderiv (𝓡 3) (𝓡 3) (ψ 1) x v] = r * α x ![v]) ∧
      ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b →
        (∀ᶠ u in 𝓝ˢ (Icc a b), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ u ∧
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ) ≠ 0) →
        (∀ u ∈ Icc a b, γ u ∉ ⋃ i, range (L i) ∧
          dC π (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)) = 0 ∧
          α (γ u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)] = 0 ∧
          β (γ u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)] = 0) →
        (∀ u, u = a ∨ u = b → ∀ v, dC π (γ u) v = 0 → α (γ u) ![v] = 0 ∧ β (γ u) ![v] = 0) →
        SlidesAlong ψ γ a b := by
  obtain ⟨T, A, hπ, hA, hAc, rfl, rfl, hAv⟩ := exists_contactPath hB hα hα' hβ hβ'
  have hG : GrayTrick.IsGrayFamily (E := Space3) A :=
    { contDiffOn := hA
      exists_ne_zero := fun t x => (nondegenerate_of_isContactForm (hAc t) x).1
      eq_zero := fun t x => (nondegenerate_of_isContactForm (hAc t) x).2 }
  have hG' := hG.reparam Real.smoothTransition.contDiff
  obtain ⟨φ, ψ, hψ, hψφ, hφ0, hvel, hval⟩ := GrayTrick.exists_isotopy_field hG
  refine ⟨ψ, hψ, hval, fun γ a b hab hγ hγp hend t => ?_⟩
  -- the forms vanish where the two forms do, on vectors of the page
  have hpage : ∀ x ∉ ⋃ i, range (L i), ∀ v, dC π x v = 0 → A 0 x ![v] = 0 → A 1 x ![v] = 0 →
      ∀ t, A t x ![v] = 0 := fun x hx v h1 h2 h3 => hAv x v h2 h3 <| by
    rw [turningForm_bookFunction_apply hB hπ hx, h1, mul_zero, Complex.zero_im, mul_zero]
  have hab' : ∀ u, u = a ∨ u = b → γ u ∉ ⋃ i, range (L i) := fun u hu => (hγp u (by
    rcases hu with rfl | rfl
    exacts [left_mem_Icc.2 hab, right_mem_Icc.2 hab])).1
  obtain ⟨ρ, hρ, hργ⟩ := exists_slide (E := Space3) (GrayTrick.contMDiff_field hG')
    (fun t ht => hG.field_reparam_eq_zero ht) (γ := γ) (a := a) (b := b)
    hγ (fun u hu => hG'.exists_field_eq_smul finrank_euclideanSpace_fin (hγ.self_of_nhdsSet u hu).2
      fun s => hpage _ (hγp u hu).1 _ (hγp u hu).2.1 (hγp u hu).2.2.1 (hγp u hu).2.2.2 _)
    fun u hu t => hG'.field_eq_zero fun v hv s => by
      have h1 := fun v h2 => hpage _ (hab' u hu) v h2 (hend u hu v h2).1 (hend u hu v h2).2
      exact h1 v (eq_zero_of_apply_eq_zero (E := Space3) (D := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (γ u))
        (fun v => ⟨_, dC_eq_im_mul hB (hab' u hu) v⟩) (hG'.exists_ne_zero t _)
        (fun v h2 => h1 v h2 _) hv) _
  obtain ⟨h1, h2, h3, h4⟩ := hρ (Real.smoothTransition t)
  refine ⟨_, h1, h2, h3, h4, fun u hu => ?_⟩
  rw [hψφ]
  exact hργ u hu (fun s => φ s (γ u)) (hφ0 _)
    (fun s hs => hvel s ⟨by linarith [hs.1], by linarith [hs.2]⟩ _) _
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

end ContactClass
