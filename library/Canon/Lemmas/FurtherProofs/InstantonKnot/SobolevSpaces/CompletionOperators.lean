/-
Operators on the completions of the smooth sections over the cylinder as operators on the weighted
Sobolev spaces.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.IntegralForms
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Operators on the weighted Sobolev spaces

Two completions of the smooth sections with compact support, with one derivative and with none, are
the weighted Sobolev spaces.  An operator on smooth sections that extends to the completions is the
operator on the Sobolev spaces that extends it.

## Main definitions and results

* `FurtherProofs.InstantonKnot.Official.IsCompletion.realisation`: the Sobolev spaces as Banach
  spaces.
* `FurtherProofs.InstantonKnot.Official.IsCompletion.realises`: the operators on them.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter Manifold MeasureTheory InstantonWeb Function
open InstantonFloer.Admissible
open FloerAnalysis.Orientation (Realisation)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official.IsCompletion

section Equivalences

variable {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] (e : U0 ≃ₗ[ℝ] W) (t : T0 ≃ₗ[ℝ] E)
  (hQ : (∀ q ∈ Q0, ∃ ℓ : W →L[ℝ] ℝ, ∀ u : U0, q u = ℓ (e u)) ∧
    ∀ u : U0, (∀ q ∈ Q0, q u = 0) → u = 0)

/-- Good unknowns and good right-hand sides that are Banach spaces. -/
private def ofEquivs : Realisation U0 T0 Q0 W E where
  emb := e
  tgt := t
  emb_injective := e.injective
  tgt_injective := t.injective
  denseRange_tgt := t.surjective.denseRange
  exists_form := hQ.1
  forms_separate := hQ.2

private theorem realises_ofEquivs {D : U → T} {L : W →L[ℝ] E}
    (h1 : ∀ u : U0, D u = t.symm (L (e u))) : (ofEquivs e t hQ).Realises D L := by
  refine ⟨?_, fun u => h1 u ▸ Subtype.mem _, fun u => ?_, fun w _ _ => ?_⟩
  · simp only [h1]
    exact ⟨fun u v => by simp, fun a u => by simp⟩
  · simp only [h1]
    exact (t.apply_symm_apply _).symm
  · exact ⟨e.symm w, e.apply_symm_apply w⟩

end Equivalences

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε : ℝ} {k : ℕ} {W E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {c : E →ₗ[ℝ] SectionClass A}
  {J : testSubmodule P →ₗ[ℝ] E} {c' : W →ₗ[ℝ] SectionClass A} {J' : testSubmodule P →ₗ[ℝ] W}

/-- The completion as the Sobolev space. -/
def sections [CompactSpace M] [CompleteSpace E] (h : IsCompletion P ε k c J) :
    sobolevSubmodule P ε k ≃ₗ[ℝ] E :=
  (LinearEquiv.ofEq _ _ h.range_eq.symm).trans (LinearEquiv.ofInjective c h.injective).symm

/-- The class of a section of the completion. -/
theorem class_sections [CompactSpace M] [CompleteSpace E] (h : IsCompletion P ε k c J)
    (u : sobolevSubmodule P ε k) :
    c (h.sections u) = u :=
  congrArg Subtype.val ((LinearEquiv.ofInjective c h.injective).apply_symm_apply
    (LinearEquiv.ofEq _ _ h.range_eq.symm u))

/-- Sections with a stronger norm. -/
theorem restrict {l : ℕ} {ν : W →L[ℝ] E} (h : IsCompletion P ε k c (ν.toLinearMap ∘ₗ J'))
    (hν : Injective ν) (hJ : DenseRange J')
    (hn : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ K : ℝ≥0, ∀ φ : testSubmodule P,
      normSq ε l i C φ ≤ K * ‖J' φ‖ₑ ^ 2)
    (hl : ∃ (s : Finset A.Index) (C : A.Index → Set (Coord 3)) (K : ℝ≥0),
      (∀ i ∈ s, IsCompact (C i) ∧ C i ⊆ A.domain i) ∧ ∀ φ : testSubmodule P,
        ‖J' φ‖ₑ ^ 2 ≤ K * ∑ i ∈ s, normSq ε l i (C i) φ) :
    IsCompletion P ε l (c ∘ₗ ν.toLinearMap) J' :=
  ⟨h.injective.comp hν, hJ, hn, hl, fun hy => h.exists_subseq ((ν.continuous.tendsto _).comp hy)⟩

variable [CompactSpace M] [CompleteSpace W] [CompleteSpace E] (h' : IsCompletion P ε 1 c' J')
  (h : IsCompletion P ε 0 c J)

/-- **The weighted Sobolev spaces as Banach spaces.** -/
def realisation :
    Realisation (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A) W E :=
  ofEquivs h'.sections h.sections <| by
    refine ⟨?_, fun u hu => h'.sections.map_eq_zero_iff.1 <|
      h'.eq_zero_of_forms ((u : SectionClass A).out_eq.trans (h'.class_sections u).symm)
        fun r hr => hu _ ⟨r, hr, rfl⟩⟩
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨ℓ, hℓ⟩ := h'.exists_form hr
    exact ⟨ℓ, fun u => hℓ _ _ ((u : SectionClass A).out_eq.trans (h'.class_sections u).symm)⟩

variable {D : (ℝ → FramePair A) → ℝ → FramePair A} {L : W →L[ℝ] E}

include h' h

/-- **Operators on smooth sections with compact support** extend to the Sobolev spaces. -/
theorem isImage_iff (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hL : ∀ φ : testSubmodule P, L (J' φ) = J ⟨D φ, hD φ φ.2⟩) (x : W) (w : SectionClass A) :
    IsImage P ε D (c' x) w ↔ w = c (L x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, v', φ, hv, rfl, hφ, hφv, hφv'⟩
    obtain ⟨y, hy, hvy⟩ := h'.exists_tendsto (φ := fun n => ⟨φ n, hφ n⟩) hφv
    obtain ⟨z, hz, hvz⟩ := h.exists_tendsto (φ := fun n => ⟨D (φ n), hD _ (hφ n)⟩) hφv'
    obtain rfl : y = x := h'.injective (hvy.symm.trans hv)
    have h1 : Tendsto (fun n => L (J' ⟨φ n, hφ n⟩)) atTop (𝓝 (L y)) :=
      (L.continuous.tendsto y).comp hy
    simp only [hL] at h1
    rw [hvz, tendsto_nhds_unique h1 hz]
  · rintro rfl
    obtain ⟨φ, hφ, -⟩ := h'.exists_seq x
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (c' x)
    obtain ⟨v', hv'⟩ := Submodule.Quotient.mk_surjective _ (c (L x))
    obtain ⟨ns, hns, hn⟩ := h'.exists_tendsToIn hφ hv
    have h1 : Tendsto (fun n => J ⟨D (φ (ns n)), hD _ (φ (ns n)).2⟩) atTop (𝓝 (L x)) := by
      have h2 : Tendsto (fun n => L (J' (φ (ns n)))) atTop (𝓝 (L x)) :=
        (L.continuous.tendsto x).comp (hφ.comp hns.tendsto_atTop)
      simpa only [hL] using h2
    obtain ⟨ms, hms, hm⟩ := h.exists_tendsToIn h1 hv'
    exact ⟨v, v', fun n => φ (ns (ms n)), hv, hv', fun n => (φ (ns (ms n))).2,
      tendsToIn_comp hn hms, hm⟩

/-- The extension of an operator on smooth sections with compact support. -/
theorem extend_eq (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hL : ∀ φ : testSubmodule P, L (J' φ) = J ⟨D φ, hD φ φ.2⟩) (x : W) :
    InstantonFloer.Admissible.extend P ε D (c' x) = c (L x) := by
  have h1 : ∃! w, IsImage P ε D (c' x) w :=
    ⟨_, (h'.isImage_iff h hD hL x _).2 rfl, fun w hw => (h'.isImage_iff h hD hL x w).1 hw⟩
  rw [InstantonFloer.Admissible.extend, dif_pos h1]
  exact (h'.isImage_iff h hD hL x _).1 h1.choose_spec.1

/-- **The realisation of an operator** on smooth sections with compact support. -/
theorem realises (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hL : ∀ φ : testSubmodule P, L (J' φ) = J ⟨D φ, hD φ φ.2⟩) :
    (h'.realisation h).Realises (InstantonFloer.Admissible.extend P ε D) L :=
  realises_ofEquivs _ _ _ fun u => by
    rw [← h'.class_sections u, h'.extend_eq h hD hL, ← h.class_sections,
      LinearEquiv.apply_symm_apply]

end FurtherProofs.InstantonKnot.Official.IsCompletion
