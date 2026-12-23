/-
An arc of maps that fills an invariant set nearby consists of translates.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Orbits

/-!
# Arcs in an invariant set

Let the translations of the strip preserve a set of maps none of which is constant, and let an
injective arc in the set contain all its members in an open set.  Translation moves the maps of
the arc freely, so along the arc it is an open map, and the part of the arc inside the open set is
one orbit.

## Main results

* `FloerTheory.BorderedNice.exists_translate_eq_of_arc`: the orbit.
-/

open Metric Set Filter Function FloerAnalysis
open scoped Topology

noncomputable section

namespace FloerTheory.BorderedNice

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {M : Set C(closedBall (0 : ℂ) 1, X)} {γ : ℝ → C(closedBall (0 : ℂ) 1, X)}
  {O : Set C(closedBall (0 : ℂ) 1, X)} {a b c d : ℝ}

/-- **The arc inside is one orbit.** -/
theorem exists_translate_eq_of_arc (hinv : ∀ τ, ∀ w ∈ M, translate τ w ∈ M)
    (hne : ∀ w ∈ M, ∃ z z', w z ≠ w z') (hγ : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Icc a b)) (hmem : ∀ s ∈ Icc a b, γ s ∈ M) (hO : IsOpen O)
    (hcover : M ∩ O ⊆ γ '' Icc a b) (hsub : Ioo c d ⊆ Icc a b)
    (hin : ∀ s ∈ Ioo c d, γ s ∈ O) {s s' : ℝ} (hs : s ∈ Ioo c d) (hs' : s' ∈ Ioo c d) :
    ∃ τ, translate τ (γ s) = γ s' := by
  refine (isPreconnected_Ioo (a := c) (b := d)).induction₂
    (fun r r' => ∃ τ, translate τ (γ r) = γ r') (fun r hr => ?_) ?_ ?_ hs hs'
  rotate_left
  · rintro r₁ r₂ r₃ - - - ⟨τ, hτ⟩ ⟨σ, hσ⟩
    exact ⟨τ + σ, by rw [← Orbits.translate_translate, hτ, hσ]⟩
  · rintro r₁ r₂ - - ⟨τ, hτ⟩
    exact ⟨-τ, by rw [← hτ, Orbits.translate_translate, add_neg_cancel, Orbits.translate_zero]⟩
  -- the translates of one map of the arc that stay inside
  have hr' := hsub hr
  set w : M := ⟨γ r, hmem r hr'⟩
  let T : ℝ → M := fun τ => ⟨translate τ w.1, hinv τ _ w.2⟩
  have hT : Continuous T :=
    (Orbits.continuous_translate hinv hne).comp (Continuous.prodMk_left w)
  set U : Set ℝ := {τ | translate τ (γ r) ∈ O}
  have hU : IsOpen U := hO.preimage (continuous_subtype_val.comp hT)
  have h0 : (0 : ℝ) ∈ U := by simpa [U, Orbits.translate_zero] using hin r hr
  let φ : ℝ → ℝ := fun τ => invFunOn γ (Icc a b) (translate τ (γ r))
  have hφ : ∀ τ ∈ U, φ τ ∈ Icc a b ∧ γ (φ τ) = translate τ (γ r) := fun τ hτ => by
    obtain ⟨y, hy, he⟩ := hcover ⟨hinv τ _ w.2, hτ⟩
    exact ⟨invFunOn_mem ⟨y, hy, he⟩, invFunOn_eq ⟨y, hy, he⟩⟩
  have hφc : ContinuousOn φ U := by
    have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hemb : Topology.IsEmbedding ((Icc a b).domRestrict γ) :=
      (hγ.domRestrict.isClosedEmbedding fun p q h => Subtype.ext (hinj p.2 q.2 h)).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun τ : U => (⟨φ τ, (hφ τ τ.2).1⟩ : Icc a b) := by
      refine hemb.isInducing.continuous_iff.2 ?_
      refine ((continuous_subtype_val.comp hT).comp continuous_subtype_val).congr fun τ => ?_
      exact (hφ τ τ.2).2.symm
    exact continuous_subtype_val.comp h1
  have hφi : InjOn φ U := by
    intro τ hτ σ hσ h
    have he : translate τ (γ r) = translate σ (γ r) := by
      rw [← (hφ τ hτ).2, ← (hφ σ hσ).2, h]
    have he' := congrArg (FloerAnalysis.translate (-σ)) he
    rw [Orbits.translate_translate, Orbits.translate_translate, add_neg_cancel,
      Orbits.translate_zero] at he'
    linarith [translate_free (hne _ w.2) he']
  have hzero : φ 0 = r :=
    hinj (hφ 0 h0).1 hr' ((hφ 0 h0).2.trans (Orbits.translate_zero _))
  refine nhdsWithin_le_nhds
    (mem_of_superset ((GLUB.isOpen_image_of_injOn_real hU hφc hφi).mem_nhds
      (hzero ▸ mem_image_of_mem φ h0)) ?_)
  rintro _ ⟨τ, hτ, rfl⟩
  exact ⟨τ, (hφ τ hτ).2.symm⟩

end FloerTheory.BorderedNice
