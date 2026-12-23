import Canon.Lemmas.Links3.Proofs.Heegaard.Moves
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.BetaPush
import Canon.Published3.HeegaardDiagram.BetaMove

/-!
# Isotopies of systems of curves and moves of the `β`-circles

A smooth surface with a system of curves is carried to a Riemann surface by a diffeomorphism. The
isotopies of the system are then the isotopies of a pointed diagram on the Riemann surface, and the
moves of the `β`-circles of a diagram are the `β`-moves there. On the smooth surface the circles of
a family are numbered subsets, on the Riemann surface only the set of the images counts. By
`Published3.Links.Heegaard.exists_isIsomorphism` every diagram with circles is isomorphic to one on
a Riemann surface.

## Main results

* `Published3.Links.Heegaard.isIsotopic_iff`: isotopic systems of curves and isotopic diagrams.
* `Published3.Links.Heegaard.IsIsomorphism.isBetaMove_iff`: the two notions of a move of the
  `β`-circles agree.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Heegaard

open Canon Canon.Floer.Heegaard

/-- **Isotopies.** Let a diffeomorphism `Θ` carry a system `c` of disjoint curves with its base
points to the pointed diagram `D`. Then a diagram `D'` is isotopic to `D` exactly when `Θ`, followed
by a biholomorphism of the Riemann surfaces, carries some system isotopic to `c` to `D'`. -/
theorem isIsotopic_iff {D D' : FloerAnalysis.PointedDiagram} {X : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {m k : ℕ}
    {c : CurveSystem X m k} {Θ : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ D.Surface}
    (hcα : Pairwise (Disjoint on c.alpha)) (hcβ : Pairwise (Disjoint on c.beta))
    (hα : (range fun i => Θ '' c.alpha i) = range (range ∘ D.lower))
    (hβ : (range fun i => Θ '' c.beta i) = range (range ∘ D.upper))
    (hw : Θ '' range c.base = range D.w) :
    D.IsIsotopic ∅ D' ∅ ↔
      ∃ (c' : CurveSystem X m k) (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface), c.IsIsotopic c' ∧
        (range fun i => (e ∘ Θ) '' c'.alpha i) = range (range ∘ D'.lower) ∧
        (range fun i => (e ∘ Θ) '' c'.beta i) = range (range ∘ D'.upper) ∧
        (e ∘ Θ) '' range c'.base = range D'.w := by
  have himg : ∀ (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) {a : Fin m → Set X}
      {γ : Fin D.d → Circle → D.Surface}, (range fun i => Θ '' a i) = range (range ∘ γ) →
      (range fun i => (e ∘ Θ) '' a i) = range fun i => range (e ∘ γ i) := fun e a γ h => by
    rw [range_image_comp, h, ← range_comp]
    simp only [comp_def, ← range_comp]
  let ψ (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ D'.Surface :=
    Θ.trans (FloerAnalysis.MOV.realDiffeomorph e)
  constructor
  · rintro ⟨e, hew, -, hl, hu⟩
    have hw' : (e ∘ Θ) '' range c.base = range D'.w := by rw [image_comp, hw, hew]
    rw [union_empty, ← hw'] at hl hu
    obtain ⟨a, ha, -, har⟩ := exists_isCircleIsotopy (Θ := ψ e) hl hcα (himg e hα)
    obtain ⟨b, hb, -, hbr⟩ := exists_isCircleIsotopy (Θ := ψ e) hu hcβ (himg e hβ)
    exact ⟨⟨a, b, c.base⟩, e, ⟨rfl, ha, hb⟩, har, hbr, hw'⟩
  · rintro ⟨c', e, ⟨hb, hl, hu⟩, hα', hβ', hw'⟩
    rw [hb] at hw'
    have hd : ∀ {γ : Fin D.d → Circle → D.Surface},
        (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) →
        Pairwise (Disjoint on fun i => range (e ∘ γ i)) := fun h i j hij => by
      simpa only [range_comp] using (disjoint_image_iff (f := ⇑e) e.injective).2 (h hij)
    refine ⟨e, ?_, image_empty _, ?_, ?_⟩
    · rw [← hw, ← image_comp, hw']
    · rw [union_empty, ← hw']
      exact isSmoothCircleIsotopy_of (Θ := ψ e) hl hcα (hd D.lower_disjoint) (himg e hα) hα'
    · rw [union_empty, ← hw']
      exact isSmoothCircleIsotopy_of (Θ := ψ e) hu hcβ (hd D.upper_disjoint) (himg e hβ) hβ'

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A diagram on the surface of `H` determines its curves. -/
theorem isCurveChange_unique {H H' : PointedHeegaardDiagram}
    {c c' : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    (h : H.IsCurveChange c H') (h' : H.IsCurveChange c' H') : c = c' := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h'
  cases h
  rfl

/-- The base points lie off the circles. -/
theorem disjoint_base (H : PointedHeegaardDiagram) {A : Set H.surface}
    (hA : A ⊆ H.curves.alphaUnion ∪ H.curves.betaUnion) : Disjoint A (range H.curves.base) := by
  refine disjoint_left.2 ?_
  rintro _ hx ⟨i, rfl⟩
  exact H.base_mem_complement i (hA hx)

/-- **Moves of the `β`-circles.** Let a smooth diagram `H` be isomorphic to the pointed diagram `D`,
and let `D'` be a pointed diagram on the same Riemann surface with the same base points. Then the
circles of `D'` arise from those of `D` by a `β`-move exactly when a move of the `β`-circles of `H`
leads to a diagram whose circles go to those of `D'`. -/
theorem IsIsomorphism.isBetaMove_iff {H : PointedHeegaardDiagram}
    {D D' : FloerAnalysis.PointedDiagram}
    {Φ : H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D).surface} (hΦ : IsIsomorphism Φ)
    (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) (he : e '' range D.w = range D'.w) :
    HeegaardDiagram.IsBetaMove D'.w (fun i => e ∘ D.lower i) (fun i => e ∘ D.upper i)
        D'.lower D'.upper ↔
      ∃ c H', H.IsCurveChange c H' ∧ H.IsBetaMove H' ∧
        (range fun i => (e ∘ Φ) '' c.alpha i) = range (range ∘ D'.lower) ∧
        (range fun i => (e ∘ Φ) '' c.beta i) = range (range ∘ D'.upper) := by
  let Ω : (smoothDiagram D).surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ (smoothDiagram D').surface :=
    (toPlane D.Surface).symm.trans
      ((FloerAnalysis.MOV.realDiffeomorph e).trans (toPlane D'.Surface))
  have hΩ : IsOrientationPreserving (smoothDiagram D).orientation (smoothDiagram D').orientation
      Ω := (isOrientationPreserving_iff rfl).2 (isOrientationPreservingOn_realDiffeomorph e)
  let Θ : H.surface ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ D'.Surface := (Φ.trans Ω).trans (toPlane D'.Surface).symm
  have hα : (range fun i => Θ '' H.curves.alpha i) = range fun i => range (e ∘ D.lower i) :=
    (range_image_comp e Φ _).trans <| (congrArg (image (image e)) hΦ.range_alpha).trans <|
      (range_comp _ _).symm.trans (range_image_alpha D e)
  have hβ : (range fun i => Θ '' H.curves.beta i) = range fun i => range (e ∘ D.upper i) :=
    (range_image_comp e Φ _).trans <| (congrArg (image (image e)) hΦ.range_beta).trans <|
      (range_comp _ _).symm.trans (range_image_beta D e)
  have hw : Θ '' range H.curves.base = range D'.w := by
    rw [← he]
    exact (image_comp e Φ _).trans (congrArg (image e) hΦ.image_base)
  have hd : Pairwise (Disjoint on fun i => range (e ∘ D.upper i)) := fun i j hij => by
    simpa only [range_comp] using
      (disjoint_image_iff (f := ⇑e) e.injective).2 (D.upper_disjoint hij)
  rw [HeegaardDiagram.IsBetaMove, ← hw]
  constructor
  · rintro ⟨ha, h⟩
    obtain ⟨b, hb, hbd, hbr⟩ : ∃ b : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
        (CurveSystem.IsCircleIsotopy H.curves.base H.curves.beta b ∨
          CurveSystem.IsCircleSlide H.curves.base H.curves.beta b) ∧ Pairwise (Disjoint on b) ∧
        (range fun i => Θ '' b i) = range fun i => range (D'.upper i) := by
      rcases h with h | h
      · exact (exists_isCircleIsotopy h H.beta_disjoint hβ).imp fun b hb => ⟨Or.inl hb.1, hb.2⟩
      · exact (exists_isCircleSlide h H.beta_disjoint hd D'.upper_disjoint
          (fun i => e.continuous.comp (D.upper_isSmoothEmbedding i).contMDiff.continuous)
          (fun i => (D'.upper_isSmoothEmbedding i).contMDiff.continuous) hβ).imp
            fun b hb => ⟨Or.inr hb.1, hb.2⟩
    obtain ⟨H', -, hH', -⟩ := exists_isCurveChange (K := smoothDiagram D') (Θ := Φ.trans Ω)
      (hΩ.comp hΦ.isOrientationPreserving (Ω.contMDiff.mdifferentiable (by simp))
        (Φ.contMDiff.mdifferentiable (by simp))) hw
      (hα.trans (ha.symm.trans (range_alpha_smoothDiagram D').symm))
      (hbr.trans (range_beta_smoothDiagram D').symm) H.alpha_disjoint hbd
    have hself := CurveSystem.isCircleIsotopy_self H.alpha_circle H.alpha_disjoint fun i =>
      disjoint_base H ((subset_iUnion H.curves.alpha i).trans subset_union_left)
    exact ⟨_, H', hH', ⟨_, hH', rfl, hb.imp (fun h => ⟨rfl, hself, h⟩)
      fun h => ⟨rfl, Or.inr ⟨h, rfl⟩⟩⟩, hα.trans ha.symm, hbr⟩
  · rintro ⟨c, H', hH', ⟨c₂, hH₂, hα₂, h⟩, ha, hb⟩
    obtain rfl := isCurveChange_unique hH' hH₂
    refine ⟨ha.symm.trans (hα₂ ▸ hα), ?_⟩
    have hself := CurveSystem.isCircleIsotopy_self H.beta_circle H.beta_disjoint fun i =>
      disjoint_base H ((subset_iUnion H.curves.beta i).trans subset_union_right)
    have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
    have : IsManifold 𝓘(ℝ, ℂ) ∞ D'.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
    rcases h with ⟨-, -, h⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact Or.inl (isSmoothCircleIsotopy_of (Θ := Θ) h H.beta_disjoint hd hβ hb)
    · exact Or.inl (isSmoothCircleIsotopy_of (Θ := Θ) hself H.beta_disjoint hd hβ (h ▸ hb))
    · obtain ⟨-, -, -, hcd, -⟩ := hH'
      exact Or.inr (isSmoothHandleslide_of (Θ := Θ) h H.beta_disjoint hcd hd D'.upper_disjoint
        (fun i => isSmoothEmbedding_comp (FloerAnalysis.MOV.realDiffeomorph e)
          (D.upper_isSmoothEmbedding i)) D'.upper_isSmoothEmbedding hβ hb)

end Published3.Links.Heegaard
