import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.HeegaardFloer.Conjugation.Multiplicity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingDefect.Defect
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.DiagramTransport

/-!
# Exchanging the two systems

The conjugate diagram `(-Σ, β, α, z)` presents the same oriented manifold as `(Σ, α, β, z)`. So a
defect of absolute gradings on a rational homology sphere vanishes on the one as soon as it does on
the other, and a surface with two systems that are realised by a diagram with orientation sign `ε`
has the exchanged systems realised by the conjugate diagram with sign `-ε`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.eq_zero_conjugateDiagram_iff`: a defect
  vanishes on the conjugate diagram exactly when it does on the diagram.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.exists_diffeomorph_conjugateDiagram`: the
  conjugate diagram realises the exchanged systems with the opposite sign. -/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Exchange.**  A defect vanishes in every structure on the conjugate of a diagram of a
rational homology sphere exactly when it does on the diagram. -/
theorem eq_zero_conjugateDiagram_iff {f : DegreeFamily} (hf : GradingDefect.IsDefect f)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o)
    (hg : 0 < D.genus) :
    (∀ t, ∀ x ∈ (conjugateDiagram D).spinGenerators t, f (conjugateDiagram D) x = 0) ↔
      ∀ t, ∀ x ∈ D.spinGenerators t, f D x = 0 := by
  have hg' : 0 < (conjugateDiagram D).genus := hg
  have hc : ∀ t : Manifold.VectorFieldClass (𝓡 3) Y,
      IsCarriedBy (Diffeomorph.refl (𝓡 3) Y ∞) t t := fun t => by
    induction t using Quotient.ind with
    | _ u => exact isCarriedBy_mk _ u.2 u.2 (fun q => by simp [mfderiv_id]; rfl) rfl rfl
  exact ⟨fun h t => hf.transport (Diffeomorph.refl (𝓡 3) Y ∞) t t (conjugateDiagram D) D hY hY
      o.preserves_diffeomorph_refl (hc t) hg' hg (h t),
    fun h t => hf.transport (Diffeomorph.refl (𝓡 3) Y ∞) t t D (conjugateDiagram D) hY hY
      o.preserves_diffeomorph_refl (hc t) hg hg' (h t)⟩

omit [CompactSpace Y] in
/-- **The exchanged systems.**  If a diffeomorphism of a surface onto that of a diagram, of
orientation sign `ε`, carries `a`, `b` and `z` to the lower circles, the upper circles and the
basepoint, one of sign `-ε` carries `b`, `a` and `z` to those of the conjugate diagram. -/
theorem exists_diffeomorph_conjugateDiagram (D : AnalyticDiagram o) {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) {ε : ℝ}
    (he : ∀ x, 0 < ε * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) :
    ∃ e' : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (conjugateDiagram D).Surface,
      (∀ x, e' x = conjugateHomeomorph D (e x)) ∧
      (∀ x, 0 < -ε * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e' x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ (i : Fin (D.genus + 1 - 1)) (c : Circle → S),
        range (e ∘ c) = range (D.upper i) → range (e' ∘ c) = range ((conjugateDiagram D).lower i)) ∧
      (∀ (i : Fin (D.genus + 1 - 1)) (c : Circle → S),
        range (e ∘ c) = range (D.lower i) → range (e' ∘ c) = range ((conjugateDiagram D).upper i)) ∧
      ∀ z, e z = D.basepoint → e' z = (conjugateDiagram D).basepoint := by
  have hh := isAntiBiholomorphic_conjugateHomeomorph D
  refine ⟨e.trans (surfaceDiffeomorph hh), fun _ => rfl, fun x => ?_, fun i c hc => ?_,
    fun i c hc => ?_, fun z hz => congrArg (conjugateHomeomorph D) hz⟩
  · have hneg : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjugateHomeomorph D) (e x) : ℂ →L[ℝ] ℂ).det < 0 := by
      refine lt_of_le_of_ne ?_ fun h0 => ?_
      · exact (det_eq_neg_normSq (f := (surfaceDeriv (conjugateHomeomorph D) (e x) : ℂ →ₗ[ℝ] ℂ))
          fun v => mfderiv_apply_eq hh.apply _ v).trans_le (neg_nonpos.2 (Complex.normSq_nonneg _))
      · exact (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
          (LinearMap.ker_eq_bot.2 (hh.injective_mfderiv (e x)))
    have hcomp : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjugateHomeomorph D ∘ e) x : ℂ →L[ℝ] ℂ).det =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjugateHomeomorph D) (e x) : ℂ →L[ℝ] ℂ).det *
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det :=
      FloerAnalysis.det_mfderiv_comp ((hh.apply.1 (e x)).mdifferentiableAt (by simp))
        ((e.contMDiff x).mdifferentiableAt (by simp))
    show 0 < -ε * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjugateHomeomorph D ∘ e) x : ℂ →L[ℝ] ℂ).det
    rw [hcomp]
    nlinarith [mul_pos (neg_pos.2 hneg) (he x)]
  · show range (conjugateHomeomorph D ∘ (e ∘ c)) = range (conjugateHomeomorph D ∘ D.upper i)
    rw [range_comp, hc, ← range_comp]
  · show range (conjugateHomeomorph D ∘ (e ∘ c)) = range (conjugateHomeomorph D ∘ D.lower i)
    rw [range_comp, hc, ← range_comp]

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
