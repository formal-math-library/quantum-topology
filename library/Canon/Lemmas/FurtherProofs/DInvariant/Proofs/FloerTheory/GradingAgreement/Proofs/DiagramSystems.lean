import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.MovedTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.PairStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Realisation

/-!
# Systems of a diagram and steps of pairs

A diagram of a rational homology sphere, read on an oriented surface, gives an admissible pair
that it realises with the sign one.  On admissible pairs, the vanishing of a defect at some
realisation of sign one passes along a dual pair in either system.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.isAdmissiblePair_read`,
  `isRealisedBy_read`: the pair of a diagram.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.vanishesSomewhere_stepRight`,
  `vanishesSomewhere_stepLeft`: the steps. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FloerAnalysis Manifold3 FloerTheory.GradingDefect
  FurtherProofs.DInvariant.FloerTheory.GradingDefect

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open _root_.FloerTheory _root_.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

section Read

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- A diagram of a rational homology sphere, read on a surface, is an admissible pair. -/
theorem isAdmissiblePair_read [RiemannSurface S] (hY : IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (h : g = D.genus + 1 - 1) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    {z : S} (hz : e z = D.basepoint) :
    IsAdmissiblePair (fun i => e.symm ∘ D.lower (Fin.cast h i))
      (fun i => e.symm ∘ D.upper (Fin.cast h i)) z := by
  subst h
  obtain rfl : z = e.symm D.basepoint := by rw [← hz, e.symm_apply_apply]
  obtain ⟨-, ha, hb, hab⟩ := isAttachingFamily_diagram D
  have ha' := MirrorDegree.isAttachingFamily_moved (g := e.symm) ha
  have hb' := MirrorDegree.isAttachingFamily_moved (g := e.symm) hb
  have hab' := isTransversePair_diffeomorph_comp e.symm (fun i => (ha.1 i).contMDiff)
    (fun i => (hb.1 i).contMDiff) hab
  have hr : ∀ c : Circle → D.Surface, range (e ∘ e.symm ∘ c) = range c := fun c => by
    simp [comp_def]
  exact ⟨ha', hb', hab', (isRationalHomologySphere_iff_det_ne_zero D rfl e.toHomeomorph ha' hb'
    hab' (fun i => hr (D.lower i)) fun i => hr (D.upper i)).1 hY⟩

omit [CompactSpace Y] in
/-- A diagram realises the pair read from it by an orientation preserving diffeomorphism. -/
theorem isRealisedBy_read (D : AnalyticDiagram o) (h : g = D.genus + 1 - 1)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) {z : S}
    (hz : e z = D.basepoint) :
    IsRealisedBy (fun i => e.symm ∘ D.lower (Fin.cast h i))
      (fun i => e.symm ∘ D.upper (Fin.cast h i)) z 1 D := by
  refine ⟨by omega, e, fun x => by simpa using he x, ?_, ?_, hz⟩ <;> subst h <;>
    simp [comp_def]

end Read

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {f : DegreeFamily} {a a' b c : Fin g → Circle → S} {z : S}

/-- **A step of the second system.** -/
theorem vanishesSomewhere_stepRight (hf : IsDefect f) (hS : _root_.Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) (hab : IsAdmissiblePair a b z) (hac : IsAdmissiblePair a c z)
    (hdual : ∃ σ : Equiv.Perm (Fin g), IsDualPair b fun i => c (σ i))
    (htriple : circleSet a ∩ circleSet b ∩ circleSet c = ∅)
    (h : VanishesSomewhere f a b z 1) : VanishesSomewhere f a c z 1 := by
  obtain ⟨σ, hσ⟩ := hdual
  exact hac.vanishesSomewhere hS (Or.inl rfl) (vanishesAt_of_dualPair hf hg hab hac hσ htriple h)

/-- **A step of the first system**, through the exchange. -/
theorem vanishesSomewhere_stepLeft (hf : IsDefect f) (hS : _root_.Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) (hab : IsAdmissiblePair a b z) (hab' : IsAdmissiblePair a' b z)
    (hdual : ∃ σ : Equiv.Perm (Fin g), IsDualPair a fun i => a' (σ i))
    (htriple : circleSet a ∩ circleSet a' ∩ circleSet b = ∅)
    (h : VanishesSomewhere f a b z 1) : VanishesSomewhere f a' b z 1 := by
  obtain ⟨σ, hσ⟩ := hdual
  have hat : VanishesAt f b a' z (-1) := vanishesAt_of_dualPair hf hg hab.symm hab'.symm hσ
    (by rwa [inter_assoc, inter_comm]) (vanishesSomewhere_swap hf (by omega) h)
  exact hab'.vanishesSomewhere hS (Or.inl rfl) 
    (neg_neg (1 : ℝ) ▸ vanishesAt_swap hf (by omega) hat)

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
