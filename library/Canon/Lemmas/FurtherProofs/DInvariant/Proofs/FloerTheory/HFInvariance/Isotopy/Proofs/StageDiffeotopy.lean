import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.AmbientDiffeotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.AdmittedStages
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.DiffeotopyMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.Segments
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.StageMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.PlusTransfer
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.ModTwo.Proofs.Relation

/-!
# Stages carried by diffeotopies of the surface

A based diffeotopy of the surface of a stage carries a pair of systems to one with a diagram that
is diffeomorphic to the first and, since it extends to an isotopy of the manifold that keeps the
sides, with the image generators of every structure.  So matchings along pointed diffeomorphisms
match the two stages.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.isImageSet_spinSet_of_carries`: the generators of a
  structure follow.
* `FurtherProofs.DInvariant.FloerTheory.stageMatched_of_isBasedDiffeotopy`: the stages are matched.
  -/

open Set Function Topology Canon HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer
  FloerAnalysis FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis.FlavourLevels

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
  {a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- The inverses of a based diffeotopy are one. -/
theorem IsBasedDiffeotopy.symm (hΦ : IsBasedDiffeotopy A Φ) :
    IsBasedDiffeotopy A fun t => (Φ t).symm :=
  ⟨hΦ.contMDiff_symm, hΦ.contMDiff,
    fun x => (Φ 0).toEquiv.symm_apply_eq.2 (hΦ.map_zero x).symm,
    fun t m => (Φ t).toEquiv.symm_apply_eq.2 (hΦ.map_w t m).symm⟩

/-- The inverse carries back. -/
theorem Carries.symm {n : ℕ} {φ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
    {c c' : Fin n → Circle → A.diagram.Surface} (h : Carries φ c c') : Carries φ.symm c' c := by
  show range (image φ.symm ∘ (range ∘ c')) = range (range ∘ c)
  rw [range_comp, ← h, ← range_comp]
  refine congrArg range (funext fun i => ?_)
  simp [image_image]

/-- Carried pairs have diffeomorphic diagrams. -/
theorem isPointedDiffeomorphism_of_carries (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b')
    (hΦ : IsBasedDiffeotopy A Φ) (ha : Carries (Φ 1) a a') (hb : Carries (Φ 1) b b') :
    g.stage.diagram.IsPointedDiffeomorphism g'.stage.diagram (Φ 1) := by
  refine ⟨FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy Φ hΦ.contMDiff hΦ.map_zero 1,
    ?_, ?_, ?_⟩
  · show range (fun i => range (Φ 1 ∘ a i)) = range (range ∘ a')
    simp only [range_comp (Φ 1)]
    exact ha
  · show range (fun i => range (Φ 1 ∘ b i)) = range (range ∘ b')
    simp only [range_comp (Φ 1)]
    exact hb
  · show Φ 1 '' range A.diagram.w = range A.diagram.w
    rw [← range_comp]
    exact congrArg range (funext (hΦ.map_w 1))

/-- **The generators of a structure follow a based diffeotopy.** -/
theorem isImageSet_spinSet_of_carries (hside : IsSide A.side) (g : A.IsSystemPair a b)
    (g' : A.IsSystemPair a' b') (hΦ : IsBasedDiffeotopy A Φ) (ha : Carries (Φ 1) a a')
    (hb : Carries (Φ 1) b b') : IsImageSet (D := g.stage.diagram)
      (D' := g'.stage.diagram) (Φ 1) (g.stage.spinSet s) (g'.stage.spinSet s) := by
  intro hd x y q hx hy
  obtain ⟨F, hF, hF0, hFside, hFmap⟩ :=
    exists_ambientDiffeotopy hside hΦ.contMDiff hΦ.contMDiff_symm hΦ.map_zero
  have hF' := _root_.Manifold.IsSmoothlyIsotopicRefl.of_family hF hF0 (φ := F 1) fun _ => rfl
  have hnum : ∀ (c c' : Fin A.diagram.d → Circle → A.diagram.Surface),
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      (Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) → Carries (Φ 1) c c' →
      ∃ σ : Fin A.diagram.d ≃ Fin A.diagram.d,
        ∀ i, range (A.map ∘ c' i) = range (F 1 ∘ A.map ∘ c (σ i)) := by
    intro c c' hc hc' hcc
    obtain ⟨σ, hσ⟩ := FloerAnalysis.Transport.exists_equiv_of_range_eq
      (f := fun i => Φ 1 '' range (c i)) (f' := range ∘ c')
      (fun i j e => FloerAnalysis.Transport.injective_range_of_disjoint hc
        ((Φ 1).injective.image_injective e))
      (FloerAnalysis.Transport.injective_range_of_disjoint hc') hcc
    refine ⟨σ, fun i => ?_⟩
    rw [range_comp A.map, show range (c' i) = Φ 1 '' range (c (σ i)) from hσ i, ← range_comp,
      ← range_comp]
    exact congrArg range (funext fun u => (hFmap 1 _).symm)
  obtain ⟨σ, hσ⟩ := hnum a a' g.lower.disjoint g'.lower.disjoint ha
  obtain ⟨τ, hτ⟩ := hnum b b' g.upper.disjoint g'.upper.disjoint hb
  have hcl : F 1 '' closure A.side = closure A.side :=
    ((F 1).toHomeomorph.image_closure _).trans (congrArg closure (hFside 1))
  have hco : F 1 '' A.sideᶜ = A.sideᶜ :=
    (image_compl_eq ⟨injective_coe (F 1), surjective_coe (F 1)⟩).trans
      (congrArg compl (hFside 1))
  set m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  rw [Stage.mem_spinSet_iff hx.symm, Stage.mem_spinSet_iff_of_range_eq (A := g'.stage)
      (y := F 1 ∘ A.map ∘ q) hy.symm σ τ (finCongr hd) (α := fun i => F 1 ∘ A.map ∘ a i)
      (β := fun i => F 1 ∘ A.map ∘ b i) hσ hτ (fun k => (hFmap 1 _).symm) m]
  show _ ↔ IsGeneratorSpinClass (closure A.side) A.sideᶜ _ _ (A.map (A.diagram.w m)) _ s
  rw [show A.map (A.diagram.w m) = F 1 (A.map (A.diagram.w m)) by rw [hFmap, hΦ.map_w]]
  rw [← hcl, ← hco]
  exact (isGeneratorSpinClass_image_iff (F 1)
    (isCarriedBy_self_of_isSmoothlyIsotopicRefl hF' s)).symm

/-- **Stages carried by based diffeotopies are matched**: a diffeotopy of the surface fixing the
basepoint which carries the circles of one admitted pair to those of another. -/
theorem stageMatched_of_isBasedDiffeotopy [ConnectedSpace M.carrier]
    (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b') (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s) (hΦ : IsBasedDiffeotopy A Φ)
    (ha : Carries (Φ 1) a a') (hb : Carries (Φ 1) b b') :
    StageMatched f s g.stage g'.stage := by
  have hside : IsSide A.side := hg.1
  have key : ∀ {c d c' d' : Fin A.diagram.d → Circle → A.diagram.Surface}
      {Ψ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
      (k : A.IsSystemPair c d) (k' : A.IsSystemPair c' d'), k.stage.IsAdmissibleFor o f s →
      k'.stage.IsAdmissibleFor o f s → IsBasedDiffeotopy A Ψ → Carries (Ψ 1) c c' →
      Carries (Ψ 1) d d' → SignedMatched f (stagePlaced k.stage s) (stagePlaced k'.stage s) := by
    intro c d c' d' Ψ k k' hk hk' hΨ hc hd
    exact SignedMatched.of_moved (P := stagePlaced k.stage s)
      (k.stage.isComplexHeegaardDiagram hk.1).isPointed.isHeegaardSplitting
      A.placed.isEmbedding (range_map k.stage) hΨ.contMDiff.continuous
      (fun t => (Ψ t).bijective) hΨ.map_zero
      (signedMatched_of_isPointedDiffeomorphism_of_admitsFlavour (Q := stagePlaced k'.stage s) (Ψ 1)
        (isPointedDiffeomorphism_of_carries k k' hΨ hc hd) A.k_eq_one
        (isImageSet_spinSet_of_carries (A := A) hk.1 k k' hΨ hc hd)
        (A.placed.isEmbedding.comp (Ψ 1).toHomeomorph.isEmbedding) rfl rfl rfl
        (Stage.isClassClosed_spinSet hk.1 s) (admitsFlavour_spinSet hk)
        (Stage.isClassClosed_spinSet hk'.1 s) (admitsFlavour_spinSet hk'))
  exact ⟨key g g' hg hg' hΦ ha hb, key g' g hg' hg hΦ.symm ha.symm hb.symm,
    ModTwo.areLevelEquivalentOn_of_isPointedDiffeomorphism_of_admitsFlavour A.k_eq_one (Φ 1)
      (isPointedDiffeomorphism_of_carries g g' hΦ ha hb)
      (Stage.isClassClosed_spinSet (A := g.stage) hside s)
      (Stage.isClassClosed_spinSet hg'.1 s) (isImageSet_spinSet_of_carries hside g g' hΦ ha hb)
      (admitsFlavour_spinSet hg) (admitsFlavour_spinSet hg')⟩

end FurtherProofs.DInvariant.FloerTheory

end
