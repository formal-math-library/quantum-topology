import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.AdmittedStages
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.StageMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.DiffeomorphismMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.ModTwo.Proofs.Relation

/-!
# Carrying stages

A diagram or a stage that a flavour admits for a `Spin^c` structure has, on the generators of the
structure, the antichain that the flavour asks for.  So a biholomorphism of two admitted stages
that commutes with the maps to the manifold, keeps the side and carries circles and basepoint
matches them (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Lemmas 4.13 and 4.14).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.admitsFlavour_pointed`: admitted diagrams have the
  antichains.
* `FurtherProofs.DInvariant.FloerTheory.stageMatched_of_biholomorph`: stages carried by a
  biholomorphism are matched. -/

open Set Function Canon HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.MOV
  FurtherProofs.DInvariant.FloerAnalysis.MOV FloerAnalysis.Degeneration

open scoped Manifold ContDiff

open FloerAnalysis.FlavourLevels

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

/-- **An admitted diagram has the antichain of the flavour** on the generators of the
structure. -/
theorem admitsFlavour_pointed {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    {o : _root_.Manifold.Orientation (𝓡 3) Y} {X : AnalyticDiagram o} {f : Flavour}
    {s : _root_.Manifold.VectorFieldClass (𝓡 3) Y} (hX : X.IsAdmissibleFor f s)
    (hd : 0 < X.genus + 1 - 1) :
    AdmitsFlavour (pointed X hd) (X.spinGenerators s) f := by
  have hidx := AnalyticBridge.hasIndexPairing X (subset_refl (X.spinGenerators s))
  by_cases hl : (-1 : ℤ) ∈ f.levels
  · exact Or.inl (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hX.1 hl) hidx)
  · exact Or.inr ⟨AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hX.2 hl) hidx,
      bddBelow_levels_of_neg_one_notMem hl⟩

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} {A B : Stage M}

omit [ConnectedSpace M.carrier] in
/-- The generators of a structure follow a diffeomorphism over the manifold that keeps the
side. -/
theorem isImageSet_spinSet_of_map_eq
    {e : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.diagram.Surface}
    (he : A.diagram.IsPointedDiffeomorphism B.diagram e) (hside : B.side = A.side)
    (hmap : B.map ∘ e = A.map) : IsImageSet e (A.spinSet s) (B.spinSet s) := by
  intro hd x y q hx hy
  obtain ⟨-, hl, hu, hw⟩ := he
  have hnum : ∀ (a : Fin A.diagram.d → Circle → A.diagram.Surface)
      (a' : Fin B.diagram.d → Circle → B.diagram.Surface),
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) →
      (Pairwise fun i j => Disjoint (range (a' i)) (range (a' j))) →
      (range fun i => range (e ∘ a i)) = range (range ∘ a') →
      ∃ σ : Fin B.diagram.d ≃ Fin A.diagram.d,
        ∀ i, range (B.map ∘ a' i) = range (A.map ∘ a (σ i)) := by
    intro a a' had had' ha
    obtain ⟨σ, hσ⟩ := FloerAnalysis.Transport.exists_equiv_of_range_eq
      (f := fun i => range (e ∘ a i)) (f' := range ∘ a') (fun i j h => by
        simp only [range_comp e] at h
        exact FloerAnalysis.Transport.injective_range_of_disjoint had
          (e.injective.image_injective h))
      (FloerAnalysis.Transport.injective_range_of_disjoint had') ha
    refine ⟨σ, fun i => ?_⟩
    rw [range_comp B.map, show range (a' i) = range (e ∘ a (σ i)) from hσ i, ← range_comp,
      ← comp_assoc, hmap]
  obtain ⟨σ, hσ⟩ := hnum _ _ A.diagram.lower_disjoint B.diagram.lower_disjoint hl
  obtain ⟨τ, hτ⟩ := hnum _ _ A.diagram.upper_disjoint B.diagram.upper_disjoint hu
  set m := Fin.cast A.k_eq_one.symm 0
  obtain ⟨m', hm'⟩ : e (A.diagram.w m) ∈ range B.diagram.w :=
    hw ▸ mem_image_of_mem _ (mem_range_self m)
  rw [Stage.mem_spinSet_iff hx.symm, Stage.mem_spinSet_iff_of_range_eq (y := A.map ∘ q) hy.symm
    σ τ (finCongr hd) (α := fun i => A.map ∘ A.diagram.lower i)
    (β := fun i => A.map ∘ A.diagram.upper i) hσ hτ (fun k => congrFun hmap _) m', hm', hside,
    show B.map (e (A.diagram.w m)) = A.map (A.diagram.w m) from congrFun hmap _]

omit [ConnectedSpace M.carrier] in
/-- A biholomorphism that carries circles and basepoint is a pointed diffeomorphism. -/
theorem isPointedDiffeomorphism_of_biholomorph
    (e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B.diagram.Surface)
    (hl : range (fun i => range (e ∘ A.diagram.lower i)) = range (range ∘ B.diagram.lower))
    (hu : range (fun i => range (e ∘ A.diagram.upper i)) = range (range ∘ B.diagram.upper))
    (hw : e '' range A.diagram.w = range B.diagram.w) :
    A.diagram.IsPointedDiffeomorphism B.diagram (realDiffeomorph e) :=
  ⟨BP.isOrientationPreservingOn_biholomorphism e, hl, hu, hw⟩

/-- **Stages carried by a biholomorphism over the manifold are matched.** -/
theorem stageMatched_of_biholomorph
    (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s)
    (hB : B.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s)
    (hside : B.side = A.side) (e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B.diagram.Surface)
    (hmap : B.map ∘ e = A.map)
    (hl : range (fun i => range (e ∘ A.diagram.lower i)) = range (range ∘ B.diagram.lower))
    (hu : range (fun i => range (e ∘ A.diagram.upper i)) = range (range ∘ B.diagram.upper))
    (hw : e '' range A.diagram.w = range B.diagram.w) : StageMatched f s A B := by
  have he := isPointedDiffeomorphism_of_biholomorph e hl hu hw
  have himg := isImageSet_spinSet_of_map_eq (s := s) he hside hmap
  have hP := Stage.isClassClosed_spinSet hA.1 s
  have hQ := Stage.isClassClosed_spinSet hB.1 s
  have hlow : closure B.side = closure A.side := by rw [hside]
  have hup : B.sideᶜ = A.sideᶜ := by rw [hside]
  exact ⟨signedMatched_of_biholomorph' (P := stagePlaced A s) (Q := stagePlaced B s) e hl hu hw
      A.k_eq_one himg A.placed.isEmbedding hmap hlow hup hP (admitsFlavour_spinSet hA) hQ
      (admitsFlavour_spinSet hB),
    signedMatched_of_biholomorph (P := stagePlaced A s) (Q := stagePlaced B s) e hl hu hw
      A.k_eq_one himg A.placed.isEmbedding hmap hlow hup hP (admitsFlavour_spinSet hA) hQ
      (admitsFlavour_spinSet hB),
    ModTwo.areLevelEquivalentOn_of_isPointedDiffeomorphism_of_admitsFlavour A.k_eq_one
      (realDiffeomorph e) he hP hQ himg (admitsFlavour_spinSet hA) (admitsFlavour_spinSet hB)⟩

end FurtherProofs.DInvariant.FloerTheory

end
