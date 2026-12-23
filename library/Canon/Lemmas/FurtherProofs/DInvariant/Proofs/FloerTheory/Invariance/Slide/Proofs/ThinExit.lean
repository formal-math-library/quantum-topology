import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Finger.Proofs.Partners
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.StageTriangles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Slide.Proofs.ThinMatching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Slide.Spin.Proofs.SpinTuples

/-!
# Thin slides match stages

With a guard of the first system and the circles before a slide, and of all thin families, the
generators of one `Spinᶜ` structure form closed sets with antichains of domains, and small triangle
classes keep the structure.  So the matchings of a thin slide match the stages (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 9.5).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.isThinSlideMatched`: thin slides off a guard.
-/

open Set Function Filter Topology Canon HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV
  _root_.FloerAnalysis.Isotopy

open HeegaardFloer.CurveFamily

open FloerAnalysis.FlavourLevels (IsClassClosed HasDomainAntichain HasStrongDomainAntichain)

open _root_.FarFloer.Signs (SlideFrame thinFamily thinTop IsThinParam thinCorners)

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- The tuples of the class of a pair are all generators of the class on its stage. -/
theorem preimage_spinTuples_eq_spinSet (g : A.IsSystemPair a b) :
    (Subtype.val ⁻¹' A.spinTuples s a b : Set g.stage.diagram.Generator) = g.stage.spinSet s :=
  Set.ext (Finger.mem_spinTuples_iff_mem_spinSet g)

/-- **Thin slides off a guard keep matchings.** -/
theorem isThinSlideMatched [ConnectedSpace M.carrier]
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (hA : IsSide A.side) :
    IsThinSlideMatched o f s A := by
  intro K B a g Q hwK hQ hQK harc hcor hQg hthin
  have hfamily : ∀ {c : Fin A.diagram.d → Circle → A.diagram.Surface} {b'}
      (g : A.IsSystemPair c b'), IsDiagramFamily A.diagram c ∧ IsDiagramFamily A.diagram b' :=
    fun g => ⟨⟨g.lower.isSmoothEmbedding, g.lower.disjoint,
      fun k h => g.diagram.w_notMem k (.inl h), g.diagram.lower_component⟩,
      ⟨g.upper.isSmoothEmbedding, g.upper.disjoint, fun k h => g.diagram.w_notMem k (.inr h),
        g.diagram.upper_component⟩⟩
  obtain ⟨ha, hcore⟩ := hfamily g
  have hoff : ∀ {b'} (g : A.IsSystemPair a b'), IsGuard o f s A a b' Q →
      Q ∪ range A.diagram.w ⊆ offCurves (range ∘ g.diagram.lower) (range ∘ g.diagram.upper) :=
    fun g h => union_subset (subset_offCurves_of_disjoint (D := g.diagram) h.1)
      (range_subset_iff.2 g.diagram.w_notMem)
  have hfam : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsDiagramFamily A.diagram (thinFamily B' ν η) := fun B' hB' ν η P =>
    let hs := (hthin B' hB' ν η P).1
    ⟨hs.isSmoothEmbedding, hs.disjoint, fun k hk => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hk
      exact disjoint_left.1 (hs.disjoint_avoid i) hi (mem_range_self k),
      fun p hp => by
        have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
        refine existsUnique_of_exists_of_unique ⟨Fin.cast A.k_eq_one.symm 0,
          hs.isPreconnected_compl.subset_connectedComponentIn hp subset_rfl ?_⟩
          fun _ _ _ _ => Subsingleton.elim _ _
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact fun i h => disjoint_left.1 (hs.disjoint_avoid i) h (mem_range_self _)⟩
  have hpair : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      Crosses a (thinFamily B' ν η) → A.IsSystemPair a (thinFamily B' ν η) :=
    fun B' hB' ν η P hac => ⟨rfl, g.lower, (hthin B' hB' ν η P).1, hac, g.lower_bounds,
      (hthin B' hB' ν η P).2.1⟩
  obtain ⟨B', hB', ν, η, P, hc, hac, o₀, obc, q₀, hone⟩ := Slide.exists_thinMatching (F := f)
    (D := A.diagram) A.k_eq_one (Fin.cast A.k_eq_one.symm 0) B ha hcore g.crosses harc hcor hwK
    hQ hQK (disjoint_union_right.1 hQg.1).1 hfam (A.spinTuples s a)
    (fun B' hB' => by
      have haA : Disjoint (B'.chart '' segment ℝ (B'.shape.oldRight : ℂ) B'.shape.keptLeft)
          (Manifold3.circleSet a) := by rw [hB'.chart, hB'.shape]; exact harc
      filter_upwards [Slide.eventually_mem_spinTuples_thin_iff hA hwK ha haA] with ν h₁
      filter_upwards [h₁] with η h P hac hno x hx y hy hT
      have hg' := hpair B' hB' ν η P hac
      rw [← hB'.coreCurve]
      exact h (hB'.coreCurve.symm ▸ hcore) (hfam B' hB' ν η P) (hB'.coreCurve.symm ▸ g.crosses)
        hac hno
        (iff_of_true (hB'.coreCurve.symm ▸ g.stage.placed.upper_null) hg'.stage.placed.upper_null)
        s x y hx hy hT)
    (by
      have := Stage.isClassClosed_spinSet (A := g.stage) hA s
      rwa [← preimage_spinTuples_eq_spinSet g] at this)
    (((hQg.hasLoopGuard_spinTuples g hA).mono subset_rfl subset_union_left).hasDomainAntichain
      (hoff g hQg))
    (fun B' hB' ν η P hc hac => by
      have hg' := hpair B' hB' ν η P hac
      have := Stage.isClassClosed_spinSet (A := hg'.stage) hA s
      rwa [← preimage_spinTuples_eq_spinSet hg'] at this)
    (by
      by_cases hf : (-1 : ℤ) ∈ f.levels
      · exact .inr ⟨(hQg.hasStrongLoopGuard_spinTuples g hA hf).hasStrongDomainAntichain
          (hoff g hQg), fun B' hB' ν η P hc hac =>
          (hthin B' hB' ν η P).2.2.hasStrongLoopGuard_spinTuples (hpair B' hB' ν η P hac) hA hf⟩
      · exact .inl ⟨bddBelow_levels_of_neg_one_notMem hf, fun B' hB' ν η P hc hac =>
          (hthin B' hB' ν η P).2.2.hasLoopGuard_spinTuples (hpair B' hB' ν η P hac) hA⟩)
  have g' := hpair B' hB' ν η P hac
  refine ⟨B', hB', ν, η, P, g', stageMatched_of_triangles g g' (hQg.isAdmissibleFor g hA)
    ((hthin B' hB' ν η P).2.2.isAdmissibleFor g' hA) o₀ obc q₀ fun õ q hrel => ?_⟩
  obtain ⟨D₁, D₂, J, J', hJ, hJ', E, _, e, F₀, hF⟩ := hone õ q hrel
  have : Finite (withCircles ha hcore g.crosses).Generator :=
    (withCircles ha hcore g.crosses).finite_generator
  refine ⟨D₁, D₂, J, J', Fin.cast A.k_eq_one.symm 0, Fin.cast A.k_eq_one.symm 0,
    hJ, hJ', ?_, ?_⟩
  · rw [← preimage_spinTuples_eq_spinSet g, ← preimage_spinTuples_eq_spinSet g']
    exact hF.nonempty_linearEquiv
  · rw [← preimage_spinTuples_eq_spinSet g, ← preimage_spinTuples_eq_spinSet g']
    exact (hF.mapped (Int.castRingHom (ZMod 2))).nonempty_linearEquiv

end FurtherProofs.DInvariant.FloerTheory

end
