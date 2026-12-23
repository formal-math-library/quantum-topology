import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Finger.Proofs.Partners
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Dual.Proofs.SpinTuplesSwap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Dual.Proofs.StageDual
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Dual.Proofs.StageSlideLower
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Slide.Proofs.ThinMatching

/-!
# Thin slides of the first system

Interchanging the families turns a thin slide of the first system into one of the second, whose
matchings, on the tuples of the class read with the sides exchanged, transpose to match the stages
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 9.5).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.isThinLowerSlideMatched`: the thin slides of the first
  system. -/

open Set Function Filter Topology Canon HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer
  HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV
  FloerAnalysis.Degeneration

open _root_.FloerAnalysis.Isotopy

open FloerAnalysis.FlavourLevels (IsClassClosed HasDomainAntichain HasStrongDomainAntichain)

open _root_.FarFloer.Signs (SlideFrame thinFamily IsThinParam thinTop)

open _root_.Manifold3 (circleSet)

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}

/-- **Thin slides of the first system off a guard keep matchings.** -/
theorem isThinLowerSlideMatched [ConnectedSpace M.carrier]
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (hA : IsSide A.side) :
    IsThinLowerSlideMatched o f s A := by
  intro K B b g Q hwK hQf hQK harc hcor hQ hthin
  let fam := fun {γ : Fin A.diagram.d → Circle → A.diagram.Surface} {δ}
    (h : A.IsSystemPair γ δ) => (⟨⟨h.lower.isSmoothEmbedding, h.lower.disjoint,
      fun k hk => h.diagram.w_notMem k (.inl hk), h.diagram.lower_component⟩,
      ⟨h.upper.isSmoothEmbedding, h.upper.disjoint,
      fun k hk => h.diagram.w_notMem k (.inr hk), h.diagram.upper_component⟩⟩ :
        IsDiagramFamily A.diagram γ ∧ IsDiagramFamily A.diagram δ)
  set m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hcore : IsDiagramFamily A.diagram B.coreCurve := (fam g).1
  let T := fun c => A.spinTuples s c b
  have hset : ∀ {c : Fin A.diagram.d → Circle → A.diagram.Surface} (h : A.IsSystemPair c b),
      (Subtype.val ⁻¹' T c : Set (Duality.dual h.diagram).Generator) =
        dualSet h.diagram (h.stage.spinSet s) := fun h => Set.ext fun x =>
    Finger.mem_spinTuples_iff_mem_spinSet h (Duality.dualGenerator h.diagram x)
  have hclosed : ∀ {c : Fin A.diagram.d → Circle → A.diagram.Surface} (h : A.IsSystemPair c b),
      IsClassClosed (Duality.dual h.diagram) (Subtype.val ⁻¹' T c) := fun h x y ⟨φ⟩ => by
    rw [hset h]
    exact (Stage.isClassClosed_spinSet (A := h.stage) hA s (Duality.dualGenerator h.diagram y)
      (Duality.dualGenerator h.diagram x) ⟨Duality.classEquiv φ⟩).symm
  have hfam : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsDiagramFamily A.diagram (thinFamily B' ν η) := fun B' hB' ν η P => by
    obtain ⟨hsys, -⟩ := hthin B' hB' ν η P
    have hw : ∀ k, A.diagram.w k ∉ circleSet (thinFamily B' ν η) := fun k h =>
      let ⟨i, hi⟩ := mem_iUnion.1 h
      disjoint_left.1 (hsys.disjoint_avoid i) hi (mem_range_self k)
    have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
    exact ⟨hsys.isSmoothEmbedding, hsys.disjoint, hw, fun p hp => ⟨m,
      hsys.isPreconnected_compl.subset_connectedComponentIn hp subset_rfl (hw m),
      fun _ _ => Subsingleton.elim _ _⟩⟩
  have pair : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      Crosses b (thinFamily B' ν η) → A.IsSystemPair (thinFamily B' ν η) b :=
    fun B' hB' ν η P hac => ⟨rfl, (hthin B' hB' ν η P).1, g.upper, crosses_swap hac,
      (hthin B' hB' ν η P).2.1, g.upper_bounds⟩
  have hguard : ∀ {c : Fin A.diagram.d → Circle → A.diagram.Surface} (h : A.IsSystemPair c b),
      IsGuard o f s A c b Q → ((-1 : ℤ) ∉ f.levels →
        HasLoopGuard (Duality.dual h.diagram) (range A.diagram.w) Q (Subtype.val ⁻¹' T c)) ∧
      ((-1 : ℤ) ∈ f.levels →
        HasLoopGuard (Duality.dual h.diagram) ∅ (Q ∪ range A.diagram.w)
          (Subtype.val ⁻¹' T c)) := fun h hc => by
    rw [hset h]
    exact ⟨fun _ => (IsGuard.hasLoopGuard (A := h.stage) hc hA).dual,
      fun hf => (IsGuard.hasStrongLoopGuard (A := h.stage) hc hA hf).dual⟩
  have hoff : Q ⊆ offCurves (range ∘ b) (range ∘ B.coreCurve) :=
    subset_offCurves_of_disjoint (D := Duality.dual g.diagram) (by rw [union_comm]; exact hQ.1)
  have hS₁ : HasDomainAntichain (Duality.dual g.diagram) (Subtype.val ⁻¹' T B.coreCurve) := by
    rw [hset g]
    exact (IsGuard.hasLoopGuard (A := g.stage) hQ hA).dual.hasDomainAntichain hoff
  have hlabel : ∀ B', HasSamePants B B' → ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsThinParam B' ν η → Crosses b (thinFamily B' ν η) →
      (∀ i j k, range (b i) ∩ range (B'.coreCurve j) ∩ range (thinFamily B' ν η k) = ∅) →
      ∀ x ∈ torus (range ∘ b) ∩ torus (range ∘ B'.coreCurve),
      ∀ y ∈ torus (range ∘ b) ∩ torus (range ∘ thinFamily B' ν η),
      Nonempty (TriangleClass (torus (range ∘ b)) (torus (range ∘ B'.coreCurve))
        (torus (range ∘ thinFamily B' ν η)) x (SymmetricProductSpace.mk (thinTop B' ν η)) y) →
      (x ∈ T B.coreCurve ↔ y ∈ T (thinFamily B' ν η)) := fun B' hB' => by
    filter_upwards [Slide.eventually_mem_spinTuples_thin_swap_iff hA hwK (fam g).2
      (B := B') (by rwa [hB'.chart, hB'.shape])] with ν hν
    filter_upwards [hν] with η hη P hac hno x hx y hy hT
    show x ∈ A.spinTuples s B.coreCurve b ↔ _
    revert g
    rw [← hB'.coreCurve]
    intro g
    intros
    exact hη (fam g).1 (hfam B' hB' ν η P) (crosses_swap g.crosses) hac hno
      ⟨fun _ => (pair B' hB' ν η P hac).stage.placed.lower_null,
        fun _ => g.stage.placed.lower_null⟩ s x y hx hy hT
  have hflav : (BddBelow f.levels ∧ ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
        ∀ (hc : IsDiagramFamily A.diagram (thinFamily B' ν η))
          (hac : Crosses b (thinFamily B' ν η)),
        HasLoopGuard (withCircles (fam g).2 hc hac) (range A.diagram.w) Q
          (Subtype.val ⁻¹' T (thinFamily B' ν η))) ∨
      (HasStrongDomainAntichain (Duality.dual g.diagram) (Subtype.val ⁻¹' T B.coreCurve) ∧
        ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
        ∀ (hc : IsDiagramFamily A.diagram (thinFamily B' ν η))
          (hac : Crosses b (thinFamily B' ν η)),
        HasLoopGuard (withCircles (fam g).2 hc hac) ∅ (Q ∪ range A.diagram.w)
          (Subtype.val ⁻¹' T (thinFamily B' ν η))) := by
    by_cases hf : (-1 : ℤ) ∈ f.levels
    · refine .inr ⟨((hguard g hQ).2 hf).hasStrongDomainAntichain
        (union_subset hoff (range_subset_iff.2 (Duality.dual g.diagram).w_notMem)), ?_⟩
      exact fun B' hB' ν η P _ hac =>
        (hguard (pair B' hB' ν η P hac) (hthin B' hB' ν η P).2.2).2 hf
    · exact .inl ⟨bddBelow_levels_of_neg_one_notMem hf, fun B' hB' ν η P _ hac =>
        (hguard (pair B' hB' ν η P hac) (hthin B' hB' ν η P).2.2).1 hf⟩
  obtain ⟨B', hB', ν, η, P, hc, hac, o₀, obc, q₀, he⟩ :=
    Slide.exists_thinMatching (D := A.diagram) A.k_eq_one m B (fam g).2 hcore
    (crosses_swap g.crosses) harc hcor hwK hQf hQK (disjoint_union_right.1 hQ.1).2 hfam T hlabel
    (hclosed g) hS₁ (fun B' hB' ν η P _ hac => hclosed (pair B' hB' ν η P hac)) (F := f) hflav
  refine ⟨B', hB', ν, η, P, pair B' hB' ν η P hac, ?_⟩
  refine stageMatched_of_dualMatchings g (pair B' hB' ν η P hac) (hQ.isAdmissibleFor g hA)
    ((hthin B' hB' ν η P).2.2.isAdmissibleFor (pair B' hB' ν η P hac) hA) o₀ obc q₀ m
    fun õ q h => ?_
  rw [← hset g, ← hset (pair B' hB' ν η P hac)]
  exact he õ q h

end FurtherProofs.DInvariant.FloerTheory

end
