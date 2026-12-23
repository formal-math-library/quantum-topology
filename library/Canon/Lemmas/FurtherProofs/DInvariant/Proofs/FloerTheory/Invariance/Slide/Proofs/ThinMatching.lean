import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.MiddleAdmissible
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.MatchingData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Proofs.LensUnit
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Slide.Proofs.Geometry
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Slide.Proofs.StageSlide
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Theta.Proofs.ThinTop

/-!
# Matchings across a thin slide

On a diagram with one basepoint let a set of generators of the circles before a slide be closed
with an antichain of domains, let the sets of the same label of the thin families be closed and
guarded, and let triangle classes at the rising zeros keep the label.  Then one thin family of a
frame with the same pants has a first triple of systems such that all related systems have regular
paths with a matching (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Slide.exists_thinMatching`: the family, the triple and the
  matchings.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)

open FloerAnalysis.FlavourLevels (HasDomainAntichain HasStrongDomainAntichain IsClassClosed
  IsPlusRegular PlusPath)

open FarFloer.ContactIndependence (TriangleOrientation)

open FloerAnalysis.Orientation

open FarFloer.Signs (SlideFrame IsThinParam thinFamily thinTop thinCorners moveTriple)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Slide

open _root_.FloerTheory _root_.FloerTheory.Slide

/-- **Matchings across a thin slide.**  The label `T` names for each second system the set of
points of the two tori that is compared. -/
theorem exists_thinMatching {D : PointedDiagram} (hk : D.k = 1) (m : Fin D.k) {K : Set D.Surface}
    (B : SlideFrame D.Surface D.d K) {a : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hcore : IsDiagramFamily D B.coreCurve)
    (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcor : Disjoint (thinCorners B) (circleSet a)) (hwK : range D.w ⊆ K) {Q : Set D.Surface}
    (hQ : Q.Finite) (hQK : Q ⊆ K) (hQa : Disjoint Q (circleSet a))
    (hfam : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsDiagramFamily D (thinFamily B' ν η))
    (T : (Fin D.d → Circle → D.Surface) → Set (SymmetricProductSpace D.Surface D.d))
    (hlabel : ∀ B', HasSamePants B B' → ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsThinParam B' ν η → Crosses a (thinFamily B' ν η) →
      (∀ i j k, range (a i) ∩ range (B'.coreCurve j) ∩ range (thinFamily B' ν η k) = ∅) →
      ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ B'.coreCurve),
      ∀ y ∈ torus (range ∘ a) ∩ torus (range ∘ thinFamily B' ν η),
      Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ B'.coreCurve))
        (torus (range ∘ thinFamily B' ν η)) x (SymmetricProductSpace.mk (thinTop B' ν η)) y) →
      (x ∈ T B.coreCurve ↔ y ∈ T (thinFamily B' ν η)))
    (hS : IsClassClosed (withCircles ha hcore hab) (Subtype.val ⁻¹' T B.coreCurve))
    (hS₁ : HasDomainAntichain (withCircles ha hcore hab) (Subtype.val ⁻¹' T B.coreCurve))
    (hS' : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      ∀ (hc : IsDiagramFamily D (thinFamily B' ν η)) (hac : Crosses a (thinFamily B' ν η)),
      IsClassClosed (withCircles ha hc hac) (Subtype.val ⁻¹' T (thinFamily B' ν η)))
    {F : Flavour}
    (hflav : (BddBelow F.levels ∧ ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
        ∀ (hc : IsDiagramFamily D (thinFamily B' ν η)) (hac : Crosses a (thinFamily B' ν η)),
        HasLoopGuard (withCircles ha hc hac) (range D.w) Q
          (Subtype.val ⁻¹' T (thinFamily B' ν η))) ∨
      (HasStrongDomainAntichain (withCircles ha hcore hab) (Subtype.val ⁻¹' T B.coreCurve) ∧
        ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
        ∀ (hc : IsDiagramFamily D (thinFamily B' ν η)) (hac : Crosses a (thinFamily B' ν η)),
        HasLoopGuard (withCircles ha hc hac) ∅ (Q ∪ range D.w)
          (Subtype.val ⁻¹' T (thinFamily B' ν η)))) :
    ∃ (B' : SlideFrame D.Surface D.d K) (_ : HasSamePants B B') (ν η : ℝ)
      (_ : IsThinParam B' ν η) (hc : IsDiagramFamily D (thinFamily B' ν η))
      (hac : Crosses a (thinFamily B' ν η))
      (o₀ : TamedOrientations (withCircles ha hcore hab))
      (obc : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) |
          IsTamedPath (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B' ν η)) J}
        (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B' ν η)))
      (q₀ : TamedOrientations (withCircles ha hc hac)),
      ∀ (õ : TamedOrientations (withCircles ha hcore hab))
        (q : TamedOrientations (withCircles ha hc hac)),
        (∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
          Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) →
        ∃ (A : AnalyticData (withCircles ha hcore hab))
          (A' : AnalyticData (withCircles ha hc hac)) (J : PlusPath (withCircles ha hcore hab))
          (J' : PlusPath (withCircles ha hc hac)),
          IsPlusRegular A J ∧ IsPlusRegular A' J' ∧
            ∃ (E : Type) (_ : Finite E)
              (e : ↥(Subtype.val ⁻¹' T B.coreCurve : Set (withCircles ha hcore hab).Generator) ⊕
                  (E ⊕ E) ≃
                ↥(Subtype.val ⁻¹' T (thinFamily B' ν η) : Set (withCircles ha hc hac).Generator))
              (f : _ → _ → ℤ → ℤ),
              IsMatching e (tamedCount õ m J (Subtype.val ⁻¹' T B.coreCurve))
                (tamedCount q m J' (Subtype.val ⁻¹' T (thinFamily B' ν η))) f F := by
  classical
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  have hQ₂ : (Q ∪ range D.w).Finite := hQ.union (finite_range _)
  have hQ₂K : Q ∪ range D.w ⊆ K := union_subset hQK hwK
  have hQ₂a : Disjoint (Q ∪ range D.w) (circleSet a) :=
    disjoint_union_left.2 ⟨hQa, disjoint_left.2 fun _ ⟨i, hi⟩ h => ha.w_notMem i (hi ▸ h)⟩
  -- one guard of the thin pairs
  obtain ⟨W, hW, hguard⟩ : ∃ W ⊆ range D.w, ∀ B', HasSamePants B B' → ∀ ν η,
      IsThinParam B' ν η → ∀ (hc : IsDiagramFamily D (thinFamily B' ν η))
        (hac : Crosses a (thinFamily B' ν η)), HasLoopGuard (withCircles ha hc hac) W
          (Q ∪ range D.w) (Subtype.val ⁻¹' T (thinFamily B' ν η)) := by
    rcases hflav with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨_, subset_rfl, fun B' h' ν η P hc hac =>
        (h B' h' ν η P hc hac).mono subset_rfl subset_union_left⟩
    · exact ⟨∅, empty_subset _, h⟩
  -- the frame and the parameters
  obtain ⟨B', ⟨hkept, hslid, hshape, hchart, hcc⟩, hgeo⟩ :=
    exists_thinSlideGeometry ha hcore hab haA hcor hQ₂ hQ₂K hQ₂a hwK
  have hB' : HasSamePants B B' := ⟨hkept, hslid, hshape, hchart, hcc⟩
  have haA' : Disjoint (B'.chart '' segment ℝ (B'.shape.oldRight : ℂ) B'.shape.keptLeft)
      (circleSet a) := by rw [hchart, hshape]; exact haA
  have hQc : ∀ y ∈ Q ∪ range D.w, ∀ l, y ∉ range (B'.coreCurve l) := fun y hy l hl => by
    obtain ⟨t, rfl⟩ := (B'.range_coreCurve l).subset hl
    exact B'.isBandFamily_shell.notMem l _ (by simp) (hQ₂K hy)
  have hQarc : Disjoint (Q ∪ range D.w)
      (B'.chart '' segment ℝ (B'.shape.oldRight : ℂ) B'.shape.keptLeft) :=
    disjoint_left.2 fun q hq ⟨z, hz, e⟩ => disjoint_left.1 B'.disjoint_avoid
      (mem_image_of_mem _ (FarFloer.Signs.segment_subset_window B' hz)) (e ▸ hQ₂K hq)
  obtain ⟨ν, hν⟩ := ((hgeo.and (hlabel B' hB')).and
    ((eventually_hasTriangleAntichain haA' ha hQ₂ hQc hQarc hQ₂a hwK).and
      (Theta.eventually_signedDiscs_thinTop_eq_zero ha haA' hwK hk m (p := 3) (by norm_num)
        ENNReal.ofNat_ne_top))).exists
  obtain ⟨η, ⟨⟨⟨P, hgeo⟩, hlabel⟩, ⟨-, hanti⟩, -, htop⟩⟩ :=
    ((hν.1.1.and hν.1.2).and (hν.2.1.and hν.2.2)).exists
  have hc := hfam B' hB' ν η P
  have hcl := hS' B' hB' ν η P
  have hgd := hguard B' hB' ν η P
  replace hflav : (BddBelow F.levels ∧ ∀ hac : Crosses a (thinFamily B' ν η),
        HasLoopGuard (withCircles ha hc hac) (range D.w) Q
          (Subtype.val ⁻¹' T (thinFamily B' ν η))) ∨
      (HasStrongDomainAntichain (withCircles ha hcore hab) (Subtype.val ⁻¹' T B.coreCurve) ∧
        ∀ hac : Crosses a (thinFamily B' ν η), HasLoopGuard (withCircles ha hc hac) ∅
          (Q ∪ range D.w) (Subtype.val ⁻¹' T (thinFamily B' ν η))) :=
    hflav.imp (fun h => ⟨h.1, fun hac => h.2 B' hB' ν η P hc hac⟩)
      fun h => ⟨h.1, fun hac => h.2 B' hB' ν η P hc hac⟩
  refine ⟨B', hB', ν, η, P, hc, ?_⟩
  clear hfam hS' hguard hν haA hcor hB'
  revert hcore hab hS hS₁ hflav hlabel
  rw [← hcc]
  intro hcore hab hS hS₁ hlabel hflav
  obtain ⟨hab', hbc, hac, h3, θ, Qs, hθ, hQs, hQQs, hwQs, hQsoff, hloops, hdata⟩ := hgeo hcore hc
  refine ⟨hac, ?_⟩
  set S : Set (withCircles ha hcore hab).Generator := Subtype.val ⁻¹' T B'.coreCurve
  set S' : Set (withCircles ha hc hac).Generator := Subtype.val ⁻¹' T (thinFamily B' ν η)
  have hno : ∀ i j k, range (a i) ∩ range (B'.coreCurve j) ∩ range (thinFamily B' ν η k) = ∅ :=
    fun i j k => subset_empty_iff.1 fun p ⟨⟨h₁, h₂⟩, h₃⟩ =>
      h3.subset ⟨⟨mem_iUnion.2 ⟨i, h₁⟩, mem_iUnion.2 ⟨j, h₂⟩⟩, mem_iUnion.2 ⟨k, h₃⟩⟩
  obtain ⟨-, E, _, e, hsmall, hpair, hsep⟩ := hdata W S S' hW (hgd hc hac) (hcl hc hac)
    fun x y hT => hlabel P hac hno x.1 x.2 y.1 y.2 (by rwa [← hθ])
  obtain ⟨Δ⟩ := (moveTriple ha hcore hc hab hbc hac h3).nonempty_multiAnalyticData
  have hmid : (withCircles hcore hc hbc).IsAdmissible := isAdmissible_middle P hcore hc hbc hwK
  obtain ⟨obcd, hcyc⟩ := htop hcore hc hab hbc hac h3 hmid Δ θ hθ
  -- each pair counts a unit
  have hunit : ∀ q : E, ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{J : (moveTriple ha hcore hc hab hbc hac h3).PathOn |
          (Δ.pairData 0 2 (by decide)).IsPath J}]
        complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ((moveTriple ha hcore hc hab hbc hac h3).pair 0 2 (by decide)).IsMinusRegular 3 J →
        ∀ o : TamedOrientations (withCircles ha hc hac),
          IsUnit (tamedCount o m J S' (e (.inr (.inl q))) (e (.inr (.inr q))) 0) := fun q => by
    obtain ⟨β, g, hg, hμ, hgQs, hflat, hpoly⟩ := hpair q
    have hev := eventually_isUnit_weightCount_zero (D := withCircles ha hc hac)
      (Δ.pairData 0 2 (by decide)) (hgd hc hac)
      (fun p hp => mem_offCurves_of_notMem (hQsoff p (hQQs hp) 0) (hQsoff p (hQQs hp) 2))
      hW hk m (e (.inr (.inl q))).2 hg (fun i => hgQs _ (hwQs (mem_range_self i)))
      (fun v hv => hgQs v (hQQs hv)) hμ hflat (Or.inr hpoly)
    exact hev.mono fun J hJ hr o =>
      hJ hr _ (fun _ hJ' => FarFloer.Signs.isTamedPath_of_isPath hJ') o
  obtain ⟨o₀, obc, q₀, h⟩ := Differences.exists_systems_forall_isMatching
    (D := withCircles ha hcore hab) (F := F) hk m (c := thinFamily B' ν η)
    ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩ hbc hac h3
    (fun i => FarFloer.Signs.exists_sum_degree_thinFamily P
      (fun l => (hc.isSmoothEmbedding l).isEmbedding.continuous) i)
    (fun y y' => FarFloer.Signs.nonempty_whitneyClass_thinFamily P D.isOfType y.2 y'.2)
    Δ (S := S) (Gbc := univ) (S' := S') hS₁ hS
    (FlavourLevels.hasDomainAntichain_of_isAdmissible hmid univ)
    (FlavourLevels.isClassClosed_univ _) (hcl hc hac)
    (fun x _ y _ v hv => hanti hcore hc hab hbc hac h3 W S' hW (hgd hc hac) ∅ isClosed_empty
      (fun _ => notMem_empty _) (empty_disjoint _) x y v hv)
    (mem_univ θ) hcyc e (fun x => (hsmall x).1) hunit hQs
    (fun p hp k => ⟨hQsoff p hp 0 k, hQsoff p hp 1 k, hQsoff p hp 2 k⟩) (hwQs (mem_range_self m))
    hloops (fun x => (hsmall x).2)
    (fun q => let ⟨β, g, h₁, h₂, h₃, _⟩ := hpair q; ⟨β, g, h₂, h₁, h₃⟩) hsep
    (hflav.imp (fun h => ⟨h.1, (h.2 hac).mono subset_rfl (subset_union_left.trans hQQs)⟩)
      fun h => ⟨h.1, (h.2 hac).mono subset_rfl hQQs⟩)
  exact ⟨o₀, obc, q₀, fun õ q hrel =>
    let ⟨A, A', J, J', hJ, hJ', f, hf⟩ := h õ q hrel
    ⟨A, A', J, J', hJ, hJ', E, ‹_›, e, f, hf⟩⟩

end FurtherProofs.DInvariant.FloerTheory.Slide

end
