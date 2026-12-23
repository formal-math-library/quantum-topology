/-
Lemmas only: signed triples of thin slides.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.ThinMatching
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedTriple

/-!
# Thin slides make signed triples

On a diagram with one basepoint let a set of generators of the circles before a slide be closed
with an antichain of domains, let the sets of the same label of the thin families be closed and
guarded, and let triangle classes at the rising zeros keep the label.  Then one thin family of a
frame with the same pants makes with the two systems a signed triple (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Section 9).

## Main results

* `FurtherProofs.ContactClass.exists_isSignedTriple_thin`: the family and the triple.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerTheory FloerTheory.Slide
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.FlavourLevels (HasDomainAntichain IsClassClosed)
open FloerAnalysis.Orientation
open FarFloer.Signs (SlideFrame IsThinParam thinFamily thinTop thinCorners moveTriple)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Thin slides make signed triples.**  The label `T` names for each second system the set of
points of the two tori that is compared; `R` is any property of all small parameters. -/
theorem exists_isSignedTriple_thin [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram} (hk : D.k = 1)
    (m : Fin D.k) {K : Set D.Surface} (B : SlideFrame D.Surface D.d K)
    {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hab : Crosses a B.coreCurve)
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
    (hguard : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      ∀ (hc : IsDiagramFamily D (thinFamily B' ν η)) (hac : Crosses a (thinFamily B' ν η)),
      HasLoopGuard (withCircles ha hc hac) (range D.w) Q (Subtype.val ⁻¹' T (thinFamily B' ν η)))
    (R : SlideFrame D.Surface D.d K → ℝ → ℝ → Prop)
    (hR : ∀ B', HasSamePants B B' → ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), R B' ν η) :
    ∃ (B' : SlideFrame D.Surface D.d K) (_ : HasSamePants B B') (ν η : ℝ) (_ : IsThinParam B' ν η)
      (_ : R B' ν η) (hc : IsDiagramFamily D (thinFamily B' ν η))
      (hbc : Crosses B.coreCurve (thinFamily B' ν η)) (hac : Crosses a (thinFamily B' ν η))
      (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B' ν η) = ∅),
      ∀ Δ : MultiAnalyticData (moveTriple ha hcore hc hab hbc hac h3), ∃ Q', Q ⊆ Q' ∧
        IsSignedTriple Δ m (Subtype.val ⁻¹' T B.coreCurve)
          (Subtype.val ⁻¹' T (thinFamily B' ν η)) Q' := by
  classical
  have hQ₂ : (Q ∪ range D.w).Finite := hQ.union (finite_range _)
  have hQ₂K : Q ∪ range D.w ⊆ K := union_subset hQK hwK
  have hQ₂a : Disjoint (Q ∪ range D.w) (circleSet a) :=
    disjoint_union_left.2 ⟨hQa, disjoint_left.2 fun _ ⟨i, hi⟩ h => ha.w_notMem i (hi ▸ h)⟩
  have haf := Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint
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
    (((eventually_hasTriangleAntichain haA' ha hQ₂ hQc hQarc hQ₂a hwK).and
      (Theta.eventually_signedDiscs_thinTop_eq_zero ha haA' hwK hk m (p := 3) (by norm_num)
        ENNReal.ofNat_ne_top)).and
      ((Theta.eventually_exists_class_thinTop haf haA' hwK).and (hR B' hB')))).exists
  obtain ⟨η, ⟨⟨⟨P, hgeo⟩, hlabel⟩, ⟨⟨-, hanti⟩, -, htop⟩, ⟨-, hdeg⟩, hRη⟩⟩ :=
    ((hν.1.1.and hν.1.2).and ((hν.2.1.1.and hν.2.1.2).and (hν.2.2.1.and hν.2.2.2))).exists
  have hc := hfam B' hB' ν η P
  have hcl := hS' B' hB' ν η P
  have hgd := hguard B' hB' ν η P
  refine ⟨B', hB', ν, η, P, hRη, hc, ?_⟩
  clear hfam hS' hguard hν haA hcor hB' hR
  revert hcore hab hS hS₁ hlabel
  rw [← hcc]
  intro hcore hab hS hS₁ hlabel
  obtain ⟨hab', hbc, hac, h3, θ, Qs, hθ, hQs, hQQs, hwQs, hQsoff, hloops, hdata⟩ := hgeo hcore hc
  refine ⟨hbc, hac, h3, fun Δ => ⟨Qs, subset_union_left.trans hQQs, ?_⟩⟩
  set S : Set (withCircles ha hcore hab).Generator := Subtype.val ⁻¹' T B'.coreCurve
  set S' : Set (withCircles ha hc hac).Generator := Subtype.val ⁻¹' T (thinFamily B' ν η)
  have hno : ∀ i j k, range (a i) ∩ range (B'.coreCurve j) ∩ range (thinFamily B' ν η k) = ∅ :=
    fun i j k => subset_empty_iff.1 fun p ⟨⟨h₁, h₂⟩, h₃⟩ =>
      h3.subset ⟨⟨mem_iUnion.2 ⟨i, h₁⟩, mem_iUnion.2 ⟨j, h₂⟩⟩, mem_iUnion.2 ⟨k, h₃⟩⟩
  have hgd' : HasLoopGuard (withCircles ha hc hac) (range D.w) (Q ∪ range D.w) S' :=
    (hgd hc hac).mono Subset.rfl subset_union_left
  obtain ⟨-, E, _, e, hsmall, hpair, hsep⟩ := hdata (range D.w) S S' Subset.rfl hgd' (hcl hc hac)
    fun x y hT => hlabel P hac hno x.1 x.2 y.1 y.2 (by rwa [← hθ])
  have hmid : (withCircles hcore hc hbc).IsAdmissible := isAdmissible_middle P hcore hc hbc hwK
  have hcont := fun l => (hc.isSmoothEmbedding l).isEmbedding.continuous
  refine ⟨FarFloer.Signs.exists_sum_degree_thinFamily P hcont,
    FarFloer.Signs.exists_sum_degree_coreCurve P hcont, θ, E, ‹_›, e, ?_, hdeg hcore hc hbc θ hθ,
    htop hcore hc hab hbc hac h3 hmid Δ θ hθ⟩
  refine ⟨fun p hp => hQsoff p hp, hwQs (mem_range_self m), hS, hcl hc hac, hS₁,
    FlavourLevels.hasDomainAntichain_of_isAdmissible hmid univ,
    fun x _ y v hv => hanti hcore hc hab hbc hac h3 (range D.w) S' Subset.rfl hgd' ∅ isClosed_empty
      (fun _ => notMem_empty _) (empty_disjoint _) x y v hv,
    hgd'.mono Subset.rfl hQQs, fun x => (hsmall x).1, fun x => (hsmall x).2, fun q => ?_,
    fun q => let ⟨β, g, h₁, h₂, h₃, _⟩ := hpair q; ⟨β, g, h₂, h₁, h₃⟩, hloops, hsep⟩
  obtain ⟨β, g, hg, hμ, hgQs, hflat, hpoly⟩ := hpair q
  have hev := eventually_isUnit_weightCount_zero (D := withCircles ha hc hac)
    (Δ.pairData 0 2 (by decide)) hgd'
    (fun p hp => mem_offCurves_of_notMem (hQsoff p (hQQs hp) 0) (hQsoff p (hQQs hp) 2))
    Subset.rfl hk m (e (.inr (.inl q))).2 hg (fun i => hgQs _ (hwQs (mem_range_self i)))
    (fun v hv => hgQs v (hQQs hv)) hμ hflat (Or.inr hpoly)
  exact hev.mono fun J hJ hr o =>
    hJ hr _ (fun _ hJ' => FarFloer.Signs.isTamedPath_of_isPath hJ') o

end FurtherProofs.ContactClass

end
