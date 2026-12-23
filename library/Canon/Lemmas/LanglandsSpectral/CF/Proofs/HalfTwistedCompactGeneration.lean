import Canon.Lemmas.LanglandsSpectral.CF.Proofs.CompactGenerationCriterion
import Canon.Lemmas.LanglandsSpectral.CF.Proofs.JointlyConservative
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.HalfTwistedUniversal

/-!
# Compact generation of half-twisted crystals from a covering family

Let a small family of morphisms to the gerbe of square roots reach each point smooth locally, let
the crystals on its sources be compactly generated and let every compact one have a universal
arrow to pullback, as for the inclusions of the co-truncative quasi-compact opens.  Then the
half-twisted crystals are compactly generated.

See more: Drinfeld and Gaitsgory's paper on compact generators for D-modules on `Bun_G`,
Sections 1 and 4.

## Main results

* `LanglandsSpectral.isCompactlyGenerated_halfTwisted_of_cover`
* `LanglandsSpectral.isCompactlyGenerated_halfTwisted_bun_of_cover`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite InfinityCat ClassicalLanglands

noncomputable section

namespace LanglandsSpectral

open DerivedGeometry LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)

/-- **Compact generation of half-twisted crystals from a covering family** whose pullbacks have
universal arrows out of compact crystals. -/
theorem isCompactlyGenerated_halfTwisted_of_cover
    (hQ : ∃ h : Quasicategory (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u}
        (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) h)
    {ι : Type (u + 1)} [Small.{u} ι] {Z : ι → ClassicalPrestack k}
    (G : ∀ i, (Z i).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    (hG : ∀ x : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj x) →
      ∀ p : PrimeSpectrum ((squareRootGerbe L).p.obj x),
        ∃ (i : ι) (z : (Z i).obj) (b : (squareRootGerbe L).obj) (m : x ⟶ b),
          Nonempty ((G i).obj z ⟶ b) ∧ ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom))
    (hZ : ∀ i, InfinityCat.IsCompactlyGenerated.{u}
      (Prestack.QCoh (Z i).deRham : SSet.{u + 1}))
    (harr : ∀ i (y : (Prestack.QCoh (Z i).deRham : SSet.{u + 1}) _⦋0⦌),
      SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} y →
      ∃ (B : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
        (e : Edge y ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (G i))).app _ B)),
        IsUniversalArrow (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (G i))) e) :
    InfinityCat.IsCompactlyGenerated.{u} (halfTwisted L : SSet.{u + 1}) := by
  obtain ⟨_, hP⟩ := exists_isPresentable_halfTwisted L hQ
  have := fun i => (hZ i).1
  refine isCompactlyGenerated_of_compactlyGenerated hZ (isCocomplete_halfTwisted L) hP.2.1
    (fun i => (halfTwisted L).ι ≫
      Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (G i)))
    (fun i K hK p c _ hc =>
      (preservesSmallColimits_halfTwisted_ι L K hK p c hc).comp fun c' hc' =>
        Prestack.preservesSmallColimits_underlyingPullback_field _ K hK _ c' hc')
    (fun i y hy => ?_) fun a b e he => ?_
  · obtain ⟨B, η, hη⟩ := harr i y hy
    obtain ⟨A, η', hη', -⟩ := exists_isUniversalArrow_halfTwisted L
      (ClassicalPrestack.deRhamMap (G i)) hη
    exact ⟨A, η', hη'⟩
  · have h : InfinityCat.IsInvertibleEdge (e.map (halfTwisted L).ι) :=
      isInvertibleEdge_of_forall_dmodPullback G hG _ fun i =>
        InfinityCat.isInvertibleEdge_of_edge_eq rfl (he i)
    exact InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) (f' := e) rfl
      (InfinityCat.isInvertibleEdge_fullSubcomplex e.edge
        (InfinityCat.isInvertibleEdge_of_edge_eq (f' := Edge.mk' e.edge.1)
          (f := e.map (halfTwisted L).ι) rfl h))

/-- **Compact generation of half-twisted crystals on the stack of bundles from a covering
family**, as for co-truncative quasi-compact opens. -/
theorem isCompactlyGenerated_halfTwisted_bun_of_cover [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hred : HopfAlgebra.IsReductive k (A := H))
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    {ι : Type (u + 1)} [Small.{u} ι] {Z : ι → ClassicalPrestack k}
    (G : ∀ i, (Z i).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    (hG : ∀ x : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj x) →
      ∀ p : PrimeSpectrum ((squareRootGerbe L).p.obj x),
        ∃ (i : ι) (z : (Z i).obj) (b : (squareRootGerbe L).obj) (m : x ⟶ b),
          Nonempty ((G i).obj z ⟶ b) ∧ ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom))
    (hZ : ∀ i, InfinityCat.IsCompactlyGenerated.{u}
      (Prestack.QCoh (Z i).deRham : SSet.{u + 1}))
    (harr : ∀ i (y : (Prestack.QCoh (Z i).deRham : SSet.{u + 1}) _⦋0⦌),
      SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} y →
      ∃ (B : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
        (e : Edge y ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (G i))).app _ B)),
        IsUniversalArrow (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (G i))) e) :
    InfinityCat.IsCompactlyGenerated.{u} (halfTwisted L : SSet.{u + 1}) :=
  have := quasicategory_dgAlgebra k
  isCompactlyGenerated_halfTwisted_of_cover L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hred C L).1 G hG hZ harr

end LanglandsSpectral

end
