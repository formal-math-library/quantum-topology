import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.TamedTorsor
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.TripleSign
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.TwistedSystems

/-!
# Matchings compose through an empty middle

`HeegaardFloer.SignedMatched.trans` asks the middle set for generators when the outer sets have
some.  A weakly admissible pair may have none although an isotopic one has.  The three homologies
are then zero, and the systems of the outer sets are matched by their differences from a fixed one
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
p.40).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Differences.exists_hasTamedDifference`: every homomorphism
  is the difference from a given system.
* `FurtherProofs.DInvariant.FloerTheory.Differences.signedMatched_trans_of_back`: composition, given
  a matching back. -/

open Set Function Manifold3 HeegaardFloer FloerAnalysis

open FarFloer.Signs (offTriple_subset)

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Differences

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : Manifold.Orientation (𝓡 3) M) {P : PlacedSet M} (hk : P.diagram.k = 1)
  (hι : Topology.IsEmbedding P.map) (hrange : range P.map = P.lowerBody ∩ P.upperBody)
  (hD : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
    (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
    (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
    (P.map ∘ P.diagram.w))

include o hk hι hrange hD

/-- **Every homomorphism is the difference from a given system.** -/
theorem exists_hasTamedDifference (õ : TamedOrientations P.diagram) (δ : C(M, Circle) →* ℤˣ) :
    ∃ õ', HasTamedDifference P õ õ' δ := by
  let D := P.diagram
  have : T2Space D.Surface := hι.t2Space
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have := compactSpace_symmetricProduct D
  have : PreconnectedSpace D.Surface := by
    refine ⟨hι.isInducing.isPreconnected_image.1 ?_⟩
    rw [image_univ, hrange]
    exact hD.isHeegaardSplitting.isConnected_inter.isPreconnected
  obtain ⟨G, hG, hG1, hdual, -, -⟩ := exists_tripleSign_of_eq (c := D.upper) o hk
    D.genus_add_k_sub_one hι hrange hD (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) (fun i => (D.isClosed_circles i).2)
    (FloerAnalysis.finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses) δ
  obtain ⟨õ', h⟩ := exists_twistedSystem D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (offTriple_subset (a := range ∘ D.lower) (b := range ∘ D.upper) (c := range ∘ D.upper)).1
    G hG hG1 õ
  exact ⟨õ', hasTamedDifference_of_sign
    (offTriple_subset (a := range ∘ D.lower) (b := range ∘ D.upper) (c := range ∘ D.upper)).1
    G hdual h⟩

variable {Q R : PlacedSet M} {f : Flavour}
  (hjoin : ∀ x ∈ P.gens, ∀ y ∈ P.gens,
    Nonempty (Degeneration.Cls P.diagram.lower P.diagram.upper x y))

include hjoin

/-- **Matchings compose**, given a matching back from the last set to the middle one, where the
systems of the last have every difference: without generators in the middle the homologies are
zero and the systems are matched by their differences from a fixed one. -/
theorem signedMatched_trans_of_back
    (htwist : ∀ (r : TamedOrientations R.diagram) δ, ∃ r', HasTamedDifference R r r' δ)
    (hQk : 0 < Q.diagram.k) (h : SignedMatched f P Q) (h' : SignedMatched f Q R)
    (hback : SignedMatched f R Q) : SignedMatched f P R := by
  classical
  by_cases hQ : Q.gens.Nonempty
  · exact h.trans h' hQk fun _ _ => hQ
  obtain ⟨μ, -, hiso⟩ := h
  obtain ⟨ν, -, -⟩ := h'
  obtain ⟨η, -, hback⟩ := hback
  obtain ⟨μ'', hμ''⟩ : ∃ μ'' : TamedOrientations P.diagram → TamedOrientations R.diagram,
      P.gens.Nonempty → ∀ õ õ' δ, HasTamedDifference P õ õ' δ →
        HasTamedDifference R (μ'' õ) (μ'' õ') δ := by
    by_cases hP : P.gens.Nonempty
    swap
    · exact ⟨fun õ => ν (μ õ), fun hne => absurd hne hP⟩
    rcases isEmpty_or_nonempty (TamedOrientations P.diagram) with hO | ⟨⟨õ₀⟩⟩
    · exact ⟨fun õ => isEmptyElim õ, fun _ õ => isEmptyElim õ⟩
    choose a ha using fun õ =>
      (existsUnique_hasTamedDifference o hk hι hrange hD hjoin hP õ₀ õ).exists
    choose v hv using fun õ => htwist (ν (μ õ₀)) (a õ)
    refine ⟨v, fun _ õ õ' δ hd => ?_⟩
    have e : a õ' = δ * a õ := (existsUnique_hasTamedDifference o hk hι hrange hD hjoin hP õ₀
      õ').unique (ha õ') (hasTamedDifference_trans (ha õ) hd)
    exact hasTamedDifference_cancel (hv õ) (e ▸ hv õ')
  refine ⟨μ'', fun hP _ => hμ'' hP, fun A A'' => ?_⟩
  obtain ⟨A'⟩ := Diag.nonempty_analyticData Q.diagram
  obtain ⟨G₀, G₁, hG₀, hG₁, e₁⟩ := hiso A A'
  obtain ⟨G₂, G₁', hG₂, hG₁', e₂⟩ := hback A'' A'
  obtain ⟨K, hK, hK'⟩ :=
    A'.toNearlySymmetricData.exists_of_holdsForGenericPath hG₁ hG₁'
  refine ⟨G₀, G₂, hG₀, hG₂, fun J J'' hJ hJ'' m m'' õ => ?_⟩
  have hzero : ∀ q : TamedOrientations Q.diagram, Subsingleton
      (levelHomology (tamedCount q ⟨0, hQk⟩ K Q.gens) f.levels) := fun q => by
    have : IsEmpty Q.gens := ⟨fun x => hQ ⟨x.1, x.2⟩⟩
    have hl : Subsingleton (Module.AEval' (lowerLevel ℤ Q.gens f.levels)) :=
      (Module.AEval'.of (lowerLevel ℤ Q.gens f.levels)).surjective.subsingleton
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
    exact congrArg _ (Subtype.ext (hl.elim _ _))
  obtain ⟨e⟩ := e₁ J K hJ hK m ⟨0, hQk⟩ õ
  obtain ⟨e'⟩ := e₂ J'' K hJ'' hK' m'' ⟨0, hQk⟩ (μ'' õ)
  have := hzero (μ õ)
  have := hzero (η (μ'' õ))
  have := e.toEquiv.subsingleton
  have := e'.toEquiv.subsingleton
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end FurtherProofs.DInvariant.FloerTheory.Differences

end
