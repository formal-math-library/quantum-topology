import Canon.Lemmas.FloerTheory.Invariance.Dual.Transpose
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusDual
import Canon.Lemmas.Manifold3.UnknotTwoBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.MatchingFromTriangles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Dual.Proofs.TurnedTamed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.ModTwo.Proofs.Relation

/-!
# Moves of the lower circles

Interchanging the families and the bodies of a placed diagram turns a move of the lower circles
into one of the upper circles.  Turned systems keep differences, as a map dual to a domain for the
interchanged bodies has as inverse one dual for the bodies, and their counts are transposed up to
signs.  So a move of the lower circles is matched once the triangle maps of the interchanged
diagrams give isomorphic homology of the transposed counts, as transposed matchings do (Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 7.1
and Section 9).

## Main results

* `FloerTheory.dualPlaced P`: the interchanged placed set, with
  `FurtherProofs.DInvariant.FloerTheory.isPointedHeegaardDiagram_dualPlaced`.
* `FurtherProofs.DInvariant.FloerTheory.nonempty_turnedHomology_equiv`: the homology of a turned
  system.
* `FurtherProofs.DInvariant.FloerTheory.signedMatched_both_of_dualTriangles`: a lower move in both
  orders and modulo two from one system for triangles there. -/

open Set Function Manifold3 HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer
  HeegaardFloer.HasChernPairing FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Orientation
  FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels FarFloer.ContactIndependence

open FarFloer.Signs (offTriple offTriple_subset revPath)

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory

variable {M : Type} [TopologicalSpace M]

/-- The placed set with the families and the bodies interchanged. -/
@[reducible] def dualPlaced (P : PlacedSet M) : PlacedSet M :=
  ⟨Duality.dual P.diagram, P.upperBody, P.lowerBody, P.map, dualSet P.diagram P.gens⟩

/-- A map dual to a domain for the interchanged bodies has its inverse dual for the bodies. -/
theorem isDual_swap {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {T : M → ℤ}
    {θ : C(M, Circle)} (h : IsDual H₁ H₂ α β T fun y => (θ y : ℂ)) :
    IsDual H₂ H₁ β α T fun y => ((θ⁻¹ : C(M, Circle)) y : ℂ) := by
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hf₁, hf₂, h₁, h₂, hd⟩ := h
  refine ⟨F₂, F₁, -f₂, -f₁, hF₂, hF₁, hf₂.neg, hf₁.neg, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · simp [h₂ y hy, mul_neg]
  · simp [h₁ y hy, mul_neg]
  · rw [inter_comm, union_comm] at hy
    simp only [Pi.neg_apply, ← hd y hy]
    ring

/-- The interchanged placed diagram is a pointed diagram. -/
theorem isPointedHeegaardDiagram_dualPlaced [T2Space M] {P : PlacedSet M}
    (hD : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
      (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
      (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
      (P.map ∘ P.diagram.w)) :
    IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.upperBody P.lowerBody
      (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
      (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
      (P.map ∘ P.diagram.w) where
  isHeegaardSplitting := ⟨(union_comm _ _).trans hD.isHeegaardSplitting.union_eq_univ,
    hD.isHeegaardSplitting.exists_homeomorph_snd, hD.isHeegaardSplitting.exists_homeomorph_fst⟩
  lower_isEmbedding := hD.upper_isEmbedding
  upper_isEmbedding := hD.lower_isEmbedding
  lower_subset i := inter_comm P.lowerBody _ ▸ hD.upper_subset i
  upper_subset i := inter_comm P.lowerBody _ ▸ hD.lower_subset i
  lower_disjoint := hD.upper_disjoint
  upper_disjoint := hD.lower_disjoint
  lower_bounds := hD.upper_bounds
  upper_bounds := hD.lower_bounds
  transverse := inter_comm P.lowerBody _ ▸ fun p hp =>
    (hD.transverse p ⟨hp.2, hp.1⟩).elim fun _ hc => hc.exists_swap
  basepoint_pos := hD.basepoint_pos
  basepoint_injective := hD.basepoint_injective
  basepoint_mem i := by
    rw [inter_comm, union_comm]
    exact hD.basepoint_mem i
  lower_component := inter_comm P.lowerBody _ ▸ hD.upper_component
  upper_component := inter_comm P.lowerBody _ ▸ hD.lower_component

/-- **Turned systems keep differences.** -/
theorem hasTamedDifference_turn {P : PlacedSet M}
    {turn : TamedOrientations (Duality.dual P.diagram) → TamedOrientations P.diagram}
    (hturn : ∀ õ õ' (x y : P.diagram.Generator) (φ : Cls P.diagram.lower P.diagram.upper x y) ε,
      HasSignRatio (x := (Duality.dualGenerator P.diagram).symm y)
        (y := (Duality.dualGenerator P.diagram).symm x) õ õ' (Duality.classEquiv φ) ε →
      HasSignRatio (turn õ) (turn õ') φ ε)
    {õ õ' : TamedOrientations (Duality.dual P.diagram)} {δ : C(M, Circle) →* ℤˣ}
    (h : HasTamedDifference (dualPlaced P) õ õ' δ) :
    HasTamedDifference P (turn õ) (turn õ') δ := by
  intro x hx φ T θ hc hT hθ
  refine hturn õ õ' x x φ _ ?_
  rw [show δ θ = δ θ⁻¹ by rw [map_inv, Int.units_inv_eq_self]]
  refine h ((Duality.dualGenerator P.diagram).symm x)
    (show Duality.dualGenerator P.diagram _ ∈ P.gens by rwa [Equiv.apply_symm_apply])
    (Duality.classEquiv φ) T θ⁻¹ ?_ (fun p hp => ?_) (isDual_swap hθ)
  · exact hc.imp_left fun h m => (Duality.hasClassMultiplicity_classEquiv_iff φ 0).2 (h m)
  · exact (Duality.hasClassMultiplicity_classEquiv_iff φ _).2
      (hT p (by rwa [offCurves, union_comm] at hp))

omit [TopologicalSpace M] in
/-- **The homology of a turned system** at a reversed path is that of the transposed counts of
the system at the path, over the integers and reduced modulo two. -/
theorem nonempty_turnedHomology_equiv {D : PointedDiagram}
    {turn : TamedOrientations (Duality.dual D) → TamedOrientations D}
    (hturn : ∀ (õ : TamedOrientations (Duality.dual D))
      (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      IsTamedPath (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) J →
      ∀ (m : Fin D.k) (S : Set D.Generator), ∃ s : S → ℤˣ, ∀ (a b : S) n,
        tamedCount (turn õ) m (revPath (d := D.d) J) S a b n =
            (s b : ℤ) * tamedCount õ m J (dualSet D S) (toDualSet D S b) (toDualSet D S a) n ∧
          (tamedCount õ m J (dualSet D S) (toDualSet D S b) (toDualSet D S a) n ≠ 0 →
            s b = -s a))
    (õ : TamedOrientations (Duality.dual D))
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTamedPath (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) K) (m : Fin D.k)
    (S : Set D.Generator) (L : Set ℤ) :
    Nonempty (levelHomology (tamedCount (turn õ) m (revPath (d := D.d) K) S) L ≃ₗ[ℤ[X]]
      levelHomology (swap (tamedCount õ m K (dualSet D S))) L) ∧
    Nonempty (levelHomology (fun a b n => Int.castRingHom (ZMod 2)
        (tamedCount (turn õ) m (revPath (d := D.d) K) S a b n)) L ≃ₗ[(ZMod 2)[X]]
      levelHomology (fun a b n => Int.castRingHom (ZMod 2)
        (tamedCount õ m K (dualSet D S) b a n)) L) := by
  obtain ⟨s, hs⟩ := hturn õ K hK m S
  refine ⟨?_, FlavourLevels.nonempty_linearEquiv_of_units (toDualSet D S) (fun _ => 1)
    fun a b n => ?_⟩
  · obtain ⟨e₁⟩ := nonempty_linearEquiv_of_signs (C := tamedCount (turn õ)
      m (revPath (d := D.d) K) S)
      (c := fun a b => tamedCount õ m K (dualSet D S) (toDualSet D S b)
        (toDualSet D S a))
      s (fun a b n => by simpa using (hs a b n).1) (fun a b n => (hs a b n).2) L
    obtain ⟨e₂⟩ := FlavourLevels.nonempty_linearEquiv_of_units (L := L)
      (c := fun a b => tamedCount õ m K (dualSet D S) (toDualSet D S b)
        (toDualSet D S a))
      (c' := swap (tamedCount õ m K (dualSet D S))) (toDualSet D S)
      (fun _ => 1) fun a b n => by simp [Function.swap]
    exact ⟨e₁.trans e₂⟩
  · rcases Int.units_eq_one_or (s b) with h | h <;>
      simp [(hs a b n).1, h, ZMod.neg_eq_self_mod_two]

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (o : _root_.Manifold.Orientation (𝓡 3) M)

include o

/-- **A move of the lower circles in both orders by triangles of the interchanged diagrams**: one
system for triangles there, and for each pair that carries one with its middle system the
isomorphism of the transposed counts, over the integers and reduced, at one pair of regular
paths. -/
theorem signedMatched_both_of_dualTriangles {P : PlacedSet M} {f : Flavour}
    (hk : P.diagram.k = 1) (hι : Topology.IsEmbedding P.map)
    (hrange : range P.map = P.lowerBody ∩ P.upperBody)
    (hD : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
      (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
      (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
      (P.map ∘ P.diagram.w))
    (hjoin : ∀ x ∈ P.gens, ∀ y ∈ P.gens, Nonempty (Cls P.diagram.lower P.diagram.upper x y))
    {c : Fin P.diagram.d → Circle → P.diagram.Surface} (hc : IsDiagramFamily P.diagram c)
    (hx : CurveFamily.Crosses c P.diagram.upper)
    {G' : Set (withCircles hc (isDiagramFamily_upper P.diagram) hx).Generator}
    (hD' : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
      (fun i => P.map ∘ c (Fin.cast P.diagram.genus_add_k_sub_one i))
      (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
      (P.map ∘ P.diagram.w))
    (hjoin' : ∀ x ∈ G', ∀ y ∈ G', Nonempty (Cls c P.diagram.upper x y))
    (hS : IsClassClosed P.diagram P.gens)
    (hS' : IsClassClosed (withCircles hc (isDiagramFamily_upper P.diagram) hx) G')
    (ha : AdmitsFlavour P.diagram P.gens f)
    (ha' : AdmitsFlavour (withCircles hc (isDiagramFamily_upper P.diagram) hx) G' f)
    (o₀ : TamedOrientations (Duality.dual P.diagram))
    (obc : CoherentOrientation {J | IsTamedPath (torus (range ∘ P.diagram.lower))
      (torus (range ∘ c)) J} (torus (range ∘ P.diagram.lower)) (torus (range ∘ c)))
    (q₀ : TamedOrientations (Duality.dual (withCircles hc (isDiagramFamily_upper P.diagram) hx)))
    (hone : ∀ (õ : TamedOrientations (Duality.dual P.diagram))
      (q : TamedOrientations
        (Duality.dual (withCircles hc (isDiagramFamily_upper P.diagram) hx))),
      (∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
        Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) →
      ∃ (B : AnalyticData (Duality.dual P.diagram))
        (B' : AnalyticData (Duality.dual (withCircles hc (isDiagramFamily_upper P.diagram) hx)))
        (K : PlusPath (Duality.dual P.diagram))
        (K' : PlusPath (Duality.dual (withCircles hc (isDiagramFamily_upper P.diagram) hx)))
        (m : Fin P.diagram.k) (m' : Fin P.diagram.k),
        IsPlusRegular B K ∧ IsPlusRegular B' K' ∧
        Nonempty (levelHomology (swap (tamedCount õ m K (dualSet P.diagram P.gens)))
            f.levels ≃ₗ[ℤ[X]]
          levelHomology (swap (tamedCount q m' K' (dualSet _ G'))) f.levels) ∧
        Nonempty (levelHomology (fun a b n =>
            Int.castRingHom (ZMod 2) (tamedCount õ m K (dualSet P.diagram P.gens) b a n))
              f.levels ≃ₗ[(ZMod 2)[X]]
          levelHomology (fun a b n =>
            Int.castRingHom (ZMod 2) (tamedCount q m' K' (dualSet _ G') b a n)) f.levels)) :
    SignedMatched f P ⟨withCircles hc (isDiagramFamily_upper P.diagram) hx, P.lowerBody,
      P.upperBody, P.map, G'⟩ ∧
    SignedMatched f ⟨withCircles hc (isDiagramFamily_upper P.diagram) hx, P.lowerBody,
      P.upperBody, P.map, G'⟩ P ∧
    AreLevelEquivalentOn f P.diagram P.gens (withCircles hc (isDiagramFamily_upper P.diagram) hx)
      G' := by
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  have : Subsingleton (Fin P.diagram.k) := by rw [hk]; infer_instance
  let D := P.diagram
  let Q := withCircles hc (isDiagramFamily_upper D) hx
  obtain ⟨tD, hrD, hcD⟩ := exists_turnedTamed D
  obtain ⟨tQ, hrQ, hcQ⟩ := exists_turnedTamed Q
  let Rel : TamedOrientations D → TamedOrientations Q → Prop := fun õ q => ∃ p r,
    (∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
      Nonempty (TriangleOrientation p obc r Jab Jbc Jac 𝒦 G₀)) ∧ tD p = õ ∧ tQ r = q
  -- related systems follow twists
  have htwist : ∀ δ : C(M, Circle) →* ℤˣ, ∃ o' q', HasTamedDifference P (tD o₀) o' δ ∧
      HasTamedDifference ⟨Q, P.lowerBody, P.upperBody, P.map, G'⟩ (tQ q₀) q' δ ∧ Rel o' q' := by
    intro δ
    have : T2Space D.Surface := hι.t2Space
    have : CompactSpace D.Surface := D.isOfType.compactSpace
    have := compactSpace_symmetricProduct D
    have hpre : PreconnectedSpace D.Surface := by
      refine ⟨hι.isInducing.isPreconnected_image.1 ?_⟩
      rw [image_univ, hrange]
      exact hD.isHeegaardSplitting.isConnected_inter.isPreconnected
    obtain ⟨G, hG, hG1, hGab, hGac, hGbc⟩ := Differences.exists_tripleSign_of_eq (c := c) o hk
      D.genus_add_k_sub_one hι (hrange.trans (inter_comm _ _))
      (isPointedHeegaardDiagram_dualPlaced hD) (fun i => (D.isClosed_circles i).2)
      (fun i => (D.isClosed_circles i).1) (fun i => (Q.isClosed_circles i).1)
      (FloerAnalysis.finite_curves_inter D.isCurveFamily_upper Q.isCurveFamily_lower
        (Duality.crosses_symm hx)) δ
    obtain ⟨o', q', ho, hq, hO⟩ := Differences.exists_twisted_triangleSystem D.isCurveFamily_upper
      D.isCurveFamily_lower Q.isCurveFamily_lower (Duality.crosses_symm D.crosses)
      (Duality.crosses_symm hx) G hG hG1 hGbc o₀ obc q₀
    exact ⟨tD o', tQ q', hasTamedDifference_turn hrD (Differences.hasTamedDifference_of_sign
        (P := dualPlaced P) (offTriple_subset).1 G hGab ho),
      hasTamedDifference_turn (P := ⟨Q, P.lowerBody, P.upperBody, P.map, G'⟩) hrQ
        (Differences.hasTamedDifference_of_sign
          (P := dualPlaced ⟨Q, P.lowerBody, P.upperBody, P.map, G'⟩)
          (offTriple_subset (a := range ∘ D.upper) (b := range ∘ D.lower) (c := range ∘ c)).2.2
          G hGac hq), o', q', hO, rfl, rfl⟩
  -- the homology of related systems, at all regular paths
  have hall : ∀ (A : AnalyticData D) (A' : AnalyticData Q) J J',
      IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m m' : Fin D.k) õ q, Rel õ q →
        Nonempty (levelHomology (tamedCount õ m J P.gens) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount q m' J' G') f.levels) := by
    rintro A A' J J' hJ hJ' m m' _ _ ⟨p, r, hpr, rfl, rfl⟩
    obtain ⟨B, B', K, K', m₁, m₁', hK, hK', ⟨e⟩, -⟩ := hone p r hpr
    rw [Subsingleton.elim m₁ m] at e
    rw [Subsingleton.elim m₁' m'] at e
    have hK₁ : IsPlusRegular (D := D) (Duality.dualData B) (revPath (d := D.d) K) := hK.dual
    have hK₁' : IsPlusRegular (D := Q) (Duality.dualData B') (revPath (d := D.d) K') := hK'.dual
    obtain ⟨⟨eP⟩, -⟩ := nonempty_turnedHomology_equiv hcD p
      (FarFloer.Signs.isTamedPath_of_isPath hK.1) m P.gens f.levels
    obtain ⟨⟨eQ⟩, -⟩ := nonempty_turnedHomology_equiv hcQ r
      (FarFloer.Signs.isTamedPath_of_isPath hK'.1) m' G' f.levels
    obtain ⟨eJ⟩ := nonempty_tamedHomology_equiv A (by norm_num) ENNReal.ofNat_ne_top hk m hJ.1
      hJ.2 hK₁.2 (Duality.dualData B) hK₁.1 (tD p) hS ha
    obtain ⟨eJ'⟩ := nonempty_tamedHomology_equiv (D := Q) A' (by norm_num) ENNReal.ofNat_ne_top
      hk m' hJ'.1 hJ'.2 hK₁'.2 (Duality.dualData B') hK₁'.1 (tQ r) hS' ha'
    exact ⟨((eJ.trans eP).trans e).trans (eJ'.trans eQ).symm⟩
  refine ⟨Differences.signedMatched_of_relation o hk hι hrange hD hjoin
      (Q := ⟨Q, P.lowerBody, P.upperBody, P.map, G'⟩) Rel (tD o₀) (tQ q₀) htwist
      fun A A' => ⟨_, _, holdsForGenericPath_isPlusRegular A,
        holdsForGenericPath_isPlusRegular A', hall A A'⟩,
    Differences.signedMatched_of_relation o (P := ⟨Q, P.lowerBody, P.upperBody, P.map, G'⟩)
      (Q := P) hk hι hrange hD' hjoin' (fun q õ => Rel õ q) (tQ q₀) (tD o₀)
      (fun δ => ?_) (fun A' A => ⟨_, _, holdsForGenericPath_isPlusRegular A',
        holdsForGenericPath_isPlusRegular A, fun J' J hJ' hJ m' m q õ h =>
          ⟨(hall A A' J J' hJ hJ' m m' õ q h).some.symm⟩⟩), ?_⟩
  · obtain ⟨o', q', ho, hq, hR⟩ := htwist δ
    exact ⟨q', o', hq, ho, hR⟩
  obtain ⟨B, B', K, K', m, m', hK, hK', -, ⟨e⟩⟩ := hone o₀ q₀ fun _ _ _ _ _ h => h
  have hK₁ : IsPlusRegular (D := D) (Duality.dualData B) (revPath (d := D.d) K) := hK.dual
  have hK₁' : IsPlusRegular (D := Q) (Duality.dualData B') (revPath (d := D.d) K') := hK'.dual
  obtain ⟨-, ⟨eP⟩⟩ := nonempty_turnedHomology_equiv hcD o₀
    (FarFloer.Signs.isTamedPath_of_isPath hK.1) m P.gens f.levels
  obtain ⟨-, ⟨eQ⟩⟩ := nonempty_turnedHomology_equiv hcQ q₀
    (FarFloer.Signs.isTamedPath_of_isPath hK'.1) m' G' f.levels
  exact ModTwo.areLevelEquivalentOn_of_castTamedCount (D' := Q) hk hk hS hS' ha ha' hK₁ hK₁'
    (tD o₀) (tQ q₀) m m' ⟨(eP.trans e).trans eQ.symm⟩

end FurtherProofs.DInvariant.FloerTheory

end
