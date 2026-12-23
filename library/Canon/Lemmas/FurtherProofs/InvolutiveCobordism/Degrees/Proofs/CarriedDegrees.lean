import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.Grading
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Assembly
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.DegreeZero

/-!
# The degrees at a carried diagram

A diagram and its image under a based diffeomorphism have one complex.  The relative gradings of a
torsion structure on them differ by an integer, by which the continuation maps raise degrees, and
the invariance of an absolute grading gives an isomorphism of `HF⁺` that keeps the rational
degrees.  Where `HF⁺` is not zero the two shifts agree, so each generator keeps its degree.

## Main results

* `FurtherProofs.InvolutiveCobordism.degree_carriedDiagram`: **equal degrees at carried
  diagrams**.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis
open KnotFloer (IsHomogeneous)

noncomputable section

open FloerTheory FurtherProofs.DInvariant.FloerTheory

namespace FurtherProofs.InvolutiveCobordism

/-- **One shift**: an isomorphism of `HF⁺` at two generic paths of a vertex raises degrees by the
difference of the relative gradings, when it is not zero. -/
theorem shift_eq_of_plusEquiv {X : BasedThreeManifold} {s : X.SpinClass} {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) (ht : HasTorsionChernClass X.orientation s)
    (n : FloerVertex X Flavour.minus s) (hn : 0 < n.diagram.genus)
    {M M' : n.diagram.Generator → ℤ} {a : ℚ} (hM : IsLiftedGrading deg n.diagram s M a)
    (hM'' : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M') {e t : ℤ}
    (hdiff : ∀ y ∈ n.diagram.spinGenerators s, M' y = M y + e) {J J' : n.diagram.StructurePath}
    (hJ : J ∈ FloerAnalysis.GenericPaths n.diagram)
    (hJ' : J' ∈ FloerAnalysis.GenericPaths n.diagram)
    {b₀ : n.diagram.homology J .plus (n.diagram.spinGenerators s)} (hb₀ : b₀ ≠ 0)
    {A : Set n.diagram.Generator} (hA : n.diagram.spinGenerators s = A)
    (Θ : levelHomology (fun y z : n.diagram.spinGenerators s =>
        levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
          n.diagram.basepoint J (y.1 : n.diagram.SymProduct) (z.1 : n.diagram.SymProduct))
        plusPairLevels ≃ₗ[(ZMod 2)[X]]
      levelHomology (fun y z : A =>
        levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
          n.diagram.basepoint J' (y.1 : n.diagram.SymProduct) (z.1 : n.diagram.SymProduct))
        plusPairLevels)
    (hΘ : ∀ r v, v ∈ levelPlusPiece _ (fun y : n.diagram.spinGenerators s => M y) r ↔
      Θ v ∈ levelPlusPiece _ (fun y : A => M' y) (r + t)) : e = t := by
  subst hA
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have h0 := TorsionGrading.gradingIndeterminacy_eq_zero ht n.diagram
    (subset_rfl : n.diagram.spinGenerators s ⊆ _)
  let n₀ : FloerVertex X Flavour.minus s := { n with path := J, mem_generic := hJ }
  let n₁ : FloerVertex X Flavour.minus s := { n with path := J', mem_generic := hJ' }
  obtain ⟨_, K, _, -, -, hμ, hbij⟩ := ContinuationEdge.exists_regular_bijective_chainMap
    (J := J) (J' := J') (f := Flavour.minus) (s := s) (D := n.diagram) (by omega)
    n.isAdmissible hJ hJ'
  have hA : IsEquivariantHomotopyInverse n₀.chainU n₀.chainDifferential n₁.chainU
      n₁.chainDifferential (continuationChainMap n.diagram Flavour.minus s K) _ :=
    ContinuationEdge.isEquivariantHomotopyInverse_of_bijective ⟨hμ.2.1, hμ.1⟩ hbij
  have hgr := IsLiftedGrading.isMinusGrading (n := n₀) hM rfl ht hdeg fun hg => absurd hg hn.ne'
  have hK : IsHomogeneous (levelDegree fun y : n.diagram.spinGenerators s => M y)
      (levelDegree fun y : n.diagram.spinGenerators s => M' y) e
      (continuationChainMap n.diagram Flavour.minus s K) := fun p p' hp => by
    have h := isHomogeneous_of_hasDegree (n := n₀) (m := n₁) hgr hgr (t := 0)
      (by simpa using hasDegree_continuationChainMap (n := n₀) ht hgr hJ' K) p p' hp
    have := hdiff _ p.1.2
    have := hdiff _ p'.1.2
    simp only [levelDegree, add_zero] at h ⊢
    omega
  obtain ⟨Θ₁, hΘ₁⟩ := VertexShift.exists_plusEquiv
    (GradedTower.isGradedBy_levelCount J hM.1 h0) (GradedTower.isGradedBy_levelCount J' hM'' h0)
    hA hK
  exact VertexShift.eq_of_plusEquiv (GradedTower.isGradedBy_levelCount J hM.1 h0)
    ⟨b₀, 0, hb₀⟩ Θ₁ Θ hΘ₁ hΘ

/-- **Equal degrees at carried diagrams**, where the plus homology of torsion structures does not
vanish. -/
theorem degree_carriedDiagram {X X' : BasedThreeManifold} {d : BasedDiffeomorphism X X'}
    {s : X.SpinClass} {s' : X'.SpinClass} {deg : DegreeFamily}
    (hne : AbsoluteGrading.HasNonzeroPlus) (hdeg : IsAbsoluteGrading deg)
    (hd : d.PushesForward s s') (ht : HasTorsionChernClass X.orientation s)
    (n : FloerVertex X Flavour.minus s) (hn : 0 < n.diagram.genus) {x : n.diagram.Generator}
    (hx : x ∈ n.diagram.spinGenerators s) :
    deg (carriedDiagram d n.diagram) x = deg n.diagram x := by
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have : ConnectedSpace X.carrier :=
    n.diagram.isDiagram.complexStructure.isHeegaardSplitting.connectedSpace
  let m := n.push d hd
  have : ConnectedSpace X'.carrier :=
    m.diagram.isDiagram.complexStructure.isHeegaardSplitting.connectedSpace
  have hS : n.diagram.spinGenerators s = (carriedDiagram d n.diagram).spinGenerators s' :=
    n.spinGenerators_push hd
  have hx' : x ∈ (carriedDiagram d n.diagram).spinGenerators s' := hS ▸ hx
  have h0 := TorsionGrading.gradingIndeterminacy_eq_zero ht n.diagram
    (subset_rfl : n.diagram.spinGenerators s ⊆ _)
  have h0' : (carriedDiagram d n.diagram).gradingIndeterminacy
      ((carriedDiagram d n.diagram).spinGenerators s') = 0 := by rw [← hS]; exact h0
  obtain ⟨M, a, hM⟩ := hdeg.lifts n.diagram s hn ht
  have hiso := hdeg.invariant d.toDiffeomorph s s' n.diagram m.diagram d.preserves hd ht hn hn
    (VertexSequences.isAdmissibleFor_plus_of_minus n n.isAdmissible)
    (VertexSequences.isAdmissibleFor_plus_of_minus m m.isAdmissible)
  obtain ⟨J, hJ, hJiso, b₀, hb₀⟩ := FlavourLevels.exists_path n.diagram
    (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_mem_genericPaths n.diagram (by omega)
        (n.mem_generic.2.1.imp fun _ hU => hU.1))
      (AnalyticDiagram.holdsForGenericPath_and hiso
        (hne n.diagram s ht hn (VertexSequences.isAdmissibleFor_plus_of_minus n n.isAdmissible))))
  obtain ⟨J', hJ', φ, hφ⟩ := FlavourLevels.exists_path m.diagram
    (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_mem_genericPaths m.diagram
        (by change 0 < n.diagram.genus + 1 - 1; omega) (m.mem_generic.2.1.imp fun _ hU => hU.1))
      hJiso)
  obtain ⟨g, q, hg, hq⟩ := AbsoluteGrading.exists_ne_zero_hasPlusDegree h0 hM hb₀
  obtain ⟨M', a', -, hM', -⟩ := (hφ q g).1 hq
  -- the shift of the rational degrees
  obtain ⟨t, ht'⟩ : ∃ t : ℤ, a = a' + t := by
    obtain ⟨k₀, -, e⟩ := (hasPlusDegree_iff h0 hx hM q g).1 hq
    obtain ⟨k₁, -, e'⟩ := (hasPlusDegree_iff h0' hx' hM' q _).1 ((hφ q g).1 hq)
    exact ⟨k₁ - k₀, by push_cast; linarith⟩
  -- the shift of the relative gradings
  have hM'' : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M' := by
    rw [hS]; exact hM'.1
  have hdiff : ∀ y ∈ n.diagram.spinGenerators s, M' y = M y + (M' x - M x) := fun y hy => by
    obtain ⟨ψ, μ, k, hμ, hk⟩ := ConjugationDegree.exists_class hx hy
    have e₁ := ConjugationDegree.sub_eq_shiftedIndex ht hM.1 hx hy ψ hμ hk
    have e₂ := ConjugationDegree.sub_eq_shiftedIndex ht hM'' hx hy ψ hμ hk
    omega
  have key : M' x - M x = t :=
    shift_eq_of_plusEquiv hdeg ht n hn hM hM'' hdiff hJ hJ' hb₀ hS φ
    fun r v => ⟨fun hv => ?_, fun hv => ?_⟩
  · rw [show deg (carriedDiagram d n.diagram) x = M' x + a' from hM'.2 x hx', hM.2 x hx, ht',
      show M' x = M x + t by omega]
    push_cast
    ring
  · obtain ⟨r', hr', e⟩ := (hasPlusDegree_iff h0' hx' hM' _ _).1
      ((hφ _ v).1 ((hasPlusDegree_iff h0 hx hM ((r : ℚ) + a) v).2 ⟨r, hv, rfl⟩))
    obtain rfl : r' = r + t := by
      exact_mod_cast (show (r' : ℚ) = ((r + t : ℤ) : ℚ) by push_cast; linarith)
    exact hr'
  · obtain ⟨r', hr', e⟩ := (hasPlusDegree_iff h0 hx hM _ v).1
      ((hφ _ v).2 ((hasPlusDegree_iff h0' hx' hM' (((r + t : ℤ) : ℚ) + a') _).2 ⟨_, hv, rfl⟩))
    obtain rfl : r' = r := by
      exact_mod_cast (show (r' : ℚ) = (r : ℚ) by push_cast at e; linarith)
    exact hr'

end FurtherProofs.InvolutiveCobordism

end
