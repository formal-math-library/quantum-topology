import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.Eta
import Canon.Lemmas.FloerTheory.TorsionGrading.SelfConjugate
import Canon.Lemmas.HeegaardFloer.Conjugation.StabilisationMove
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Assembly
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.DegreeZero

/-!
# The degrees at conjugate diagrams

The map `η` of conjugate vertices of a self-conjugate torsion structure has an inverse and shifts
the lifted relative degrees by one integer.  By the absence of a shift between the vertices of one
manifold it is homotopic to a map of degree zero.  Two equivalences with two shifts exist only
where the plus homology vanishes, so where it does not, carried generators have one degree.

## Main results

* `FurtherProofs.InvolutiveCobordism.nontrivial_plus`: non-vanishing at generic paths is
  non-vanishing at every vertex.
* `FurtherProofs.InvolutiveCobordism.degree_eq_of_isConjugate`: **equal degrees at conjugate
  vertices**.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis
open KnotFloer (IsHomogeneous)

noncomputable section

open FloerTheory.ConjugationDegree FloerTheory FurtherProofs.DInvariant.FloerTheory

namespace FurtherProofs.InvolutiveCobordism

variable {X : BasedThreeManifold} {s : X.SpinClass} {deg : DegreeFamily}
  {n : FloerVertex X Flavour.minus s}
  {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}

/-- **Non-vanishing at a vertex**: if the plus homology of torsion structures is not zero at
generic paths, it is not zero at the path of a vertex. -/
theorem nontrivial_plus (hne : AbsoluteGrading.HasNonzeroPlus)
    (ht : HasTorsionChernClass X.orientation s) (hn : 0 < n.diagram.genus)
    (h : n.IsMinusGrading deg gr c) :
    Nontrivial (n.diagram.homology n.path .plus (n.diagram.spinGenerators s)) := by
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have : ConnectedSpace X.carrier :=
    n.diagram.isDiagram.complexStructure.isHeegaardSplitting.connectedSpace
  obtain ⟨M, hM, rfl, H⟩ := exists_isGradedBy ht h
  obtain ⟨J, hJ, a, ha⟩ := FlavourLevels.exists_path n.diagram
    (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_mem_genericPaths n.diagram (by omega)
        (n.mem_generic.2.1.imp fun _ hU => hU.1))
      (hne n.diagram s ht hn (VertexSequences.isAdmissibleFor_plus_of_minus n n.isAdmissible)))
  by_contra hz
  rw [not_nontrivial_iff_subsingleton] at hz
  have hcontr : n.AreHomotopic n LinearMap.id 0 :=
    VertexShift.areEquivariantlyHomotopic_id_zero (H n.path)
      (GenericPaths.chainDifferential_mul_self n) hz
  let n₀ : FloerVertex X Flavour.minus s := { n with path := J, mem_generic := hJ }
  obtain ⟨_, K, _, -, -, hμ, hbij⟩ := ContinuationEdge.exists_regular_bijective_chainMap
    (J := J) (J' := n.path) (f := Flavour.minus) (s := s) (D := n.diagram) (by omega)
    n.isAdmissible hJ n.mem_generic
  obtain ⟨hA, hB, hl, -⟩ : IsEquivariantHomotopyInverse n₀.chainU n₀.chainDifferential n.chainU
      n.chainDifferential (continuationChainMap n.diagram Flavour.minus s K) _ :=
    ContinuationEdge.isEquivariantHomotopyInverse_of_bijective ⟨hμ.2.1, hμ.1⟩ hbij
  have h0 : n₀.AreHomotopic n₀ LinearMap.id 0 := by
    refine hl.symm.trans ?_
    convert (hcontr.comp_right hA).comp_left hB using 1
    · rfl
    · refine LinearMap.ext fun v => ?_
      exact (map_zero (LinearEquiv.ofBijective
        (continuationChainMap n.diagram Flavour.minus s K) hbij).symm).symm
  have hinv : n₀.IsHomotopyInverse n₀ 0 0 := ⟨h0.2.1, h0.2.1, by simpa using h0.symm,
    by simpa using h0.symm⟩
  obtain ⟨Θ, hΘ⟩ := VertexShift.exists_plusEquiv (H J) (H J) hinv (k := 0)
    fun p q hq => absurd hq (Finset.notMem_empty q)
  obtain ⟨Θ', hΘ'⟩ := VertexShift.exists_plusEquiv (H J) (H J) hinv (k := 1)
    fun p q hq => absurd hq (Finset.notMem_empty q)
  exact absurd (VertexShift.eq_of_plusEquiv (H J) ⟨a, 0, ha⟩ Θ Θ' hΘ hΘ') (by norm_num)

variable {n' : FloerVertex X Flavour.minus s} {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
  {gr' : n'.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c' : ℚ}

/-- **Carried generators of conjugate vertices have one degree**, where the plus homology of
torsion structures does not vanish. -/
theorem degree_eq_of_isConjugate (hne : AbsoluteGrading.HasNonzeroPlus)
    (hdeg : IsAbsoluteGrading deg) (hs : SmoothEulerStructure.conj s = s)
    (hc : n.IsConjugate n' h) (hgr : n.IsMinusGrading deg gr c)
    (hgr' : n'.IsMinusGrading deg gr' c') {x : n.diagram.Generator}
    (hx : x ∈ n.diagram.spinGenerators s) {y : n'.diagram.Generator}
    (hy : y ∈ n'.diagram.spinGenerators s) (hxy : Carries h x.1 y.1) :
    deg n'.diagram y = deg n.diagram x := by
  classical
  have ht := TorsionGrading.hasTorsionChernClass_of_conj_eq X.orientation hs
  have hg : n'.diagram.genus = n.diagram.genus := hc.1.1
  rcases Nat.eq_zero_or_pos n.diagram.genus with hn | hn
  · rw [hgr.2.2.2.1 hn x hx, hgr'.2.2.2.1 (hg.trans hn) y hy]
  have hm : 0 < n'.diagram.genus := hg ▸ hn
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have : Finite n'.diagram.Generator := AnalyticBridge.finite_generator n'.diagram
  have hnt := nontrivial_plus hne ht hn hgr
  obtain ⟨M, hM, rfl, H⟩ := exists_isGradedBy ht hgr
  obtain ⟨M', hM', rfl, H'⟩ := exists_isGradedBy ht hgr'
  obtain ⟨k, hk⟩ := exists_shiftsBy (M := fun x : n.diagram.spinGenerators s => M x)
    (M' := fun y : n'.diagram.spinGenerators s => M' y)
    (c := pointCoefficient fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
      Carries h x.1.1 y.1.1) fun x y i x' y' i' h₁ h₂ => by
    simp only [pointCoefficient, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h₁ h₂
    have := sub_eq_of_isConjugateDiagram ht hc.1 hM.1 hM'.1 x.2 x'.2 y.2 y'.2 h₁.2 h₂.2
    omega
  have hxk : M' y = M x + k := by
    simpa using hk ⟨x, hx⟩ ⟨y, hy⟩ 0 (by simp [pointCoefficient, hxy])
  have hinv := hc.isHomotopyInverse_conjugationIso hs
  have hη : IsHomogeneous (levelDegree fun x : n.diagram.spinGenerators s => M x)
      (levelDegree fun y : n'.diagram.spinGenerators s => M' y) k (n.conjugationIso n' h) := by
    rw [hc.conjugationIso_eq hs]
    exact hk.isHomogeneous
  obtain ⟨Φ, he, hd⟩ := exists_homotopic_hasDegree_zero ht hdeg hn hm hgr hgr' hinv
    (hc.isEquivariantChainMap_conjugationIso hs hs).homotopic hη
  by_contra hxy'
  obtain ⟨k', hk', hkk⟩ : ∃ k', IsHomogeneous
      (levelDegree fun x : n.diagram.spinGenerators s => M x)
      (levelDegree fun y : n'.diagram.spinGenerators s => M' y) k' Φ ∧ k ≠ k' := by
    by_cases h0 : ∃ p q, q ∈ (Φ (Finsupp.single p 1)).support
    · obtain ⟨p, q, hq⟩ := h0
      have e := hd p q hq
      rw [InvolutiveCobordism.degree_eq hgr, InvolutiveCobordism.degree_eq hgr', add_zero] at e
      refine ⟨levelDegree (fun y : n'.diagram.spinGenerators s => M' y) q -
          levelDegree (fun x : n.diagram.spinGenerators s => M x) p,
        isHomogeneous_of_hasDegree hgr hgr' ?_, fun hkk => hxy' ?_⟩
      · convert hd using 1
        push_cast
        linarith
      · rw [hM.2 x hx, hM'.2 y hy, hxk, hkk]
        push_cast
        linarith
    · exact ⟨k + 1, fun p q hq => absurd ⟨p, q, hq⟩ h0, by omega⟩
  obtain ⟨-, hΨ, hl, hr⟩ := hinv
  obtain ⟨Θ, hΘ⟩ := VertexShift.exists_plusEquiv (H n.path) (H' n'.path)
    (hc.isHomotopyInverse_conjugationIso hs) hη
  obtain ⟨Θ', hΘ'⟩ := VertexShift.exists_plusEquiv (H n.path) (H' n'.path)
    (⟨he.2.1, hΨ, (he.symm.comp_left hΨ).trans hl, (he.symm.comp_right hΨ).trans hr⟩ :
      n.IsHomotopyInverse n' Φ (n'.conjugationIso n h.symm)) hk'
  exact hkk (VertexShift.eq_of_plusEquiv (H n.path) hnt Θ Θ' hΘ hΘ')

end FurtherProofs.InvolutiveCobordism

end
