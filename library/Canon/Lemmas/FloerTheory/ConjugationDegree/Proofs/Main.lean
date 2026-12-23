/-
Conjugation maps of torsion structures are homotopic to maps of degree zero.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.Eta
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.StabilisationMove
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.TriangleMoves
import Canon.Lemmas.FloerTheory.TorsionGrading.Proofs.Vertex
import Canon.Lemmas.FloerTheory.TorsionGrading.SelfConjugate
import Canon.Lemmas.HeegaardFloer.Conjugation.System
import Canon.Lemmas.HeegaardFloer.Involutive.Levels
import Canon.Lemmas.HeegaardFloer.MinusGrading

/-!
# The degree of composites along moves and of conjugation maps

In a torsion structure every composite of chain maps along moves is homotopic to a homogeneous
map, and so is `ι = Φ ∘ η`.  As `ι ∘ ι` is homotopic to the identity, `ι` is homotopic to a map of
degree zero, which is again a conjugation map.

## Main results

* `FloerTheory.ConjugationDegree.isHomogeneousUpToHomotopy_of_composite`,
  `FloerTheory.ConjugationDegree.isHomotopicToHomogeneous_of_composite`: composites along moves.
* `FloerTheory.ConjugationDegree.exists_homotopic_hasDegree_zero`: every conjugation map.
* `FloerTheory.ConjugationDegree.exists_isConjugationMap_hasDegree_zero`: one of degree zero.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis HeegaardFloer
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.ConjugationDegree

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  (ht : HasTorsionChernClass X.orientation s)
include ht

/-- The identity is homogeneous in any two relative gradings. -/
theorem isHomogeneousUpToHomotopy_id (n : FloerVertex X f s) {M M' : n.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M') :
    IsHomogeneousUpToHomotopy n n M M' LinearMap.id := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ n.diagram.spinGenerators s, M' x = M x + k := by
    by_cases h : (n.diagram.spinGenerators s).Nonempty
    · obtain ⟨y, hy⟩ := h
      exact ⟨M' y - M y, fun x hx => by
        have := sub_sub_eq ht hM hM' hx hy
        omega⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩
  refine .of_isHomogeneous IsEquivariantChainMap.id (k := k) fun p q hq => ?_
  obtain rfl : q = p := by
    change q ∈ (Finsupp.single p (1 : ZMod 2)).support at hq
    exact ((Finsupp.mem_support_single _ _ _).1 hq).1
  have := hk q.1.1 q.1.2
  simp only [levelDegree]
  omega

/-- In a relative grading the differential lowers the degree by one. -/
theorem isHomogeneous_chainDifferential (n : FloerVertex X f s) {M : n.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M) :
    IsHomogeneous (levelDegree fun x : n.diagram.spinGenerators s => M x)
      (levelDegree fun x : n.diagram.spinGenerators s => M x) (-1) n.chainDifferential := by
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have H := GradedTower.isGradedBy_levelCount n.path hM
    (TorsionGrading.gradingIndeterminacy_eq_zero ht n.diagram subset_rfl)
  intro p q hq
  have := H.lowersByOne f.levels p q (Finsupp.mem_support_iff.1 hq)
  omega

omit ht

variable {n n' : FloerVertex X Flavour.minus s} {deg : DegreeFamily}

/-- **Composites along moves** are homotopic to homogeneous maps in all relative gradings. -/
theorem isHomogeneousUpToHomotopy_of_composite (hdeg : IsAbsoluteGrading deg)
    (ht : HasTorsionChernClass X.orientation s) {Φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsChainMoveComposite n n' Φ) :
    ∀ {M : n.diagram.Generator → ℤ} {M' : n'.diagram.Generator → ℤ},
      n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M →
      n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M' →
      IsHomogeneousUpToHomotopy n n' M M' Φ := by
  induction h with
  | refl n => exact fun hM hM' => isHomogeneousUpToHomotopy_id ht n hM hM'
  | symm _ ψ hψ ih =>
    intro M M' hM hM'
    exact (ih hM' hM).homotopyInverse (InvolutiveCone.isHomogeneous_U _)
      (InvolutiveCone.isHomogeneous_U _) (isHomogeneous_chainDifferential ht _ hM')
      (isHomogeneous_chainDifferential ht _ hM) hψ
  | @trans a b c _ _ _ _ ih ih' =>
    intro M M' hM hM'
    obtain ⟨_, _, g⟩ := InvolutiveCobordism.exists_isMinusGrading_normalised hdeg ht b
    obtain ⟨L, hL, -⟩ := g.exists_isLiftedGrading
    exact (ih' hL.1 hM').comp (ih hM hL.1)
  | @move a b μ φ hφ =>
    intro M M' hM hM'
    cases μ with
    | tautological _ _ d hd transport =>
      obtain ⟨h, hT, e⟩ := hφ
      exact isHomogeneousUpToHomotopy_tautological ht d.toDiffeomorph hM hM' hT e
    | continuation _ J hP => exact isHomogeneousUpToHomotopy_continuation ht a J hP hM hM' hφ
    | deformation _ _ joined =>
      obtain ⟨T, E, F, F', K, hG, e⟩ := hφ
      exact isHomogeneousUpToHomotopy_deformation ht hM hM' hG e
    | upper _ _ σ => exact isHomogeneousUpToHomotopy_upper ht σ hM hM' hφ
    | lower _ _ σ => exact isHomogeneousUpToHomotopy_lower ht σ hM hM' hφ
    | stabilisation _ _ K hs hgen ε J' stretched long =>
      exact isHomogeneousUpToHomotopy_stabilisation ht hM hM' stretched hφ
    | destabilisation _ _ K hs hgen ε J' stretched long =>
      obtain ⟨ψ, hψ, hinv⟩ := hφ
      exact (isHomogeneousUpToHomotopy_stabilisation ht hM' hM stretched hψ).homotopyInverse
        (InvolutiveCone.isHomogeneous_U _) (InvolutiveCone.isHomogeneous_U _)
        (isHomogeneous_chainDifferential ht _ hM') (isHomogeneous_chainDifferential ht _ hM) hinv

/-- **Composites along moves between graded vertices** are homotopic to homogeneous maps. -/
theorem isHomotopicToHomogeneous_of_composite (hdeg : IsAbsoluteGrading deg)
    (ht : HasTorsionChernClass X.orientation s) {deg' : DegreeFamily}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    {gr' : n'.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c' : ℚ}
    (hn : n.IsMinusGrading deg' gr c) (hn' : n'.IsMinusGrading deg' gr' c')
    {Φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsChainMoveComposite n n' Φ) :
    IsHomotopicToHomogeneous gr gr' n.chainU n.chainDifferential n'.chainU n'.chainDifferential
      Φ := by
  obtain ⟨M, hM, rfl⟩ := hn.exists_isLiftedGrading
  obtain ⟨M', hM', rfl⟩ := hn'.exists_isLiftedGrading
  exact isHomogeneousUpToHomotopy_of_composite hdeg ht h hM.1 hM'.1

/-- **Every conjugation map** of a self-conjugate structure is homotopic to one of degree zero. -/
theorem exists_homotopic_hasDegree_zero (hdeg : IsAbsoluteGrading deg)
    (S : IsConjugationSystem Flavour.minus s) {deg' : DegreeFamily}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (hn : n.IsMinusGrading deg' gr c) {ι : n.Chains →ₗ[ZMod 2] n.Chains}
    (hι : n.IsConjugationMap ι) :
    ∃ ψ, n.AreHomotopic n ι ψ ∧ n.IsConjugationMap ψ ∧ n.HasDegree deg' n 0 ψ := by
  have ht := TorsionGrading.hasTorsionChernClass_of_conj_eq X.orientation hι.1
  obtain ⟨M, hM, -⟩ := hn.exists_isLiftedGrading
  have hι' := hι
  obtain ⟨hs, n₁, h, Φ, hc, hΦ, e⟩ := hι'
  obtain ⟨_, _, g⟩ := InvolutiveCobordism.exists_isMinusGrading_normalised hdeg ht n₁
  obtain ⟨L, hL, -⟩ := g.exists_isLiftedGrading
  have hhom : IsHomogeneousUpToHomotopy n n M M ι :=
    .of_homotopic e ((isHomogeneousUpToHomotopy_of_composite hdeg ht hΦ hL.1 hM.1).comp
      (isHomogeneousUpToHomotopy_conjugationIso ht hc hs hM.1 hL.1))
  obtain ⟨ψ, hψ, eψ⟩ := exists_homotopic_isHomogeneous_zero (InvolutiveCone.isHomogeneous_U _)
    (isHomogeneous_chainDifferential ht n hM.1) (S.homotopic_sq hι) hhom
  refine ⟨ψ, eψ, ⟨hs, n₁, h, Φ, hc, hΦ, eψ.symm.trans e⟩, fun p q hq => ?_⟩
  have := hψ p q hq
  simp only [levelDegree, add_zero] at this
  rw [hM.2 _ p.1.2, hM.2 _ q.1.2, add_zero]
  have : ((M q.1.1 + 2 * (q.2 : ℤ) : ℤ) : ℚ) = ((M p.1.1 + 2 * (p.2 : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast this
  push_cast at this
  linarith

/-- **A conjugation map of degree zero** at every graded vertex. -/
theorem exists_isConjugationMap_hasDegree_zero (hdeg : IsAbsoluteGrading deg)
    (hs : SmoothEulerStructure.conj s = s) (S : IsConjugationSystem Flavour.minus s)
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (hn : n.IsMinusGrading deg gr c) : ∃ ι, n.IsConjugationMap ι ∧ n.HasDegree deg n 0 ι := by
  obtain ⟨ι, hι⟩ := S.exists_isConjugationMap hs n
  obtain ⟨ψ, -, hψ, hψ₀⟩ := exists_homotopic_hasDegree_zero hdeg S hn hι
  exact ⟨ψ, hψ, hψ₀⟩

end FloerTheory.ConjugationDegree

end
