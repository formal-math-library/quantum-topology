import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Transversality
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.VertexMaps
import Canon.Lemmas.FloerTheory.Naturality.Proofs.ContinuationChainEdge
import Canon.Lemmas.FloerTheory.TorsionGrading.Proofs.Indeterminacy
import Canon.Lemmas.FloerTheory.VertexSequences
import Canon.Lemmas.FloerTheory.VertexShift.Contraction
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.HeegaardFloer.MinusGrading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.TowerBottoms

/-!
# No shift between the vertices of one manifold

At a torsion `Spin^c` structure an equivariant homotopy equivalence of the minus complexes of
degree `k` gives an isomorphism of `HF⁺` that raises degrees by `k`, and continuation maps carry
it to generic paths.  There the invariance of an absolute grading gives one that keeps degrees, so
`k = 0` unless `HF⁺` vanishes, and then the minus complexes are contractible and every map is
homotopic to zero, which has every degree.

Route: the invariance clause of `IsAbsoluteGrading` stands for the degree formula of Ozsváth and
Szabó along the moves.

## Main results

* `FurtherProofs.InvolutiveCobordism.holdsForGenericPath_mem_genericPaths`: a generic path is one
  of `FloerAnalysis.GenericPaths`.
* `FurtherProofs.InvolutiveCobordism.hasDegree_continuationChainMap`: continuation counts have
  degree zero.
* `FurtherProofs.InvolutiveCobordism.exists_homotopic_hasDegree_zero`: **no shift**.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set HeegaardFloer FloerAnalysis FloerTheory FloerTheory.VertexShift
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **A generic path is a generic path in the sense of the Floer system**: near the complex
structure the structures are free of spheres and generic transversality holds. -/
theorem holdsForGenericPath_mem_genericPaths (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    (hU : ∃ U, FloerAnalysis.GenericPaths.IsNeighbourhoodFor D U) :
    D.HoldsForGenericPath fun J => J ∈ FloerAnalysis.GenericPaths D := by
  obtain ⟨U, hU⟩ := hU
  obtain ⟨W, hW, rfl⟩ := hU.1
  have hP : D.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, J r ∈
          {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
            D.metric F} ∩ W :=
    ⟨W, hW, hU.2.1.2, univ, IsGδ.univ, dense_univ, fun J _ => ⟨J.2.1, J.2.2⟩⟩
  exact AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_and_data hd hP
      (GenericPaths.holdsForGenericPath_isTransverse (AnalyticBridge.data D hd)))
    fun J hJ => ⟨hJ.1.1, ⟨_, hU, hJ.1.2⟩, hJ.2⟩

end Diagram

/-- A coordinate of `[x, i]` under the map of coefficients is one of the coefficients. -/
theorem coefficient_ne_zero {G G' : Type*} {R : Type*} [CommRing R] {c : G → G' → ℤ → R}
    {L : Set ℤ} {p : G × L} {p' : G' × L} (h : levelMap c L (Finsupp.single p 1) p' ≠ 0) :
    c p.1 p'.1 ((p.2 : ℤ) - p'.2) ≠ 0 := by
  revert h
  simp only [levelMap, Finsupp.linearCombination_single, one_smul]
  refine finsum_induction (fun v : G' × L →₀ R => v p' ≠ 0 → c p.1 p'.1 ((p.2 : ℤ) - p'.2) ≠ 0)
    (fun h => absurd (Finsupp.zero_apply ..) h) (fun v w hv hw h => ?_) fun q hq => ?_
  · by_cases hv0 : v p' = 0
    · exact hw fun hw0 => h (by rw [Finsupp.add_apply, hv0, hw0, add_zero])
    · exact hv hv0
  · by_cases e : q = p'
    · subst e
      rwa [Finsupp.single_eq_same] at hq
    · exact absurd (Finsupp.single_eq_of_ne (Ne.symm e)) hq

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {deg : DegreeFamily}

/-- **Continuation counts have degree zero**: a strip of index zero and multiplicity `k` from `x`
to `y` makes the degree of `y` two `k` above that of `x`. -/
theorem hasDegree_continuationChainMap (ht : HasTorsionChernClass X.orientation s)
    {n : FloerVertex X f s} {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c) {J : n.diagram.StructurePath}
    (hP : J ∈ FloerAnalysis.GenericPaths n.diagram)
    (K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct) :
    n.HasDegree deg ({ n with path := J, mem_generic := hP } : FloerVertex X f s) 0
      (continuationChainMap n.diagram f s K) := by
  obtain ⟨M, hM, -⟩ := h.exists_isLiftedGrading
  rintro ⟨x, i⟩ ⟨y, j⟩ hq
  rw [continuationChainMap_eq_levelMap] at hq
  have hne := coefficient_ne_zero (Finsupp.mem_support_iff.1 hq)
  simp only [continuationCount] at hne
  obtain ⟨u, φ, hμ, hk, -⟩ :=
    Set.nonempty_of_ncard_ne_zero fun h0 => hne (by rw [h0, Nat.cast_zero])
  have := hM.1 x.1 x.2 y.1 y.2 φ 0 ((i : ℤ) - j) ((hμ 0).2 rfl) ((hk _).2 rfl)
  rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) n.diagram.basepoint (n.diagram.spinGenerators s) = 0 from
    TorsionGrading.gradingIndeterminacy_eq_zero ht n.diagram subset_rfl, Nat.cast_zero,
    Int.modEq_zero_iff] at this
  simp only
  rw [hM.2 _ x.2, hM.2 _ y.2, add_zero]
  have e : ((M y.1 + 2 * (j : ℤ) : ℤ) : ℚ) = ((M x.1 + 2 * (i : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast (show M y.1 + 2 * (j : ℤ) = M x.1 + 2 * (i : ℤ) by omega)
  push_cast at e
  linarith

variable {n m : FloerVertex X Flavour.minus s}
  {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
  {gr' : m.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c' : ℚ}

/-- The counts at a graded vertex of a torsion structure are graded, and the degrees of classes
are read off from them. -/
theorem exists_isGradedBy (ht : HasTorsionChernClass X.orientation s)
    (h : n.IsMinusGrading deg gr c) :
    ∃ M : n.diagram.Generator → ℤ, IsLiftedGrading deg n.diagram s M c ∧
      gr = levelDegree (fun x : n.diagram.spinGenerators s => M x) ∧
      ∀ J : n.diagram.StructurePath, GradedTower.IsGradedBy
        (fun x y : n.diagram.spinGenerators s => levelCount SymmetricProductSpace.mk
          (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint J
          (x.1 : n.diagram.SymProduct) (y.1 : n.diagram.SymProduct)) fun x => M x := by
  obtain ⟨M, hM, hgr⟩ := h.exists_isLiftedGrading
  exact ⟨M, hM, hgr, fun J => GradedTower.isGradedBy_levelCount J hM.1
    (TorsionGrading.gradingIndeterminacy_eq_zero ht n.diagram subset_rfl)⟩

/-- The degree `k` of a map between graded vertices is that of a homogeneous map. -/
theorem isHomogeneous_of_hasDegree (h : n.IsMinusGrading deg gr c)
    (h' : m.IsMinusGrading deg gr' c') {t : ℤ} {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hφ : n.HasDegree deg m ((t : ℚ) + c' - c) φ) : IsHomogeneous gr gr' t φ := fun p q hq => by
  have e := hφ p q hq
  rw [InvolutiveCobordism.degree_eq h, InvolutiveCobordism.degree_eq h'] at e
  exact_mod_cast (show ((gr' q : ℤ) : ℚ) = ((gr p + t : ℤ) : ℚ) by push_cast; linarith)

/-- **No shift**: a map with a homotopy inverse that is homotopic to a homogeneous map between
the minus complexes at two vertices of positive genus of a torsion structure is homotopic to a map
of degree zero. -/
theorem exists_homotopic_hasDegree_zero (ht : HasTorsionChernClass X.orientation s)
    (hdeg : IsAbsoluteGrading deg)
    (hn : 0 < n.diagram.genus) (hm : 0 < m.diagram.genus)
    (h : n.IsMinusGrading deg gr c) (h' : m.IsMinusGrading deg gr' c')
    {Φ Φ₁ : n.Chains →ₗ[ZMod 2] m.Chains} {Ψ : m.Chains →ₗ[ZMod 2] n.Chains}
    (hinv : n.IsHomotopyInverse m Φ Ψ) (he : n.AreHomotopic m Φ Φ₁) {k : ℤ}
    (hk : IsHomogeneous gr gr' k Φ₁) :
    ∃ Φ₀, n.AreHomotopic m Φ Φ₀ ∧ n.HasDegree deg m 0 Φ₀ := by
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have : Finite m.diagram.Generator := AnalyticBridge.finite_generator m.diagram
  have : ConnectedSpace X.carrier :=
    n.diagram.isDiagram.complexStructure.isHeegaardSplitting.connectedSpace
  obtain ⟨M, hM, rfl, H⟩ := exists_isGradedBy ht h
  obtain ⟨M', hM', rfl, H'⟩ := exists_isGradedBy ht h'
  obtain ⟨-, hΨ, hl, hr⟩ := hinv
  -- generic paths at which the invariance of the grading holds
  have hiso := hdeg.invariant (Diffeomorph.refl (𝓡 3) X.carrier ∞) s s n.diagram m.diagram
    X.orientation.preserves_diffeomorph_refl
    (DInvariant.FloerTheory.CorrectionTerm.isCarriedBy_refl s) ht hn hm
    (VertexSequences.isAdmissibleFor_plus_of_minus n n.isAdmissible)
    (VertexSequences.isAdmissibleFor_plus_of_minus m m.isAdmissible)
  obtain ⟨J, hJ, hJiso⟩ := FlavourLevels.exists_path n.diagram
    (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_mem_genericPaths n.diagram (by omega)
        (n.mem_generic.2.1.imp fun _ hU => hU.1)) hiso)
  obtain ⟨J', hJ', Θ, hΘ⟩ := FlavourLevels.exists_path m.diagram
    (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_mem_genericPaths m.diagram (by omega)
        (m.mem_generic.2.1.imp fun _ hU => hU.1)) hJiso)
  let n₀ : FloerVertex X Flavour.minus s := { n with path := J, mem_generic := hJ }
  let m₀ : FloerVertex X Flavour.minus s := { m with path := J', mem_generic := hJ' }
  have h₀ : n₀.IsMinusGrading deg (levelDegree fun x : n.diagram.spinGenerators s => M x) c := h
  -- move the equivalence to these paths
  obtain ⟨_, K, _, -, -, hμ, hbij⟩ := ContinuationEdge.exists_regular_bijective_chainMap
    (J := J) (J' := n.path) (f := Flavour.minus) (s := s) (D := n.diagram) (by omega)
    n.isAdmissible hJ n.mem_generic
  obtain ⟨_, K', _, -, -, hμ', hbij'⟩ := ContinuationEdge.exists_regular_bijective_chainMap
    (J := m.path) (J' := J') (f := Flavour.minus) (s := s) (D := m.diagram) (by omega)
    m.isAdmissible m.mem_generic hJ'
  have hA : IsEquivariantHomotopyInverse n₀.chainU n₀.chainDifferential n.chainU
      n.chainDifferential (continuationChainMap n.diagram Flavour.minus s K) _ :=
    ContinuationEdge.isEquivariantHomotopyInverse_of_bijective ⟨hμ.2.1, hμ.1⟩ hbij
  have hB : IsEquivariantHomotopyInverse m.chainU m.chainDifferential m₀.chainU
      m₀.chainDifferential (continuationChainMap m.diagram Flavour.minus s K') _ :=
    ContinuationEdge.isEquivariantHomotopyInverse_of_bijective ⟨hμ'.2.1, hμ'.1⟩ hbij'
  have hΦ₁ : n.IsHomotopyInverse m Φ₁ Ψ :=
    ⟨he.2.1, hΨ, (he.symm.comp_left hΨ).trans hl, (he.symm.comp_right hΨ).trans hr⟩
  have hA0 : IsHomogeneous (levelDegree fun x : n.diagram.spinGenerators s => M x)
      (levelDegree fun x : n.diagram.spinGenerators s => M x) 0
      (continuationChainMap n.diagram Flavour.minus s K) :=
    isHomogeneous_of_hasDegree (n := n₀) (m := n) h₀ h
      (by simpa using hasDegree_continuationChainMap (n := n₀) ht h₀ n.mem_generic K)
  have hB0 : IsHomogeneous (levelDegree fun x : m.diagram.spinGenerators s => M' x)
      (levelDegree fun x : m.diagram.spinGenerators s => M' x) 0
      (continuationChainMap m.diagram Flavour.minus s K') :=
    isHomogeneous_of_hasDegree (n := m) (m := m₀) h' h'
      (by simpa using hasDegree_continuationChainMap (n := m) ht h' hJ' K')
  have hχ : IsHomogeneous (levelDegree fun x : n.diagram.spinGenerators s => M x)
      (levelDegree fun x : m.diagram.spinGenerators s => M' x) k
      ((continuationChainMap m.diagram Flavour.minus s K' ∘ₗ Φ₁) ∘ₗ
        continuationChainMap n.diagram Flavour.minus s K) := by
    have := Involutive.LocalMap.isHomogeneous_comp hA0
      (Involutive.LocalMap.isHomogeneous_comp hk hB0)
    rw [add_zero, zero_add] at this
    exact this
  obtain ⟨Θ₁, hΘ₁⟩ := exists_plusEquiv (H J) (H' J') (hA.comp (hΦ₁.comp hB)) hχ
  rcases subsingleton_or_nontrivial (n.diagram.homology J .plus (n.diagram.spinGenerators s))
    with hz | hz
  · -- the minus complexes are contractible
    have hsq : n₀.chainDifferential * n₀.chainDifferential = 0 :=
      GenericPaths.chainDifferential_mul_self n₀
    have hcontr : n₀.AreHomotopic n₀ LinearMap.id 0 :=
      areEquivariantlyHomotopic_id_zero (H J) hsq hz
    have hn0 : n.AreHomotopic n LinearMap.id 0 := by
      refine hA.2.2.2.symm.trans ?_
      convert (hcontr.comp_left hA.1).comp_right hA.2.1 using 1
      · rfl
      · exact LinearMap.ext fun v =>
          (map_zero (continuationChainMap n.diagram Flavour.minus s K)).symm
    refine ⟨0, ?_, fun p q hq => absurd hq (Finset.notMem_empty q)⟩
    convert hn0.comp_left he.1 using 1
    · rfl
    · exact LinearMap.ext fun v => (map_zero Φ).symm
  · -- one shift
    have h0 := TorsionGrading.gradingIndeterminacy_eq_zero ht n.diagram
      (subset_rfl : n.diagram.spinGenerators s ⊆ _)
    have h0' := TorsionGrading.gradingIndeterminacy_eq_zero ht m.diagram
      (subset_rfl : m.diagram.spinGenerators s ⊆ _)
    obtain ⟨q, a, ha, hane⟩ := exists_levelPlusPiece_ne_zero (H J) hz
    obtain ⟨x₀, hx₀⟩ : (n.diagram.spinGenerators s).Nonempty := by
      by_contra hne
      exact hane (levelPlusPiece_eq_zero_of_lt (H J) (fun x => absurd ⟨x.1, x.2⟩ hne) ha)
    obtain ⟨y₀, hy₀⟩ : (m.diagram.spinGenerators s).Nonempty := by
      by_contra hne
      exact hane (Θ₁.map_eq_zero_iff.1 (levelPlusPiece_eq_zero_of_lt (H' J')
        (fun y => absurd ⟨y.1, y.2⟩ hne) ((hΘ₁ q a).1 ha)))
    have hΘ' : ∀ q a, a ∈ levelPlusPiece
        (fun x y : n.diagram.spinGenerators s => levelCount SymmetricProductSpace.mk
          (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint J
          (x.1 : n.diagram.SymProduct) (y.1 : n.diagram.SymProduct)) (fun x => M x) q →
        ∃ q' : ℤ, Θ a ∈ levelPlusPiece
          (fun x y : m.diagram.spinGenerators s => levelCount SymmetricProductSpace.mk
            (range ∘ m.diagram.lower) (range ∘ m.diagram.upper) m.diagram.basepoint J'
            (x.1 : m.diagram.SymProduct) (y.1 : m.diagram.SymProduct)) (fun y => M' y) q' ∧
          (q : ℚ) + c = q' + c' := fun q a ha =>
      (hasPlusDegree_iff h0' hy₀ hM' _ _).1 ((hΘ _ a).1 ((hasPlusDegree_iff h0 hx₀ hM _ a).2
        ⟨q, ha, rfl⟩))
    obtain ⟨q', -, hq'⟩ := hΘ' q a ha
    have hkey : k = q' - q := by
      refine eq_of_plusEquiv (H J) hz Θ₁ Θ hΘ₁ fun r b => ⟨fun hb => ?_, fun hb => ?_⟩
      · obtain ⟨r', hr', he'⟩ := hΘ' r b hb
        obtain rfl : r' = r + (q' - q) := by
          exact_mod_cast (show (r' : ℚ) = ((r + (q' - q) : ℤ) : ℚ) by push_cast; linarith)
        exact hr'
      · obtain ⟨r', hr', he'⟩ := (hasPlusDegree_iff h0 hx₀ hM _ b).1
          ((hΘ ((r + (q' - q) : ℤ) + c') b).2 ((hasPlusDegree_iff h0' hy₀ hM' _ _).2
            ⟨_, hb, rfl⟩))
        obtain rfl : r' = r := by
          exact_mod_cast (show (r' : ℚ) = (r : ℚ) by push_cast at he'; linarith)
        exact hr'
    refine ⟨Φ₁, he, fun p p' hp => ?_⟩
    rw [InvolutiveCobordism.degree_eq h, InvolutiveCobordism.degree_eq h', hk p p' hp, hkey]
    push_cast
    linarith

end FurtherProofs.InvolutiveCobordism

end
