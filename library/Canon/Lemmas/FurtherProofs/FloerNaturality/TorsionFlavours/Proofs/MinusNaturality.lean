/-
The naturality maps of a torsion structure come from the minus flavour.
-/
import Canon.Lemmas.FloerTheory.ContinuationU.Commutes
import Canon.Lemmas.FloerTheory.Naturality.ContinuationGenusZero
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationInverse
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.TautologicalIso
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Perturbation
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.Proofs.TriangleMaps
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.GenericPaths.VertexComplex
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed
import Canon.StatementNotions.ChainNaturality

/-!
# Naturality maps in every flavour

For a structure with torsion Chern class a move of any flavour is one of the minus flavour, and the
counts that give its maps have finite support.  So every naturality map has, up to homotopy, the
coefficients of a naturality map of the minus complexes.

## Main results

* `FurtherProofs.FloerNaturality.exists_isNaturalityMap_minus`: the map of minus complexes.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality StatementNotions
open FloerAnalysis.AnalyticBridge (data)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- Without circles the map of complexes of every family over the strip is the identity. -/
theorem continuationChainMap_of_genus_eq_zero {D : AnalyticDiagram X.orientation} (h0 : D.genus = 0)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) :
    continuationChainMap D f s K = LinearMap.id := by
  have hd : D.genus + 1 - 1 = 0 := by omega
  have : Subsingleton D.SymProduct := ⟨fun x y => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
    exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)⟩
  refine (continuationChainMap_eq_levelMap ..).trans ((congrArg (levelMap · f.levels)
    (funext fun x => funext fun y => funext fun n => ?_)).trans (levelMap_id_coefficient f.levels))
  obtain rfl : x = y := Subtype.ext (Subtype.ext (Subsingleton.elim x.1.1 y.1.1))
  rw [FloerTheory.ContinuationEdge.continuationCount_of_eq_zero hd]
  simp [pointCoefficient]

/-- **The map of complexes of a regular family** between generic paths is a bijective chain map. -/
theorem isEquivariantChainMap_continuationChainMap {n : FloerVertex X f s}
    {J : n.diagram.StructurePath} {hJ : J ∈ FloerAnalysis.GenericPaths n.diagram} {T : ℝ}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    {K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct}
    (hK : IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
      n.diagram.nearDiagonal n.diagram.metric U n.path J T K)
    (hreg : IsRegularStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) K) :
    IsEquivariantChainMap n.chainU n.chainDifferential
        (FloerVertex.chainU { n with path := J, mem_generic := hJ })
        (FloerVertex.chainDifferential { n with path := J, mem_generic := hJ })
        (continuationChainMap n.diagram f s K) ∧
      Function.Bijective (continuationChainMap n.diagram f s K) := by
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | hpos
  · rw [continuationChainMap_of_genus_eq_zero h0]
    refine ⟨⟨rfl, ?_⟩, Function.bijective_id⟩
    have e : ∀ m : FloerVertex X f s, m.diagram = n.diagram → m.chainDifferential = 0 :=
      fun m hm => SphereDiagram.levelDifferential_levelCount_eq_zero _ (hm ▸ h0) _ _ _
    rw [e n rfl, e { n with path := J, mem_generic := hJ } rfl]
    exact (LinearMap.comp_zero _).trans (LinearMap.zero_comp _).symm
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hd : 0 < n.diagram.genus + 1 - 1 := by omega
    obtain ⟨c, hc, hb, -⟩ := exists_bijective_of_isStripFamily (A := data n.diagram hd) rfl
      (0 : Fin 1) (by norm_num) ENNReal.ofNat_ne_top (isClassClosed_spinGenerators' hd s) f
      (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd n.isAdmissible)
      (hasStrongDomainAntichain_of_isAdmissibleFor n.diagram hd n.isAdmissible)
      (isLowRegular_vertex n hd _)
      (isLowRegular_vertex { n with path := J, mem_generic := hJ } hd _) hK
      fun x _ y _ φ u hu => hreg.1 x.1 x.2 y.1 y.2 φ u hu
    exact ⟨⟨hc.2.1, hc.1⟩, hb⟩

/-- **The map of a change through regular choices**, the identity of the generators, is a bijective
chain map. -/
theorem isEquivariantChainMap_sameGenerators {n n' : FloerVertex X f s}
    (hp : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path)
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h) :
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
        (sameGenerators f s h) ∧ Function.Bijective (sameGenerators f s h) := by
  obtain ⟨h', hI, hcount⟩ := exists_levelCount_eq_of_joined hp
  obtain rfl : h' = h := Homeomorph.ext fun p =>
    n'.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hI.2.2.2.1 p).trans (congrFun hh.2.2.2.1 p).symm)
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hI
  have hsame : sameGenerators f s h' = relabel (ZMod 2) f.levels e :=
    levelMap_pointCoefficient_equiv e he _
  rw [hsame]
  exact ⟨isEquivariantChainMap_relabel e fun x y k =>
    hcount x.1 x.2 y.1 y.2 _ _ ((he x _).2 rfl) ((he y _).2 rfl) k, bijective_relabel e⟩

/-- An injective map of minus complexes counts strips of finitely many multiplicities. -/
theorem hasFiniteSupport_continuationCount {D : AnalyticDiagram X.orientation}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    {J J' : D.StructurePath} {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J'
      T K) (h : Function.Injective (continuationChainMap D .minus s K)) :
    FloerAnalysis.FlavourLevels.HasFiniteSupport fun x y : D.spinGenerators s =>
      continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1.1 y.1.1 := by
  obtain ⟨ha, hb, -⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  exact hasFiniteSupport_of_injective (fun x y n hn =>
    FloerTheory.ContinuationU.continuationCount_eq_zero_of_neg
      (fun k => (isCompact_range (ha.continuous k)).isClosed)
      (fun k => (isCompact_range (hb.continuous k)).isClosed)
      D.meetsEveryRegion D.basepoint_mem_marked hK x.1.1 y.1.1 hn) h

/-- In every flavour the map of complexes of a family has the coefficients of that of the minus
complexes. -/
theorem inFlavour_continuationChainMap {D : AnalyticDiagram X.orientation}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    {J J' : D.StructurePath} {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J'
      T K) (h : Function.Injective (continuationChainMap D .minus s K)) :
    inFlavour f (continuationChainMap D .minus s K) = continuationChainMap D f s K := by
  have := AnalyticBridge.finite_generator D
  rw [continuationChainMap_eq_levelMap, continuationChainMap_eq_levelMap]
  exact inFlavour_levelMap (hasFiniteSupport_continuationCount hK h)

/-- **The map `x ↦ x × {c}`** of a stabilisation with a long neck is a chain map to the complex of
the stretched path, for every placement. -/
theorem appendsCrossing_comm {n n' : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path}
    {ε : ℝ} {J' : n'.diagram.StructurePath} (hlong : IsLongNeck K ε s J')
    {hε : ε ∈ Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ n'.diagram.Surface}
    (hp : K.IsPlacedBy ⟨ε, hε⟩ n'.diagram J' h) :
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU
      (levelDifferential (fun x y : n'.diagram.spinGenerators s =>
        levelCount SymmetricProductSpace.mk (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper)
          n'.diagram.basepoint J' x.1.1 y.1.1) f.levels)
      (levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
        (y : n'.diagram.spinGenerators s) => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1)
          f.levels) := by
  obtain ⟨σ, ⟨-, hε', h', hp', hσ⟩, -⟩ := existsUnique_isStabilisationMap_of_isLongNeck n hlong
  rw [show (fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
      K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) =
        fun x y => K.AppendsCrossing ⟨ε, hε'⟩ h' x.1.1 y.1.1 from funext₂ fun x y => propext
      (FloerTheory.NaturalityStabilisation.appendsCrossing_iff hp hp' x.1 y.1.1)]
  exact ⟨hσ.2.1, hσ.1⟩

/-- The map `x ↦ x × {c}` of a stabilisation with a long neck induces a map on homology, for every
placement. -/
private theorem exists_inducesOnHomology_appendsCrossing {n n' : FloerVertex X f s}
    {K : StabilisationDatum n.diagram n.path}
    {ε : ℝ} {J' : n'.diagram.StructurePath} (hlong : IsLongNeck K ε s J')
    {hε : ε ∈ Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ n'.diagram.Surface}
    (hp : K.IsPlacedBy ⟨ε, hε⟩ n'.diagram J' h) :
    ∃ (ψ : n.Chains →ₗ[ZMod 2] n'.Chains)
      (σ : n.floerGroup →ₗ[Polynomial (ZMod 2)]
        n'.diagram.homology J' f (n'.diagram.spinGenerators s)),
      ψ = (levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
        (y : n'.diagram.spinGenerators s) => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1)
          f.levels :) ∧ InducesOnHomology ψ σ := by
  obtain ⟨σ, ⟨-, hε', h', hp', hσ⟩, -⟩ := existsUnique_isStabilisationMap_of_isLongNeck n hlong
  rw [show (fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
      K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) =
        fun x y => K.AppendsCrossing ⟨ε, hε'⟩ h' x.1.1 y.1.1 from funext₂ fun x y => propext
      (FloerTheory.NaturalityStabilisation.appendsCrossing_iff hp hp' x.1 y.1.1)]
  exact ⟨_, σ, rfl, hσ⟩

variable (ht : HasTorsionChernClass X.orientation s)

/-- **Naturality maps of a torsion structure** are those of the minus flavour: every one has, up to
homotopy, the coefficients of a naturality map of the minus complexes, which is a homotopy
equivalence. -/
theorem exists_isNaturalityMap_minus {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsNaturalityMap n n' φ) :
    ∃ ψ : (minusVertex ht n).Chains →ₗ[ZMod 2] (minusVertex ht n').Chains,
      IsNaturalityMap (minusVertex ht n) (minusVertex ht n') ψ ∧
        (∃ χ, (minusVertex ht n).IsHomotopyInverse (minusVertex ht n') ψ χ) ∧
          n.AreHomotopic n' φ (inFlavour f ψ) := by
  induction h with
  | refl n =>
    have := AnalyticBridge.finite_generator n.diagram
    exact ⟨LinearMap.id, .refl _, HasHomotopyInverse.of_bijective .id Function.bijective_id,
      (congrArg (n.AreHomotopic n _) (inFlavour_id (G := n.diagram.spinGenerators s))).mpr
        IsEquivariantChainMap.id.homotopic⟩
  | lower σ φ hφ =>
    obtain ⟨ψ, hψ, hinv⟩ := exists_isLowerChainMap (minusLower ht σ)
    exact ⟨ψ, .lower _ ψ hψ, hinv, areHomotopic_inFlavour_lower ht hφ hψ⟩
  | upper σ φ hφ =>
    obtain ⟨ψ, hψ, hinv⟩ := exists_isUpperChainMap (minusUpper ht σ)
    exact ⟨ψ, .upper _ ψ hψ, hinv, areHomotopic_inFlavour_upper ht hφ hψ⟩
  | @stabilisation n n' K ha hK ε J' stretched long φ hφ =>
    obtain ⟨hε, h, _, _, hp, rfl, _, T, L, hL, hreg, hhom⟩ := hφ
    have := AnalyticBridge.finite_generator n'.diagram
    have hA := appendsCrossing_comm (n := minusVertex ht n) (n' := minusVertex ht n') long hp
    obtain ⟨_, σ, rfl, hσ⟩ := exists_inducesOnHomology_appendsCrossing (n := minusVertex ht n)
      (n' := minusVertex ht n') long hp
    obtain ⟨c, hc, hb⟩ := exists_bijective_continuationChainMap (n := minusVertex ht n)
      (n' := minusVertex ht n') long hL hreg
    have hψ : IsStabilisationChainMap (minusVertex ht n) (minusVertex ht n') K ε J' _ :=
      ⟨hε, h, _, σ, hp, rfl, hσ, T, L, hL, hreg,
        (IsEquivariantChainMap.comp ⟨hc.2.1, hc.1⟩ hA).homotopic⟩
    refine ⟨_, .stabilisation (n := minusVertex ht n) (n' := minusVertex ht n') K ha hK ε J'
      stretched long _ hψ, exists_isHomotopyInverse_of_isStabilisationChainMap
        (n := minusVertex ht n) (n' := minusVertex ht n') long hψ, ?_⟩
    exact (congrArg (n.AreHomotopic n' φ) ((inFlavour_comp (G' := n'.diagram.spinGenerators s)
      (G'' := n'.diagram.spinGenerators s) hA.1 hc.2.1).trans (congrArg₂ (· ∘ₗ ·)
        (inFlavour_continuationChainMap hL hb.injective)
        (inFlavour_levelMap (hasFiniteSupport_pointCoefficient _))))).mpr hhom
  | @diffeomorphism n n' d hd h hh φ hφ =>
    obtain ⟨E, hE, hc⟩ := exists_equiv_matchingMap (n := minusVertex ht n) (m := minusVertex ht n')
      (FurtherTheory.Naturality.pushesForward_self hd s) hh
    have hc' := hc.homotopic
    nth_rw 2 [hE] at hc'
    exact ⟨E.toLinearMap, .diffeomorphism (n := minusVertex ht n) (n' := minusVertex ht n') d hd h
      hh _ hc', HasHomotopyInverse.of_bijective hc E.bijective,
      areHomotopic_inFlavour_of_levelMap ht (hasFiniteSupport_pointCoefficient _) hφ hc'⟩
  | @continuation n J hJ φ hφ =>
    obtain ⟨U, hU, T, K, hK, hreg, hhom⟩ := hφ
    obtain ⟨hc, hb⟩ := isEquivariantChainMap_continuationChainMap (n := minusVertex ht n) (hJ := hJ)
      hK hreg
    exact ⟨_, .continuation _ ⟨U, hU, T, K, hK, hreg, hc.homotopic⟩,
      HasHomotopyInverse.of_bijective hc hb,
      areHomotopic_inFlavour_of_levelMap ht (n := n) (n' := { n with path := J, mem_generic := hJ })
        (hasFiniteSupport_continuationCount hK hb.injective) hhom hc.homotopic⟩
  | @perturbation n n' hp h hh φ hφ =>
    obtain ⟨hc, hb⟩ := isEquivariantChainMap_sameGenerators (n := minusVertex ht n)
      (n' := minusVertex ht n') hp hh
    exact ⟨_, .perturbation (n := minusVertex ht n) (n' := minusVertex ht n') hp h hh _
      hc.homotopic, HasHomotopyInverse.of_bijective hc hb,
      areHomotopic_inFlavour_of_levelMap ht (hasFiniteSupport_pointCoefficient _) hφ hc.homotopic⟩
  | @symm n n' φ _ χ hχ ih =>
    obtain ⟨ψ, hψ, ⟨η, hη⟩, hφ⟩ := ih
    exact ⟨η, hψ.symm η hη, ⟨ψ, hη.symm⟩, hχ.unique (isHomotopyInverse_inFlavour ht hη) hφ⟩
  | @trans n n' n'' φ φ' _ _ ih ih' =>
    obtain ⟨ψ, hψ, ⟨η, hη⟩, hφ⟩ := ih
    obtain ⟨ψ', hψ', ⟨η', hη'⟩, hφ'⟩ := ih'
    have := AnalyticBridge.finite_generator n'.diagram
    have := AnalyticBridge.finite_generator n''.diagram
    exact ⟨ψ' ∘ₗ ψ, hψ.trans hψ', ⟨_, hη.comp hη'⟩, (congrArg (n.AreHomotopic n'' _)
      (inFlavour_comp (G' := n'.diagram.spinGenerators s) (G'' := n''.diagram.spinGenerators s)
        hη.1.1 hη'.1.1)).mpr (hφ'.comp hφ)⟩

end FurtherProofs.FloerNaturality

end
