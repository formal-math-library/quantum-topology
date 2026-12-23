/-
Every triangle step has its map, which is a homotopy equivalence.
-/
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepPaths
import Canon.Lemmas.FloerTheory.TriangleChainMaps.GenusZero
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.Continuation
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepCoefficients
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepSettings

/-!
# The maps of triangle steps

For a generic path on the pair of the two related families of a triangle step, every top generator
and a generic family over the triangle, the count of triangles is a chain map, and any two such
maps are homotopic.  So the step has a map of complexes, and this map is a homotopy equivalence
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 9).

## Main results

* `FurtherProofs.FloerNaturality.exists_isUpperChainMap`,
  `FurtherProofs.FloerNaturality.exists_isLowerChainMap`: the maps of complexes.
* `FurtherProofs.FloerNaturality.exists_isMap_upper`,
  `FurtherProofs.FloerNaturality.exists_isMap_lower`: the maps of Floer groups.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FloerTheory.TriangleEdges
open FurtherTheory.TriangleEdges (isRegularPath_upper isRegularPath_lower)
open scoped Manifold ENNReal Polynomial

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}

section Exchange

variable {N : ℕ} {M : MultiDiagram N} {i j l o : Fin N}

/-- The triangles at a corner of two families match the generators of the pairs with a third one,
the sides of these being exchanged. -/
private theorem matchesAlong_swapSet {y : M.Generator i j} {S : Set (M.Generator j l)}
    {S' : Set (M.Generator i l)} (h : ∀ x v, M.TriClass y x v → (x ∈ S ↔ v ∈ S')) :
    MatchesAlong y (swapSet S') (swapSet S) :=
  fun x v ⟨ψ⟩ => (h (swapGenerator v) (swapGenerator x) (rotateClass (rotateClass ψ))).symm

/-- Changes of the lower circles are homotopy equivalences, the exchanged sets being given. -/
private theorem hasInverseAt_lower_of_eq [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData M}
    {m : Fin M.k} {T : Set (Fin N)} {S : ∀ b, Set (M.Generator o b)} {hjl : j ≠ l} {hlo : l ≠ o}
    {hjo : j ≠ o} {P R : M.PathOn} {S₂ : Set (M.Generator l o)} {S₃ : Set (M.Generator j o)}
    (h₂ : swapSet (S l) = S₂) (h₃ : swapSet (S j) = S₃) (H : IsHalfSetting M m f o T S)
    (hj : j ∈ T) (hl : l ∈ T) (hS : ∀ y ∈ torsionGenerators M m j l, MatchesAlong y (S j) (S l))
    (hP : Δ.IsRegularPath 3 l o hlo P) (hR : Δ.IsRegularPath 3 j o hjo R)
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hjl P R φ) : HasInverseAt m P R φ := by
  subst h₂ h₃
  exact H.hasInverseAt_lower hj hl hS hP hR hφ

variable {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  (hd : 0 < D.genus + 1 - 1) (σ : LowerTriangleStep f s D J D' J')

/-- The sets of a change of the lower circles with the sides exchanged. -/
private theorem swapSet_lowerSets : swapSet (lowerSets hd σ 0) = D.spinGenerators s ∧
    swapSet (lowerSets hd σ 2) = (lowerOutput hd σ).spinGenerators s :=
  have h {a b} (S : Set ((triple σ.toTripleData hd).Generator a b)) : swapSet (swapSet S) = S := rfl
  ⟨h (a := 0) (b := 1) _, h (a := 2) (b := 1) _⟩

/-- The triangles at a torsion corner of a change of the lower circles keep the structure. -/
private theorem matchesAlong_lowerSets {y : (triple σ.toTripleData hd).Generator 2 0}
    (hy : y ∈ torsionGenerators (triple σ.toTripleData hd) 0 2 0) :
    MatchesAlong (i := 1) y (lowerSets hd σ 2) (lowerSets hd σ 0) :=
  matchesAlong_swapSet (M := triple σ.toTripleData hd) (i := 2) (j := 0) (l := 1)
    (S := D.spinGenerators s) (S' := (lowerOutput hd σ).spinGenerators s)
    fun _ _ ψ => mem_spinGenerators_lower hd σ hy ψ s

end Exchange

section Positive

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : 0 < n.diagram.genus + 1 - 1)
include hd

/-- A change of the upper circles has a map if there are circles. -/
private theorem exists_isUpperChainMap_of_pos
    (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    ∃ φ, IsUpperChainMap n n' σ φ ∧
      HasHomotopyInverse n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have H := isHalfSetting_upper hd σ
  obtain ⟨hP, hR⟩ := isRegularPath_upper σ hd n.mem_generic n'.mem_generic
  obtain ⟨φ, hφ⟩ := H.side.exists_isUpperMap H.one (f := f) (hjl := h12) (by simp) (by simp)
    (upperSets hd σ 1) (upperSets hd σ 2) hP hR
  obtain ⟨e, he, hσ⟩ := exists_relabel_upperStep σ hd
  have ht := isTransport_upperOutput hd σ
  have hrel : IsEquivariantChainMap (lowerLevel (ZMod 2) (upperSets hd σ 2) f.levels)
      (pathDifferential (D := triple σ.toTripleData hd) 0 f (upperSets hd σ 2) σ.output)
      n'.chainU n'.chainDifferential (relabel (ZMod 2) f.levels e) :=
    isEquivariantChainMap_relabel e fun v w k => FurtherTheory.Naturality.levelCount_eq ht
      σ.isNearlySymmetric.2.1 n'.mem_generic.1.1 (he v) (he w) k
  refine ⟨relabel (ZMod 2) f.levels e ∘ₗ φ, ?_, ?_⟩
  · obtain ⟨G, hG, hG', hJ⟩ := (tripleData σ.toTripleData hd).holdsForGenericPath_isRegularPath
      hp hp' h12
    refine ⟨G, hG, hG', fun Q hQ => ?_⟩
    have hQ := hJ Q hQ
    refine ⟨H.side.exists_isTopGenerator H.one h12 (by simp) (by simp) hQ, fun θ hθ T hT => ?_⟩
    obtain ⟨hne, F, hF, hF', hK⟩ := holdsForGenericTriangleFamily_isRegularFamily
      (Δ := tripleData σ.toTripleData hd) (J := trianglePaths (0 : Fin 3) 2 n.path Q.1 σ.output)
      h01 h12 h02 hp hp' hP.path hQ.path hR.path T hT
    refine ⟨hne, F, hF, hF', fun K hKF => ?_⟩
    exact (congrArg (n.AreHomotopic n' _) (hσ K.1 θ)).mpr <|
      (hφ.areHomotopicAt (H.product_upper (tripleData _ hd) (by simp) (by simp) h12) hP hR
        (isUpperMap_rightProduct h01 h12 (hK K hKF) hθ hQ)).comp_left hrel
  · obtain ⟨ψ, hψ⟩ := H.hasInverseAt_upper (by simp) (by simp)
      (fun y hy x v ⟨ψ⟩ => mem_spinGenerators_upper hd σ hy ψ s) hP hR hφ
    obtain ⟨ε, hε⟩ := HasHomotopyInverse.of_bijective hrel (bijective_relabel e)
    exact ⟨_, hψ.comp hε⟩

/-- A change of the lower circles has a map if there are circles. -/
private theorem exists_isLowerChainMap_of_pos
    (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    ∃ φ, IsLowerChainMap n n' σ φ ∧
      HasHomotopyInverse n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have H := isHalfSetting_lower hd σ
  obtain ⟨hP, hR⟩ := isRegularPath_lower σ hd n.mem_generic n'.mem_generic
  obtain ⟨h₀, h₂⟩ := swapSet_lowerSets hd σ
  obtain ⟨φ, hφ⟩ := H.side.exists_isLowerMap H.one (f := f) (l := 1) (hij := h20) (by simp)
    (by simp) (n.diagram.spinGenerators s) ((lowerOutput hd σ).spinGenerators s) hP hR
  obtain ⟨e, he, hσ⟩ := exists_relabel_lowerStep σ hd
  have ht := isTransport_lowerOutput hd σ
  have hrel : IsEquivariantChainMap
      (lowerLevel (ZMod 2) ((lowerOutput hd σ).spinGenerators s) f.levels)
      (pathDifferential (D := triple σ.toTripleData hd) (a := 2) (b := 1) 0 f
        ((lowerOutput hd σ).spinGenerators s) σ.output)
      n'.chainU n'.chainDifferential (relabel (ZMod 2) f.levels e) :=
    isEquivariantChainMap_relabel e fun v w k => FurtherTheory.Naturality.levelCount_eq ht
      σ.isNearlySymmetric.2.1 n'.mem_generic.1.1 (he v) (he w) k
  refine ⟨relabel (ZMod 2) f.levels e ∘ₗ φ, ?_, ?_⟩
  · obtain ⟨G, hG, hG', hJ⟩ := (tripleData σ.toTripleData hd).holdsForGenericPath_isRegularPath
      hp hp' h20
    refine ⟨G, hG, hG', fun Q hQ => ?_⟩
    have hQ := hJ Q hQ
    refine ⟨H.side.exists_isTopGenerator H.one h20 (by simp) (by simp) hQ, fun θ hθ T hT => ?_⟩
    obtain ⟨hne, F, hF, hF', hK⟩ := holdsForGenericTriangleFamily_isRegularFamily
      (Δ := tripleData σ.toTripleData hd) (J := trianglePaths (2 : Fin 3) 1 Q.1 n.path σ.output)
      h20 h01 h21 hp hp' hQ.path hP.path hR.path T hT
    refine ⟨hne, F, hF, hF', fun K hKF => ?_⟩
    exact (congrArg (n.AreHomotopic n' _) (hσ K.1 θ)).mpr <|
      (hφ.areHomotopicAt
        (h₀ ▸ h₂ ▸ H.product_lower (tripleData _ hd) (by simp) (by simp) h20) hP hR
        (isLowerMap_leftProduct h20 h01 (hK K hKF) hθ hQ)).comp_left hrel
  · obtain ⟨ψ, hψ⟩ := hasInverseAt_lower_of_eq h₀ h₂ H (by simp) (by simp)
      (fun _ => matchesAlong_lowerSets hd σ) hP hR hφ
    obtain ⟨ε, hε⟩ := HasHomotopyInverse.of_bijective hrel (bijective_relabel e)
    exact ⟨_, hψ.comp hε⟩

end Positive

/-- Without circles the identification of the surfaces gives a homotopy equivalence. -/
private theorem exists_areHomotopic_of_genus_eq_zero (h0 : n.diagram.genus = 0)
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hb : n'.diagram.lowerBody = n.diagram.lowerBody ∧ n'.diagram.upperBody = n.diagram.upperBody)
    (hI : n'.diagram.inclusion ∘ h = n.diagram.inclusion ∧
      h n.diagram.basepoint = n'.diagram.basepoint) :
    ∃ φ, n.AreHomotopic n' φ (levelMap (pointCoefficient
        fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
          Carries h x.1.1 y.1.1) f.levels) ∧
      HasHomotopyInverse n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ := by
  have hg := genus_eq_of_homeomorph h
  have : IsEmpty (Fin (n.diagram.genus + 1 - 1)) := by rw [h0]; exact Fin.isEmpty
  have : IsEmpty (Fin (n'.diagram.genus + 1 - 1)) := by rw [hg, h0]; exact Fin.isEmpty
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators (h := h)
    (BasedDiffeomorphism.pushesForward_id s) ⟨hg, (image_id _).trans hb.1.symm,
      (image_id _).trans hb.2.symm, hI.1, (range_eq_empty _).trans (range_eq_empty _).symm,
      (range_eq_empty _).trans (range_eq_empty _).symm, hI.2⟩ hh
  have hn : n.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero _ h0 _ _ _
  have hn' : n'.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero _ (hg.trans h0) _ _ _
  have hφ : IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
      (relabel (ZMod 2) f.levels e) :=
    ⟨(isEquivariantChainMap_relabel e (a := 0) (b := 0) fun _ _ _ => rfl).1, by
      rw [hn, hn']
      exact (LinearMap.comp_zero _).trans (LinearMap.zero_comp _).symm⟩
  refine ⟨_, ?_, .of_bijective hφ (bijective_relabel e)⟩
  rw [levelMap_pointCoefficient_equiv e fun x y => ⟨fun hy =>
    Subtype.ext (Subtype.ext (Carries.unique hy (he x))), fun hy => hy ▸ he x⟩]
  exact hφ.homotopic

/-- **A change of the upper circles has a map of complexes**, a homotopy equivalence. -/
theorem exists_isUpperChainMap (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    ∃ φ, IsUpperChainMap n n' σ φ ∧
      HasHomotopyInverse n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | hd
  · obtain ⟨φ, hφ, h⟩ := exists_areHomotopic_of_genus_eq_zero h0 σ.holomorphic.1 σ.bodies_eq
      σ.inclusion_eq
    exact ⟨φ, (FloerTheory.TriangleChainMaps.isUpperChainMap_iff σ h0 φ).2 hφ, h⟩
  · exact exists_isUpperChainMap_of_pos (by omega) σ

/-- **A change of the lower circles has a map of complexes**, a homotopy equivalence. -/
theorem exists_isLowerChainMap (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    ∃ φ, IsLowerChainMap n n' σ φ ∧
      HasHomotopyInverse n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | hd
  · obtain ⟨φ, hφ, h⟩ := exists_areHomotopic_of_genus_eq_zero h0 σ.holomorphic.1 σ.bodies_eq
      σ.inclusion_eq
    exact ⟨φ, (FloerTheory.TriangleChainMaps.isLowerChainMap_iff σ h0 φ).2 hφ, h⟩
  · exact exists_isLowerChainMap_of_pos (by omega) σ

section Homology

variable {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- **Homotopic maps of Floer complexes** induce the same map of Floer groups. -/
theorem inducesOnHomology_of_areHomotopic (hm : InducesOnHomology φ m) (h : n.AreHomotopic n' φ ψ) :
    InducesOnHomology ψ m := by
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology h.2.1.2 h.2.1.1
  exact InducesOnHomology.eq_of_areEquivariantlyHomotopic hm hm' h ▸ hm'

/-- The map of complexes of a change of the upper circles induces its triangle map. -/
theorem isMap_of_isUpperChainMap {σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path}
    (hφ : IsUpperChainMap n n' σ φ) (hm : InducesOnHomology φ m) : σ.IsMap m := by
  obtain ⟨G, hG, hG', hJ⟩ := hφ
  refine ⟨G, hG, hG', fun J h => ⟨(hJ J h).1, fun θ hθ T hT => ?_⟩⟩
  obtain ⟨hne, F, hF, hF', hK⟩ := (hJ J h).2 θ hθ T hT
  exact ⟨hne, F, hF, hF', fun K h => inducesOnHomology_of_areHomotopic hm (hK K h)⟩

/-- The map of complexes of a change of the lower circles induces its triangle map. -/
theorem isMap_of_isLowerChainMap {σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path}
    (hφ : IsLowerChainMap n n' σ φ) (hm : InducesOnHomology φ m) : σ.IsMap m := by
  obtain ⟨G, hG, hG', hJ⟩ := hφ
  refine ⟨G, hG, hG', fun J h => ⟨(hJ J h).1, fun θ hθ T hT => ?_⟩⟩
  obtain ⟨hne, F, hF, hF', hK⟩ := (hJ J h).2 θ hθ T hT
  exact ⟨hne, F, hF, hF', fun K h => inducesOnHomology_of_areHomotopic hm (hK K h)⟩

end Homology

/-- **A change of the upper circles has a triangle map** of Floer groups. -/
theorem exists_isMap_upper (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup, σ.IsMap m := by
  obtain ⟨φ, hφ, ψ, hψ⟩ := exists_isUpperChainMap σ
  obtain ⟨m, hm⟩ := exists_inducesOnHomology hψ.1.2 hψ.1.1
  exact ⟨m, isMap_of_isUpperChainMap hφ hm⟩

/-- **A change of the lower circles has a triangle map** of Floer groups. -/
theorem exists_isMap_lower (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path) :
    ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup, σ.IsMap m := by
  obtain ⟨φ, hφ, ψ, hψ⟩ := exists_isLowerChainMap σ
  obtain ⟨m, hm⟩ := exists_inducesOnHomology hψ.1.2 hψ.1.1
  exact ⟨m, isMap_of_isLowerChainMap hφ hm⟩

end FurtherProofs.FloerNaturality
