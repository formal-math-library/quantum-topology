/-
The map of complexes of a family over the strip that does not depend on `t`.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The family that stays at one path

For a family over the strip that stays at the path `J` the moduli spaces are those of the
`J`-holomorphic discs.  When these discs are constant in the classes of index zero, as translation
forces for a regular path, each generator has one strip to itself, at multiplicity zero, and to no
other generator.  So the map of complexes is the identity in every flavour and the identity is the
continuation map from `J` to itself, on diagrams with any number of generators and of circles.

## Main results

* `FloerTheory.ContinuationTests.continuationCount_const`: the count is a Kronecker delta.
* `FloerTheory.ContinuationTests.continuationChainMap_const`: the map of complexes is the identity.
* `FloerTheory.ContinuationTests.isContinuationMap_id`: the identity is a continuation map.
* `FloerTheory.ContinuationTests.inducesOnHomology_const_iff`: that family induces nothing else.
-/

open scoped Manifold ContDiff Polynomial
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.ContinuationTests

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {J : D.StructurePath}

/-- Coefficients that are one from each generator to itself at multiplicity zero and zero otherwise
give the identity. -/
theorem levelMap_eq_id {R G : Type*} [CommRing R] {c : G → G → ℤ → R} [DecidableEq G]
    (hc : ∀ x y n, c x y n = if y = x ∧ n = 0 then 1 else 0) (L : Set ℤ) :
    levelMap c L = LinearMap.id := by
  refine Finsupp.lhom_ext fun p r => ?_
  rw [levelMap, Finsupp.linearCombination_single, finsum_eq_single _ p, hc,
    if_pos ⟨rfl, sub_self _⟩]
  · simp
  · intro q hq
    rw [hc, if_neg, Finsupp.single_zero]
    exact fun h => hq (Prod.ext h.1 (Subtype.ext (by have := h.2; omega)))

variable (D J) in
/-- The `J`-holomorphic discs between generators in the classes of Maslov index zero are constant:
the consequence of translation invariance and transversality for a regular path. -/
abbrev ConstantInIndexZero : Prop :=
  ∀ x y : D.Generator, ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ c c', u c = u c'

/-- **The strips of the family that stays at `J`**: one from each generator to itself, at
multiplicity zero, and no other. -/
theorem continuationCount_const (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (hconst : ConstantInIndexZero D J) [DecidableEq D.Generator] (x y : D.Generator) (n : ℤ) :
    continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint (fun r _ => J r) x.1 y.1 n =
      if y = x ∧ n = 0 then 1 else 0 := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hz := fun j => DiagramClasses.basepoint_notMem D.isDiagram
    (a := D.lower) (b := D.upper) (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint)
    (fun _ => rfl) 0 j
  -- the constant disc and its class
  set c : C(closedBall (0 : ℂ) 1, D.SymProduct) := ContinuousMap.const _ x.1
  have hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  have hrefl := CPT.classEquiv_mk_of_forall_eq x.2 hW fun _ => rfl
  have hμ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      (Quot.mk _ ⟨c, hW⟩ : WhitneyClass _ _ x.1 x.1) 0 := by
    have h := MaslovSplice.maslovIndex_refl ha hb hab x.2
    rwa [(Equiv.symm_apply_eq _).2 hrefl.symm] at h
  have hmult : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint (Quot.mk _ ⟨c, hW⟩ : WhitneyClass _ _ x.1 x.1) 0 :=
    hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff (fun k => (hz k).1) x.2 hrefl
  have huniq : ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint (Quot.mk _ ⟨c, hW⟩ : WhitneyClass _ _ x.1 x.1) m ↔ m = 0 :=
    fun m => ⟨fun h => DiagramClasses.hasClassMultiplicity_unique (fun k => (hz k).1)
      (fun k => (hz k).2) h hmult, fun h => h ▸ hmult⟩
  -- a strip in a class of index zero is that disc
  have key : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) u,
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (fun r _ => J r)
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ → y = x ∧ u = c := by
    rintro φ u h0 ⟨hK, hu', hφ, hsm, heq⟩
    have hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ :=
      ⟨GenericPaths.isAlmostComplexFamily_const_iff.1 hK, hu', hφ, hsm, heq⟩
    have hux : ∀ z, u z = x.1 := fun z =>
      (hconst x y φ h0 u hu z StripPath.bottomPoint).trans (hu'.1 StripPath.bottomPoint rfl)
    exact ⟨Subtype.ext ((hu'.2.1 StripPath.topPoint rfl).symm.trans (hux _)),
      ContinuousMap.ext hux⟩
  unfold continuationCount
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hev : ∀ w ∈ ball (0 : ℂ) 1, diskExtension c w = y.1 := fun w hw => by
      simp [c, diskExtension, dif_pos (ball_subset_closedBall hw)]
    have hmem : c ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (fun r _ => J r)
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 y.1 (Quot.mk _ ⟨c, hW⟩) := by
      refine ⟨GenericPaths.isAlmostComplexFamily_const_iff.2 hJ, hW, rfl,
        contMDiffOn_const.congr hev, fun w hw => ?_⟩
      rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hev).mfderiv_eq, mfderiv_const]
      exact (map_zero _).symm
    suffices hset : {u | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        y.1 y.1,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ m ↔ m = 0) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (fun r _ => J r)
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 y.1 φ} = {c} by
      rw [hset]
      simp
    refine eq_singleton_iff_unique_mem.2 ⟨⟨_, fun μ => ?_, huniq, hmem⟩, ?_⟩
    · exact ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab _).unique h' hμ,
        fun e => e ▸ hμ⟩
    · rintro u ⟨φ, hφ0, -, hu⟩
      exact (key φ u ((hφ0 0).2 rfl) hu).2
  · refine (congrArg (fun U : Set _ => (U.ncard : ZMod 2)) (eq_empty_of_forall_notMem ?_)).trans
      (by simp)
    rintro u ⟨φ, hφ0, hφn, hu⟩
    obtain ⟨rfl, rfl⟩ := key φ u ((hφ0 0).2 rfl) hu
    obtain ⟨-, hu', rfl, -⟩ := hu
    exact h ⟨rfl, ((hφn 0).1 hmult).symm⟩

/-- **The map of complexes of the family that stays at `J` is the identity**, in every flavour and
`Spin^c` structure. -/
theorem continuationChainMap_const (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (hconst : ConstantInIndexZero D J) (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    continuationChainMap D f s (fun r _ => J r) = LinearMap.id := by
  classical
  rw [continuationChainMap_eq_levelMap]
  refine levelMap_eq_id (fun x y n => ?_) _
  refine (continuationCount_const hJ hconst x.1 y.1 n).trans (if_congr ?_ rfl rfl)
  simp [Subtype.ext_iff]

/-- **The identity is the continuation map from a path to itself**, in any set of structures in
which the path lies, when the family that stays at the path is regular. -/
theorem isContinuationMap_id
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (hU : ∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked
      D.nearDiagonal D.metric (J r) ∧ J r ∈ U)
    (hreg : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) fun r _ => J r)
    (hconst : ConstantInIndexZero D J) (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    IsContinuationMap D U f s J J LinearMap.id := by
  refine ⟨1, fun r _ => J r, ⟨GenericPaths.isAlmostComplexFamily_const_iff.2 hJ,
    fun r hr _ => ⟨hU r hr, fun _ => rfl, fun _ => rfl⟩⟩, hreg, ?_⟩
  rw [continuationChainMap_const hJ hconst]
  exact InducesOnHomology.id

/-- The family that stays at `J` induces the identity and no other map, so where the Floer group is
not zero it does not induce zero. -/
theorem inducesOnHomology_const_iff (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (hconst : ConstantInIndexZero D J) (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J f (D.spinGenerators s)) :
    InducesOnHomology (continuationChainMap D f s fun r _ => J r) m ↔ m = LinearMap.id := by
  rw [continuationChainMap_const hJ hconst]
  exact ⟨fun h => h.unique InducesOnHomology.id, fun h => h ▸ InducesOnHomology.id⟩

end FloerTheory.ContinuationTests

end
