/-
The continuation map between two regular paths of an admissible diagram is an isomorphism.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerTheory.Naturality.InducedBijection
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationFamilies
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StrongContinuation
import Canon.Lemmas.FloerAnalysis.Flavours.TriangularMaps
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.Invariance.SelfMatching
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.WeaklyAdmissible
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed

/-!
# Continuation maps of regular paths

The number modulo two of the strips of a joining family at each multiplicity is the count of
continuation.  On the generators of a `Spin^c` structure for which the diagram is admissible these
counts commute with the differentials, and as only constants preserve the weight they give a
bijection of the chains of the flavour.  So each regular joining gives a continuation map of Floer
groups and the map is bijective (Ozsváth and Szabó, Theorem 4.1).

## Main results

* `FloerTheory.ContinuationEdge.continuationCount_eq_pointCount`: the two counts agree.
* `FloerTheory.ContinuationEdge.exists_bijective_inducesOnHomology`: the map of a joining.
* `FloerTheory.ContinuationEdge.exists_bijective_isContinuationMap`: continuation maps.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerTheory.ContinuationEdge

open FloerAnalysis.Continuation (IsPathJoining IsRegularMember discs)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)

omit [CompactSpace Y] in
/-- The count of continuation is the number of the solutions over the classes of index zero. -/
theorem continuationCount_eq_pointCount (K : ℝ → D.StructurePath) (x y : D.Generator) (n : ℤ) :
    continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint (fun s t => K t s)
        x.1 y.1 n =
      DiscLevels.pointCount (familyPoints (D := pointed D hd) K) D.basepoint x y n := by
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have hiff : ∀ φ : Cls D.lower D.upper x y,
      ((∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ μ ↔ μ = 0) ∧
        ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ k ↔ k = n) ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n := fun φ =>
    ⟨fun h => ⟨(h.1 0).2 rfl, (h.2 n).2 rfl⟩, fun h =>
      ⟨fun μ => ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique h'
        h.1, fun e => e ▸ h.1⟩,
        fun k => ⟨fun h' => (existsUnique_mult φ hz).unique h' h.2, fun e => e ▸ h.2⟩⟩⟩
  unfold continuationCount DiscLevels.pointCount
  rw [← Nat.card_coe_set_eq]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.symm (Equiv.ofBijective
    (fun t => ⟨t.1.2.1, t.1.1.1, ((hiff _).2 ⟨t.1.1.2, t.2⟩).1, ((hiff _).2 ⟨t.1.1.2, t.2⟩).2,
      t.1.2.2⟩) ⟨?_, ?_⟩)))
  · rintro ⟨⟨⟨φ, hφ⟩, u, hu⟩, hn⟩ ⟨⟨⟨ψ, hψ⟩, v, hv⟩, hn'⟩ h
    obtain rfl : u = v := congrArg Subtype.val h
    obtain rfl : φ = ψ := hu.2.choose_spec.1.symm.trans hv.2.choose_spec.1
    rfl
  · rintro ⟨u, φ, hμ, hn, hu⟩
    exact ⟨⟨⟨⟨φ, ((hiff φ).1 ⟨hμ, hn⟩).1⟩, u, hu⟩, ((hiff φ).1 ⟨hμ, hn⟩).2⟩, rfl⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The map of a joining**: the strips of a joining of regular paths with regular members give
a bijective chain map of an admissible diagram, and it induces a bijection of Floer groups. -/
theorem exists_bijective_inducesOnHomology (hadm : D.IsAdmissibleFor f s) {J J' : D.StructurePath}
    (hJ : (data D hd).IsPath J) (hr : (pointed D hd).IsMinusRegular 3 J)
    (hJ' : (data D hd).IsPath J') (hr' : (pointed D hd).IsMinusRegular 3 J')
    {K : ℝ → D.StructurePath} (hjoin : IsPathJoining K J J' 1)
    (hK : ∀ t, (data D hd).IsPath (K t))
    (hreg : ∀ (a b : (pointed D hd).Generator)
      (φ : Cls (pointed D hd).lower (pointed D hd).upper a b),
      ∀ u ∈ @familyPoints (pointed D hd) K a b φ, (∃ z z', u z ≠ u z') →
        IsRegularMember 3 K (TR.lowerTorus (pointed D hd)) (TR.upperTorus (pointed D hd))
          a.1 b.1 u) :
    ∃ m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
        D.homology J' f (D.spinGenerators s),
      FloerAnalysis.InducesOnHomology (continuationChainMap D f s fun s t => K t s) m ∧
        Function.Bijective (continuationChainMap D f s fun s t => K t s) ∧
        Function.Bijective m := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hS := isClassClosed_spinGenerators hd (D := D) s
  have hμ := AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s))
  have hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators s) := by
    by_cases h : (-1 : ℤ) ∈ f.levels
    · exact (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
        (hadm.1 h) hμ).hasDomainAntichain
    · exact AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hadm.2 h) hμ
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have := (pointed D hd).finite_generator
  have : Finite (D.spinGenerators s) := Subtype.finite
  have hN := (data D hd).mapInputs hp hp' rfl (0 : Fin 1) hJ hr hJ' hr' hjoin hK hreg hanti
  let c : D.StructurePath → ↥(D.spinGenerators s) → ↥(D.spinGenerators s) → ℤ → ZMod 2 :=
    fun P => FlavourLevels.setCount (pointed D hd) (0 : Fin 1) P (D.spinGenerators s)
  let F : ↥(D.spinGenerators s) → ↥(D.spinGenerators s) → ℤ → ZMod 2 := fun a b =>
    DiscLevels.pointCount (familyPoints (D := pointed D hd) K) D.basepoint a.1 b.1
  have hmap : continuationChainMap D f s (fun s t => K t s) = levelMap F f.levels :=
    (continuationChainMap_eq_levelMap ..).trans (congrArg (levelMap · f.levels) (funext fun a =>
      funext fun b => funext fun n => continuationCount_eq_pointCount D hd K a.1 b.1 n))
  have hF : ∀ a b n, n < 0 → F a b n = 0 := fun _ _ _ hn => hN.pointCount_of_neg _ _ hn
  have hc : ∀ P a b n, n < 0 → c P a b n = 0 :=
    fun P => FlavourLevels.setCount_of_neg (D := pointed D hd) (0 : Fin 1) P _
  have hnn : ∀ {P : D.StructurePath}, (data D hd).IsPath P →
      ∀ (x y : (pointed D hd).Generator) (φ : Cls (pointed D hd).lower (pointed D hd).upper x y),
        (Orbits (pointed D hd).lower (pointed D hd).upper P φ).Nonempty → ∀ n,
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n → 0 ≤ n := by
    rintro P hP x y φ ⟨-, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hP hu
      ((pointed D hd).w_notMem (0 : Fin 1)) hn
  have hcomm : FlavourLevels.convolve F (c J') = FlavourLevels.convolve (c J) F :=
    funext fun x => funext fun y => funext fun n =>
      (hN.convolve_comm (pointed D hd).isCurveFamily_lower (pointed D hd).isCurveFamily_upper
        (pointed D hd).crosses ((pointed D hd).w_notMem (0 : Fin 1))
        (fun a b ha hcls => (hS a b hcls).1 ha)
        (fun a ha b hb r =>
          (data D hd).finite_levelDisc hp hp' hJ hr rfl (0 : Fin 1) hw hanti ha hb r)
        (fun a ha b hb r =>
          (data D hd).finite_levelDisc hp hp' hJ' hr' rfl (0 : Fin 1) hw hanti ha hb r)
        (hnn hJ) (hnn hJ') x y n).symm
  have hdiag : ∀ x, F x x 0 = 1 := fun x =>
    (data D hd).pointCount_self_zero hp hp' rfl (0 : Fin 1) hJ hr hjoin hK hanti x.2
  rw [hmap]
  by_cases h : (-1 : ℤ) ∈ f.levels
  · have hstrong := AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hd := hd)
      (hadm.1 h) hμ
    have hs : FlavourLevels.HasFiniteSupport F :=
      (data D hd).hasFiniteSupport_pointCount hp hp' rfl (0 : Fin 1) hstrong hJ hr hJ' hr' hjoin
        hK hreg
    have hsJ : FlavourLevels.HasFiniteSupport (c J) :=
      (data D hd).hasFiniteSupport_setCount hp hp' rfl (0 : Fin 1) hstrong hJ hr
    have hsJ' : FlavourLevels.HasFiniteSupport (c J') :=
      (data D hd).hasFiniteSupport_setCount hp hp' rfl (0 : Fin 1) hstrong hJ' hr'
    obtain ⟨wt, hwt⟩ := (data D hd).exists_weight_lt rfl (0 : Fin 1) hjoin hK
      (S := D.spinGenerators s) ⊤ hstrong.eq_zero
    have hbij : Function.Bijective (levelMap F f.levels) :=
      FlavourLevels.bijective_levelMap_of_isTriangular (e := Equiv.refl _) (E := wt)
        ⟨fun x => (hdiag x).symm ▸ isUnit_one,
          fun x y n hne => hwt x y n (AddSubmonoid.mem_top n) hne⟩ (hs.isSummable _)
    obtain ⟨m, hm, hmb⟩ := InducesOnHomology.exists_bijective_of_convolve_eq
      (G := ↥(D.spinGenerators s)) (G' := ↥(D.spinGenerators s)) f hsJ.neg hsJ'.neg hs.neg
      (hsJ.isSummable _) (hsJ'.isSummable _) (hs.isSummable _) ((hsJ.convolve hs).isSummable _)
      hcomm hbij
    exact ⟨m, hm, hbij, hmb⟩
  · have hb := HeegaardFloer.bddBelow_levels_of_neg_one_notMem' (f := f) h
    obtain ⟨wt, hwt⟩ := (data D hd).exists_weight_lt rfl (0 : Fin 1) hjoin hK
      (S := D.spinGenerators s) ⊥ hanti.eq_zero
    have hbij : Function.Bijective (levelMap F f.levels) :=
      FlavourLevels.bijective_levelMap_of_triangular_zero (e := Equiv.refl _) (E := wt) hF
        (fun x => (hdiag x).symm ▸ isUnit_one)
        (fun x y hne => (hwt x y 0 (zero_mem _) hne).imp_left And.left) hb
    obtain ⟨m, hm, hmb⟩ := InducesOnHomology.exists_bijective_of_convolve_eq
      (G := ↥(D.spinGenerators s)) (G' := ↥(D.spinGenerators s)) f (hc J) (hc J') hF
      (FlavourLevels.isSummable_of_bddBelow (hc J) hb)
      (FlavourLevels.isSummable_of_bddBelow (hc J') hb)
      (FlavourLevels.isSummable_of_bddBelow hF hb)
      (FlavourLevels.isSummable_of_bddBelow (fun x y n hn => by
        simp [FlavourLevels.convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]) hb)
      hcomm hbij
    exact ⟨m, hm, hbij, hmb⟩

/-- **Continuation maps are isomorphisms**: between two regular paths of an admissible diagram
there is a continuation map of Floer groups, and it is bijective. -/
theorem exists_bijective_isContinuationMap (hadm : D.IsAdmissibleFor f s) {J J' : D.StructurePath}
    (hJ : (data D hd).IsPath J) (hr : (pointed D hd).IsMinusRegular 3 J)
    (hJ' : (data D hd).IsPath J') (hr' : (pointed D hd).IsMinusRegular 3 J') :
    ∃ m, IsContinuationMap D univ f s J J' m ∧ Function.Bijective m := by
  obtain ⟨K, hjoin, hK, hreg, hR⟩ := FloerTheory.ContinuationEdge.exists_regular_joining' D hd hJ hr
    hJ' hr'
  obtain ⟨m, hm, -, hbij⟩ :=
    exists_bijective_inducesOnHomology D hd hadm hJ hr hJ' hr' hjoin hK hreg
  exact ⟨m,
    ⟨1, _, FloerTheory.ContinuationEdge.isStripFamily_of_isPathJoining' D hd hjoin hK, hR, hm⟩, hbij⟩

end FloerTheory.ContinuationEdge

end
