/-
Isomorphisms of the integral plus homology that keep relative gradings keep the degrees.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.UniversalCoefficients
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.IntegralBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SignedLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus

/-!
# Degrees of isomorphisms of the integral plus homology

In a structure with torsion first Chern class the degrees in which the plus homology modulo two is
not zero are read from the integral groups, by universal coefficients.  They do not depend on the
path.  They are not empty and are bounded below.  So an isomorphism of the integral groups of two
diagrams of one manifold that keeps relative gradings keeps invariant degrees, as some isomorphism
modulo two does.

## Main results

* `FurtherProofs.CobordismDegrees.exists_equiv_of_isRegular`: change of the path.
* `FurtherProofs.CobordismDegrees.eq_of_gradedEquiv`: the two lifts have one constant.
* `FurtherProofs.CobordismDegrees.exists_mem_plusPiece`: the degree of an image.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerTheory.CorrectionTerm FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FurtherProofs.DInvariant.FloerTheory.CorrectionTerm (signedLevels_of_isRegular)
open HeegaardFloer.AnalyticDiagram (holdsForGenericPath_and)

noncomputable section

namespace FurtherProofs.CobordismDegrees

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- The classes of degree `k` of the plus homology modulo two. -/
abbrev modTwoPiece (D : AnalyticDiagram o) (J : D.StructurePath)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (M : D.Generator → ℤ) (k : ℤ) :
    AddSubgroup (D.homology J .plus (D.spinGenerators t)) :=
  levelPlusPiece (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
    (fun x => M x) k

variable {D : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1} {J J' : D.StructurePath}
  {M M' : D.Generator → ℤ}

omit [CompactSpace Y] in
/-- The differences of a relative grading by the integers. -/
theorem sub_eq_of_isRelativeGrading (hM : D.IsRelativeGrading (D.spinGenerators t) M)
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0) {x y : D.Generator}
    (hx : x ∈ D.spinGenerators t) (hy : y ∈ D.spinGenerators t)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {μ n : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n) :
    M x - M y = μ - 2 * n := by
  have h := hM x hx y hy φ μ n hμ hn
  unfold AnalyticDiagram.gradingIndeterminacy at h0
  rwa [h0, Nat.cast_zero, Int.modEq_zero_iff] at h

/-- Two relative gradings of the generators of a torsion structure differ by a constant. -/
theorem exists_eq_add (ht : HasTorsionChernClass o t) (hg : 0 < D.genus)
    (hM : D.IsRelativeGrading (D.spinGenerators t) M)
    (hM' : D.IsRelativeGrading (D.spinGenerators t) M') :
    ∃ m : ℤ, ∀ x ∈ D.spinGenerators t, M' x = M x + m := by
  have hgr := isGradedSet_spinGenerators ht D (by omega)
  have h0 := gradingIndeterminacy_eq_zero_of_isGradedSet hgr
  rcases (D.spinGenerators t).eq_empty_or_nonempty with hG | ⟨y, hy⟩
  · exact ⟨0, fun x hx => absurd hx (hG ▸ notMem_empty x)⟩
  refine ⟨M' y - M y, fun x hx => ?_⟩
  obtain ⟨-, ⟨φ, μ, n, hμ, hn, rfl⟩, -⟩ := hgr x hx y hy
  have h := sub_eq_of_isRelativeGrading hM h0 hx hy hμ (hn (0 : Fin 1))
  have h' := sub_eq_of_isRelativeGrading hM' h0 hx hy hμ (hn (0 : Fin 1))
  omega

/-- The differential modulo two at a regular path squares to zero. -/
theorem levelCount_comp_self (hadm : D.IsAdmissibleFor .plus t)
    (hM : D.IsRelativeGrading (D.spinGenerators t) M)
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0) (hJ : IsRegular D hd J)
    (v : D.spinGenerators t × Flavour.plus.levels →₀ ZMod 2) :
    levelDifferential (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
      Flavour.plus.levels (levelDifferential (fun x y : D.spinGenerators t => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.plus.levels v) = 0 := by
  have := AnalyticBridge.finite_generator D
  obtain ⟨or⟩ := D.nonempty_orientations
  obtain ⟨h₁, h₂⟩ := signedLevels_of_isRegular hJ or hadm hM h0
  rw [← h₂]
  exact castTwo_comp_self (GradedTower.isGradedBy_integralCoefficients or J hM h0) h₁ v

/-- At two regular paths the counts are equivalent up to every multiplicity, by coefficients that
keep the degrees. -/
theorem exists_shiftsDegrees (hadm : D.IsAdmissibleFor .plus t)
    (hM : D.IsRelativeGrading (D.spinGenerators t) M)
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0) (hJ : IsRegular D hd J)
    (hJ' : IsRegular D hd J') (N : ℕ) :
    ∃ f, FlavourLevels.IsEquivUpTo N
        (FlavourLevels.setCount (pointed D hd) (0 : Fin 1) J (D.spinGenerators t))
        (FlavourLevels.setCount (pointed D hd) (0 : Fin 1) J' (D.spinGenerators t)) f ∧
      FloerTheory.AbsoluteGrading.ShiftsDegrees (fun x : D.spinGenerators t => (M x.1 : ℚ))
        (fun x : D.spinGenerators t => (M x.1 : ℚ)) f := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators t) :=
    DInvariant.FloerAnalysis.AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible
      (hadm.2 fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num))
      (DInvariant.FloerAnalysis.AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators t)))
  obtain ⟨f, hf, hcls⟩ := (data D hd).exists_isEquivUpTo_setCount_classes (by norm_num)
    ENNReal.ofNat_ne_top rfl (0 : Fin 1) hJ.1 hJ.2 hJ'.1 hJ'.2 hanti
    (DInvariant.HeegaardFloer.isClassClosed_spinGenerators hd t) N
  refine ⟨f, hf, fun x y n hne => ?_⟩
  obtain ⟨φ, hμ, hn⟩ := hcls x y n hne
  have := sub_eq_of_isRelativeGrading hM h0 x.2 y.2 hμ hn
  show (M y.1 : ℚ) = M x.1 + 2 * n
  exact_mod_cast (by omega : M y.1 = M x.1 + 2 * n)

/-- **Change of the path**: at two regular paths of an admissible diagram some isomorphism keeps
the degrees of the classes that are not zero. -/
theorem exists_equiv_of_isRegular (hadm : D.IsAdmissibleFor .plus t)
    (hM : D.IsRelativeGrading (D.spinGenerators t) M)
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0) (hJ : IsRegular D hd J)
    (hJ' : IsRegular D hd J') :
    ∃ φ : D.homology J .plus (D.spinGenerators t) ≃ₗ[(ZMod 2)[X]]
        D.homology J' .plus (D.spinGenerators t),
      ∀ h ≠ 0, ∀ k, h ∈ modTwoPiece D J t M k ↔ φ h ∈ modTwoPiece D J' t M k := by
  have := AnalyticBridge.finite_generator D
  obtain ⟨φ, hφ⟩ := FloerTheory.AbsoluteGrading.exists_equiv_plus_of_shift
    (GradedTower.isGradedBy_levelCount J hM h0) (GradedTower.isGradedBy_levelCount J' hM h0)
    (levelCount_comp_self hadm hM h0 hJ) (levelCount_comp_self hadm hM h0 hJ')
    (δ := fun x => M x.1) (δ' := fun x => M x.1) (a := 0) (a' := 0)
    (fun x => (add_zero _).symm) (fun x => (add_zero _).symm)
    (exists_shiftsDegrees hadm hM h0 hJ hJ')
  refine ⟨φ, fun h hne k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · obtain ⟨j, hj, hb⟩ := (hφ h hne k).1 ⟨k, (add_zero _).symm, hk⟩
    obtain rfl : k = j := by exact_mod_cast hj.trans (add_zero _)
    exact hb
  · obtain ⟨j, hj, hb⟩ := (hφ h hne k).2 ⟨k, (add_zero _).symm, hk⟩
    obtain rfl : k = j := by exact_mod_cast hj.trans (add_zero _)
    exact hb

/-- So the degrees in which the homology modulo two is not zero do not depend on the path. -/
theorem exists_ne_zero_of_isRegular (hadm : D.IsAdmissibleFor .plus t)
    (hM : D.IsRelativeGrading (D.spinGenerators t) M)
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0) (hJ : IsRegular D hd J)
    (hJ' : IsRegular D hd J') {k : ℤ} (h : ∃ b ∈ modTwoPiece D J t M k, b ≠ 0) :
    ∃ b ∈ modTwoPiece D J' t M k, b ≠ 0 := by
  obtain ⟨b, hb, hne⟩ := h
  obtain ⟨φ, hφ⟩ := exists_equiv_of_isRegular hadm hM h0 hJ hJ'
  exact ⟨φ b, (hφ b hne k).1 hb, fun h => hne (φ.map_eq_zero_iff.1 h)⟩

omit [CompactSpace Y] in
/-- Raising a relative grading by a constant moves the parts of the integral homology. -/
theorem plusPiece_add (or : D.Orientations) (J : D.StructurePath) {G : Set D.Generator}
    {A B : {A : D.Generator → ℤ // D.IsRelativeGrading G A ∧ D.gradingIndeterminacy G = 0}}
    {m : ℤ} (h : ∀ x ∈ G, B.1 x = A.1 x + m) (k : ℤ) :
    plusPiece or J G B (k + m) = plusPiece or J G A k :=
  DInvariant.FloerTheory.levelPlusPiece_congr (integralCoefficients or J G) (M := fun x => A.1 x)
    (M' := fun x => B.1 x) (fun x => h x.1 x.2) k

omit [CompactSpace Y] in
/-- Homology that is not zero has a class of some degree that is not zero. -/
theorem exists_modTwoPiece_ne_zero (hM : D.IsRelativeGrading (D.spinGenerators t) M)
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0)
    {h : D.homology J .plus (D.spinGenerators t)} (hne : h ≠ 0) :
    ∃ k, ∃ b ∈ modTwoPiece D J t M k, b ≠ 0 := by
  have := AnalyticBridge.finite_generator D
  obtain ⟨s, y, hy, rfl⟩ :=
    exists_sum_piece (GradedTower.isGradedBy_levelCount J hM h0) Flavour.plus h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨k, y k, hy k, hk⟩

variable {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}
  {D' : AnalyticDiagram o'}

/-- Let an isomorphism keep the degrees.  If the first homology is not zero in the part `k` of its
lift and the second is zero below this part, the second lift has no larger constant. -/
theorem le_of_hasDegreeEquiv {deg : DegreeFamily} {J : D.StructurePath} {J' : D'.StructurePath}
    {M : D.Generator → ℤ} {M' : D'.Generator → ℤ} {a a' : ℚ} (hM : IsLiftedGrading deg D t M a)
    (hM' : IsLiftedGrading deg D' t' M' a')
    (h0 : D.gradingIndeterminacy (D.spinGenerators t) = 0)
    (h0' : D'.gradingIndeterminacy (D'.spinGenerators t') = 0)
    (hiso : HasDegreeEquiv deg D t J deg D' t' J') {k : ℤ}
    (hk : ∃ b ∈ modTwoPiece D J t M k, b ≠ 0)
    (hmin : ∀ j, (∃ b ∈ modTwoPiece D' J' t' M' j, b ≠ 0) → k ≤ j) : a' ≤ a := by
  obtain ⟨φ, hφ⟩ := hiso
  obtain ⟨b, hb, hne⟩ := hk
  have hne' : φ b ≠ 0 := fun h => hne (φ.map_eq_zero_iff.1 h)
  obtain ⟨x, hx⟩ := nonempty_of_ne_zero hne
  obtain ⟨y, hy⟩ := nonempty_of_ne_zero hne'
  obtain ⟨j, hj, e⟩ := (hasPlusDegree_iff h0' hy hM' _ _).1
    ((hφ _ b).1 ((hasPlusDegree_iff h0 hx hM _ _).2 ⟨k, hb, rfl⟩))
  have : (k : ℚ) ≤ j := by exact_mod_cast hmin j ⟨_, hj, hne'⟩
  linarith

/-- **The constants of two lifts agree** when some isomorphism of the integral plus homology keeps
their parts, for diagrams of manifolds that a diffeomorphism carries to one another. -/
theorem eq_of_gradedEquiv {deg : DegreeFamily} (hdeg : HasInvariantDegrees deg)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : IsCarriedBy Φ t t')
    (hg : 0 < D.genus) (hg' : 0 < D'.genus) (hadm : D.IsAdmissibleFor .plus t)
    (hadm' : D'.IsAdmissibleFor .plus t') {J : D.StructurePath} {J' : D'.StructurePath}
    (hJ : J ∈ GenericPaths D) (hJ' : J' ∈ GenericPaths D') {or : D.Orientations}
    {or' : D'.Orientations} {M : D.Generator → ℤ} {M' : D'.Generator → ℤ} {a a' : ℚ}
    (hM : IsLiftedGrading deg D t M a) (hM' : IsLiftedGrading deg D' t' M' a')
    (e : plusHomology or J (D.spinGenerators t) ≃ₗ[ℤ[X]] plusHomology or' J' (D'.spinGenerators t'))
    (he : ∀ k g, g ∈ levelPlusPiece (integralCoefficients or J (D.spinGenerators t))
      (fun x => M x) k ↔ e g ∈ levelPlusPiece (integralCoefficients or' J' (D'.spinGenerators t'))
        (fun x => M' x) k) : a = a' := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  have := AnalyticBridge.finite_generator D
  have := AnalyticBridge.finite_generator D'
  have : ConnectedSpace Y := D.isDiagram.complexStructure.isHeegaardSplitting.connectedSpace
  have : ConnectedSpace Y' := D'.isDiagram.complexStructure.isHeegaardSplitting.connectedSpace
  have h0 := gradingIndeterminacy_eq_zero_of_isGradedSet (isGradedSet_spinGenerators hM.3 D hd)
  have h0' :=
    gradingIndeterminacy_eq_zero_of_isGradedSet (isGradedSet_spinGenerators hM'.3 D' hd')
  -- generic paths at which some isomorphism keeps the degrees
  obtain ⟨J₁, ⟨hJ₁, h, hne⟩, hiso⟩ := FlavourLevels.exists_path D (holdsForGenericPath_and
    (holdsForGenericPath_and (AnalyticBridge.holdsForGenericPath_isRegular D hd)
      (DInvariant.FloerTheory.TorsionNonvanishing.hasNonzeroPlus D t hM.3 hg hadm))
    (hdeg Φ t t' D D' hΦ hs hM.3 hg hg' hadm hadm'))
  obtain ⟨J₁', hJ₁', hiso⟩ := FlavourLevels.exists_path D' (holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular D' hd') hiso)
  -- the homologies modulo two are not zero in the same degrees
  have hr := FloerTheory.GenericPaths.isRegular_of_mem hd hJ
  have hr' := FloerTheory.GenericPaths.isRegular_of_mem hd' hJ'
  have huc : ∀ k, (∃ b ∈ modTwoPiece D J t M k, b ≠ 0) ↔
      ∃ b ∈ modTwoPiece D' J' t' M' k, b ≠ 0 := fun k => by
    obtain ⟨h₁, h₂⟩ := signedLevels_of_isRegular hr or hadm hM.1 h0
    obtain ⟨h₁', h₂'⟩ := signedLevels_of_isRegular hr' or' hadm' hM'.1 h0'
    have := exists_castTwo_ne_zero_iff_of_equiv
      (GradedTower.isGradedBy_integralCoefficients or J hM.1 h0)
      (GradedTower.isGradedBy_integralCoefficients or' J' hM'.1 h0') h₁ h₁' e he k
    rwa [h₂, h₂'] at this
  have hall : ∀ k, (∃ b ∈ modTwoPiece D J₁ t M k, b ≠ 0) ↔
      ∃ b ∈ modTwoPiece D' J₁' t' M' k, b ≠ 0 := fun k =>
    ⟨fun h => exists_ne_zero_of_isRegular hadm' hM'.1 h0' hr' hJ₁'
        ((huc k).1 (exists_ne_zero_of_isRegular hadm hM.1 h0 hJ₁ hr h)),
      fun h => exists_ne_zero_of_isRegular hadm hM.1 h0 hr hJ₁
        ((huc k).2 (exists_ne_zero_of_isRegular hadm' hM'.1 h0' hJ₁' hr' h))⟩
  obtain ⟨m, hm⟩ := GradedTower.exists_piece_eq_bot (GradedTower.isGradedBy_levelCount J₁ hM.1 h0)
  obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd
    (P := fun k => ∃ b ∈ modTwoPiece D J₁ t M k, b ≠ 0)
    ⟨m, fun k ⟨b, hb, hne⟩ => by
      by_contra hlt
      exact hne ((AddSubgroup.mem_bot).1 (hm k (by omega) ▸ hb))⟩
    (exists_modTwoPiece_ne_zero hM.1 h0 hne)
  refine le_antisymm ?_ (le_of_hasDegreeEquiv hM hM' h0 h0' hiso hk fun j hj =>
    hmin j ((hall j).2 hj))
  obtain ⟨φ, hφ⟩ := hiso
  exact le_of_hasDegreeEquiv hM' hM h0' h0 ⟨φ.symm, fun q b => by
    rw [hφ, φ.apply_symm_apply]⟩ ((hall k).1 hk) hmin

/-- **The degree of an image**: an isomorphism of the integral plus homology that keeps some
relative gradings keeps invariant degrees. -/
theorem exists_mem_plusPiece {deg : DegreeFamily} (hdeg : HasInvariantDegrees deg)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : IsCarriedBy Φ t t')
    (hg : 0 < D.genus) (hg' : 0 < D'.genus) (hadm : D.IsAdmissibleFor .plus t)
    (hadm' : D'.IsAdmissibleFor .plus t') {J : D.StructurePath} {J' : D'.StructurePath}
    (hJ : J ∈ GenericPaths D) (hJ' : J' ∈ GenericPaths D') {or : D.Orientations}
    {or' : D'.Orientations} {F : plusHomology or J (D.spinGenerators t) →ₗ[ℤ[X]]
      plusHomology or' J' (D'.spinGenerators t')} (hF : Function.Bijective F)
    {A B : {A : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators t) A ∧
      D.gradingIndeterminacy (D.spinGenerators t) = 0}}
    {A' B' : {A : D'.Generator → ℤ // D'.IsRelativeGrading (D'.spinGenerators t') A ∧
      D'.gradingIndeterminacy (D'.spinGenerators t') = 0}}
    (h : ∀ k g, g ∈ plusPiece or J (D.spinGenerators t) B k ↔
      F g ∈ plusPiece or' J' (D'.spinGenerators t') B' k) {a a' : ℚ}
    (hA : IsLiftedGrading deg D t A.1 a) (hA' : IsLiftedGrading deg D' t' A'.1 a') {k : ℤ}
    {g : plusHomology or J (D.spinGenerators t)}
    (hk : g ∈ plusPiece or J (D.spinGenerators t) A k) :
    ∃ k' : ℤ, F g ∈ plusPiece or' J' (D'.spinGenerators t') A' k' ∧ (k' : ℚ) + a' = k + a := by
  obtain ⟨m, hm⟩ := exists_eq_add hA.3 hg A.2.1 B.2.1
  obtain ⟨m', hm'⟩ := exists_eq_add hA'.3 hg' A'.2.1 B'.2.1
  have e := eq_of_gradedEquiv hdeg Φ hΦ hs hg hg' hadm hadm' hJ hJ' (M := B.1) (M' := B'.1)
    (a := a - m) (a' := a' - m')
    ⟨B.2.1, fun x hx => by rw [hA.2 x hx, hm x hx]; push_cast; ring, hA.3⟩
    ⟨B'.2.1, fun x hx => by rw [hA'.2 x hx, hm' x hx]; push_cast; ring, hA'.3⟩
    (LinearEquiv.ofBijective F hF) h
  refine ⟨k + m - m', ?_, by push_cast; linarith⟩
  rw [← plusPiece_add or' J' hm', sub_add_cancel, ← h, plusPiece_add or J hm]
  exact hk

end FurtherProofs.CobordismDegrees

end
