import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedBlock
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedMaps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.Blocks

/-!
# The blocks of the signed complex

On a diagram of a rational homology sphere with a system of orientations the signed counts of
discs between all generators keep the structure.  At generic paths their blocks have the integral
correction terms as bottoms, they square to zero on `+`, and they reduce to the counts modulo two.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.Poincare.signedCount`: the signed counts between all
  generators.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.holdsForGenericPath_integralTower`: the generic
  inputs at once.
* `FurtherProofs.DInvariant.FloerTheory.Poincare.isBlockBottom_signedCount`,
  `levelMap_sq_signedCount`, `cast_signedCount`: the blocks, the square and the reduction. -/

open scoped Manifold ContDiff

open Set HeegaardFloer AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower FloerAnalysis.Degeneration
  FloerTheory.CorrectionTerm FurtherProofs.DInvariant.FloerTheory.CorrectionTerm
  FloerTheory.NegativeDefinite FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

open _root_.FloerTheory.Poincare

variable {M : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}

/-- The signed counts of discs between all generators. -/
@[reducible]
def signedCount (or : D.Orientations) (J : D.StructurePath) : D.Generator → D.Generator → ℤ → ℤ :=
  DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
    (fun a b (s : Disc D.lower D.upper J a b) =>
      CoherentOrientation.diskSign or (x := a) (y := b) J s.1.1 s.2.1) D.basepoint

/-- What is used of a generic path with a system of orientations: at every structure the bottom
of the tower, the square zero and the reduction. -/
def HasSignedBlocks (deg : {deg : DegreeFamily // IsAbsoluteGrading deg}) (or : D.Orientations)
    (J : D.StructurePath) (d : Manifold.VectorFieldClass (𝓡 3) M.carrier → ℚ) : Prop :=
  ∀ t, IsBottomIn deg or J t (d t) ∧
    (∀ v, levelDifferential (integralCoefficients or J (D.spinGenerators t))
        Flavour.infinity.levels (levelDifferential (integralCoefficients or J (D.spinGenerators t))
          Flavour.infinity.levels v) = 0) ∧
    castTwo (integralCoefficients or J (D.spinGenerators t)) =
      fun x y : D.spinGenerators t => totalCount D J x.1 y.1

/-- **The generic inputs at once**, for finitely many systems of orientations. -/
theorem holdsForGenericPath_integralTower
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (hT : HasIntegralTowers M)
    (deg : {deg : DegreeFamily // IsAbsoluteGrading deg}) (hg : 0 < D.genus)
    {d : Manifold.VectorFieldClass (𝓡 3) M.carrier → ℚ}
    (hd : ∀ t, IsCorrectionTerm M.orientation t (d t)) {κ : Type*} [Finite κ]
    (or : κ → D.Orientations) :
    D.HoldsForGenericPath fun J => ∀ k, HasSignedBlocks deg (or k) J d := by
  classical
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have := finite_vectorFieldClass hM D hg
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M.carrier)
  have := Fintype.ofFinite κ
  refine holdsForGenericPath_imp D (holdsForGenericPath_finset D
    (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators D hg (isAdmissible hM D))
    (ι := κ × Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (fun p => holdsForGenericPath_and D (hT p.2 (d p.2) (hd p.2) deg D hg (or p.1))
      (holdsForGenericPath_signedLevels hM hg p.2)) Finset.univ) fun J hJ k t => ?_
  obtain ⟨h1, h2⟩ := hJ.2 (k, t) (Finset.mem_univ _)
  exact ⟨h1.2, h2 (or k)⟩

variable {deg : {deg : DegreeFamily // IsAbsoluteGrading deg}} {or : D.Orientations}
  {J : D.StructurePath} {d : Manifold.VectorFieldClass (𝓡 3) M.carrier → ℚ}
  (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (hg : 0 < D.genus)
  (hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
  (hnn : ∀ (x y : D.Generator) (t : Disc D.lower D.upper J x y) n,
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 n → 0 ≤ n)
  (hfin : ∀ x y n, Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n))
  {σ : D.Generator → Manifold.VectorFieldClass (𝓡 3) M.carrier}
  (hσ : ∀ x, x ∈ D.spinGenerators (σ x))

include hM hσ in
/-- The signed counts keep the structure. -/
theorem eq_of_signedCount_ne_zero {x y : D.Generator} {n : ℤ} (h : signedCount or J x y n ≠ 0) :
    σ x = σ y :=
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  (SpinClass.existsUnique_mem_spinGenerators D y).unique
    ((mem_spinGenerators_of_weightCount_ne_zero h).1 (hσ x)) (hσ y)

include hz hnn hfin in
/-- On the generators of one structure the signed counts are the integral coefficients. -/
theorem restrictCoeff_signedCount (G : Set D.Generator) :
    restrictCoeff (signedCount or J) G G = integralCoefficients or J G :=
  funext fun x => funext fun y => (integralCoefficients_apply hz or hnn hfin x y).symm

include hM hg hz hnn hfin hσ in
/-- **The bottom of a block over the integers** is the correction term. -/
theorem isBlockBottom_signedCount (h : HasSignedBlocks deg or J d)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    IsBlockBottom (signedCount or J) σ (deg.1 D) t (d t) := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨L, a, hL⟩ := deg.2.lifts D t hg
    (hasTorsionChernClass_of_isRationalHomologySphere M.orientation hM t)
  unfold IsBlockBottom
  rw [preimage_eq_spinGenerators D hσ t, restrictCoeff_signedCount hz hnn hfin]
  exact ⟨fun x => L x.1, a, fun x => hL.2 x.1 x.2,
    isGradedBy_integralCoefficients or J hL.1
      (RationalGrading.gradingIndeterminacy_eq_zero hM D hg _),
    isLevelTowerBottom_of_isBottomIn hL (h t).1⟩

include hM hg hz hnn hfin hσ in
/-- **The signed counts square to zero** on `+`. -/
theorem levelMap_sq_signedCount (h : HasSignedBlocks deg or J d)
    (v : D.Generator × Flavour.plus.levels →₀ ℤ) :
    levelMap (signedCount or J) Flavour.plus.levels
      (levelMap (signedCount or J) Flavour.plus.levels v) = 0 := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hneg : ∀ x y n, n < 0 → signedCount or J x y n = 0 := fun x y n hn =>
    DiscLevels.weightCount_of_neg hnn x y hn
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  have hblock : ∀ w : (D.spinGenerators (σ x)) × Flavour.plus.levels →₀ ℤ,
      levelMap (integralCoefficients or J (D.spinGenerators (σ x))) Flavour.plus.levels
        (levelMap (integralCoefficients or J (D.spinGenerators (σ x))) Flavour.plus.levels w) =
          0 := fun w => by
    obtain ⟨L, a, hL⟩ := deg.2.lifts D (σ x) hg
      (hasTorsionChernClass_of_isRationalHomologySphere M.orientation hM (σ x))
    have H := isGradedBy_integralCoefficients or J hL.1
      (RationalGrading.gradingIndeterminacy_eq_zero hM D hg (D.spinGenerators (σ x)))
    have hs := isSummable_of_finite H.finite Flavour.infinity.levels
    let ι : (D.spinGenerators (σ x)) × Flavour.plus.levels →
        (D.spinGenerators (σ x)) × Flavour.infinity.levels := fun p => (p.1, ⟨p.2, trivial⟩)
    have hι : Function.Injective ι := fun p q h =>
      Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Subtype.mk.inj (Prod.mk.inj h).2))
    obtain ⟨u, rfl⟩ : ∃ u, plusProjection ℤ (D.spinGenerators (σ x)) u = w :=
      ⟨Finsupp.mapDomain ι w, Finsupp.ext fun ⟨y, k⟩ => by
        rw [projection_apply]
        exact (Finsupp.mapDomain_apply hι w (y, k) :)⟩
    rw [← plusProjection_levelMap H.eq_zero_of_neg hs, ← plusProjection_levelMap H.eq_zero_of_neg hs,
      ← AnalyticBridge.levelDifferential_eq_levelMap, (h (σ x)).2.1, map_zero]
  have hr := respectsBlock_of_label (f := signedCount or J) (σ := σ) (σ' := σ)
    (fun x y n hn => eq_of_signedCount_ne_zero hM hσ hn) {σ x}
  have hto : ∀ w, toBlock (σ ⁻¹' {σ x}) Flavour.plus.levels
      (levelMap (signedCount or J) Flavour.plus.levels w) =
        levelMap (restrictCoeff (signedCount or J) (σ ⁻¹' {σ x}) (σ ⁻¹' {σ x})) Flavour.plus.levels
          (toBlock (σ ⁻¹' {σ x}) Flavour.plus.levels w) :=
    fun w => toBlock_levelMap hr (isSummable_hat_plus hneg).2 w
  have hz' : ∀ u, levelMap (restrictCoeff (signedCount or J) (σ ⁻¹' {σ x}) (σ ⁻¹' {σ x}))
      Flavour.plus.levels (levelMap (restrictCoeff (signedCount or J) (σ ⁻¹' {σ x})
        (σ ⁻¹' {σ x})) Flavour.plus.levels u) = 0 := by
    rw [preimage_eq_spinGenerators D hσ (σ x), restrictCoeff_signedCount hz hnn hfin]
    exact hblock
  have := DFunLike.congr_fun ((hto _).trans ((congrArg _ (hto v)).trans (hz' _)))
    (⟨x, rfl⟩, i)
  simpa [toBlock_apply] using this

include hM hz hnn hfin hσ in
/-- **The reduction of the signed counts** is the count modulo two. -/
theorem cast_signedCount (h : HasSignedBlocks deg or J d) (x y : D.Generator) (n : ℤ) :
    (signedCount or J x y n : ZMod 2) = totalCount D J x y n := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  by_cases hy : y ∈ D.spinGenerators (σ x)
  · have e := congrFun (congrFun (congrFun (h (σ x)).2.2 ⟨x, hσ x⟩) ⟨y, hy⟩) n
    simpa only [castTwo, ← restrictCoeff_signedCount hz hnn hfin] using e
  · have h1 : signedCount or J x y n = 0 := by_contra fun hne =>
      hy ((mem_spinGenerators_of_weightCount_ne_zero hne).1 (hσ x))
    have h2 : totalCount D J x y n = 0 := by_contra fun hne =>
      hy (NegativeDefinite.eq_of_levelCount_ne_zero D (hσ x) (hσ y) hne ▸ hσ y)
    rw [h1, h2, Int.cast_zero]

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
