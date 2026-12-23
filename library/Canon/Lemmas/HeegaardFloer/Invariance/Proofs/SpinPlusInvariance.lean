/-
The relatively graded plus homology of a rational homology sphere is an invariant.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusPoint
import Canon.Lemmas.FloerAnalysis.INV.Proofs.GenusOneDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.HeegaardFloer.DiagramPushforward
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.HeegaardFloer.GradedEquivUpTo
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.PlusStageSteps
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.PositiveGenus
import Canon.Lemmas.KnotFloer.SurgeryFormula.BasisMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaLevels
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Invariance of `HF⁺` as a relatively graded module

On a rational homology sphere the relative degree between two generators of one structure is one
integer, so maps that pass degrees have a degree, and the plus homologies of any two diagrams are
isomorphic as relatively graded modules.  A diagram without circles has one generator, as has one
of genus one of the same manifold, and both count nothing.  Hence modules that are
`HF⁺(Y, s)` as relatively graded modules are isomorphic as such, also along orientation preserving
diffeomorphisms: Theorem 1.1 of Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, with the grading of its Section 4.

## Main results

* `FloerAnalysis.FlavourLevels.AreDegreeEquivalentUpTo.areGradedEquivalentUpTo`: maps that pass
  exact degrees have a degree.
* `HeegaardFloer.exists_equiv_isSpinPlusHomology_invariant`: the invariance.
-/

open scoped Manifold ContDiff Polynomial
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open KnotFloer.SurgeryFormula

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {G G' R : Type*} [CommRing R] {P : G → G → ℤ → Prop} {P' : G' → G' → ℤ → Prop}
  {M : G → ℤ} {M' : G' → ℤ}

/-- Coefficients that pass exact degrees have a degree. -/
theorem PassesDegrees.exists_hasLevelShift {f : G → G' → ℤ → R} (hf : PassesDegrees P P' f)
    (hM : ∀ x y d, P x y d ↔ M x - M y = d) (hM' : ∀ x y d, P' x y d ↔ M' x - M' y = d) :
    ∃ k, HasLevelShift M M' k f := by
  by_cases h : ∃ x y n, f x y n ≠ 0
  · obtain ⟨x₀, y₀, n₀, h₀⟩ := h
    refine ⟨M' y₀ - 2 * n₀ - M x₀, fun x y n hne => ?_⟩
    have := (hM' _ _ _).1 ((hf x₀ y₀ n₀ x y n h₀ hne (M x₀ - M x)).2 ((hM _ _ _).2 rfl))
    omega
  · exact ⟨0, fun x y n hne => absurd ⟨x, y, n, hne⟩ h⟩

/-- **Equivalences that pass exact degrees have degrees.** -/
theorem AreDegreeEquivalentUpTo.areGradedEquivalentUpTo {N : ℕ} {c : G → G → ℤ → R}
    {c' : G' → G' → ℤ → R} (h : AreDegreeEquivalentUpTo N P P' c c')
    (hM : ∀ x y d, P x y d ↔ M x - M y = d) (hM' : ∀ x y d, P' x y d ↔ M' x - M' y = d) :
    AreGradedEquivalentUpTo N c M c' M' := by
  obtain ⟨⟨f, hf, hfd⟩, g, hg, hgd⟩ := h
  obtain ⟨k, hk⟩ := hfd.exists_hasLevelShift hM hM'
  obtain ⟨l, hl⟩ := hgd.exists_hasLevelShift hM' hM
  exact ⟨⟨k, f, hf, hk⟩, l, g, hg, hl⟩

end FloerAnalysis.FlavourLevels

namespace HeegaardFloer

open AnalyticBridge (pointed data IsRegular)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

variable (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
include hY

omit [CompactSpace Y] in
/-- **The relative degree of two generators of one structure** is the difference of the values of
a relative grading. -/
theorem hasDegreeDifference_iff_of_isRelativeGrading [CompactSpace Y] {D : AnalyticDiagram o}
    (hd : 0 < D.genus + 1 - 1) {s : Manifold.VectorFieldClass (𝓡 3) Y} {M : D.Generator → ℤ}
    (hM : D.IsRelativeGrading (D.spinGenerators s) M) (x y : D.spinGenerators s) (d : ℤ) :
    (pointed D hd).HasDegreeDifference x.1 y.1 d ↔ M x.1 - M y.1 = d := by
  have h0 : gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint (D.spinGenerators s) = 0 :=
    RationalGrading.gradingIndeterminacy_eq_zero hY D (by omega) _
  have key : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x.1 : D.SymProduct) y.1) (μ : ℤ) (nw : Fin 1 → ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ (nw 0) →
      maslovDifference μ nw = M x.1 - M y.1 := fun φ μ nw hμ hn => by
    have h := hM x.1 x.2 y.1 y.2 φ μ (nw 0) hμ hn
    rw [h0, Nat.cast_zero, Int.modEq_zero_iff] at h
    rw [h]
    simp [maslovDifference]
  refine ⟨fun ⟨φ, μ, nw, hμ, hn, hd'⟩ => (key φ μ nw hμ (hn 0)).symm.trans hd'.symm, fun h => ?_⟩
  obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators D x.2 y.2
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (RationalGrading.basepoint_mem_offCurves D)
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
  exact ⟨φ, μ, fun _ => n, hμ, fun _ => hn, h.symm.trans (key φ μ (fun _ => n) hμ hn).symm⟩

/-- **Two diagrams of positive genus have isomorphic relatively graded plus homologies.** -/
theorem hasRelativelyGradedEquiv_homologyDegree [ConnectedSpace Y] {D D' : AnalyticDiagram o}
    (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {J : D.StructurePath} {J' : D'.StructurePath}
    (hJ : IsRegular D hd J) (hJ' : IsRegular D' hd' J')
    (hsq : ∀ v, levelMap (setCount (pointed D hd) (0 : Fin 1) J (D.spinGenerators s))
      Flavour.plus.levels (levelMap (setCount (pointed D hd) (0 : Fin 1) J (D.spinGenerators s))
        Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap (setCount (pointed D' hd') (0 : Fin 1) J' (D'.spinGenerators s))
      Flavour.plus.levels (levelMap (setCount (pointed D' hd') (0 : Fin 1) J'
        (D'.spinGenerators s)) Flavour.plus.levels v) = 0)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M})
    (M' : {M : D'.Generator → ℤ // D'.IsRelativeGrading (D'.spinGenerators s) M}) :
    HasRelativelyGradedEquiv (R := ZMod 2) (D.homologyDegree J .plus (D.spinGenerators s) M)
      (D'.homologyDegree J' .plus (D'.spinGenerators s) M') := by
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D (by omega) (D.spinGenerators s)
  have h0' := RationalGrading.gradingIndeterminacy_eq_zero hY D' (by omega) (D'.spinGenerators s)
  have := AnalyticBridge.finite_generator D
  have := AnalyticBridge.finite_generator D'
  have H := GradedTower.isGradedBy_levelCount J M.2 h0
  have H' := GradedTower.isGradedBy_levelCount J' M'.2 h0'
  have key := hasRelativelyGradedEquiv_plus H H' hsq hsq' fun N =>
    (FurtherProofs.DInvariant.HeegaardFloer.arePlusEquivalentOn_spinGenerators hY D D' hd hd' s
      (data D hd) (data D' hd') J J' hJ hJ'
      (0 : Fin 1) (0 : Fin 1) N).areGradedEquivalentUpTo
      (hasDegreeDifference_iff_of_isRelativeGrading hY hd M.2)
      (hasDegreeDifference_iff_of_isRelativeGrading hY hd' M'.2)
  rw [homologyDegree_eq_piece h0, homologyDegree_eq_piece h0']
  exact key

/-- **Two modules that are `HF⁺(Y, s)` as relatively graded modules are isomorphic as such.** -/
theorem hasRelativelyGradedEquiv_of_isSpinPlusHomology [ConnectedSpace Y]
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2)[X] V] [AddCommGroup W] [Module (ZMod 2)[X] W]
    {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}
    (hP : IsSpinPlusHomology o s P) (hQ : IsSpinPlusHomology o s Q) :
    HasRelativelyGradedEquiv (R := ZMod 2) P Q := by
  obtain ⟨D, hd, J, hJ, M, hPD⟩ := exists_of_isSpinPlusHomology hY hP
  obtain ⟨D', hd', J', hJ', M', hQD⟩ := exists_of_isSpinPlusHomology hY hQ
  exact hasRelativelyGradedEquiv_trans hPD (hasRelativelyGradedEquiv_trans
    (hasRelativelyGradedEquiv_homologyDegree hY hd hd' hJ.1 hJ'.1 hJ.2 hJ'.2 M M')
    (hasRelativelyGradedEquiv_symm hQD))

omit hY in
/-- **An orientation preserving diffeomorphism carries `HF⁺`.** -/
theorem isSpinPlusHomology_of_isCarriedBy {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [CompactSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y')
    {Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'} (hΦ : o.Preserves o' Φ)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (hs : IsCarriedBy Φ s s') {V : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V]
    {P : ℤ → AddSubgroup V} (h : IsSpinPlusHomology o s P) : IsSpinPlusHomology o' s' P := by
  obtain ⟨D, -, hD⟩ := h
  refine ⟨pushforwardDiagram D Φ hΦ, RationalGrading.isAdmissibleFor hY' _ _ _, ?_⟩
  rw [spinGenerators_pushforwardDiagram D Φ hΦ hs]
  exact hD

omit hY in
/-- **The relatively graded `HF⁺` of rational homology spheres is invariant** under orientation
preserving diffeomorphisms. -/
theorem exists_equiv_isSpinPlusHomology_invariant {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [CompactSpace Y'] [ConnectedSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    [IsManifold (𝓡 3) ∞ Y'] {o' : Manifold.Orientation (𝓡 3) Y'}
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y') (h : o.Diffeomorphic o') :
    ∃ f : Manifold.VectorFieldClass (𝓡 3) Y ≃ Manifold.VectorFieldClass (𝓡 3) Y',
      ∀ (s) (V W : Type) [AddCommGroup V] [Module (ZMod 2)[X] V] [AddCommGroup W]
        [Module (ZMod 2)[X] W] (P : ℤ → AddSubgroup V) (Q : ℤ → AddSubgroup W),
        IsSpinPlusHomology o s P → IsSpinPlusHomology o' (f s) Q →
          HasRelativelyGradedEquiv (R := ZMod 2) P Q := by
  obtain ⟨Φ, hΦ⟩ := h
  choose f hf using exists_isCarriedBy Φ
  choose g hg using exists_isCarriedBy Φ.symm
  exact ⟨⟨f, g, fun s => (hg (f s)).eq _ (IsCarriedBy.symm Φ (hf s)),
      fun t => (hf (g t)).eq _ (IsCarriedBy.symm Φ.symm (hg t))⟩,
    fun s V W _ _ _ _ P Q hP hQ => hasRelativelyGradedEquiv_of_isSpinPlusHomology hY'
      (isSpinPlusHomology_of_isCarriedBy hY' hΦ (hf s) hP) hQ⟩

end HeegaardFloer

end
