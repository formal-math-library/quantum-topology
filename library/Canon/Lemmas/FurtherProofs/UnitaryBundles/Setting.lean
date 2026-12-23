/-
The setting for the determinants of a simply connected compact group.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.MarkedPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.Representation
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaCharts
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.SharpDegree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Detects
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Pointed
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# The setting for the determinants

A simply connected compact group `G` has a faithful special unitary representation with irreducible
blocks whose trace form is a multiple of a given one.  On the curve of a Teichmüller point there are
marked points and degrees for which the determinants of this representation detect the semistable
bundles, and for which the functions with poles of these degrees are as many as they should be.

## Main results

* `UnitaryBundles.Cover.IsPointed.infinite_range`: the half-plane covers infinitely many points of
  the first chart.
* `UnitaryBundles.exists_setting_of_isIrreducible`: the setting for a given representation.
* `UnitaryBundles.exists_setting`: **the setting.**
-/

open AlgebraicGeometry BundleQuotient CategoryTheory ClassicalLanglands FlatConnection Filter
open LowDimensionalTopology.TwistedHodge LaszloTheta QuantumRep.SUn FurtherProofs.LaszloSection
open TensorProduct Topology UpperHalfPlane
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

namespace UnitaryBundles

/-- The points of the half-plane lie over infinitely many points of the first chart. -/
theorem Cover.IsPointed.infinite_range {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)}
    {C : TwoChartCurve ℂ} {U : Cover j C} {d : ℕ} (hj : IsProperCocompact j) (hU : U.IsPointed d) :
    (Set.range U.v₀).Infinite := fun h ↦ by
  obtain ⟨f, hf, -, hI⟩ := hU.exists_order_eq hj
  have hI' := (hI I ((hU.mem_iff I).2 ⟨1, by simp⟩)).2
  have ht := tendsto_cobounded_of_meromorphicOrderAt_neg (f := f) (x := (I : ℍ)) (by
    rw [hI']
    exact_mod_cast Int.neg_neg_of_pos (Int.natCast_pos.2 hU.pos))
  have hb : Bornology.IsBounded (f '' {z | ∃ z' : ℍ, z' ∉ U.D₀ ∧ (z' : ℂ) = z}) := by
    refine (h.image fun v ↦ v C.t).isBounded.subset ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, hf ⟨z, hz⟩⟩
  obtain ⟨S, hS, -, hD⟩ := U.isChart₀.exists_finite
  obtain ⟨w, hw, hw'⟩ := ((ht.eventually (Bornology.isBounded_def.1 hb)).and
    (eventually_notMem hj hS hD I)).exists
  exact hw ⟨w, hw', rfl⟩

variable {A : Type} [CommRing A] [IsDomain A] [HopfAlgebra ℂ A] [Algebra.FinitePresentation ℂ A]
  {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {d : ℕ}

/-- The setting for the determinants of a representation that is irreducible in blocks. -/
theorem exists_setting_of_isIrreducible {V : BlockRepresentation ℂ A} (hV : V.IsIrreducible)
    (hA : HopfAlgebra.IsReductive ℂ A) (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) :
    ∃ (D : Setting C.toTwoChartCurve A) (x : Fin (D.r * D.e) → ℍ), D.toBlockRepresentation = V ∧
      D.DetectsSemistable ∧ (∀ i, ∃ hz : x i ∉ U.D₀, U.v₀ ⟨x i, hz⟩ = D.x i) ∧
      (∀ i, (x i : ℂ) ∉ markedOrbit (mirrorMarking h)) ∧
      IsGoodDegree (mirrorMarking h) D.n (D.m * d).toNat ∧
      IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat ∧
      D.r * D.e = D.r * functionCount (mirrorMarking h) (D.m * d).toNat := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_isGoodDegree_mirrorMarking hg hh V.n
  obtain ⟨n₁, hn₁⟩ := exists_forall_isSharpDegree_mirrorMarking hg hh V.n
  let q := Module.finrank ℂ (C.toTwoChartCurve.A ⧸
    LinearMap.range (C.toTwoChartCurve.twistedDifference (-1))) + 1
  obtain ⟨D, rfl, hx, hDm, hDe, hDr⟩ := BundleQuotient.exists_setting C.toTwoChartCurve V
    (hU.infinite_range (isProperCocompact_mirrorHom hg hh)) (max q (max n₀ n₁))
    fun _ e ↦ (V.n * e) ^ 3 + V.n * (2 * e)
  choose z hz using hx
  have hq : q < D.e := (le_max_left _ _).trans_lt hDe
  obtain ⟨M, hM⟩ : ∃ M : ℕ, D.m = M := ⟨D.m.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hMd : (D.m * d).toNat = M * d := by
    rw [hM]
    exact_mod_cast Int.toNat_natCast _
  have hle : max n₀ n₁ ≤ M * d := by
    have := Nat.le_mul_of_pos_right M hU.pos
    omega
  refine ⟨D, fun i ↦ (z i).1, rfl, D.detectsSemistable hA hV hq hDr, fun i ↦ ⟨(z i).2, hz i⟩,
    fun i hi ↦ (z i).2 ((mem_markedOrbit_iff hg hh hU.mem_iff _).1 hi), ?_, ?_, ?_⟩
  · rw [hMd]
    exact hn₀ _ ((le_max_left _ _).trans hle)
  · rw [hMd]
    exact hn₁ _ ((le_max_right _ _).trans hle)
  · rw [hMd, ← hU.finrank_ker hg hh M, ← hM, D.finrank_ker]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)} {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] HopfAlgebra.PointDerivation ℂ A}
  {b : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ A)}

/-- **The setting for the determinants of a simply connected compact group.** -/
theorem exists_setting (hι : HopfAlgebra.IsComplexification ι)
    (hδ : HopfAlgebra.IsDifferential 𝓘(ℝ, E) ι δ) (hspan : Submodule.span ℂ (Set.range δ) = ⊤)
    (hb : ∀ Z W, b (δ Z) (δ W) = -(B Z W : ℂ)) (hB : H.IsLongRootNormalized (-(B.baseChange ℂ)))
    (hA : HopfAlgebra.IsReductive ℂ A) (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) :
    ∃ (D : Setting C.toTwoChartCurve A) (x : Fin (D.r * D.e) → ℍ) (m : ℕ)
      (V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ), 0 < m ∧ 2 ≤ D.n ∧ D.DetectsSemistable ∧
        (∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j)) ∧ Continuous V ∧ Function.Injective V ∧
        ThetaMetric.IsTraceForm V B m ∧ D.toBlockRepresentation.IsIrreducible ∧
        (∀ i, ∃ hz : x i ∉ U.D₀, U.v₀ ⟨x i, hz⟩ = D.x i) ∧
        (∀ i, (x i : ℂ) ∉ markedOrbit (mirrorMarking h)) ∧
        IsGoodDegree (mirrorMarking h) D.n (D.m * d).toNat ∧
        IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat ∧
        D.r * D.e = D.r * functionCount (mirrorMarking h) (D.m * d).toNat ∧
        (FDComod.ofMatrix D.c D.isComatrix).traceForm = m • b := by
  obtain ⟨V, ρ, m, hm, hn, hirr, hV, hVc, hVi, hform, htr⟩ :=
    BundleQuotient.exists_isIrreducible hι hδ hspan hb hB
  obtain ⟨D, x, rfl, hD, hx, h₁, h₂, h₃, h₄⟩ := exists_setting_of_isIrreducible hirr hA hg hh hU
  exact ⟨D, x, m, ρ, hm, hn, hD, hV, hVc, hVi, hform, hirr, hx, h₁, h₂, h₃, h₄, htr⟩

end UnitaryBundles
