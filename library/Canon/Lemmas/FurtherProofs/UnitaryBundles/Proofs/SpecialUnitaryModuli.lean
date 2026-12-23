/-
The moduli space of semistable bundles as the moduli space of flat SU(N)-connections.
-/
import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety.SemistableModuli
import Canon.Lemmas.Gauge.SpecialUnitaryConnected
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.ModuliClasses
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.ModuliQuotient
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.PeriodStructure
import Canon.Lemmas.FurtherProofs.UnitaryBundles.SpecialLinear

/-!
# Semistable bundles and flat `SU(N)`-connections

The moduli space of semistable bundles of rank `N` with trivial determinant on the curve of a point
of Teichmüller space is the moduli space of flat `SU(N)`-connections on the surface, with the
complex structure of that point on the irreducible locus, which is Zariski open.

## Main results

* `UnitaryBundles.exists_homeomorph_specialUnitaryModuli`
* `UnitaryBundles.exists_opens_irreducibleModuli`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands StatementNotions FlatConnection
open BundleQuotient CharacterVariety LowDimensionalTopology.TwistedHodge HopfAlgebra ComplementaryLemmas
open QuantumRep.SUn Goldman UpperHalfPlane ThetaMetric FurtherProofs.LaszloSection LaszloRoute
open FurtherTheory.Faithful
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicSet CurveField CurveField.Complex StackVerlinde.Bridge
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace UnitaryBundles

variable {g N : ℕ} [NeZero N] {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {d : ℕ}

attribute [local instance] Published.Links.SpecialUnitary.chartedSpace
  Published.Links.SpecialUnitary.lieGroup t2Space_moduli

/-- **The moduli space of semistable bundles of rank `N` with trivial determinant is the moduli
space of flat `SU(N)`-connections**, with the complex structure of the point `h` of Teichmüller
space. -/
theorem exists_homeomorph_specialUnitaryModuli
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g N))) (irreducibleModuli g N 0)]
    [IsManifold (𝓡 (moduliDim g N)) ∞ (irreducibleModuli g N 0)] (hA : IsModuliAtlas g N 0)
    (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {J : ∀ m : irreducibleModuli g N 0,
      TangentSpace (𝓡 (moduliDim g N)) m →L[ℝ] TangentSpace (𝓡 (moduliDim g N)) m}
    (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m)) (hU : U.IsPointed d)
    {y : Surface (RationalFunctions X)}
    (hy : ∀ x : Surface (RationalFunctions X), (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y)
    (S : Scheme.SemistableModuli X N) :
    ∃ Φ : analyticPoints S.space.pt ≃ₜ SpecialUnitaryModuli g N 0,
      (∀ (ρ : Rep g N) (T : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve ℂ)
        (M : Model T), U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T (AlgHom.id ℂ ℂ) →
          ∃ hM : semistableFamilies X N M.obj, ∀ p : analyticPoints S.space.pt,
            p.1 = (S.space.ι.app ⟨M.obj, hM⟩).left → Φ p = ρ.toModuli) ∧
      IsComplexStructure (𝓡 (moduliDim g N)) (fun m : irreducibleModuli g N 0 => Φ.symm m.1) J := by
  have : CompactSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) := compactSpace_su
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup N
  let _ := homConjTopology (RelatorGroup g) (Matrix.specialUnitaryGroup (Fin N) ℂ)
  obtain ⟨e, he⟩ := exists_pairGenerator_equiv g
  obtain ⟨T, p, hT, hp, hq⟩ := exists_isSmoothQuotient_irreducibleModuli hA hg he
  obtain ⟨Φ, h1, -, h2⟩ := exists_homeomorph_isModuliSpace (E := suAlgebra N) hg hh hU hy
    isComplexification_unitaryPoint (w := MonoidHom.id _) continuous_id Function.injective_id rfl
    S.isModuliSpace he
  obtain ⟨j, I, hj, hI, hI'⟩ := h2 hq
  refine ⟨Φ.trans T, fun ρ P M hP => ?_, ?_⟩
  · obtain ⟨hM, h3⟩ := h1 (surfaceHom ρ) P M hP
    exact ⟨hM, fun q hq => by rw [Homeomorph.trans_apply, h3 q hq, hT, rep_surfaceHom he]; rfl⟩
  · have hIJ : I = J := eq_of_isPeriodRotation hA hg hh he hp (fun ρ =>
      (mem_centralLocus_iff he).2 (by rw [rep_surfaceHom he]; exact ρ.2)) hI' hJ
    have hjm : j = fun m => (Φ.trans T).symm m.1 := funext fun m => by
      obtain ⟨φ, rfl⟩ := hq.surjective m
      rw [hp, ← hT, ← hj]
      exact ((Φ.trans T).symm_apply_apply _).symm
    rw [← hjm, ← hIJ]
    exact hI

/-- **The classes of irreducible representations form a Zariski open set** in the moduli space of
semistable bundles.  `Φ` is its homeomorphism with the moduli space of flat `SU(N)`-connections. -/
theorem exists_opens_irreducibleModuli (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) {y : Surface (RationalFunctions X)}
    (hy : ∀ x : Surface (RationalFunctions X), (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y)
    (S : Scheme.SemistableModuli X N) {Φ : analyticPoints S.space.pt ≃ₜ SpecialUnitaryModuli g N 0}
    (hΦ : ∀ (ρ : Rep g N) (T : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve ℂ)
      (M : Model T), U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T (AlgHom.id ℂ ℂ) →
        ∃ hM : semistableFamilies X N M.obj, ∀ p : analyticPoints S.space.pt,
          p.1 = (S.space.ι.app ⟨M.obj, hM⟩).left → Φ p = ρ.toModuli) :
    ∃ W : S.space.pt.left.Opens, ∀ p : analyticPoints S.space.pt,
      p ∈ SchemePoints.pointsIn W ↔ Φ p ∈ irreducibleModuli g N 0 := by
  have : CompactSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) := compactSpace_su
  have := isTopologicalGroup_su (n := N)
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup N
  let _ := homConjTopology (RelatorGroup g) (Matrix.specialUnitaryGroup (Fin N) ℂ)
  obtain ⟨e, he⟩ := exists_pairGenerator_equiv g
  obtain ⟨Φ₀, h1, ⟨W, hW⟩, -⟩ := exists_homeomorph_isModuliSpace (E := suAlgebra N) hg hh hU hy
    isComplexification_unitaryPoint (w := MonoidHom.id _) continuous_id Function.injective_id rfl
    S.isModuliSpace he
  have h2 (ρ : Rep g N) (p : analyticPoints S.space.pt) (hp : Φ p = ρ.toModuli) :
      Φ₀ p = HomConj.mk (surfaceHom ρ) := by
    obtain ⟨T, hT⟩ := exists_isFlatAt U hg hh isComplexification_unitaryPoint (surfaceHom ρ)
    obtain ⟨M⟩ := BunG.nonempty_model T
    obtain ⟨hM, h3⟩ := hΦ ρ T M hT
    obtain ⟨_, h4⟩ := h1 (surfaceHom ρ) T M hT
    let q : analyticPoints S.space.pt :=
      ⟨(S.space.ι.app ⟨M.obj, hM⟩).left, Over.w (S.space.ι.app ⟨M.obj, hM⟩)⟩
    rw [Φ.injective (hp.trans (h3 q rfl).symm)]
    exact h4 q rfl
  refine ⟨W, fun p => (hW p).trans ⟨fun ⟨φ, hφ, h3⟩ => ?_, fun ⟨ρ, hρ, h3⟩ => ?_⟩⟩
  · obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (Φ p)
    have h4 := (isHomConj_iff he).1 (Quotient.exact ((h2 ρ p hρ.symm).symm.trans h3))
    rw [rep_surfaceHom he] at h4
    exact ⟨_, (mem_centralLocus_iff he).1 hφ, h4.symm.trans hρ⟩
  · exact ⟨surfaceHom ρ, (mem_centralLocus_iff he).2 (by rw [rep_surfaceHom he]; exact hρ),
      h2 ρ p h3.symm⟩

end UnitaryBundles
