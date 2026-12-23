/-
The moduli space of semistable bundles as the space of classes of representations.
-/
import Canon.Lemmas.ClassicalLanglands.Semistable.FieldExtension
import Canon.Lemmas.FurtherProofs.BundleQuotient.FaithfulRepresentation
import Canon.Lemmas.FurtherProofs.BundleQuotient.Moduli
import Canon.Lemmas.FurtherProofs.CompactFactors.BigCell
import Canon.Lemmas.FurtherProofs.CompactFactors.CompactClasses
import Canon.Lemmas.FurtherProofs.UnitaryBundles.CentralOpen
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.Homeomorphism
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Setting
import Canon.Lemmas.StatementNotions.ChernForm.Isomorphism

/-!
# The moduli space of semistable bundles as a space of classes

For a compact simply connected group the moduli space of semistable bundles on a curve is
homeomorphic to the space of classes of representations of the surface group: the point of a flat
bundle is the class of its representation.  The irreducible classes form a Zariski open set, on
which the complex structure rotates the periods of every faithful unitary representation.

## Main results

* `UnitaryBundles.exists_setting_of_injective`: the determinants.
* `UnitaryBundles.exists_homeomorph_isModuliSpace`: the moduli space.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands StatementNotions FlatConnection
open BundleQuotient CharacterVariety LaszloTheta LowDimensionalTopology.TwistedHodge
open FurtherProofs.CompactFactors
open QuantumRep.SUn Goldman ThetaMetric FurtherProofs.LaszloSection
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (IsComplexification)
open CurveField.Complex StackVerlinde.Bridge
open scoped Manifold ContDiff MatrixGroups

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {d : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FinitePresentation ℂ A]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}

include E in
/-- **The setting for a faithful unitary representation**: determinants of its blocks detect the
semistable bundles. -/
theorem exists_setting_of_injective (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hι : IsComplexification ι) {n : ℕ} {w : G →* Matrix.specialUnitaryGroup (Fin n) ℂ}
    (hw : Continuous w) (hw' : Function.Injective w) :
    ∃ (D : Setting C.toTwoChartCurve A) (V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ)
      (f : Matrix (Fin D.n) (Fin D.n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ), D.DetectsSemistable ∧
        IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat ∧
        D.toBlockRepresentation.IsIrreducible ∧ (∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j)) ∧
        Continuous V ∧ Function.Injective V ∧ (∀ k, f (V k).1 = (w k).1) ∧
        ∀ k k' M, f ((V k).1 * M * (V k').1) = (w k).1 * f M * (w k').1 := by
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by simpa using ENat.LEInfty.out (m := 3))
  obtain ⟨_, hred⟩ := isReductive_of_isComplexification E hι
  obtain ⟨V, ρ, f, hV, hρ, hρc, hρ', hf, hf'⟩ := exists_isIrreducible_of_injective E hι hw hw'
  obtain ⟨n₀, hn₀⟩ := exists_forall_isSharpDegree_mirrorMarking hg hh V.n
  let q := Module.finrank ℂ (C.toTwoChartCurve.A ⧸
    LinearMap.range (C.toTwoChartCurve.twistedDifference (-1))) + 1
  obtain ⟨D, rfl, hx, hDm, hDe, hDr⟩ := BundleQuotient.exists_setting C.toTwoChartCurve V
    (hU.infinite_range (isProperCocompact_mirrorHom hg hh)) (max q n₀)
    fun _ e ↦ (V.n * e) ^ 3 + V.n * (2 * e)
  have hq : q < D.e := (le_max_left _ _).trans_lt hDe
  obtain ⟨M, hM⟩ : ∃ M : ℕ, D.m = M := ⟨D.m.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hsharp : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat := by
    have hMd : (D.m * d).toNat = M * d := by
      rw [hM]
      exact_mod_cast Int.toNat_natCast _
    rw [hMd]
    have := Nat.le_mul_of_pos_right M hU.pos
    exact hn₀ _ (by omega)
  exact ⟨D, ρ, f, D.detectsSemistable hred hV hq hDr, hsharp, hV, hρ, hρc, hρ', hf, hf'⟩

/-- **The moduli space of semistable bundles is the space of classes of representations.** -/
theorem exists_homeomorph_isModuliSpace (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) {y : Surface (RationalFunctions X)}
    (hy : ∀ x : Surface (RationalFunctions X), (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y)
    (hι : IsComplexification ι) {n : ℕ} {w : G →* Matrix.specialUnitaryGroup (Fin n) ℂ}
    (hw : Continuous w) (hw' : Function.Injective w)
    {ss : ObjectProperty (Bun X ((Spec (.of A)).asOver (Spec (.of ℂ))))}
    (hss : ss = Bun.IsSemistable) {c : Cocone (ss.ι ⋙ Bun.toBase)} (hc : IsModuliSpace c)
    {e : RelatorGroup g ≃* SurfaceGroup g}
    (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x) :
    letI : TopologicalSpace (HomConj (RelatorGroup g) G) := homConjTopology _ G
    ∃ Φ : analyticPoints c.pt ≃ₜ HomConj (RelatorGroup g) G,
      (∀ (φ : RelatorGroup g →* G) (T : TwoChartTorsor A C.toTwoChartCurve ℂ) (M : Model T),
        U.IsFlatAt ι φ T (AlgHom.id ℂ ℂ) → ∃ hM : ss M.obj,
          ∀ p : analyticPoints c.pt, p.1 = (c.ι.app ⟨M.obj, hM⟩).left → Φ p = HomConj.mk φ) ∧
      (∃ W : c.pt.left.Opens, ∀ p : analyticPoints c.pt, p ∈ SchemePoints.pointsIn W ↔
        ∃ φ ∈ centralLocus (RelatorGroup g) G, Φ p = HomConj.mk φ) ∧
      ∀ {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
        {p : centralLocus (RelatorGroup g) G → M},
        IsSmoothQuotient 𝓘(ℝ, E) (𝓡 m) (centralLocus (RelatorGroup g) G) p →
        ∃ (j : M → analyticPoints c.pt)
          (I : ∀ y : M, TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 m) y),
          (∀ φ : centralLocus (RelatorGroup g) G, Φ (j (p φ)) = HomConj.mk φ.1) ∧
            IsComplexStructure (𝓡 m) j I ∧
            IsPeriodRotation E h (fun φ : centralLocus (RelatorGroup g) G => rep w e φ.1) p I := by
  let _ : TopologicalSpace (HomConj (RelatorGroup g) G) := homConjTopology _ G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by simpa using ENat.LEInfty.out (m := 3))
  obtain ⟨_, hred⟩ := isReductive_of_isComplexification E hι
  rw [Bun.isSemistable_eq_hasSemistableAdjoint hred X] at hss
  subst hss
  have : Algebra.Smooth ℂ A := hred.1
  obtain ⟨μ, hμ⟩ := hι.exists_isNormalizedIntegral
  obtain ⟨D, ρ, f, hD, hsharp, hV, hρ, hρc, hρ', hf, hf'⟩ :=
    exists_setting_of_injective (E := E) hg hh hU hι hw hw'
  -- the moduli space as a quotient
  have hline := exists_family_line_of_isComplexification E hι hy
  obtain ⟨T₀, hT₀⟩ := UnitaryBundles.exists_isFlatAt U hg hh hι 1
  obtain ⟨l₀, w₀, h₀⟩ := hT₀.exists_isThetaFrame hg hh hU hι hD
  obtain ⟨L, _, _, γ, ν, J, _, l, 𝒜, Q, hγ, hν, _, _, h𝒜, hA, hl, hcharts, hmod, _, _, hcomp, -⟩ :=
    D.exists_quotient hD hμ hline h₀
  have hfin (i) : Algebra.FiniteType ℂ (𝒜.B i) := by
    have := (hcharts i).1
    infer_instance
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_point (E := E) hg hh hU hsharp hred hι hρ hρ' hV hD hγ hν h𝒜
    hA Q hline
  obtain ⟨u, hu⟩ : ∃ u : Q.pt ≅ c.pt, ∀ z, Q.q.app z ≫ u.hom = c.ι.app z :=
    ⟨hmod.nonempty_isColimit.some.coconePointUniqueUpToIso hc.nonempty_isColimit.some,
      hmod.nonempty_isColimit.some.comp_coconePointUniqueUpToIso_hom hc.nonempty_isColimit.some⟩
  obtain ⟨W, hW⟩ := exists_opens_centralLocus hg hh hU hsharp hι hρ hρ'
    (WittenVolume.finite_center (E := E)) hV hγ hν h𝒜 hA Q
  refine ⟨(analyticPointsHomeo u).symm.trans Φ, fun φ T N hT ↦ ?_, ⟨u.inv.left ⁻¹ᵁ W, fun p ↦ ?_⟩,
    fun {m M} _ _ _ _ {p} hp ↦ ?_⟩
  · obtain ⟨i, x, hx⟩ := exists_isMember hg hh hU hι hD hA φ
    obtain ⟨hN, f, hf⟩ := hx.exists_liesOver hT N
    refine ⟨hN, fun p hp ↦ ?_⟩
    have h₁ : p = analyticPointsHomeo u (Q.point i x) := by
      refine Subtype.ext (hp.trans ?_)
      rw [← hu, Over.comp_left]
      exact congrArg (· ≫ u.hom.left)
        (congrArg Over.Hom.left ((Q.q_app hf).trans (Category.id_comp _)))
    rw [h₁, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hΦ φ i x hx]
  · obtain ⟨z, rfl⟩ := (analyticPointsHomeo u).surjective p
    have h₁ (φ : RelatorGroup g →* G) (hφ : Φ z = HomConj.mk φ) :
        z ∈ SchemePoints.pointsIn W ↔ φ ∈ centralLocus (RelatorGroup g) G := by
      obtain ⟨i, x, hx⟩ := exists_isMember hg hh hU hι hD hA φ
      rw [Φ.injective (hφ.trans (hΦ φ i x hx).symm), hW φ i x hx]
    have h₂ : analyticPointsHomeo u z ∈ SchemePoints.pointsIn (u.inv.left ⁻¹ᵁ W) ↔
        z ∈ SchemePoints.pointsIn W := iff_of_eq <|
      congrArg (· ∈ SchemePoints.pointsIn W) ((analyticPointsHomeo u).symm_apply_apply z)
    rw [h₂, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    obtain ⟨φ, hφ⟩ := Quotient.exists_rep (Φ z)
    exact ⟨fun h ↦ ⟨φ, (h₁ φ hφ.symm).1 h, hφ.symm⟩, fun ⟨φ', h, h'⟩ ↦ (h₁ φ' h').2 h⟩
  · obtain ⟨j, I, hj, hI, hI'⟩ := exists_isPeriodRotation hg hh hU hsharp hred hι hρ hρ' he hV hD hγ
      hν h𝒜 hA Q Φ hΦ hp
    exact ⟨analyticPointsHomeo u ∘ j, I, fun φ ↦ by simp [hj], hI.comp_iso u,
      hI'.map hρc hw f hf hf'⟩

end UnitaryBundles
