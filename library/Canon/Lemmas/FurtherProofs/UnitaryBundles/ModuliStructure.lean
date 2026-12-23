/-
The complex structure of the manifold of classes of representations.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ComplexStructure
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ClassTangents
import Canon.Lemmas.FurtherProofs.UnitaryBundles.MemberCharts

/-!
# The complex structure of the moduli space

The manifold of classes of representations of the surface group whose centraliser is the centre is
an open part of the moduli space of semistable bundles.  Its complex structure rotates periods.

## Main results

* `UnitaryBundles.exists_isPeriodRotation`: the complex structure and its periods.
-/

noncomputable section

open BundleQuotient CategoryTheory AlgebraicGeometry ClassicalLanglands Filter FlatConnection
open CharacterVariety LowDimensionalTopology.TwistedHodge Goldman LaszloTheta QuantumRep.SUn StatementNotions
open FurtherProofs.LaszloSection RightComodule ThetaMetric Topology UpperHalfPlane
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (IsComplexification)
open scoped ContDiff Manifold MatrixGroups

/-- The invariants of the charts as functions on a space over the quotient. -/
theorem AlgebraicGeometry.QuotientCharts.Quotient.exists_functions {L J : Type} [CommRing L]
    [HopfAlgebra ℂ L] {Y : Type*} [Category Y] {π : Y ⥤ Over (Spec (CommRingCat.of ℂ))}
    {𝒜 : QuotientCharts L π J} (Q : 𝒜.Quotient) {M : Type*} (j : M → analyticPoints Q.pt) :
    ∃ F : ∀ i, 𝒜.B i → M → ℂ, ∀ i, ∀ b ∈ (𝒜.coaction i).invariants, ∀ y x,
      Q.point i x = j y → F i b y = x b := by
  classical
  refine ⟨fun i b y => if hx : ∃ x, Q.point i x = j y then hx.choose b else 0,
    fun i b hb y x hx => ?_⟩
  have h1 : ∃ x, Q.point i x = j y := ⟨x, hx⟩
  exact (dif_pos h1).trans (Q.point_eq_iff.1 (h1.choose_spec.trans hx.symm) b hb)

namespace UnitaryBundles

section Moduli

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FinitePresentation ℂ A] {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [Group G] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {D : Setting C.toTwoChartCurve A} {L J : Type}
  [CommRing L] [HopfAlgebra ℂ L] {l : J → Fin (D.r * D.e) → Fin D.r → ℂ} {γ : Fin D.a → Fin D.a → L}
  {𝒜 : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := A)) ⋙
    Bun.toBase) J}
  {d : ℕ} {V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ} {e : RelatorGroup g ≃* SurfaceGroup g}
  {μ : L →ₗ[ℂ] ℂ}

omit [T2Space G] in
/-- **The flat bundles near a point of the moduli space** are members of a chart. -/
theorem Cover.IsMember.exists_isFlatNear [IsTopologicalGroup G] (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hι : IsComplexification ι) (h𝒜 : D.IsThetaAtlas l γ 𝒜)
    (hA : 𝒜.IsAtlas) (Q : 𝒜.Quotient) {ρ : RelatorGroup g →* G} {i j : J} {x : 𝒜.B i →ₐ[ℂ] ℂ}
    {y : 𝒜.B j →ₐ[ℂ] ℂ} (hx : U.IsMember ι ρ x) (hy : Q.point j y = Q.point i x) :
    ∃ (T : TwoChartTorsor A C.toTwoChartCurve (𝒜.B j)) (v : _)
      (χ : (RelatorGroup g →* G) → 𝒜.B j →ₐ[ℂ] ℂ), D.IsUniversal (l j) T v ∧
        D.IsFrameAction T v γ (𝒜.isAlgebraCoaction j) ∧ U.IsFlatNear ι ρ T χ ∧
        U.IsFlatAt ι ρ T (χ ρ) ∧ ∀ ρ', U.IsFlatAt ι ρ' T (χ ρ') → U.IsMember ι ρ' (χ ρ') := by
  have h1 := hx.exists_isMember hA Q hy
  have h2 := h𝒜.exists_model j
  obtain ⟨y', hy'⟩ := h1
  obtain ⟨T, v, M, f, hf, hT, hv, -⟩ := h2
  have h3 := (Cover.isMember_iff hf).1 hy'
  have h4 := UnitaryBundles.exists_isFlatNear hg hh hι hT h3
  obtain ⟨χ, h5, hχ⟩ := h4
  exact ⟨T, v, χ, hT, hv, hχ, h5 ▸ h3, fun ρ' hρ' => (Cover.isMember_iff hf).2 hρ'⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **The invariants near a class** are those of flat bundles in a universal family. -/
theorem exists_isFlatNear_proj (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hι : IsComplexification ι) (hD : D.DetectsSemistable) (h𝒜 : D.IsThetaAtlas l γ 𝒜)
    (hA : 𝒜.IsAtlas) (Q : 𝒜.Quotient) (e : RelatorGroup g ≃* SurfaceGroup g) {n : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {p : centralLocus (RelatorGroup g) G → M}
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 n) (centralLocus (RelatorGroup g) G) p)
    {j : M → analyticPoints Q.pt} (hj : ∀ φ i (x : 𝒜.B i →ₐ[ℂ] ℂ), U.IsMember ι φ.1 x →
      Q.point i x = j (p φ)) {F : ∀ i, 𝒜.B i → M → ℂ}
    (hF : ∀ i, ∀ b ∈ (𝒜.coaction i).invariants, ∀ y x, Q.point i x = j y → F i b y = x b)
    {φ : centralLocus (RelatorGroup g) G} {i : J} {x : 𝒜.B i →ₐ[ℂ] ℂ} (hx : Q.point i x = j (p φ)) :
    (∀ b ∈ (𝒜.coaction i).invariants, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (F i b) (p φ)) ∧
      ∃ (T : TwoChartTorsor A C.toTwoChartCurve (𝒜.B i)) (v : _)
        (χ : (RelatorGroup g →* G) → 𝒜.B i →ₐ[ℂ] ℂ), D.IsUniversal (l i) T v ∧
          D.IsFrameAction T v γ (𝒜.isAlgebraCoaction i) ∧ U.IsFlatNear ι φ.1 T χ ∧
          ∀ b ∈ (𝒜.coaction i).invariants, ∀ a : ℝ → centralLocus (RelatorGroup g) G,
            IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) → a 0 = φ →
              mvfderiv (𝓡 n) (F i b) (p φ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (p ∘ a) 0 (1 : ℝ)) =
                deriv (fun t => χ (a t).1 b) 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have h1 := exists_isMember (𝒜 := 𝒜) hg hh hU hι hD hA φ.1
  obtain ⟨i', x', hx'⟩ := h1
  have h2 := hx'.exists_isFlatNear hg hh hι h𝒜 hA Q (hx.trans (hj φ i' x' hx').symm)
  obtain ⟨T, v, χ, hT, hv, hχ, -, hmem⟩ := h2
  have h3 {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (s : Y → centralLocus (RelatorGroup g) G) (y : Y)
      (hs : ∀ γ, ContMDiffAt 𝓘(ℝ, Y) 𝓘(ℝ, E) ∞ (fun z => (s z).1 γ) y) (hy : s y = φ)
      (b) (hb : b ∈ (𝒜.coaction i).invariants) :
      (fun z => F i b (p (s z))) =ᶠ[𝓝 y] fun z => χ (s z).1 b := by
    subst hy
    filter_upwards [hχ.eventually_isFlatAt (s := fun z => (s z).1) hι hs] with z hz
    exact hF i b hb _ _ (hj (s z) i _ (hmem _ hz))
  have h4 (b) (hb : b ∈ (𝒜.coaction i).invariants) :
      ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (F i b) (p φ) :=
    hp.contMDiffAt_of_families e fun s z hs hz => by
      refine ContDiffAt.congr_of_eventuallyEq ?_ (h3 s z hs hz b hb)
      subst hz
      exact Cover.IsFlatNear.contDiffAt (s := fun z => (s z).1) hι hs hχ b
  exact ⟨h4, T, v, χ, hT, hv, hχ, fun b hb a ha ha₀ =>
    (hp.mvfderiv_mfderiv e ((h4 b hb).mdifferentiableAt (by simp)) ha ha₀).trans
      (h3 a 0 ha.contMDiffAt ha₀ b hb).deriv_eq⟩

variable [ConnectedSpace G] [SimplyConnectedSpace G] [IsDomain L] [Algebra.FiniteType ℂ L]
  [∀ i, Algebra.FiniteType ℂ (𝒜.B i)]

/-- **The complex structure of the manifold of classes** rotates periods. -/
theorem exists_isPeriodRotation (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat) (hA' : HopfAlgebra.IsReductive ℂ A)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x)
    (hirr : D.toBlockRepresentation.IsIrreducible) (hD : D.DetectsSemistable)
    (hγ : IsBlockLinear ℂ D.frameBlock γ) (hμ : IsNormalizedIntegral μ)
    (h𝒜 : D.IsThetaAtlas l γ 𝒜) (hA : 𝒜.IsAtlas) (Q : 𝒜.Quotient) :
    letI : TopologicalSpace (HomConj (RelatorGroup g) G) := homConjTopology _ G
    ∀ Φ : analyticPoints Q.pt ≃ₜ HomConj (RelatorGroup g) G,
      (∀ (ρ : RelatorGroup g →* G) (i : J) (x : 𝒜.B i →ₐ[ℂ] ℂ), U.IsMember ι ρ x →
        Φ (Q.point i x) = HomConj.mk ρ) →
      ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        {p : centralLocus (RelatorGroup g) G → M},
        IsSmoothQuotient 𝓘(ℝ, E) (𝓡 n) (centralLocus (RelatorGroup g) G) p →
        ∃ (j : M → analyticPoints Q.pt)
          (I : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y),
          (∀ φ : centralLocus (RelatorGroup g) G, Φ (j (p φ)) = HomConj.mk φ.1) ∧
            IsComplexStructure (𝓡 n) j I ∧
            IsPeriodRotation E h (fun φ : centralLocus (RelatorGroup g) G => rep V e φ.1) p I := by
  let _ : TopologicalSpace (HomConj (RelatorGroup g) G) := homConjTopology _ G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hfin : Finite (Subgroup.center G) := WittenVolume.finite_center (E := E)
  intro Φ hΦ n M _ _ _ _ p hp
  -- the embedding
  let c (y : M) : HomConj (RelatorGroup g) G := HomConj.mk (hp.surjective y).choose.1
  have hc (φ : centralLocus (RelatorGroup g) G) : c (p φ) = HomConj.mk φ.1 := by
    obtain ⟨k, hk⟩ := (hp.eq_iff _ φ).1 (hp.surjective (p φ)).choose_spec
    exact Quotient.sound ⟨k, hk.symm⟩
  have hj : IsOpenEmbedding (Φ.symm ∘ c) :=
    Φ.symm.isOpenEmbedding.comp (hp.isOpenEmbedding_mk e hc)
  obtain ⟨F, hF⟩ := Q.exists_functions (Φ.symm ∘ c)
  have h1 (φ : centralLocus (RelatorGroup g) G) (i : J) (x : 𝒜.B i →ₐ[ℂ] ℂ)
      (hx : U.IsMember ι φ.1 x) : Q.point i x = (Φ.symm ∘ c) (p φ) := by
    rw [Function.comp_apply, hc, ← hΦ φ.1 i x hx, Φ.symm_apply_apply]
  have h2 {φ : centralLocus (RelatorGroup g) G} {i : J} {x : 𝒜.B i →ₐ[ℂ] ℂ} :=
    exists_isFlatNear_proj (φ := φ) (i := i) (x := x) hg hh hU hι hD h𝒜 hA Q e hp h1 hF
  have h3 := exists_isComplexStructure hμ hj (f := F) (fun i b hb y x hx => by
    obtain ⟨φ, rfl⟩ := hp.surjective y
    exact ⟨hF i b hb _ x hx, (h2 hx).1 b hb⟩) fun i y x hx u => by
      obtain ⟨φ, rfl⟩ := hp.surjective y
      obtain ⟨-, T, v, χ, hT, hv, hχ, ha⟩ := h2 hx
      exact hχ.existsUnique_eq_I_mul hg hh hU hn hA' hι hV hV' hirr hγ hμ hT hv hp e ha u
  obtain ⟨I, hI, hI'⟩ := h3
  refine ⟨Φ.symm ∘ c, I, fun φ => (Φ.apply_symm_apply _).trans (hc φ), hI,
    fun a b hab ha hb h => ?_⟩
  have h4 := exists_isMember (𝒜 := 𝒜) hg hh hU hι hD hA (a 0).1
  obtain ⟨i, x, hx⟩ := h4
  have h5 := h1 _ i x hx
  obtain ⟨-, T, v, χ, hT, hv, hχ, h6⟩ := h2 h5
  exact hχ.isRotation_of_invariants hg hh hU hn hι hV hV' he hirr hγ hμ hT hv (a 0).2 ha rfl hb
    (congrArg Subtype.val hab.symm) fun f hf => by
      rw [← h6 f hf b hb hab.symm, ← h6 f hf a ha rfl, ← hI' i _ x h5 _ f hf, ← h]

end Moduli

end UnitaryBundles
