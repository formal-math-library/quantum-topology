import Canon.Lemmas.FurtherProofs.UnitaryBundles.ConjugateMembers
import Canon.Lemmas.FurtherProofs.UnitaryBundles.FlatCurves
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PointContinuity
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.CentralRepresentation
import Canon.Lemmas.FurtherProofs.UnitaryBundles.UniversalLine
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Complexification
import Canon.Lemmas.WittenVolume.WittenZetaSum

/-!
# The points of the moduli space are flat bundles

Every point of the moduli space of semistable bundles is that of a flat bundle, so the moduli space
is the space of classes of representations of the surface group.

## Main results

* `UnitaryBundles.exists_isMember_point_eq`: every point is that of a flat bundle.
* `UnitaryBundles.exists_homeomorph_point`: the homeomorphism with the classes of representations.
-/

noncomputable section

open Filter Topology Polynomial BundleQuotient QuantumRep.SUn
open FlatConnection Goldman RightComodule LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open CategoryTheory AlgebraicGeometry ClassicalLanglands CharacterVariety StatementNotions
open LaszloTheta
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (IsComplexification)
open scoped ContDiff Manifold MatrixGroups

namespace UnitaryBundles

/-- The representations of a group in a compact group form a compact space. -/
theorem compactSpace_hom (Γ K : Type*) [Group Γ] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K] :
    @CompactSpace (Γ →* K) (Goldman.homTopology Γ K) := by
  let _ := Goldman.homTopology Γ K
  exact (⟨⟨⟨rfl⟩, DFunLike.coe_injective⟩, MonoidHom.isClosed_range_coe Γ K⟩ :
    IsClosedEmbedding fun ρ : Γ →* K ↦ (ρ : Γ → K)).compactSpace

/-- A rational function is continuous where its denominator is not zero. -/
theorem continuousAt_of_forall_notMem {S : Set ℂ} (hS : S.Finite) {f : ℂ → ℂ} {p q : ℂ[X]}
    (hf : ∀ z ∉ S, q.eval z ≠ 0 ∧ f z = p.eval z / q.eval z) {z : ℂ} (hz : z ∉ S) :
    ContinuousAt f z := by
  refine (p.continuous.continuousAt.div q.continuous.continuousAt (hf z hz).1).congr ?_
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hz] with w hw using (hf w hw).2.symm

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FinitePresentation ℂ A] {G : Type} [Group G] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {D : Setting C.toTwoChartCurve A} {L J : Type} [CommRing L] [HopfAlgebra ℂ L]
  {l : J → Fin (D.r * D.e) → Fin D.r → ℂ} {γ : Fin D.a → Fin D.a → L} {ρ : RelatorGroup g →* G}
  {𝒜 : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := A)) ⋙
    Bun.toBase) J}
  [TopologicalSpace G] [CompactSpace G] {μ : L →ₗ[ℂ] ℂ} [∀ i, Algebra.FiniteType ℂ (𝒜.B i)]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space G] [ConnectedSpace G] [SimplyConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {d : ℕ} {V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ} [IsDomain L] [Algebra.FiniteType ℂ L]

omit [Algebra.FinitePresentation ℂ A] [IsDomain L] [Algebra.FiniteType ℂ L] in
include E in
/-- Near a flat bundle whose centraliser is the centre all bundles of a line are flat. -/
theorem Cover.IsFlatAt.eventually_line {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] {T : TwoChartTorsor A C.toTwoChartCurve B}
    {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {P : RightComodule ℂ L B}
    {hP : P.IsAlgebraCoaction} {l : Fin (D.r * D.e) → Fin D.r → ℂ} {x : B →ₐ[ℂ] ℂ}
    (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hA' : HopfAlgebra.IsReductive ℂ A) (hι : IsComplexification ι)
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j)) (hV' : Function.Injective V)
    (hT : D.IsUniversal l T v) (hγ : IsBlockLinear ℂ D.frameBlock γ)
    (hv : D.IsFrameAction T v γ hP) (hx : U.IsFlatAt ι ρ T x)
    (hρ : ρ ∈ centralLocus (RelatorGroup g) G) {F : TwoChartTorsor A C.toTwoChartCurve ℂ[X]}
    {T₀ : TwoChartTorsor A C.toTwoChartCurve ℂ} {s : ℂ}
    (h₀ : Nonempty (TwoChartTorsor.Hom (aeval s) F T₀))
    (hx₀ : Nonempty (TwoChartTorsor.Hom x T T₀)) :
    ∀ᶠ z in 𝓝 s, ∃ ρ' ∈ centralLocus (RelatorGroup g) G, U.IsFlatAt ι ρ' F (aeval z) := by
  have := FurtherProofs.VerlindeRow.connectedSpace_of_isComplexification hι
  obtain ⟨S, f, hS, hs, hf, h⟩ := exists_rational_line hT F h₀ hx₀
  have h₁ : U.IsFlatAt ι ρ T (f s) := (Cover.isFlatAt_iff_of_hom hx₀ (h s hs T₀ h₀)).1 hx
  filter_upwards [h₁.eventually_isFlatAt (E := E) hg hh hU hA' hι hV hV' hT hγ hv hρ rfl fun b ↦ by
    obtain ⟨p, q, hpq⟩ := hf b
    exact continuousAt_of_forall_notMem hS hpq hs, hS.isClosed.isOpen_compl.mem_nhds hs]
    with z ⟨ρ', hρ', hz⟩ hzS
  obtain ⟨T', hT'⟩ := F.exists_hom (aeval z)
  exact ⟨ρ', hρ', (Cover.isFlatAt_iff_of_hom (h z hzS T' hT') hT').1 hz⟩

include E in
/-- **Every point of the moduli space is that of a flat bundle.** -/
theorem exists_isMember_point_eq (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat) (hA' : HopfAlgebra.IsReductive ℂ A)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (hirr : D.toBlockRepresentation.IsIrreducible)
    (hD : D.DetectsSemistable) (hγ : IsBlockLinear ℂ D.frameBlock γ) (hμ : IsNormalizedIntegral μ)
    (h𝒜 : D.IsThetaAtlas l γ 𝒜) (hA : 𝒜.IsAtlas) (Q : 𝒜.Quotient) [IsSeparated Q.pt.hom]
    (hline : ∀ T T' : TwoChartTorsor A C.toTwoChartCurve ℂ,
      ∃ F : TwoChartTorsor A C.toTwoChartCurve ℂ[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T')) (p : analyticPoints Q.pt) :
    ∃ (i : J) (x : 𝒜.B i →ₐ[ℂ] ℂ) (ρ : RelatorGroup g →* G),
      U.IsMember ι ρ x ∧ Q.point i x = p := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ := Goldman.homTopology (RelatorGroup g) G
  have := compactSpace_hom (RelatorGroup g) G
  have := SchemePoints.t2Space_analyticPoints (X := Q.pt)
  have := FurtherProofs.VerlindeRow.connectedSpace_of_isComplexification hι
  have hc : Finite (Subgroup.center G) := WittenVolume.finite_center (E := E)
  have hi : Function.Injective ι := fun k k' hk ↦ hV' <| Subtype.ext <| Matrix.ext fun i j ↦ by
    rw [hV, hV, hk]
  choose i₁ x₁ hx₁ using exists_isMember (ι := ι) hg hh hU hι hD hA
  have hF {ρ i} {x : 𝒜.B i →ₐ[ℂ] ℂ} (hx : U.IsMember ι ρ x) :
      Q.point (i₁ ρ) (x₁ ρ) = Q.point i x := (hx₁ ρ).point_eq Q hx
  have hFc : Continuous fun ρ ↦ Q.point (i₁ ρ) (x₁ ρ) := continuous_iff_continuousAt.2 fun ρ ↦
    (hx₁ ρ).tendsto hg hh hι h𝒜 Q fun _ _ _ ↦ hF
  -- The chart of `p` and a line from `p` to a flat bundle whose centraliser is the centre.
  obtain ⟨i, hip⟩ := Q.exists_mem_range (SchemePoints.basePoint p)
  obtain ⟨y, rfl⟩ := (Q.exists_point_eq_iff hμ).2 hip
  obtain ⟨T, v, M, f, hf, hT, hv, -⟩ := h𝒜.exists_model i
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_centralLocus (E := E) (G := G) hg
  obtain ⟨T₀, v₀, M₀, f₀, hf₀, hT₀, hv₀, -⟩ := h𝒜.exists_model (i₁ ρ₀)
  obtain ⟨T', hy⟩ := T.exists_hom y
  obtain ⟨T₁, hT₁⟩ := T₀.exists_hom (x₁ ρ₀)
  obtain ⟨F, hF₀, hF₁⟩ := hline T' T₁
  obtain ⟨S, b, hS, hs, hb, hbT⟩ := exists_rational_line hT F hF₀ hy
  obtain ⟨z, hz, ρ₁, hρ₁, hzF⟩ := (hS.countable.dense_compl ℝ).inter_nhds_nonempty
    (((Cover.isMember_iff hf₀).1 (hx₁ ρ₀)).eventually_line (E := E) hg hh hU hA' hι hV hV' hT₀ hγ
      hv₀ hρ₀ hF₁ hT₁)
  obtain ⟨T₂, hT₂⟩ := F.exists_hom (aeval z)
  have hz₁ : U.IsFlatAt ι ρ₁ T (b z) := (Cover.isFlatAt_iff_of_hom (hbT z hz T₂ hT₂) hT₂).2 hzF
  -- The flat bundles are closed in the chart.
  have hcl (w : ℕ → 𝒜.B i →ₐ[ℂ] ℂ) (x : 𝒜.B i →ₐ[ℂ] ℂ)
      (hw : ∀ n, ∃ ρ : RelatorGroup g →* G, U.IsFlatAt ι ρ T (w n))
      (hwx : ∀ a ∈ (𝒜.coaction i).invariants, Tendsto (fun n ↦ w n a) atTop (𝓝 (x a))) :
      ∃ u : 𝒜.B i →ₐ[ℂ] ℂ, (∃ ρ : RelatorGroup g →* G, U.IsFlatAt ι ρ T u) ∧
        ∀ a ∈ (𝒜.coaction i).invariants, u a = x a := by
    choose r hr using hw
    obtain ⟨ρ, hρ⟩ := exists_clusterPt_of_compactSpace (map r atTop)
    have h₁ : Q.point (i₁ ρ) (x₁ ρ) = Q.point i x := by
      refine eq_of_nhds_neBot ((hρ.map hFc.continuousAt tendsto_map).mono ?_)
      exact map_map.trans_le <| (Q.tendsto_point.2 hwx).congr fun n ↦
        (hF ((Cover.isMember_iff hf).2 (hr n))).symm
    obtain ⟨u, hu⟩ := (hx₁ ρ).exists_isMember hA Q h₁.symm
    exact ⟨u, ⟨ρ, (Cover.isMember_iff hf).1 hu⟩, Q.point_eq_iff.1 ((hF hu).symm.trans h₁)⟩
  -- They are open at the stable points.
  obtain ⟨u, ⟨ρ, hu⟩, h⟩ := (𝒜.isAlgebraCoaction i).exists_mem_of_line_of_isClosedOrbit hμ
    (S := {x | ∃ ρ : RelatorGroup g →* G, U.IsFlatAt ι ρ T x})
    (fun x ⟨ρ, hx⟩ s ↦ ⟨ρ, (hx.isFlatAt_iff hT hγ hv).2 ⟨s, rfl⟩⟩)
    (fun x ⟨ρ, hx⟩ _ hs f z₀ hf₀ hf ↦ (hx.eventually_isFlatAt (E := E) hg hh hU hA' hι hV hV' hT hγ
      hv (hz₁.mem_centralLocus hg hh hι hi hc hirr hT hγ hv hρ₁ hx hs) hf₀ hf).mono
        fun z ⟨ρ', _, h⟩ ↦ ⟨ρ', h⟩) hcl hS hb hs hz ⟨ρ₁, hz₁⟩
    (hz₁.isClosedOrbit hg hh hU hn hι hV hT hγ hv)
    (hz₁.hasTrivialStabilizer hg hh hι hi hc hirr hT hv hρ₁)
  refine ⟨i, u, ρ, (Cover.isMember_iff hf).2 hu, Q.point_eq_iff.2 fun a ha ↦ (h a ha).trans ?_⟩
  obtain ⟨⟨h₁⟩, ⟨h₂⟩⟩ := hbT 0 hs T' hF₀, hy
  obtain ⟨s, hs⟩ := hT.exists_eq_translate hγ hv h₂ h₁
  exact hs ▸ DFunLike.congr_fun ((𝒜.isAlgebraCoaction i).translate_comp_val y s) ⟨a, ha⟩

include E in
/-- **The moduli space is the space of classes of representations.** -/
theorem exists_homeomorph_point (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat) (hA' : HopfAlgebra.IsReductive ℂ A)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (hirr : D.toBlockRepresentation.IsIrreducible)
    (hD : D.DetectsSemistable) (hγ : IsBlockLinear ℂ D.frameBlock γ) (hμ : IsNormalizedIntegral μ)
    (h𝒜 : D.IsThetaAtlas l γ 𝒜) (hA : 𝒜.IsAtlas) (Q : 𝒜.Quotient) [IsSeparated Q.pt.hom]
    (hline : ∀ T T' : TwoChartTorsor A C.toTwoChartCurve ℂ,
      ∃ F : TwoChartTorsor A C.toTwoChartCurve ℂ[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T')) :
    letI : TopologicalSpace (HomConj (RelatorGroup g) G) := homConjTopology _ G
    ∃ Φ : analyticPoints Q.pt ≃ₜ HomConj (RelatorGroup g) G,
      ∀ (ρ : RelatorGroup g →* G) (i : J) (x : 𝒜.B i →ₐ[ℂ] ℂ), U.IsMember ι ρ x →
        Φ (Q.point i x) = HomConj.mk ρ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ := Goldman.homTopology (RelatorGroup g) G
  let _ := homConjTopology (RelatorGroup g) G
  have := compactSpace_hom (RelatorGroup g) G
  have := SchemePoints.t2Space_analyticPoints (X := Q.pt)
  have : CompactSpace (HomConj (RelatorGroup g) G) := Quotient.compactSpace
  choose i₁ x₁ hx₁ using exists_isMember (ι := ι) hg hh hU hι hD hA
  have hF {ρ i} {x : 𝒜.B i →ₐ[ℂ] ℂ} (hx : U.IsMember ι ρ x) :
      Q.point (i₁ ρ) (x₁ ρ) = Q.point i x := (hx₁ ρ).point_eq Q hx
  let F : HomConj (RelatorGroup g) G → analyticPoints Q.pt :=
    Quotient.lift (fun ρ ↦ Q.point (i₁ ρ) (x₁ ρ)) fun ρ ρ' ⟨k, hk⟩ ↦ Eq.symm <| hF <| by
      obtain ⟨T, M, f, hf, h⟩ := hx₁ ρ
      exact ⟨T, M, f, hf, hk ▸ h.conj k⟩
  have hFc : Continuous F := continuous_coinduced_dom.2 <| continuous_iff_continuousAt.2 fun ρ ↦
    (hx₁ ρ).tendsto hg hh hι h𝒜 Q fun _ _ _ ↦ hF
  have hFb : Function.Bijective F := by
    constructor
    · rintro ⟨ρ⟩ ⟨ρ'⟩ h
      obtain ⟨k, hk⟩ := (hx₁ ρ).exists_conj_eq hg hh hU hn hι hV hV' hγ hμ h𝒜 hA Q (hx₁ ρ') h
      exact Quotient.sound ⟨k, hk.symm⟩
    · intro p
      obtain ⟨i, x, ρ, hx, rfl⟩ := exists_isMember_point_eq (E := E) hg hh hU hn hA' hι hV hV' hirr
        hD hγ hμ h𝒜 hA Q hline p
      exact ⟨HomConj.mk ρ, hF hx⟩
  refine ⟨(hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb)).symm, fun ρ i x hx ↦ ?_⟩
  exact (Equiv.symm_apply_eq _).2 (hF hx).symm

end UnitaryBundles
