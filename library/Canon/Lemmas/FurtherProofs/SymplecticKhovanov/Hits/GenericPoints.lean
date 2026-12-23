/-
Generic regularity of conditions on the centres of discs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.RegularValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.GenericJets
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Generic regularity of conditions on the centre

Take a manifold times a pair of planes with two subsets that do not move, and structures that are
sheared over an open set which all discs meet that leave the region of rest.  Let smooth functions
have independent differentials along the first factor where they vanish.  For a generic structure
the discs of this kind on whose centres the functions vanish are cut out transversally.

## Main definitions

* `SeidelSmith.PointCondition.AreRegularAt`: conditions on the centre are cut out together.

## Main results

* `SymplecticKhovanov.exists_isGδ_dense_areRegularAt`: the generic regularity.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open HeegaardFloer.PathCoefficients
open FloerAnalysis.GLUB (flatDeriv flatPath fibreDeriv)
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {κ : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X}

namespace PointCondition

/-- The values of functions at the centres of sections of a chart family. -/
def centreValues (h : κ → PointCondition d X) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (z : P × StripSections d p) (i : κ) : ℂ :=
  (h i).toFun (Φ (centre, CR.rep z.2 centre))

/-- The sections at whose centres the functions are defined. -/
def centreDomain (P : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] (h : κ → PointCondition d X)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) :
    Set (P × StripSections d p) :=
  {z | ∀ i, (centre, CR.rep z.2 centre) ∈ V ∩ Φ ⁻¹' (h i).source}

variable {h : κ → PointCondition d X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The values at the centres are smooth, and their derivatives are the forms of the functions. -/
theorem contDiffOn_centreValues [Fintype κ] (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (h : κ → PointCondition d X) :
    IsOpen (centreDomain P p h Φ V) ∧ ContDiffOn ℝ ∞ (centreValues h Φ) (centreDomain P p h Φ V) ∧
      ∀ z ∈ centreDomain P p h Φ V, ∀ v, fderiv ℝ (centreValues h Φ) z v = fun i =>
        (h i).form (Φ (centre, CR.rep z.2 centre))
          (fibreDeriv Φ (centre, CR.rep z.2 centre) (CR.rep v.2 centre)) := by
  have h1 := fun i => (h i).contDiffOn_centre (p := p) hΦ hp hp'
  have hO : IsOpen (centreDomain P p h Φ V) := by
    simp only [centreDomain, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (h1 i).1.preimage continuous_snd
  refine ⟨hO, contDiffOn_pi.2 fun i => (h1 i).2.1.comp contDiff_snd.contDiffOn fun z hz => hz i,
    fun z hz v => ?_⟩
  have h2 : HasFDerivAt (centreValues (P := P) h Φ) _ z := hasFDerivAt_pi.2 fun i =>
    (((h1 i).2.1.contDiffAt ((h1 i).1.mem_nhds (hz i))).differentiableAt
      (by simp)).hasFDerivAt.comp z hasFDerivAt_snd
  rw [h2.fderiv]
  exact funext fun i => (h1 i).2.2 z.2 (hz i) v.2

variable {u : C(closedBall (0 : ℂ) 1, X)}

/-- The conditions on the centre are cut out transversally together at the disc `u` from `x` to `y`:
in every chart family in which the disc is a section the linearised equation together with the
derivatives of the functions at the centre is onto. -/
def AreRegularAt (h : κ → PointCondition d X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Tα Tβ : Set X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : X) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ Φ Ψ V W ρ R, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R → ∀ ξ : StripSections d p, IsSectionOf Φ ρ ξ u →
    Function.Surjective fun v => (linearisation Φ J ξ v, fun i => (h i).form (stripForm u centre)
      (fibreDeriv Φ (centre, CR.rep ξ centre) (CR.rep v centre)))

/-- Each of the conditions is cut out transversally. -/
theorem AreRegularAt.isRegularAt (hh : AreRegularAt h p Tα Tβ J x y u) (i : κ) :
    (h i).IsRegularAt p Tα Tβ J x y u := fun Φ Ψ V W ρ R hΦ ξ hξ z => by
  obtain ⟨v, hv⟩ := hh Φ Ψ V W ρ R hΦ ξ hξ (z.1, fun _ => z.2)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  exact ⟨v, Prod.ext h1 (congrFun h2 i)⟩

/-- The pairs with a disc on whose centre the functions vanish. -/
def centrePairs (P : Type*) (h : κ → PointCondition d X) : Set (P × C(closedBall (0 : ℂ) 1, X)) :=
  {v | ∀ i, stripForm v.2 centre ∈ (h i).fibre 0}

/-- The values at the centres as conditions on sections. -/
def centreConditions (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fintype κ] (h : κ → PointCondition d X) (Tα Tβ : Set X)
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (x y : X) :
    Set (LocalConditions p (κ → ℂ) Tα Tβ 𝒥 (centrePairs P h) x y) :=
  {L | L.toFun = centreValues h L.chart ∧ L.domain = centreDomain P p h L.chart L.source}

theorem exists_mem_centreConditions [Fintype κ] (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (h : κ → PointCondition d X)
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) :
    ∃ L ∈ centreConditions P p h Tα Tβ 𝒥 x y, L.chart = Φ ∧ L.source = V ∧ L.radius = ρ := by
  obtain ⟨h1, h2, -⟩ := contDiffOn_centreValues (P := P) hΦ hp hp' h
  refine ⟨⟨Φ, Ψ, V, W, ρ, R, hΦ, _, _, h1, h2, fun K _ z _ w hw _ hwz => funext fun i => ?_⟩,
    ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  exact (congrArg (h i).toFun (hwz.2 centre centre_mem_strip).symm).trans (hw i).2

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- If the conditions are cut out transversally in one chart family, they are in every other. -/
theorem areRegularAt_of_chart (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDiscBetween Tα Tβ J x y u)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hs : Function.Surjective fun v => (linearisation Φ J ξ v, fun i =>
      (h i).form (stripForm u centre) (fibreDeriv Φ (centre, CR.rep ξ centre) (CR.rep v centre)))) :
    AreRegularAt h p Tα Tβ J x y u := by
  intro Φ' Ψ' V' W' ρ' R' hΦ' ξ' hξ'
  obtain ⟨E, M, hM, hE⟩ := hT.exists_linearisation_change hJ hp hp' hu hΦ hΦ' hξ hξ'
  rintro ⟨f, z⟩
  obtain ⟨g, rfl⟩ := hM f
  obtain ⟨v, hv⟩ := hs (g, z)
  refine ⟨E v, Prod.ext ((hE v).1.trans (congrArg M (congrArg Prod.fst hv))) (funext fun i => ?_)⟩
  exact (congrArg ((h i).form (stripForm u centre)) ((hE v).2 centre centre_mem_strip)).trans
    (congrFun (congrArg Prod.snd hv) i)

/-- Where the conditions on the sections are cut out, those on the centre are. -/
theorem areRegularAt_of_mem_centreConditions [Fintype κ] (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {L : LocalConditions p (κ → ℂ) Tα Tβ 𝒥 (centrePairs P h) x y}
    (hL : L ∈ centreConditions P p h Tα Tβ 𝒥 x y) {v : P × C(closedBall (0 : ℂ) 1, X)}
    (hv : L.IsRegularAt J v) (hu : IsDiscBetween Tα Tβ J x y v.2) :
    AreRegularAt h p Tα Tβ J x y v.2 := by
  obtain ⟨ξ, hξ, hm, hs⟩ := hv
  refine areRegularAt_of_chart hT hJ hp hp' hu L.isDiscChart hξ fun ⟨f, c⟩ => ?_
  obtain ⟨w, hw⟩ := hs (f, c)
  have h1 := (contDiffOn_centreValues L.isDiscChart hp hp' h).2.2 _ (hL.2 ▸ hm) w
  rw [← hL.1] at h1
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hw
  refine ⟨w.2, Prod.ext h2 (Eq.trans ?_ (h1.symm.trans h3))⟩
  rw [hξ.2 centre centre_mem_strip]

end PointCondition

open PointCondition

/-- A connected open subset of the plane stays connected without one of its points. -/
theorem isPreconnected_sdiff_singleton {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hc : IsPreconnected S)
    (q : ℝ × ℝ) : IsPreconnected (S \ {q}) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  rw [← e.isPreconnected_preimage, preimage_sdiff, ← e.apply_symm_apply q, ← image_singleton,
    e.preimage_image]
  exact SurfaceHomogeneous.isPreconnected_diff_singleton (hS.preimage e.continuous)
    (e.isPreconnected_preimage.2 hc) _

/-- **Velocities for conditions on the centre.**  Let vectors in `W` take all values of the
differentials of the functions at the centre of a disc.  Then vertical velocities over an open set
complete the range of the linearised equation together with the conditions on the centre. -/
theorem IsStraightPair.exists_centreDirections [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X]
    [Fintype κ] (hT : IsStraightPair (d := d) Tα Tβ)
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (hJ : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) {h : κ → PointCondition d X}
    {v : P × C(closedBall (0 : ℂ) 1, X)} (hv : v ∈ centrePairs P h)
    (hu : IsDiscBetween Tα Tβ J x y v.2) {W : Set (Fin d → ℂ)}
    (hW : ∀ c : κ → ℂ, ∃ e ∈ W, ∀ i, (h i).form (stripForm v.2 centre) e = c i) {m : ℕ}
    (hfib : ∀ r : StripRep d X,
      r.IsOver (Quot.mk _ ⟨v.2, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x y) →
      (∀ q ∈ HeegaardFloer.strip, r.map q = diskExtension v.2 (HeegaardFloer.stripPoint q)) →
      r.IsLinearization J → ∃ (Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin m → ℂ))
        (E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin d → ℂ)), IsFibred p (r.operator J) Q E ∧
          ∀ q ∈ HeegaardFloer.strip, ∀ e, Q q e = 0 ↔ r.frame q e ∈ W) {Y : Type*}
    {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUs : U ⊆ openStrip)
    (hinj : ∀ z ∈ U, stripForm v.2 z ≠ x ∧ stripForm v.2 z ≠ y ∧
      ∀ t, stripForm v.2 (z.1, t) = stripForm v.2 z → t = z.2)
    (hvel : ∀ z ∈ U, ∀ w ∈ W, ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ q in 𝓝 (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm v.2 z) (stripForm v.2 z)),
        ContinuousAt (coefficients Z₀ (stripForm v.2 z)) q) ∧ (∀ s q e, flatPath Z₀ s q e ∈ W) ∧
      flatPath Z₀ z.1 (stripForm v.2 z) (flatDeriv (stripForm v.2) z (0, 1)) = w ∧ ∃ r > 0,
      ∀ f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm v.2 z) (stripForm v.2 z)),
        f.rOut ≤ r → ∃ y, IsCutOffOf (stripForm v.2 z) f Z₀ (vel y J)) :
    ∃ L ∈ centreConditions P p h Tα Tβ 𝒥 x y, L.HasDirections vel J v := by
  obtain ⟨t₀, u⟩ := v
  obtain ⟨Φ, Ψ, V, W', ρ, T, hΦ, ξ, hsec⟩ :=
    hT.exists_sectionChart hJ p hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hm, hl⟩ := hT.isLinearization_section hJ hp hp' hu hΦ hsec
  obtain ⟨Q, E, hQE, hQV⟩ := hfib _ (hT.linearisation_eq hJ hp hp' hu hΦ hsec).1 hm hl
  obtain ⟨L, hL, hLΦ, hLV, hLρ⟩ := exists_mem_centreConditions (P := P) hΦ hp hp' h 𝒥
  have hcs := centre_mem_strip
  have hcV : (centre, CR.rep ξ centre) ∈ V := hΦ.rep_mem_source hsec hcs
  have hcu : stripForm u centre = Φ (centre, CR.rep ξ centre) := hsec.2 centre hcs
  have hmem : (t₀, ξ) ∈ centreDomain P p h Φ V := fun i => ⟨hcV, by
    rw [mem_preimage, ← hcu]
    exact (hv i).1⟩
  let Λ : StripSections d p →L[ℝ] κ → ℂ :=
    (fderiv ℝ (centreValues h Φ) (t₀, ξ)).comp (ContinuousLinearMap.inr ℝ P _)
  have hΛ : ∀ η, Λ η = fun i => (h i).form (stripForm u centre)
      (fibreDeriv Φ (centre, CR.rep ξ centre) (CR.rep η centre)) := fun η =>
    hcu ▸ (contDiffOn_centreValues hΦ hp hp' h).2.2 (t₀, ξ) hmem (0, η)
  obtain ⟨n, Y', hY, hspan⟩ : ∃ (n : ℕ) (Y' : Fin n → Y) (hm : ∀ i, MemLp
      (velocityTerm Φ (vel (Y' i) J) (stripForm u) (CR.rep ξ)) p (volume.restrict strip)),
      ∀ η c, ∃ (ξ' : StripSections d p) (a : Fin n → ℝ),
        linearisation Φ J ξ ξ' + ∑ i, a i • (hm i).toLp _ = η ∧ Λ ξ' = c := by
    refine hT.exists_constrained_directions hJ hfred hp hp' hu hΦ hsec (V := fun _ => W) hQE hQV
      (Ω := openStrip \ {centre}) (isOpen_openStrip.sdiff isClosed_singleton)
      (isPreconnected_sdiff_singleton isOpen_openStrip
        ((convex_Ioo 0 1).prod convex_univ).isPreconnected _)
      sdiff_subset (fun η hη => ?_) (fun c => ?_)
      (U := U \ {centre}) (hU.sdiff isClosed_singleton)
      (((countable_singleton centre).dense_compl ℝ).inter_open_nonempty U hU hUne)
      (sdiff_subset_sdiff_left hUs) (fun z hz => hinj z hz.1) fun z hz => hvel z hz.1
    · rw [hΛ, hη centre fun h => h.2 rfl, map_zero]
      exact funext fun i => map_zero _
    · obtain ⟨e, he, hec⟩ := hW c
      obtain ⟨e₀, rfl⟩ := (hΦ.isInvertible _ hcV).surjective e
      have hQe : Q centre e₀ = 0 := (hQV centre hcs e₀).2 he
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_openStrip centre
        ⟨by norm_num [centre], mem_univ _⟩
      let χ : ContDiffBump centre := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
      have hχ : tsupport (χ : ℝ × ℝ → ℝ) ⊆ openStrip := by
        rw [χ.tsupport_eq]
        exact (closedBall_subset_ball (half_lt_self hδ)).trans hsub
      have hs : tsupport (fun q => χ q • verticalPart Q E q e₀) ⊆ tsupport (χ : ℝ × ℝ → ℝ) :=
        tsupport_smul_subset_left _ _
      refine ⟨fun q => χ q • verticalPart Q E q e₀, contDiff_iff_contDiffAt.2 fun q => ?_,
        χ.hasCompactSupport.smul_right, hs.trans hχ, fun q hq => (hQV q hq _).1 ?_, ?_,
        fun η hη => ?_⟩
      · by_cases hq : q ∈ tsupport (χ : ℝ × ℝ → ℝ)
        · have h1 := hQE.contDiffOn_verticalPart.contDiffAt
            (mem_of_superset (isOpen_openStrip.mem_nhds (hχ hq)) TR.openStrip_subset_strip)
          exact χ.contDiff.contDiffAt.smul (h1.clm_apply contDiffAt_const)
        · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with z hz
          simp [hz]
      · rw [map_smul, hQE.proj_verticalPart hq, smul_zero]
      · filter_upwards [TR.ae_mem_openStrip, ae_restrict_of_ae
          (compl_mem_ae_iff.2 (measure_singleton centre))] with q hq hqc hqΩ
        exact (hqΩ ⟨hq, hqc⟩).elim
      · have h1 : CR.rep η centre = e₀ := by
          rw [hη]
          refine (congrArg₂ (· • ·) (χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le))
            (show verticalPart Q E centre e₀ = e₀ - E centre (Q centre e₀) from rfl)).trans ?_
          rw [hQe, map_zero, sub_zero, one_smul]
        rw [hΛ, h1]
        exact funext hec
  subst hLΦ hLV hLρ
  exact ⟨L, hL, ξ, hsec, hL.2 ▸ hmem, n, Y', hY, fun η c => by
    obtain ⟨ξ', a, h1, h2⟩ := hspan η c
    exact ⟨ξ', a, h1, hL.1 ▸ h2⟩⟩

end SeidelSmith

namespace SymplecticKhovanov

open EmbeddedKahler SeidelSmith SeidelSmith.PointCondition

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Shears

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {κ : Type*} [Fintype κ] {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O U : Set (M × B)} {L V : Set M} {L' V' : Set B}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {x y : M × B}

/-- **Shears for conditions on the centre.** -/
theorem HasClock.exists_centreDirections [T2Space M] [T2Space B]
    {v : P × C(closedBall (0 : ℂ) 1, M × B)} (hc : HasClock n (basePart v.2))
    (hT : IsStraightPair (d := d + n) (L ×ˢ L') (V ×ˢ V'))
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)))
    (hAt : IsTamedPath (L ×ˢ L') (V ×ˢ V') A) (hA : IsSheared J O A)
    (hfred : HasFredholmDiscs p (L ×ˢ L') (V ×ˢ V') A) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween (L ×ˢ L') (V ×ˢ V') A x y v.2)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) (complexStructurePath (d := n) B))
    {φ' : WhitneyClass L' V' x.2 y.2} {k : ℕ}
    (hv : IsCutOutWithIndex (d := n) (complexStructurePath B) φ' (basePart v.2) k) (hU : IsOpen U)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ HeegaardFloer.strip) (hmem : stripForm v.2 q₀ ∈ U)
    {h : κ → PointCondition (d + n) (M × B)} (hvh : v ∈ centrePairs P h)
    (hW : ∀ c : κ → ℂ, ∃ e ∈ verticalVectors d n, ∀ i, (h i).form (stripForm v.2 centre) e = c i) :
    ∃ L₀ ∈ centreConditions P p h (L ×ˢ L') (V ×ˢ V') 𝒥 x y,
      L₀.HasDirections (fun Z : {Z // IsShear J U Z} => fun _ => Z.1) A v := by
  obtain ⟨W, hW', hWne, hWs, hWi⟩ := hc.exists_isOpen_injective hu hU hq₀ hmem
  refine hT.exists_centreDirections 𝒥 hAt hfred hp hp' hvh hu (W := verticalVectors d n) hW
    (fun r hr hm hl => exists_isFibred_of_isCutOut hp' hA hI hv hr
      (fun q hq => by rw [hm q hq, diskExtension_basePart]) hl) hW' hWne hWs
    (fun z hz => ⟨fun h => (hWi z hz).2.1 (congrArg Prod.snd h),
      fun h => (hWi z hz).2.2.1 (congrArg Prod.snd h),
      fun t h => (hWi z hz).2.2.2.1 t (congrArg Prod.snd h)⟩) fun z hz w hw => ?_
  obtain ⟨Z₀, hc, hver, hZ, hcut⟩ := exists_shear_eq hA.isAlmostComplexPath_shearedPath hU
    (hWs hz).1 (hWi z hz).1 (hWi z hz).2.2.2.2 ((joinEquiv d n).symm w).1
  have hw' : w = joinEquiv d n (((joinEquiv d n).symm w).1, 0) :=
    (joinEquiv d n).symm_apply_eq.1 (Prod.ext rfl hw)
  exact ⟨Z₀, hc, hver, hZ.trans hw'.symm, hcut⟩

end Shears

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {κ : Type*} [Finite κ] {L V : Set M}
  {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O U : Set (M × PlanePair)}
  {A₀ : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

/-- **Generic regularity of conditions on the centre.** -/
theorem exists_isGδ_dense_areRegularAt
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L) (movingSet (fun _ => id) V))
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      (complexStructurePath (d := d + (1 + 1)) (M × PlanePair)))
    {N : ℕ} {e : M × PlanePair → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin (d + (1 + 1)) → ℂ) (movingSet (fun _ => id) V) (restingSet L) e)
    (hU : IsOpen U) (hUO : U ⊆ O)
    (htame : ∀ A ∈ shearedOff J O U A₀, IsTamedPath (restingSet L) (movingSet (fun _ => id) V) A)
    (hmeet : ∀ A ∈ shearedOff J O U A₀, ∀ x y u,
      IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u →
        (∃ z, (u z).2 ∉ restRegion) → ∃ q ∈ HeegaardFloer.strip, stripForm u q ∈ U)
    {h : κ → PointCondition (d + (1 + 1)) (M × PlanePair)}
    (hh : ∀ q, (∀ i, q ∈ (h i).fibre 0) → ∀ c : κ → ℂ,
      ∃ v ∈ verticalVectors d (1 + 1), ∀ i, (h i).form q v = c i) :
    ∃ G : Set (shearedOff J O U A₀), IsGδ G ∧ Dense G ∧ ∀ A ∈ G, ∀ x y u,
      IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A.1 x y u →
        (∃ z, (u z).2 ∉ restRegion) → (∀ i, stripForm u centre ∈ (h i).fibre 0) →
          AreRegularAt h 4 (restingSet L) (movingSet (fun _ => id) V) A.1 x y u := by
  cases nonempty_fintype κ
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hemb := T.isClosedEmbedding.isEmbedding
  have : T2Space (M × PlanePair) := hemb.t2Space
  have : SecondCountableTopology (M × PlanePair) := hemb.secondCountableTopology
  have : T2Space M := .of_injective_continuous (f := fun m : M => (m, corners (true, true)))
    (fun _ _ h => congrArg Prod.fst h) (by fun_prop)
  have : BaireSpace (shearedOff J O U A₀) := baireSpace_shearedOff
  have : FirstCountableTopology (shearedOff J O U A₀) := firstCountableTopology_shearedOff
  have hfred : ∀ A ∈ shearedOff J O U A₀,
      HasFredholmDiscs 4 (restingSet L) (movingSet (fun _ => id) V) A := fun A hA =>
    hT.hasFredholmDiscs (htame A hA) hp hp' hI fun z hz => hT.exists_isEndBasis (htame A hA) hz
  -- the discs are a countable union of closed classes
  have hrest : IsOpen restRegionᶜ := by
    simpa [shearRegion, compl_def] using
      (isOpen_shearRegion (isOpen_univ (X := Unit))).preimage (Continuous.prodMk_right ())
  obtain ⟨C, hC, hCr, hCu, -⟩ := hrest.exists_iUnion_isClosed
  obtain ⟨S, hS, hSs⟩ := hemb.isInducing.isOpen_iff.1
    (isOpen_iInter_of_finite fun i => (h i).isOpen_source)
  obtain ⟨D, hD, hDr, hDu, -⟩ := hS.exists_iUnion_isClosed
  let P := EuclideanSpace ℝ (Fin 0)
  let 𝒬 (k : ℕ × ℕ) : Set (P × C(closedBall (0 : ℂ) 1, M × PlanePair)) :=
    {v | v ∈ centrePairs P h ∧ e (stripForm v.2 centre) ∈ D k.1 ∧ ∃ z, (v.2 z).2 ∈ C k.2}
  obtain ⟨g, hg, hgu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := M × PlanePair)
  have hev : Continuous fun v : P × C(closedBall (0 : ℂ) 1, M × PlanePair) =>
      stripForm v.2 centre := by
    simp only [← hgu _ _ centre_mem_strip]
    fun_prop
  have h𝒬 (k : ℕ × ℕ) : IsClosed (𝒬 k) := by
    have hc : IsClosed {v : P × C(closedBall (0 : ℂ) 1, M × PlanePair) |
        e (stripForm v.2 centre) ∈ D k.1 ∧ ∃ z, (v.2 z).2 ∈ C k.2} :=
      ((hD k.1).preimage (hemb.continuous.comp hev)).inter
        ((isClosed_setOf_exists_mem continuous_snd (hC k.2)).preimage continuous_snd)
    have hs (v) (hv : e (stripForm v centre) ∈ D k.1) := mem_iInter.1 (hSs.le (hDr k.1 hv))
    convert hc.inter (isClosed_iInter fun i => ((h i).contMDiffOn.continuousOn.comp
      hev.continuousOn fun v hv => hs v.2 hv.1 i).preimage_isClosed_of_isClosed hc
        (isClosed_singleton (x := (0 : ℂ)))) using 1
    ext v
    simp only [𝒬, centrePairs, fibre, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      Function.comp_apply, mem_singleton_iff]
    exact ⟨fun h => ⟨h.2, fun i => ⟨h.2, (h.1 i).2⟩⟩,
      fun h => ⟨fun i => ⟨hs v.2 h.1.1 i, (h.2 i).2⟩, h.1⟩⟩
  have key (k : ℕ × ℕ) := (isPathStock_shearedOff hUO htame).exists_isGδ_dense_of_mem_conditions hT
    hfred hp hp' T (F := κ → ℂ) (𝒬 := 𝒬 k) (𝒬' := centrePairs P h) (fun v hv => hv.1)
    (fun A A₁ v v₁ _ hv hA _ => (h𝒬 k).mem_of_tendsto hv (.of_forall fun n => (hA n).1))
    (𝒞 := fun x y => centreConditions P 4 h _ _ _ x y) fun A hA x y v hv𝒬 hu _ => by
      have hne := hv𝒬.2.2.imp fun z hz => hCr _ hz
      obtain ⟨q₀, hq₀, hqU⟩ := hmeet A hA x y v.2 hu hne
      have hxy := snd_ne_of_notMem_restRegion hA.1 hu hne
      have hAt := htame A hA
      have hAf := hfred A hA
      rw [movingSet_id] at hT hu hAt hAf ⊢
      have hv := isDiscBetween_basePart hA.1 hu
      obtain ⟨φ, k, hk⟩ := exists_isCutOutWithIndex_planes hv
      exact (hasClock_planes hv hxy).exists_centreDirections hT _ hAt hA.1 hAf hp hp' hu
        isAlmostComplexPath_complexStructurePath_planePair hk hU hq₀ hqU hv𝒬.1 (hh _ hv𝒬.1)
  choose G hG hGd hreg using key
  refine ⟨⋂ k, G k, .iInter hG, dense_iInter_of_Gδ hG hGd, fun A hA x y u hu hne hj => ?_⟩
  have hxy := snd_ne_of_notMem_restRegion A.2.1 hu hne
  obtain ⟨z, hz⟩ := hne
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hCu.ge hz)
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hDu.ge (hSs.ge (mem_iInter.2 fun i => (hj i).1)))
  obtain ⟨L₀, hL₀, hr⟩ := hreg (l, k) A (mem_iInter.1 hA (l, k)) x y ((0 : P), u) ⟨hj, hl, z, hk⟩ hu
    ⟨⟨-Complex.I, by simp⟩, ⟨Complex.I, by simp⟩, fun h => hxy <| congrArg Prod.snd <|
      (hu.isWhitneyDisk.1 _ rfl).symm.trans (h.trans (hu.isWhitneyDisk.2.1 _ rfl))⟩
  exact areRegularAt_of_mem_centreConditions hT (htame _ A.2) hp hp' hL₀ hr hu

end SymplecticKhovanov
