/-
The path from the linearised equations of pairs to those of the blow-up.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedSolution
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedPoints
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# From pairs to the blow-up along a trajectory

The linearised equations of pairs along a flow line and those of the blow-up along the trajectory
above it are connected by a path of equations.  It has the same properties at all times: the limits
depend on the critical points only, they have no imaginary eigenvalue, and the decaying solutions
are zero if they satisfy conditions that separate the variations of pairs modulo gauge.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsPointPath hn q c b`: the path at a point.
* `FurtherProofs.MonopoleKnot.SeparatesVariations he u q x y z t₀ Λ`: conditions which separate
  the decaying variations modulo gauge.
* `FurtherProofs.MonopoleKnot.IsTrajectoryPath hT q γ x y t₀ b b' P K B`: the path along a
  trajectory.

## Main result

* `FurtherProofs.MonopoleKnot.exists_isTrajectoryPath`: the paths exist.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction)
open scoped Manifold ContDiff BoundedContinuousFunction unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

/-- The bounded operators `b z` start at the extended Hessian of the pair below the point `c` and
end at the operator of `c`, both up to the free operator. -/
structure IsPointPath (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (c : BlownUp Y)
    (b : I → Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)) :
    Prop where
  apply_zero (v w : FrameFields he SpinorPair) :
    extendedSection (pairHessian he u q c.blowDown (extendedSection.symm ⇑v)) =
      ⇑(w - freeOperator hn v) → b 0 v = w
  apply_one (v w : FrameFields he SpinorPair) :
    extendedSection (extendedHessian he u q c (extendedSection.symm ⇑v)) =
      ⇑(w - freeOperator hn v) → b 1 v = w

variable (he u q) in
/-- The map `Λ` of the triples at the time `t₀` vanishes on functions and gauge directions, and each
decaying variation along `z` where it vanishes is a gauge direction. -/
structure SeparatesVariations {W : Type*} [Zero W] (x y : MonopoleFloer.Field Y)
    (z : ℝ → MonopoleFloer.Field Y) (t₀ : ℝ) (Λ : FrameFields he SpinorPair → W) : Prop where
  eq_zero (v : FrameFields he SpinorPair) (g : Y → ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
    (extendedSection.symm ⇑v).2 = orbitDirection he u (z t₀) g → Λ v = 0
  exists_eq_orbitDirection (w : ℝ → MonopoleFloer.Field Y) : DecaysBetween he u x y w →
    pairFlow he u q z w = 0 → ∀ v : FrameFields he SpinorPair,
      (extendedSection.symm ⇑v).2 = w t₀ → Λ v = 0 →
        ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ t, w t = orbitDirection he u (z t) g

/-- The operators `-T + K z t`, where `T` is the free operator, connect the extended Hessians of the
pairs below the trajectory `γ` with the operators of its points.  The operators `K z t` have the
bounded extensions `B z t` with the limits `b z` and `b' z`.  The maps `P z` connect the identity
with the map from variations of the blow-up to variations of pairs at the time `t₀`, and conditions
that separate the variations of pairs are injective on their values at decaying solutions. -/
structure IsTrajectoryPath (hT : SolvableOperator (freeOperator hn))
    (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (γ : ℝ → BlownUp Y)
    (x y : MonopoleFloer.Field Y) (t₀ : ℝ) (b b' P : I →
      Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair))
    (K : I → ℝ → End ℝ (FrameFields he SpinorPair)) (B : I → ℝ →ᵇ
      Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)) :
    Prop where
  continuous_term : Continuous B
  isOrderZero (z : I) : IsOrderZero hT (K z) (B z)
  isPointPath (t : ℝ) : IsPointPath hn q (γ t) fun z => B z t
  tendsto_atBot (z : I) : Tendsto (B z) atBot (𝓝 (b z))
  tendsto_atTop (z : I) : Tendsto (B z) atTop (𝓝 (b' z))
  continuous_map : Continuous P
  map_zero : P 0 = .id ℝ _
  map_one (v w : FrameFields he SpinorPair) :
    extendedSection (spread e (γ t₀) (extendedSection.symm ⇑v)) = ⇑w → P 1 v = w
  eq_zero (z : I) {r : ℝ} : 0 < r → ∀ v ∈ InstantonKnot.weightedPaths hT (-r) r,
    SolvesPath (freeOperator hn) (K z) 0 v →
      ∀ {k : ℕ} {Λ : FrameFields he SpinorPair →ₗ[ℝ] Fin k → ℝ},
        SeparatesVariations he u q x y (fun t => (γ t).blowDown) t₀ Λ →
          (∀ w : FrameFields he SpinorPair, P z (v t₀) = w → Λ w = 0) → v = 0

section Oriented

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)} {c : BlownUp Y}

omit [T2Space Y] in
/-- The path of a point consists of the terms of order zero. -/
theorem isPointPath_of_eq (hq : IsSmoothMap q) (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0)
    {b : I → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)}
    (h : ∀ (z : I) (v : FrameFields e.isFrame SpinorPair), b z v = (mixedTerm hn hq hc hr z v :
      Completion (FrameFields e.isFrame SpinorPair))) : IsPointPath hn q c b := by
  refine ⟨fun v w hw => ?_, fun v w hw => ?_⟩
  · have h1 := LinearMap.congr_fun (freeOperator_sub_pairTerm (he := e.isFrame) hn hq
      (isSmoothField_blowDown hc.1)) v
    have h2 : sliceOperator hn hq (isSmoothField_blowDown hc.1) v = w - freeOperator hn v :=
      FrameFields.ext' hw
    rw [LinearMap.sub_apply, LinearMap.neg_apply, h2, neg_sub, sub_right_inj] at h1
    rw [h, Icc.coe_zero, mixedTerm_zero, h1]
  · have h1 : pointTerm hn hq hc hr v - freeOperator hn v = w - freeOperator hn v :=
      FrameFields.ext' ((extendedSection_extendedHessian hn hq hc hr
        (extendedSection.apply_symm_apply ⇑v)).symm.trans hw)
    rw [h, Icc.coe_one, mixedTerm_one, sub_left_inj.1 h1]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) (hq : IsTame e.isFrame u q)
  (hc : IsConfiguration e.toFun c)

include hu hu0 hT

/-- The stretchings on the path are bounded. -/
theorem exists_continuous_stretch (r : ℝ) :
    ∃ P : I → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair), Continuous P ∧ P 0 = .id ℝ _ ∧
      ∀ (z : I) (v : FrameFields e.isFrame SpinorPair), P z v =
        (stretch e (spinorField e hc.1.2) (1 - z + z * r) v :
          Completion (FrameFields e.isFrame SpinorPair)) := by
  let R := termExtension hT ⟨_, const_mem_convergingTerms (stretch_mem_adjointableTerms hu hu0 hn hT
    (spinorField e hc.1.2) r)⟩ 0
  have hR (v : FrameFields e.isFrame SpinorPair) : R v = (stretch e (spinorField e hc.1.2) r v :
    Completion (FrameFields e.isFrame SpinorPair)) := (isOrderZero_termExtension _).apply_coe 0 v
  refine ⟨fun z => (1 - (z : ℝ)) • .id ℝ _ + (z : ℝ) • R, by fun_prop, by simp, fun z v => ?_⟩
  rw [← smul_one_add_smul_stretch, add_apply, smul_apply, smul_apply, hR,
    ContinuousLinearMap.id_apply, ← Completion.coe_smul, ← Completion.coe_smul,
    ← Completion.coe_add]
  rfl

/-- The operators on the path at a single point. -/
theorem exists_continuous_mixedTerm [ConnectedSpace Y] (hr : c.radius ≠ 0) :
    ∃ b : I → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair), Continuous b ∧
      ∀ (z : I) (v : FrameFields e.isFrame SpinorPair), b z v =
        (mixedTerm hn hq.isSmoothMap hc hr z v :
          Completion (FrameFields e.isFrame SpinorPair)) := by
  have h := isConvergingPoints_const (hT := hT) hq.isSmoothMap hc hr
  obtain ⟨B, hB, hBz⟩ := h.exists_continuous_mixedTerm hu hu0 hq
  exact ⟨fun z => B z 0, (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).continuous.comp hB,
    fun z v => (hBz z).1.apply_coe 0 v⟩

omit [T2Space Y] hu hu0 hT in
/-- Stretchings are the maps from variations of the blow-up to variations of pairs. -/
theorem stretch_eq_of_spread {v w : FrameFields e.isFrame SpinorPair}
    (h : extendedSection (spread e.toFun c (extendedSection.symm ⇑v)) = ⇑w) :
    stretch e (spinorField e hc.1.2) c.radius v = w := by
  have h1 := extendedSection_spread (e := e) (c := c) ⟨contMDiff_const, contMDiff_const, hc.1.2⟩
    (isSmoothExtended_symm v.contMDiff)
  refine FrameFields.ext' (Eq.trans ?_ (h1.symm.trans h))
  rw [show tripleField e _ = v from FrameFields.ext' (extendedSection.apply_symm_apply ⇑v)]
  rfl

variable [ConnectedSpace Y] {δ : EReal → BlownUp Y} in
/-- The operators along converging points. -/
theorem IsConvergingPoints.exists_isTrajectoryPath (h : IsConvergingPoints hT hq.isSmoothMap δ)
    (hγ : IsSmoothTangentPath (coordinates fun t : ℝ => δ t))
    (hflow : ∀ t : ℝ, tangentTimeDeriv (coordinates fun t : ℝ => δ t) t =
      -blownGradient e.isFrame u q (δ t)) (hx : IsMonopole e.isFrame u q (δ ⊥).blowDown)
    (hy : IsMonopole e.isFrame u q (δ ⊤).blowDown) (hz : IsFlowLine e.isFrame u q (δ ⊥).blowDown
      (δ ⊤).blowDown fun t : ℝ => (δ t).blowDown) (t₀ : ℝ)
    {b b' : I → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)}
    (hb : ∀ (z : I) (v : FrameFields e.isFrame SpinorPair), b z v =
      (mixedTerm hn hq.isSmoothMap (h.isConfiguration ⊥) (h.radius_ne_zero ⊥) z v :
        Completion (FrameFields e.isFrame SpinorPair)))
    (hb' : ∀ (z : I) (v : FrameFields e.isFrame SpinorPair), b' z v =
      (mixedTerm hn hq.isSmoothMap (h.isConfiguration ⊤) (h.radius_ne_zero ⊤) z v :
        Completion (FrameFields e.isFrame SpinorPair))) :
    ∃ P K B, IsTrajectoryPath hT q (fun t : ℝ => δ t) (δ ⊥).blowDown (δ ⊤).blowDown t₀ b b'
      P K B := by
  obtain ⟨B, hB, hBz⟩ := h.exists_continuous_mixedTerm hu hu0 hq
  obtain ⟨P, hP, hP0, hPz⟩ :=
    exists_continuous_stretch hu hu0 hT (h.isConfiguration t₀) (δ t₀).radius
  refine ⟨P, fun z t => mixedTerm hn hq.isSmoothMap (h.isConfiguration t) (h.radius_ne_zero t) z, B,
    hB, fun z => (hBz z).1, fun t => isPointPath_of_eq hq.isSmoothMap (h.isConfiguration t)
      (h.radius_ne_zero t) fun z v => (hBz z).1.apply_coe t v, fun z => ?_, fun z => ?_, hP, hP0,
        fun v w hw => ?_, fun z r hr₀ v hv hs k Λ hΛ h0 => ?_⟩
  · obtain ⟨B₀, B₁, h2, -, h3, -⟩ := (hBz z).2
    rwa [← eq_of_forall_coe fun v => (h3 v).trans (hb z v).symm]
  · obtain ⟨B₀, B₁, -, h2, -, h3⟩ := (hBz z).2
    rwa [← eq_of_forall_coe fun v => (h3 v).trans (hb' z v).symm]
  · rw [hPz, Icc.coe_one, sub_self, zero_add, one_mul,
      stretch_eq_of_spread (h.isConfiguration t₀) hw]
  · exact h.eq_zero_of_solvesPath hu hu0 hq hγ hflow hx hy hz z hr₀ hv hs hΛ.eq_zero
      hΛ.exists_eq_orbitDirection (h0 _ (hPz z (v t₀)))

omit hc in
include hq in
/-- The operators on the path at all points. -/
private theorem exists_forall_mixedTerm [ConnectedSpace Y] : ∃ b : BlownUp Y → I →
      Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair),
    ∀ c (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0), Continuous (b c) ∧
      ∀ (z : I) (v : FrameFields e.isFrame SpinorPair), b c z v =
        (mixedTerm hn hq.isSmoothMap hc hr z v : Completion _) := by
  classical
  choose b hb using fun (c : BlownUp Y) (h : IsConfiguration e.toFun c ∧ c.radius ≠ 0) =>
    exists_continuous_mixedTerm hu hu0 hT hq h.1 h.2
  refine ⟨fun c => if h : _ then b c h else 0, fun c hc hr => ?_⟩
  simp only [hc, hr, ne_eq, not_false_eq_true, and_self, dif_pos]
  exact hb c ⟨hc, hr⟩

end Oriented

variable [ConnectedSpace Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hT : SolvableOperator (freeOperator (he := he) hn)) (hq : IsTame he u q)

include hu hq in
/-- **From the equations of pairs to those of the blow-up.**  Gauge transformations carry the limits
along. -/
theorem exists_isTrajectoryPath : ∃ b : BlownUp Y → I →
      Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair),
    (∀ c, IsNondegenerate he u q c → c.radius ≠ 0 → Continuous (b c) ∧ IsPointPath hn q c (b c) ∧
      ∀ z, HasGap (freeOperator hn) 0 (b c z)) ∧
    (∀ {a a' : CriticalClass he u q} {γ : ℝ → BlownUp Y} {c c' : BlownUp Y},
      IsTrajectory he u q a a' γ → IsCriticalPoint he u q c → IsCriticalPoint he u q c' →
      c.radius ≠ 0 → c'.radius ≠ 0 → TendsToPoint e atBot γ c → TendsToPoint e atTop γ c' →
      ∀ t₀ : ℝ, ∃ P K B,
        IsTrajectoryPath hT q γ c.blowDown c'.blowDown t₀ (b c) (b c') P K B) ∧
    ∀ {c c' : BlownUp Y} {g : Y → ℂ} (hg : g ∈ gaugeGroup Y), c' = c.gauge (e := e) he u g →
      IsCriticalPoint he u q c → IsCriticalPoint he u q c' → c.radius ≠ 0 →
      ∀ z, CarriesTerm (-freeOperator hn) (turnFields hn hu0 hg) (b c z) (b c' z) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨b, hb⟩ := exists_forall_mixedTerm hu hu0 hT hq
  refine ⟨b, fun c hN hr => ?_, fun {a a' γ c c'} hγ hc hc' hr hr' h₀ h₁ t₀ => ?_,
    fun {c c' g} hg h hc hc' hr z => ?_⟩
  · obtain ⟨h1, h2⟩ := hb c hN.1.1 hr
    exact ⟨h1, isPointPath_of_eq hq.isSmoothMap hN.1.1 hr h2, fun z =>
      hasGap_mixedTerm hu hu0 hT hq hr hN z (h2 z)⟩
  · have hx := (isCriticalPoint_iff hc.1 hr).1 hc
    have hy := (isCriticalPoint_iff hc'.1 hr').1 hc'
    have hz := isFlowLine_blowDown hu hu0 hq hγ hc.1 hc'.1 h₀ h₁
    obtain ⟨δ, h0, h1, ht, h⟩ : ∃ δ : EReal → BlownUp Y, δ ⊥ = c ∧ δ ⊤ = c' ∧
        (fun t : ℝ => δ t) = γ ∧ IsConvergingPoints hT hq.isSmoothMap δ :=
      ⟨_, rfl, rfl, rfl, isConvergingPoints_of_isTrajectory hu hu0 hq hγ hc hc' hr hr' h₀ h₁⟩
    subst h0 h1 ht
    exact h.exists_isTrajectoryPath hu hu0 hT hq hγ.1 hγ.2.2.1 hx hy hz t₀ (hb _ _ _).2 (hb _ _ _).2
  · subst h
    exact carriesTerm_mixedTerm hn hu0 hg hq hc hc' hr z ((hb _ _ _).2 z) ((hb _ _ _).2 z)

end FurtherProofs.MonopoleKnot
