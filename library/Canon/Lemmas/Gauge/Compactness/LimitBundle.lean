/-
The limit bundle of a sequence of instantons and the isomorphisms off the bubble points.
-/
import Canon.Gauge.MatrixBundle.FourManifold
import Canon.Lemmas.Gauge.Compactness.PunctureTrivialisation
import Canon.Lemmas.Gauge.MatrixBundle.BallTrivialisation
import Canon.Lemmas.Gauge.Patching.GaugeTrivialisation
import Canon.Lemmas.Gauge.Patching.IsomorphismConvergence
import Canon.Lemmas.Gauge.Patching.LimitValues
import Canon.Lemmas.Gauge.Patching.LocalGaugeIsomorphism
import Canon.Lemmas.Gauge.Patching.PunctureBalls
import Canon.Lemmas.Gauge.Patching.SpecialUnitary
import Canon.Lemmas.Gauge.SimpleGroup

/-!
# The limit bundle

Let connections on an `SU(2)`-bundle over a closed four-manifold have, on countably many chart
domains covering the complement of finitely many points, local gauges in which their forms
converge, to anti-self-dual forms of integrable energy density.  Along a subsequence the limit
forms are those of an anti-self-dual connection on a bundle over all of the manifold, and
isomorphisms of this bundle with the given one off the points carry the connections to it with
all derivatives on compact sets.

## Main results

* `Gauge.Compactness.exists_limit_bundle`: the bundle, the connection and the isomorphisms.
-/

open Set Metric Filter Module MeasureTheory
open scoped Manifold ContDiff Topology Ring Bundle Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.Compactness

open SmoothConvergence GaugePatching Gauge.MatrixBundle

universe u w

/-- The index `f n ≤ n` can be chosen to tend to infinity with `Q (f n) n`, when `Q m` holds
eventually for each `m` and `Q 0` always. -/
theorem exists_diagonal_index {Q : ℕ → ℕ → Prop} (h0 : ∀ n, Q 0 n)
    (hQ : ∀ m, ∀ᶠ n in atTop, Q m n) :
    ∃ f : ℕ → ℕ, (∀ n, Q (f n) n) ∧ Tendsto f atTop atTop := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun m => Q m n) n,
    fun n => Nat.findGreatest_spec (P := fun m => Q m n) (Nat.zero_le n) (h0 n),
    tendsto_atTop.2 fun m => ?_⟩
  filter_upwards [hQ m, eventually_ge_atTop m] with n hn hmn
  exact Nat.le_findGreatest hmn hn

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A limit form read in its chart is the form it comes from. -/
theorem ofSubsingleton_symm_formInChartB_limitForm {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {c : M} {α : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] 𝔸}
    {form : (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 1]→L[ℝ] 𝔸} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ (extChartAt (𝓡 4) c).target)
    (hform : form ((extChartAt (𝓡 4) c).symm z) =
      limitForm (𝓡 4) c α ((extChartAt (𝓡 4) c).symm z)) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) 𝔸 (0 : Fin 1)).symm
      (Manifold.formInChartB (𝓡 4) c form z) = α z := by
  have hs : (extChartAt (𝓡 4) c).symm z ∈ (extChartAt (𝓡 4) c).source :=
    (extChartAt (𝓡 4) c).map_target hz
  have hcs : (extChartAt (𝓡 4) c).symm z ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) c).source := by
    rwa [← extChartAt_source (𝓡 4)]
  ext1 v
  show Manifold.formInChartB (𝓡 4) c form z (fun _ => v) = _
  rw [Manifold.formInChart_apply, hform]
  show α (extChartAt (𝓡 4) c ((extChartAt (𝓡 4) c).symm z))
    (mfderiv (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (extChartAt (𝓡 4) c)
      ((extChartAt (𝓡 4) c).symm z) _) = _
  rw [(extChartAt (𝓡 4) c).right_inv hz]
  refine congrArg (α z) ?_
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hcs]
  exact (tangentCoordChange_comp
    ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans (tangentCoordChange_self hs)

/-- The Hodge star at a point depends only on the form at that point. -/
theorem hodgeStar_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M)
    {η η' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] F} {x : M} (h : η x = η' x) :
    Manifold.hodgeStar g o 2 η x = Manifold.hodgeStar g o 2 η' x := by
  simp [Manifold.hodgeStar, h]

/-- Bundles with local gauges over the set off closed coordinate balls whose transition functions
are those of the second bundle, and a member of the second cover round each centre, have a map
between them off the centres, the inverse of the gauges off slightly larger balls. -/
theorem exists_isCocycleMap_off_points [T2Space M]
    {P P' : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hG : ∀ b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit b ∧ b⁻¹ʳ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {k : ℕ} {e : Fin k → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (he : ∀ s, ChartBridge.IsSmoothChart (e s)) {pt : Fin k → M}
    (hpt : ∀ s, pt s ∈ (e s).source ∧ e s (pt s) = 0) {R : ℝ}
    (htarget : ∀ s, closedBall (0 : EuclideanSpace ℝ (Fin 4)) R ⊆ (e s).target)
    (hdisj : Pairwise fun s t => Disjoint ((e s).source ∩ e s ⁻¹' ball 0 R)
      ((e t).source ∩ e t ⁻¹' ball 0 R))
    {r ρ R₁ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R₁) (hR : R₁ ≤ R) (jin : Fin k → P'.ι)
    (hjin : ∀ s, ∀ x ∈ (e s).source, ‖e s x‖ < R₁ → x ∈ P'.baseSet (jin s))
    {κ : Type*} (j : κ → P'.ι) (hcov : outsideClosedBalls e r ⊆ ⋃ a, P'.baseSet (j a))
    (τ : κ → P.ι → M → Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : ∀ a, P.IsLocalGauge (outsideClosedBalls e r ∩ P'.baseSet (j a)) (τ a))
    (htrans : ∀ a b, ∀ x ∈ outsideClosedBalls e r ∩ (P'.baseSet (j a) ∩ P'.baseSet (j b)),
      P.gaugeTransition (τ a) (τ b) x = P'.transition (j a) (j b) x) :
    ∃ f : P.ι → P'.ι → M → Matrix (Fin 2) (Fin 2) ℂ,
      IsCocycleMap (E := EuclideanSpace ℝ (Fin 4)) (Matrix.specialUnitaryGroup (Fin 2) ℂ)
        P.baseSet P.transition P'.baseSet P'.transition {x | ∀ s, x ≠ pt s} f ∧
      ∀ i a, ∀ x ∈ outsideClosedBalls e r ∩ P.baseSet i ∩ P'.baseSet (j a),
        (∀ s, x ∈ (e s).source → ρ ≤ ‖e s x‖) → f i (j a) x = (τ a i x)⁻¹ʳ := by
  have hR0 : 0 < R := (hr.trans (hrρ.trans hρR)).trans_le hR
  choose θ hθ using fun s => exists_isLocalGauge_ball P (he s) hR0 (htarget s)
  have hWo : IsOpen (outsideClosedBalls e r) := isOpen_outsideClosedBalls e fun s =>
    (closedBall_subset_closedBall ((hrρ.trans hρR).le.trans hR)).trans (htarget s)
  obtain ⟨f₁, hf₁, hf₁eq⟩ := MatrixBundle.exists_isCocycleMap_of_localGauges hG j hWo hcov τ hτ
    htrans
  have hB : ∀ s, ∀ x ∈ (e s).source ∩ e s ⁻¹' (ball 0 R₁ \ {0}),
      x ∈ (e s).source ∩ e s ⁻¹' ball 0 R ∧ x ∈ P'.baseSet (jin s) := fun s x hx =>
    ⟨⟨hx.1, ball_subset_ball hR hx.2.1⟩, hjin s x hx.1 (mem_ball_zero_iff.1 hx.2.1)⟩
  have hsub : ∀ s, (e s).source ∩ e s ⁻¹' ball 0 R₁ ⊆ (e s).source ∩ e s ⁻¹' ball 0 R := fun s =>
    inter_subset_inter_right _ (preimage_mono (ball_subset_ball hR))
  obtain ⟨f₂, hf₂, hf₂eq⟩ := exists_extension_complement (U := P.baseSet) (g := P.transition)
    (V := P'.baseSet) (g' := P'.transition) hG P.isOpen_baseSet P'.isOpen_baseSet e
    (fun s => (he s).contMDiffOn) (fun s => (he s).contMDiffOn_symm) pt hpt hr.le hrρ hρR
    (fun s => (ball_subset_ball hR).trans (ball_subset_closedBall.trans (htarget s)))
    (fun s t hst => (hdisj hst).mono (hsub s) (hsub t))
    (fun x _ => ⟨P.exists_mem x, P'.exists_mem x⟩) hWo (fun x hx => hx) hf₁ θ
    (fun s => ⟨fun i => ((hθ s).contMDiffOn i).mono fun x hx => ⟨(hB s x hx.1).1, hx.2⟩,
      fun i x hx => (hθ s).mem i x ⟨(hB s x hx.1).1, hx.2⟩,
      fun i l x hx => (hθ s).mul_eq i l x ⟨(hB s x hx.1).1, hx.2⟩⟩)
    (fun s => P'.transition (jin s))
    (fun s => ⟨fun l => (P'.contMDiffOn_transition (jin s) l).mono fun x hx =>
        ⟨(hB s x hx.1).2, hx.2⟩,
      fun l x hx => P'.transition_mem _ l x ⟨(hB s x hx.1).2, hx.2⟩,
      fun l l' x hx => P'.transition_mul _ l l' x ⟨⟨(hB s x hx.1).2, hx.2.1⟩, hx.2.2⟩⟩)
  exact ⟨f₂, hf₂, fun i a x hx hxρ => (hf₂eq x hxρ i _).trans (hf₁eq i a x hx)⟩

/-- Local gauges with the transition functions of a cocycle make it trivial in the coordinates of
an annulus in a chart. -/
theorem exists_isTrivialisation_annulus
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hG : ∀ b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit b ∧ b⁻¹ʳ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {κ : Type*} {U : κ → Set M} (hU : ∀ a, IsOpen (U a))
    {gl : κ → κ → M → Matrix (Fin 2) (Fin 2) ℂ}
    (hgl : ∀ a b, ∀ x ∈ U a ∩ U b, gl a b x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (gl a b) x)
    (hcoc : ∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d, gl a b x * gl b d x = gl a d x)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} (he : ChartBridge.IsSmoothChart e)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hball : closedBall 0 R ⊆ e.target) {W : Set M}
    (hW : ∀ x ∈ e.source, r < ‖e x‖ → ‖e x‖ < R → x ∈ W) {F : Set κ}
    (hcov : W ⊆ ⋃ a ∈ F, U a) {τ : κ → P.ι → M → Matrix (Fin 2) (Fin 2) ℂ}
    (hτ : ∀ a ∈ F, P.IsLocalGauge (W ∩ U a) (τ a))
    (htrans : ∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ W ∩ (U a ∩ U b),
      P.gaugeTransition (τ a) (τ b) x = gl a b x) :
    ∃ t, IsTrivialisation (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (fun a => e.target ∩ e.symm ⁻¹' U a) (fun a b z => gl a b (e.symm z))
      {y : EuclideanSpace ℝ (Fin 4) | r < ‖y‖ ∧ ‖y‖ < R} t := by
  obtain ⟨θ, hθ⟩ := exists_isLocalGauge_ball P he (hr.trans_lt hrR) hball
  set Wa : Set M := e.source ∩ e ⁻¹' {y | r < ‖y‖ ∧ ‖y‖ < R}
  have hWaW : Wa ⊆ W := fun x hx => hW x hx.1 hx.2.1 hx.2.2
  have hWab : Wa ⊆ e.source ∩ e ⁻¹' ball 0 R := fun x hx => ⟨hx.1, mem_ball_zero_iff.2 hx.2.2⟩
  obtain ⟨t, ht⟩ := exists_isTrivialisationM_of_localGauges (P := P) (W := Wa) (gl := gl)
    (τ := τ) (F := F) (θ := θ) hG hU hgl hcoc
    (e.isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)))
    ⟨fun i => (hθ.contMDiffOn i).mono fun x hx => ⟨hWab hx.1, hx.2⟩,
      fun i x hx => hθ.mem i x ⟨hWab hx.1, hx.2⟩,
      fun i l x hx => hθ.mul_eq i l x ⟨hWab hx.1, hx.2⟩⟩
    (hWaW.trans hcov)
    (fun a ha => ⟨fun i => ((hτ a ha).contMDiffOn i).mono fun x hx =>
        ⟨⟨hWaW hx.1.1, hx.1.2⟩, hx.2⟩,
      fun i x hx => (hτ a ha).mem i x ⟨⟨hWaW hx.1.1, hx.1.2⟩, hx.2⟩,
      fun i l x hx => (hτ a ha).mul_eq i l x ⟨⟨hWaW hx.1.1, hx.1.2⟩, hx.2⟩⟩)
    (fun a ha b hb x hx => htrans a ha b hb x ⟨hWaW hx.1, hx.2⟩)
  refine ⟨_, ht.inCoordinates he.contMDiffOn_symm
    (fun z hz => hball (mem_closedBall_zero_iff.2 hz.2.le)) fun z hz => ?_⟩
  have hzt : z ∈ e.target := hball (mem_closedBall_zero_iff.2 hz.2.le)
  refine ⟨e.map_target hzt, ?_⟩
  rw [mem_preimage, e.right_inv hzt]
  exact hz

/-- A cocycle with anti-self-dual forms and fillings round finitely many points which it leaves
out give an anti-self-dual connection on a bundle over the manifold, with the members of the
cocycle and one member round each point. -/
theorem exists_filled_bundle
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M)
    (hG : ∀ b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit b ∧ b⁻¹ʳ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {κ : Type} {U : κ → Set M} (hU : ∀ a, IsOpen (U a))
    {gl : κ → κ → M → Matrix (Fin 2) (Fin 2) ℂ}
    (hgl : ∀ a b, ∀ x ∈ U a ∩ U b, gl a b x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (gl a b) x)
    (hgl1 : ∀ a, ∀ x ∈ U a, gl a a x = 1)
    (hcoc : ∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d, gl a b x * gl b d x = gl a d x)
    {form : κ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hsmooth : ∀ a x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 4) x₀ (form a))
      ((extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' U a))
    (hmem : ∀ a, ∀ x ∈ U a, ∀ v,
      form a x v ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hcompat : ∀ a b, ∀ x ∈ U a ∩ U b, ∀ v : TangentSpace (𝓡 4) x,
      form b x ![v] = gl b a x * form a x ![v] * gl a b x +
        gl b a x * NormedSpace.fromTangentSpace (gl a b x)
          (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (gl a b) x v))
    (hASD : ∀ a, ∀ x ∈ U a, Manifold.hodgeStar g o 2
      (Manifold.extDeriv (𝓡 4) (form a) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (form a) (form a)) x =
      -((Manifold.extDeriv (𝓡 4) (form a) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (form a) (form a)) x))
    {k : ℕ} {V : Fin k → Set M} {t : Fin k → κ → M → Matrix (Fin 2) (Fin 2) ℂ}
    {B : Fin k → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hVo : ∀ s, IsOpen (V s)) (hVd : ∀ s s', s ≠ s' → Disjoint (V s) (V s'))
    (hcov : ∀ x, (∃ a, x ∈ U a) ∨ ∃ s, x ∈ V s)
    (hfill : ∀ s, IsPunctureFilling g o U gl form (V s) (t s) (B s)) :
    ∃ (P' : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (A' : P'.Connection)
      (jo : κ → P'.ι) (ji : Fin k → P'.ι), A'.IsAntiSelfDual g o ∧
      (∀ a, P'.baseSet (jo a) = U a) ∧ (∀ s, P'.baseSet (ji s) = V s) ∧
      (∀ a b, P'.transition (jo a) (jo b) = gl a b) ∧
      ∀ a, ∀ x ∈ U a, A'.form (jo a) x = form a x := by
  let D : FillingData (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) (ULift.{w} κ)
      (ULift.{w} (Fin k)) :=
    { outer := fun a => U a.down
      inner := fun s => V s.down
      isOpen_outer := fun a => hU _
      isOpen_inner := fun s => hVo _
      disjoint_inner := fun s s' hs => hVd _ _ fun h => hs (ULift.ext _ _ h)
      exists_mem := fun x =>
        (hcov x).imp (fun ⟨a, ha⟩ => ⟨⟨a⟩, ha⟩) fun ⟨s, hs⟩ => ⟨⟨s⟩, hs⟩
      trans := fun a b => gl a.down b.down
      contMDiffOn_trans := fun a b x hx => (hgl _ _ x hx).2.contMDiffWithinAt
      trans_mem := fun a b x hx => (hgl _ _ x hx).1
      trans_self := fun a => hgl1 _
      trans_mul := fun a b d => hcoc _ _ _
      form := fun a => form a.down
      smoothOn_form := fun a => hsmooth _
      form_mem := fun a => hmem _
      form_compatible := fun a b => hcompat _ _
      triv := fun s a => t s.down a.down
      contMDiffOn_triv := fun s a => (hfill s.down).contMDiffOn_triv _
      triv_mem := fun s a => (hfill s.down).triv_mem _
      triv_mul := fun s a b => (hfill s.down).triv_mul _ _
      innerForm := fun s => B s.down
      smoothOn_innerForm := fun s => (hfill s.down).smoothOn_innerForm
      innerForm_mem := fun s => (hfill s.down).innerForm_mem
      innerForm_compatible := fun s a => (hfill s.down).innerForm_compatible _ }
  refine ⟨D.bundle hG, D.connection hG, fun a => Sum.inl ⟨a⟩, fun s => Sum.inr ⟨s⟩,
    fun i x hx => ?_, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun a x hx =>
      D.filledForm_inl (a := ⟨a⟩) hx⟩
  cases i with
  | inl a =>
    rw [hodgeStar_congr g o (D.curvature_inl hG hx)]
    exact (hASD a.down x hx).trans (congrArg Neg.neg (D.curvature_inl hG hx).symm)
  | inr s =>
    rw [hodgeStar_congr g o (D.curvature_inr hG hx)]
    exact ((hfill s.down).antiSelfDual x hx).trans
      (congrArg Neg.neg (D.curvature_inr hG hx).symm)

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **The limit bundle.**  Convergent local gauges off finitely many points, with anti-self-dual
limits of integrable energy density, give along a subsequence an anti-self-dual connection on a
bundle over the manifold to which the connections converge under isomorphisms off the points. -/
theorem exists_limit_bundle
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M)
    {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} {A : ℕ → P.Connection}
    {S : Finset M} {κ : Type} [Countable κ] {U : κ → Set M} (hU : ∀ a, IsOpen (U a))
    {c : κ → M} (hUc : ∀ a, U a ⊆ (extChartAt (𝓡 4) (c a)).source)
    (hUS : ∀ a, ∀ x ∈ U a, x ∉ S) (hcov : ∀ x ∉ S, ∃ a, x ∈ U a)
    {σ : ℕ → κ → P.ι → M → Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : ∀ a, ∀ᶠ n in atTop, P.IsLocalGauge (U a) (σ n a))
    {α : κ → EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hα : ∀ a, ∀ y ∈ U a, TendstoNear atTop (fun n => (A n).gaugedForm (σ n a) (c a)) (α a)
      (extChartAt (𝓡 4) (c a) y))
    (hASD : ∀ a, ∀ x ∈ U a, Manifold.hodgeStar g o 2
      (Manifold.extDeriv (𝓡 4) (limitForm (𝓡 4) (c a) (α a)) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (limitForm (𝓡 4) (c a) (α a))
        (limitForm (𝓡 4) (c a) (α a))) x =
      -((Manifold.extDeriv (𝓡 4) (limitForm (𝓡 4) (c a) (α a)) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (limitForm (𝓡 4) (c a) (α a))
        (limitForm (𝓡 4) (c a) (α a))) x))
    {d : M → ℝ} (hd : Integrable d (Riemannian.volumeMeasure g))
    (hdens : ∀ a, ∀ x ∈ U a, d x =
      letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
      haveI : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
        inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
      let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) x)
      2⁻¹ * ∑ i, ∑ j, ∑ p, ∑ q, ‖(Manifold.extDeriv (𝓡 4) (limitForm (𝓡 4) (c a) (α a)) +
        Manifold.wedgeOne (𝓡 4) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
          (limitForm (𝓡 4) (c a) (α a)) (limitForm (𝓡 4) (c a) (α a))) x
          ![b i, b j] p q‖ ^ 2) :
    ∃ (φ : ℕ → ℕ) (P' : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (A' : P'.Connection) (Φ : ℕ → IsomorphismOn P' P (S : Set M)ᶜ),
      StrictMono φ ∧ A'.IsAntiSelfDual g o ∧
        IsomorphismOn.ConvergesSmoothly Φ (fun n => A (φ n)) A' := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M
  obtain ⟨N, r, hS⟩ := exists_isRetractGroup_specialUnitary
  have hG : ∀ b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit b ∧ b⁻¹ʳ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun b hb => ⟨hS.isUnit b hb, hS.inverse_mem b hb⟩
  -- coordinate balls round the points
  set pt : Fin S.card → M := fun s => (S.equivFin.symm s : M) with hpt
  have hptS : ∀ s, pt s ∈ S := fun s => (S.equivFin.symm s).2
  have hSpt : ∀ x ∈ S, ∃ s, pt s = x := fun x hx => ⟨S.equivFin ⟨x, hx⟩, by simp [hpt]⟩
  obtain ⟨e, R, hR, he, hep, hdisj⟩ := exists_disjoint_coordinate_balls
    (E := EuclideanSpace ℝ (Fin 4)) (p := pt)
    (Subtype.val_injective.comp S.equivFin.symm.injective) (fun _ => univ) fun _ => univ_mem
  have hne : ∀ x ∉ S, ∀ s, x ∈ (e s).source → e s x ≠ 0 := fun x hx s hs h0 =>
    hx (by rw [← (e s).left_inv hs, h0, ← (hep s).2.1, (e s).left_inv (hep s).1]; exact hptS s)
  set rad : ℕ → ℝ := fun m => R / (m + 3) with hrad
  have hrad0 : ∀ m, 0 < rad m := fun m => by positivity
  have hradR : ∀ m, rad m < R := fun m => by
    rw [hrad, div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hradanti : ∀ {m k : ℕ}, m ≤ k → rad k ≤ rad m := fun {m k} h =>
    div_le_div_of_nonneg_left hR.le (by positivity) (by gcongr)
  have hradlim : ∀ ε > 0, ∀ᶠ m in atTop, rad m < ε := fun ε hε => by
    have h : Tendsto rad atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact h.eventually (Iio_mem_nhds hε)
  set K : ℕ → Set M := fun m => outsideBalls e (rad m)
  set W : ℕ → Set M := fun m => outsideClosedBalls e (rad m)
  have htarget : ∀ m s, closedBall (0 : EuclideanSpace ℝ (Fin 4)) (rad m) ⊆ (e s).target :=
    fun m s => (closedBall_subset_closedBall (hradR m).le).trans (hep s).2.2.1
  have hWo : ∀ m, IsOpen (W m) := fun m => isOpen_outsideClosedBalls e (htarget m)
  have hWK : ∀ m, W m ⊆ interior (K m) := fun m =>
    interior_maximal outsideClosedBalls_subset (hWo m)
  have hKU : ∀ m, K m ⊆ ⋃ a, U a := fun m x hx => mem_iUnion.2 (hcov x fun hxS => by
    obtain ⟨s, rfl⟩ := hSpt x hxS
    have := hx s (hep s).1
    rw [(hep s).2.1, norm_zero] at this
    exact this.not_gt (hrad0 m))
  have hKmono : Monotone K := fun m k h x hx s hs => (hradanti h).trans (hx s hs)
  have hWmono : Monotone W := fun m k h x hx s hs => (hradanti h).trans_lt (hx s hs)
  have hWcov : ∀ x ∉ S, ∀ᶠ m in atTop, x ∈ W m := fun x hx => by
    refine eventually_all.2 fun s => ?_
    by_cases hs : x ∈ (e s).source
    · filter_upwards [hradlim _ (norm_pos_iff.2 (hne x hx s hs))] with m hm _
      exact hm
    · exact Eventually.of_forall fun m h => absurd h hs
  -- the global limit
  obtain ⟨φ, gl, h, hφ, hgl, hcoc, hgl1, -, hτ, htrans, hlim⟩ :=
    Connection.exists_global_limit hS Gauge.isCompact_specialUnitaryGroup hU hUc hσ hα
      (fun m => isCompact_outsideBalls e (rad m)) hKmono hKU
  set τ : ℕ → κ → P.ι → M → Matrix (Fin 2) (Fin 2) ℂ :=
    fun n a i y => h n a y * σ (φ n) a i y with hτdef
  have : ∀ m, ∃ F : Finset κ, K m ⊆ ⋃ a ∈ F, U a := fun m =>
    (isCompact_outsideBalls e (rad m)).elim_finite_subcover U hU (hKU m)
  choose F₀ hF₀ using this
  let _ := Encodable.ofCountable κ
  set F : ℕ → Set κ := fun m => ↑(F₀ m) ∪ Encodable.encode ⁻¹' Iic m
  have hFfin : ∀ m, (F m).Finite := fun m => (F₀ m).finite_toSet.union
    ((finite_Iic m).preimage Encodable.encode_injective.injOn)
  have hFcov : ∀ m, W m ⊆ ⋃ a ∈ F m, U a := fun m x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hF₀ m (outsideClosedBalls_subset hx))
    exact mem_iUnion₂.2 ⟨a, Or.inl ha, hxa⟩
  set Q : ℕ → ℕ → Prop := fun m n => ∀ a ∈ F m, P.IsLocalGauge (W m ∩ U a) (τ n a) ∧
    ∀ b ∈ F m, ∀ x ∈ W m ∩ (U a ∩ U b), P.gaugeTransition (τ n a) (τ n b) x = gl a b x
  have hQ : ∀ m, ∀ᶠ n in atTop, Q m n := fun m => (hFfin m).eventually_all.2 fun a _ => by
    filter_upwards [hτ a m, (hFfin m).eventually_all.2 fun b _ => htrans a b m] with n h1 h2
    exact ⟨⟨fun i => (h1.contMDiffOn i).mono fun x hx => ⟨⟨hWK m hx.1.1, hx.1.2⟩, hx.2⟩,
      fun i x hx => h1.mem i x ⟨⟨hWK m hx.1.1, hx.1.2⟩, hx.2⟩,
      fun i j x hx => h1.mul_eq i j x ⟨⟨hWK m hx.1.1, hx.1.2⟩, hx.2⟩⟩,
      fun b hb x hx => h2 b hb x ⟨hWK m hx.1, hx.2⟩⟩
  -- the fillings round the points
  have hballW : ∀ m s x, x ∈ (e s).source → e s x ∈ ball 0 R → rad m < ‖e s x‖ → x ∈ W m := by
    intro m s x hx hxR hxr t ht
    rcases eq_or_ne s t with rfl | hst
    · exact hxr
    · by_contra hle
      exact Set.disjoint_left.1 (hdisj hst) ⟨hx, hxR⟩
        ⟨ht, mem_ball_zero_iff.2 ((not_lt.1 hle).trans_lt (hradR m))⟩
  set form : κ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    fun a => limitForm (𝓡 4) (c a) (α a) with hformdef
  have hsmooth : ∀ a x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 4) x₀ (form a))
      ((extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' U a) := fun a x₀ =>
    contDiffOn_limitForm (hU a) (hUc a) (fun y hy => by
      obtain ⟨V, hV, hyV, -, hαV, -⟩ := hα a y hy
      exact ⟨V, hV, hyV, hαV⟩) x₀
  have hmem : ∀ a, ∀ x ∈ U a, ∀ v,
      form a x v ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := fun a x hx v =>
    limitForm_mem (fun u => Connection.limit_mem_lieAlgebra (hU a) (hσ a) (hα a x hx)
      ((extChartAt (𝓡 4) (c a)).map_source (hUc a hx))
      (by rw [(extChartAt (𝓡 4) (c a)).left_inv (hUc a hx)]; exact hx) u) v
  have hcompat : ∀ a b, ∀ x ∈ U a ∩ U b, ∀ v : TangentSpace (𝓡 4) x,
      form b x ![v] = gl b a x * form a x ![v] * gl a b x +
        gl b a x * NormedSpace.fromTangentSpace (gl a b x)
          (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (gl a b) x v) := fun a b x hx v =>
    limitForm_compatible (hUc a hx.1) (hUc b hx.2)
      ((hgl a b x hx).2.1.mdifferentiableAt (by simp))
      (by rw [hcoc b a b x ⟨⟨hx.2, hx.1⟩, hx.2⟩, hgl1 b x hx.2]) (hgl a b x hx).2.2 v
  have hfill : ∀ s, ∃ (V : Set M) (t : κ → M → Matrix (Fin 2) (Fin 2) ℂ)
      (B : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      IsOpen V ∧ pt s ∈ V ∧ V ⊆ (e s).source ∩ e s ⁻¹' ball 0 R ∧
      IsPunctureFilling g o U gl form V t B := by
    intro s
    refine exists_isPunctureFilling g o hU hsmooth hmem hcompat hASD (N := univ) univ_mem
      hd.integrableOn hdens ⟨(he s).1, (he s).2⟩ (hep s).1 (hep s).2.1 hR
      (ball_subset_closedBall.trans (hep s).2.2.1) (fun x hx hxs => hcov x fun hxS => ?_)
      (fun a ha => hUS a _ ha (hptS s)) fun r hr hrR => ?_
    · obtain ⟨t, rfl⟩ := hSpt x hxS
      have hst : s ≠ t := fun h => hxs (h ▸ rfl)
      exact Set.disjoint_left.1 (hdisj hst) hx ⟨(hep t).1, by simp [(hep t).2.1, hR]⟩
    · obtain ⟨m, hm⟩ := (hradlim r hr).exists
      obtain ⟨n, hn⟩ := (hQ m).exists
      exact exists_isTrivialisation_annulus hG hU
        (fun a b x hx => ⟨(hgl a b x hx).1, (hgl a b x hx).2.1⟩) hcoc ⟨(he s).1, (he s).2⟩ hr.le
        hrR (hep s).2.2.1
        (fun x hx hxr hxR => hballW m s x hx (mem_ball_zero_iff.2 hxR) (hm.trans hxr))
        (hFcov m) (fun a ha => (hn a ha).1) fun a ha b hb x hx => (hn a ha).2 b hb x hx
  choose V t B hVo hVs hVR hfill using hfill
  -- the filled bundle
  obtain ⟨P', A', jo, ji, hA'asd, hjo, hji, hjt, hjf⟩ := exists_filled_bundle g o hG hU
    (fun a b x hx => ⟨(hgl a b x hx).1, (hgl a b x hx).2.1⟩) hgl1 hcoc hsmooth hmem hcompat hASD
    hVo (fun s k hsk => (hdisj hsk).mono (hVR s) (hVR k))
    (fun x => if hx : x ∈ S then Or.inr (let ⟨s, hs⟩ := hSpt x hx; ⟨s, hs ▸ hVs s⟩)
      else Or.inl (hcov x hx)) hfill
  -- a smaller common radius inside the sets round the punctures
  obtain ⟨R₁, hR₁, hR₁R, hR₁V⟩ : ∃ R₁ > 0, R₁ ≤ R ∧
      ∀ s, ∀ x ∈ (e s).source, ‖e s x‖ < R₁ → x ∈ V s := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s, ∀ x ∈ (e s).source, ‖e s x‖ < r → x ∈ V s := by
      refine eventually_all.2 fun s => ?_
      have h0 : (e s).symm ⁻¹' V s ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 4)) := by
        refine ((e s).continuousAt_symm ((hep s).2.2.1 (mem_closedBall_self hR.le))).preimage_mem_nhds
          ((hVo s).mem_nhds ?_)
        rw [← (hep s).2.1, (e s).left_inv (hep s).1]
        exact hVs s
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 h0
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr x hx hxr
      rw [← (e s).left_inv hx]
      exact hsub (mem_ball_zero_iff.2 (hxr.trans hr.2))
    obtain ⟨R₁, h1, h2⟩ := (h.and (Ioc_mem_nhdsGT hR)).exists
    exact ⟨R₁, h2.1, h2.2, h1⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, R / (m₀ + 2) < R₁ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (R / R₁)
    refine ⟨m, (div_lt_iff₀ (by positivity)).2 ?_⟩
    rw [div_lt_iff₀ hR₁] at hm
    nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hQ m₀)
  obtain ⟨f, hf, hflim⟩ := exists_diagonal_index (Q := fun m n => Q (m₀ + m) (n + N₀))
    (fun n => hN₀ _ (Nat.le_add_left N₀ n))
    fun m => (tendsto_add_atTop_nat N₀).eventually (hQ (m₀ + m))
  -- the isomorphisms
  have hiso : ∀ n, ∃ Φ : IsomorphismOn P' P (S : Set M)ᶜ,
      ∀ i, ∀ a ∈ F (m₀ + f n), ∀ x ∈ W (m₀ + f n) ∩ P.baseSet i ∩ U a,
        (∀ s, x ∈ (e s).source → R / ((m₀ + f n : ℕ) + 2) ≤ ‖e s x‖) →
        Φ.toFun i (jo a) x = (τ (n + N₀) a i x)⁻¹ʳ := by
    intro n
    set m := m₀ + f n
    have hn : Q m (n + N₀) := hf n
    have hρ : rad m < R / ((m : ℝ) + 2) :=
      div_lt_div_of_pos_left hR (by positivity) (by linarith)
    have hρR : R / ((m : ℝ) + 2) < R₁ := lt_of_le_of_lt (div_le_div_of_nonneg_left hR.le
      (by positivity) (by simp only [m, Nat.cast_add]; linarith [(Nat.cast_nonneg (f n) : (0:ℝ) ≤ f n)]))
      hm₀
    obtain ⟨f₂, hf₂, hf₂eq⟩ := exists_isCocycleMap_off_points (P := P) (P' := P') hG
      (fun s => ⟨(he s).1, (he s).2⟩) (fun s => ⟨(hep s).1, (hep s).2.1⟩)
      (fun s => (hep s).2.2.1) hdisj (hrad0 m) hρ hρR hR₁R ji (fun s x hx hxR => (hji s).symm ▸ hR₁V s x hx hxR)
      (fun a : F m => jo a)
      (fun x hx => by
        obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hFcov m hx)
        exact mem_iUnion.2 ⟨⟨a, ha⟩, (hjo a).symm ▸ hxa⟩)
      (fun a => τ (n + N₀) a) (fun a => by rw [hjo]; exact (hn a a.2).1) fun a b x hx => by
        rw [hjt]; rw [hjo, hjo] at hx; exact (hn a a.2).2 b b.2 x hx
    have hset : ((S : Set M)ᶜ) = {x | ∀ s, x ≠ pt s} := by
      ext x
      exact ⟨fun hx s h => hx (h ▸ Finset.mem_coe.2 (hptS s)),
        fun hx h => let ⟨s, hs⟩ := hSpt x h; hx s hs.symm⟩
    obtain ⟨Φ, hΦ⟩ := MatrixBundle.exists_isomorphismOn hG (V := (S : Set M)ᶜ)
      (hset.symm ▸ hf₂ : IsCocycleMap (E := EuclideanSpace ℝ (Fin 4))
        (Matrix.specialUnitaryGroup (Fin 2) ℂ) P.baseSet P.transition P'.baseSet P'.transition
        (S : Set M)ᶜ f₂)
    refine ⟨Φ, fun i a ha x hx hxρ => ?_⟩
    exact (congrFun (congrFun (congrFun hΦ i) _) x).trans
      (hf₂eq i ⟨a, ha⟩ x ⟨hx.1, (hjo a).symm ▸ hx.2⟩ hxρ)
  choose Φ hΦ using hiso
  refine ⟨fun n => φ (n + N₀), P', A', Φ, hφ.comp fun _ _ h => Nat.add_lt_add_right h N₀,
    hA'asd, IsomorphismOn.convergesSmoothly_of_localGauges hG Φ
      S.finite_toSet.isClosed.isOpen_compl _ A' fun y hy => ?_⟩
  obtain ⟨a, hya⟩ := hcov y hy
  obtain ⟨M₀, hM₀⟩ := (hWcov y hy).exists
  refine ⟨W M₀ ∩ U a, jo a, c a, fun n => τ (n + N₀) a, (hWo M₀).inter (hU a), ⟨hM₀, hya⟩,
    (hjo a).symm ▸ inter_subset_right, inter_subset_right.trans (hUc a), ?_, ?_, fun x hx => ?_⟩
  · refine (tendsto_add_atTop_nat N₀).eventually
      (p := fun m => P.IsLocalGauge (W M₀ ∩ U a) (τ m a)) ((hτ a M₀).mono fun n hn => ?_)
    exact ⟨fun i => (hn.contMDiffOn i).mono fun x hx => ⟨⟨hWK M₀ hx.1.1, hx.1.2⟩, hx.2⟩,
      fun i x hx => hn.mem i x ⟨⟨hWK M₀ hx.1.1, hx.1.2⟩, hx.2⟩,
      fun i j x hx => hn.mul_eq i j x ⟨⟨hWK M₀ hx.1.1, hx.1.2⟩, hx.2⟩⟩
  · filter_upwards [tendsto_atTop.1 hflim (max (M₀ + 1) (Encodable.encode a))] with n hn i x hx
    have h1 : M₀ + 1 ≤ m₀ + f n := ((le_max_left _ _).trans hn).trans (Nat.le_add_left _ _)
    have h2 : Encodable.encode a ≤ m₀ + f n :=
      ((le_max_right _ _).trans hn).trans (Nat.le_add_left _ _)
    refine hΦ n i a (Or.inr h2) x ⟨⟨hWmono (Nat.le_of_succ_le h1) hx.1.1.1, hx.1.2⟩, hx.1.1.2⟩
      fun s hs => le_trans ?_ (hx.1.1.1 s hs).le
    refine div_le_div_of_nonneg_left hR.le (by positivity) ?_
    have : ((M₀ + 1 : ℕ) : ℝ) ≤ ((m₀ + f n : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this ⊢
    linarith
  · have hz : extChartAt (𝓡 4) (c a) x ∈ (extChartAt (𝓡 4) (c a)).target :=
      (extChartAt (𝓡 4) (c a)).map_source (hUc a hx.2)
    have hl := SmoothConvergence.TendstoNear.comp_tendsto (hlim a M₀ x ⟨hWK M₀ hx.1, hx.2⟩)
      (tendsto_add_atTop_nat N₀) (Eventually.of_forall fun _ => rfl)
    refine hl.congr (((continuousOn_extChartAt_symm (c a)).isOpen_inter_preimage
      (isOpen_extChartAt_target (c a)) (hU a)).mem_nhds ⟨hz, by
        rw [mem_preimage, (extChartAt (𝓡 4) (c a)).left_inv (hUc a hx.2)]; exact hx.2⟩)
      (Eventually.of_forall fun n z _ => rfl) fun z hz => ?_
    exact ofSubsingleton_symm_formInChartB_limitForm hz.1 (hjf a _ hz.2)

end Gauge.Compactness

end
