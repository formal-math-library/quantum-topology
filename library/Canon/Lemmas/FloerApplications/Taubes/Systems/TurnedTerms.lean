/-
Operators on the cylinder in a frame that turns.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.LoopSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.TurnedFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedTerms

/-!
# Operators on the cylinder in a turning frame

If functions on the cylinder are read at another time `t` and in a frame that turns, then operators
`∂/∂s + i ∂/∂t + a` are carried to such operators. So their terms over the circle correspond, too.

## Main result

* `FarFloer.Taubes.exists_turn`: **the isomorphisms**, and the terms which correspond.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Function MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section Slices

/-- Operators which are given by paths of terms correspond if their terms do. -/
private theorem apply_eq_of_slices {X L C : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (S : L ≃ₗᵢ[ℝ] Lp C 2 (MeasureTheory.volume : Measure ℝ)) {D j : X → L}
    {T : (ℝ →ᵇ C →L[ℝ] C) → X → L} (hT : ∀ c K, S (T c K) =ᵐ[MeasureTheory.volume] fun t =>
      S (D K) t + c t (S (j K) t)) {a : X → X} {b : L → L} {e : C ≃ₗᵢ[ℝ] C}
    (ha : ∀ K, j (a K) = b (j K))
    (hb : ∀ f, S (b f) =ᵐ[MeasureTheory.volume] fun t => e (S f t)) {r r' : C →L[ℝ] C}
    (hr : ∀ K, T (.const ℝ r') (a K) = b (T (.const ℝ r) K)) {c c' : ℝ →ᵇ C →L[ℝ] C}
    (hc : ∀ t x, (c' t - r') (e x) = e ((c t - r) x)) (K : X) : T c' (a K) = b (T c K) := by
  refine S.injective (Lp.ext ?_)
  have h1 := hT c' (a K)
  have h2 := hT (.const ℝ r') (a K)
  rw [ha] at h1 h2
  rw [hr] at h2
  filter_upwards [h1, h2, hT c K, hT (.const ℝ r) K, hb (T c K), hb (T (.const ℝ r) K), hb (j K)]
    with t h1 h2 h3 h4 h5 h6 h7
  rw [h6, h7, h4] at h2
  rw [h1, h5, h3, h7]
  have h8 := hc t (S (j K) t)
  rw [_root_.sub_apply, _root_.sub_apply, sub_eq_iff_eq_add] at h8
  rw [h8, add_left_comm]
  refine (congrArg (_ + ·) h2.symm).trans ((map_add e _ _).symm.trans (congrArg e ?_))
  change _ - r _ + (_ + r _) = _
  abel

private theorem ae_eq_of_eq_compLpL {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f g : Lp C 2 (MeasureTheory.volume : Measure ℝ)} {L : C →L[ℝ] C}
    (h : f = L.compLpL 2 MeasureTheory.volume g) : f =ᵐ[MeasureTheory.volume] fun t => L (g t) :=
  h ▸ L.coeFn_compLpL g

/-- Sums of functions with values in a space. -/
private theorem coeFn_map_add {X C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (S : X ≃ₗᵢ[ℝ] Lp C 2 (MeasureTheory.volume : Measure ℝ)) {f g k : X} (h : k = f + g)
    {r : ℝ → C} (hr : S g =ᵐ[MeasureTheory.volume] r) :
    S k =ᵐ[MeasureTheory.volume] fun t => S f t + r t := by
  rw [h, map_add]
  filter_upwards [Lp.coeFn_add (S f) (S g), hr] with t h1 h2
  rw [h1, Pi.add_apply, h2]

end Slices

/-- The slices of the operator of a path of terms. -/
private theorem coeFn_sliceEquiv_cylinderLine (c : ℝ →ᵇ CircleTerm) (K : CylinderSobolev) :
    circleBundle.sliceEquiv (cylinderLine c K) =ᵐ[MeasureTheory.volume] fun t =>
      circleBundle.sliceEquiv ((MetricBundle.trivial circleMetric.cylinder ℂ).diracOperator
        ![.id ℝ ℂ, mulI] 0 K) t + c t (circleBundle.sliceEquiv
          ((MetricBundle.trivial circleMetric.cylinder ℂ).jetValue K) t) := by
  have h (f : CylinderSquare) : (ContinuousLinearMap.id ℝ ℂ).compLpL 2 _ f = f :=
    Lp.ext (ContinuousLinearMap.coeFn_compLpL _ f)
  have h1 : cylinderLine c = (MetricBundle.trivial circleMetric.cylinder ℂ).diracOperator
      ![.id ℝ ℂ, mulI] (circleBundle.sliceTerm c) :=
    congrArg (MetricBundle.diracOperator _ _) (ContinuousLinearMap.ext fun f =>
      (h _).trans (congrArg (circleBundle.sliceTerm c) (h f)))
  exact coeFn_map_add circleBundle.sliceEquiv ((DFunLike.congr_fun h1 K).trans
    (MetricBundle.diracOperator_eq_add (F := .trivial circleMetric.cylinder ℂ) K))
      (circleBundle.coeFn_sliceEquiv_sliceTerm c _)

variable {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hup : Periodic u 1) (hu1 : ∀ t, ‖u t‖ = 1)

include hu hup hu1 in
/-- Loops at another time and in a frame that turns. -/
private theorem exists_turnLoop (θ : ℝ) : ∃ U : loops ≃ₗᵢ[ℝ] loops,
    ∀ f t, (U f : ℝ → ℂ) t = conj (u t) * (f : ℝ → ℂ) (t + θ) := by
  refine ⟨.ofSurjective
    { toFun f := ⟨fun t => conj (u t) * (f : ℝ → ℂ) (t + θ), (conjCLE.contDiff.comp hu).mul
        ((contDiff_loop f).comp (contDiff_id.add contDiff_const)), fun t => by
          simp only [hup t, add_right_comm t 1, periodic_loop f _]⟩
      map_add' f g := Subtype.ext (funext fun t => mul_add _ _ _)
      map_smul' c f := Subtype.ext (funext fun t => mul_smul_comm c _ _)
      norm_map' f := by
        have h1 : Periodic (fun t => ‖(f : ℝ → ℂ) t‖ ^ 2) 1 := fun t => by
          simp only [periodic_loop f t]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [norm_sq_eq_integral, norm_sq_eq_integral, ← integral_comp_add h1 θ]
        simp [hu1] }
    fun g => ⟨⟨fun t => u (t - θ) * (g : ℝ → ℂ) (t - θ), ?_, ?_⟩, ?_⟩, fun _ _ => rfl⟩
  · exact (hu.comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_loop g).comp (contDiff_id.sub contDiff_const))
  · intro t
    simp only [add_sub_right_comm t 1 θ, hup _, periodic_loop g _]
  · refine Subtype.ext (funext fun t => ?_)
    change conj (u t) * (u (t + θ - θ) * (g : ℝ → ℂ) (t + θ - θ)) = _
    rw [add_sub_cancel_right, ← mul_assoc, conj_mul', hu1]
    simp

/-- The operator `i ∂/∂t` on loops. -/
private theorem sectionLoop_operator (v : SmoothSection circleBundle) (t : ℝ) :
    (sectionLoop (isParallelSymbol_mulI.operator v) : ℝ → ℂ) t =
      I * deriv (sectionLoop v : ℝ → ℂ) t :=
  (isParallelSymbol_mulI.operator_apply v _).trans ((Fin.sum_univ_one _).trans
    (congrArg mulI (loopDeriv_sectionLoop v t).symm))

private theorem loopTerm_apply {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A) (hp : Periodic A 1)
    (v : SmoothSection circleBundle) :
    loopTerm A v = sectionLoop.symm (loopProd hA hp (sectionLoop v)) :=
  exists_loopTerm.choose_spec.1 A hA hp v _ fun t => by
    rw [← sectionLoop_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl

variable {θ : ℝ} {V : SmoothSection circleBundle ≃ₗᵢ[ℝ] SmoothSection circleBundle}
  (hV : ∀ v t, (sectionLoop (V v) : ℝ → ℂ) t = conj (u t) * (sectionLoop v : ℝ → ℂ) (t + θ))

include hu hup hu1 hV in
/-- The terms of loops correspond. -/
private theorem carriesTerm_loopTerm {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A)
    (hp : Periodic A 1) : CarriesTerm isParallelSymbol_mulI.operator V (loopTerm A)
      (loopTerm (framedLoop 1 θ u A)) := by
  intro v
  rw [loopTerm_apply hA hp, loopTerm_apply (contDiff_framedLoop hu hA 1 θ)
    (periodic_framedLoop hup hp θ), ← Completion.coe_add, ← Completion.coe_add, completionCongr_coe]
  refine congrArg _ (sectionLoop.injective (Subtype.ext (funext fun t => ?_)))
  rw [hV, map_add, map_add sectionLoop, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  have h1 := I_mul_deriv_add_framedLoop (hu.differentiable (by simp)) hu1
    (differentiable_loop (sectionLoop v)) A θ t
  have h2 := sectionLoop_operator (V v) t
  rw [funext (hV _)] at h2
  exact (congrArg₂ (· + ·) (congrArg (framedLoop 1 θ u A t) (hV _ t)) h2).trans
    ((add_comm _ _).trans (h1.trans (congrArg (_ * ·) ((add_comm _ _).trans
      (congrArg (_ + ·) (sectionLoop_operator v (t + θ)).symm)))))

private theorem isSmooth_cylinder {w : ℝ × Circle → ℂ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ w) : circleBundle.cylinder.IsSmooth w := by
  have h : IsParallel (.trivial circleMetric.cylinder ℂ) circleBundle.cylinder
      (ContinuousLinearMap.id ℝ ℂ).toLinearMap :=
    ⟨fun _ _ => rfl, fun _ i _ => Fin.cases rfl (fun _ => rfl) i⟩
  exact h.isSmooth (MetricBundle.isSmooth_trivial.2 hw)

include hu hup hV in
/-- The square integrable functions as functions of the time `s`. -/
private theorem IsTurn.coeFn_sliceEquiv {a : CylinderSobolev ≃L[ℝ] CylinderSobolev}
    {b : CylinderSquare ≃L[ℝ] CylinderSquare} (h : IsTurn θ u a b) (f : CylinderSquare) :
    circleBundle.sliceEquiv (b f) =ᵐ[MeasureTheory.volume] fun t =>
      completionCongr V (circleBundle.sliceEquiv f t) := by
  let L := (completionCongr V).toContinuousLinearEquiv.toContinuousLinearMap
  refine ae_eq_of_eq_compLpL (L := L)
    ((MetricBundle.denseRange_jetValue (.trivial circleMetric.cylinder ℂ)).induction_on f
      (isClosed_eq (circleBundle.sliceEquiv.continuous.comp b.continuous)
        ((ContinuousLinearMap.continuous _).comp circleBundle.sliceEquiv.continuous)) fun K => ?_)
  refine MetricBundle.jets_induction (P := fun K => circleBundle.sliceEquiv
    (b (MetricBundle.jetValue _ K)) = L.compLpL 2 MeasureTheory.volume (circleBundle.sliceEquiv
      (MetricBundle.jetValue _ K))) (isClosed_eq (by fun_prop) (by fun_prop)) (fun K w _ hK => ?_) K
  have hw := MetricBundle.isSmooth_trivial.1 hK.isSmooth
  have h1 := isSmooth_cylinder hw
  have h2 := isSmooth_cylinder (contMDiff_turned (θ := θ) hu hup hw)
  refine Lp.ext ?_
  filter_upwards [h2.coeFn_sliceEquiv ((h.ae_eq _).trans (turned_ae_eq hK.fst_ae_eq)),
    h1.coeFn_sliceEquiv hK.fst_ae_eq,
    L.coeFn_compLpL (p := 2) (circleBundle.sliceEquiv (MetricBundle.jetValue _ K))] with s h4 h5 h6
  refine h4.trans (Eq.trans ?_ ((congrArg (completionCongr V) h5).symm.trans h6.symm))
  refine Eq.trans ?_ (completionCongr_coe V _).symm
  refine congrArg _ (DFunLike.ext _ _ fun z => ?_)
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  exact (turned_exp hup w s t).trans (hV (h1.path s) t).symm

include hu hup hu1 in
/-- **Functions on the cylinder** at another time and in a frame that turns. The terms over the
circle correspond. -/
theorem exists_turn (θ : ℝ) : ∃ a b, IsTurn θ u a b ∧ ∃ φ : CircleTerm → CircleTerm,
    LipschitzWith 1 φ ∧
    (∀ A, ContDiff ℝ ∞ A → Periodic A 1 → φ (loopTerm A) = loopTerm (framedLoop 1 θ u A)) ∧
    ∀ c c' : ℝ →ᵇ CircleTerm, (∀ t, c' t = φ (c t)) →
      ∀ K, cylinderLine c' (a K) = b (cylinderLine c K) := by
  obtain ⟨A₀, -⟩ := exists_complexLoop
  have hA := isNondegeneratePotential_framedLoop_one A₀.2.1 A₀.2.2 θ hu hup hu1
  have hi (A : Loop) : (periodicMap fun p => A.1 p.2).IsInvertible :=
    cylinderLine_const_eq A.2.1 ▸ exists_loopTerm.choose_spec.2.2 A.1 A.2.1 A.2.2
  obtain ⟨a, b, h, hr⟩ := exists_isTurn hu hup hu1 θ A₀.2.1 hA.1 (hi A₀) (hi ⟨_, hA⟩)
  obtain ⟨U, hU⟩ := exists_turnLoop hu hup hu1 θ
  have hV (v t) : (sectionLoop (sectionLoop.trans (U.trans sectionLoop.symm) v) : ℝ → ℂ) t =
      conj (u t) * (sectionLoop v : ℝ → ℂ) (t + θ) :=
    (congrFun (congrArg Subtype.val (sectionLoop.apply_symm_apply _)) t).trans (hU _ t)
  have hc {A} := carriesTerm_loopTerm hu hup hu1 hV (A := A)
  choose φ hφ using fun β => (hc A₀.2.1.contDiff A₀.2.1.periodic).exists_term β
  refine ⟨a, b, h, φ, .of_dist_le_mul fun β β' => ?_, fun A hA hp => (hφ _).eq (hc hA hp),
    fun c c' h' K => ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (hφ β).norm_sub_le (hφ β')
  · refine apply_eq_of_slices circleBundle.sliceEquiv coeFn_sliceEquiv_cylinderLine h.jetValue_eq
      (h.coeFn_sliceEquiv hu hup hV) (r := loopTerm A₀.1) (r' := loopTerm (framedLoop 1 θ u A₀.1))
      (fun K => ?_)
      (fun t x => h' t ▸ (hφ (c t)).sub_apply (hc A₀.2.1.contDiff A₀.2.1.periodic) x) K
    rw [cylinderLine_const_eq A₀.2.1, cylinderLine_const_eq hA.1]
    exact hr K

end FarFloer.Taubes
