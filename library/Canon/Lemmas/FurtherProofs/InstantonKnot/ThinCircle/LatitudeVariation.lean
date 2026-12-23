/-
Variations of solutions of low energy on sums of a cylinder and the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SecondOrderError
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EnergyComparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.CompactChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.StaticVariation

/-!
# Variations of solutions of low energy

Let a solution of low energy on a sum along a circle of latitude be given, and a variation in the
kernel of the linearised equation.  Along the variation the equation holds up to the second order.
So the energy off the side of the plane is of fourth order, and on the side of the plane the
connections stay near the solutions there.

## Main results

* `FurtherProofs.InstantonKnot.LatitudeSum.core_eq`: the tubes in the plane.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsLow.exists_eventually_le`: the variations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory Kirby
open FurtherProofs.PropertyP (FormSpace IsExhaustion selfDual selfDualPart)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Smooth sections of class `L²_1` are near to sections with compact support which agree with them
up to a given time. -/
private theorem MetricBundle.IsJet.exists_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] {n : ℕ}
    {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    {J : F.jets} {w : M → V} (hJ : F.IsJet J.1 w) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ (J' : F.jets) (w' : M → V), F.IsJet J'.1 w' ∧ ‖J' - J‖ ≤ ε ∧ HasCompactSupport w' ∧
      ∀ x, τ x ≤ R → w' =ᶠ[𝓝 x] w := by
  obtain ⟨ψ, C, hC, -, -, hc, hb, hψ0, hψ1⟩ := hτ.exists_cutoffs
  have h1 (k : ℕ) (x : M) (hx : τ x < k + 1) : (fun y => ψ k (τ y)) =ᶠ[𝓝 x] fun _ => 1 :=
    hτ.comp_eventuallyEq_one (hψ1 k) hx
  have h2 := tendsto_jetSmul hc (C := C) (fun k x => ⟨(hb k x).1, fun i => ((hb k x).2 i).trans
    (div_le_self hC (by linarith [k.cast_nonneg (α := ℝ)]))⟩) (fun x => by
      obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
      filter_upwards [eventually_ge_atTop N] with k hk
      exact h1 k x (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hk))) J
  obtain ⟨N, hN⟩ := exists_nat_gt R
  obtain ⟨k, hk, hkN⟩ := ((Metric.tendsto_nhds.1 h2 ε hε).and (eventually_ge_atTop N)).exists
  refine ⟨_, _, hJ.smulJet (hc k), (dist_eq_norm _ _).symm.trans_le hk.le,
    (hτ.hasCompactSupport_comp (hψ0 k)).smul_right, fun x hx => ?_⟩
  filter_upwards [h1 k x (hx.trans_lt (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hkN)))]
    with y hy
  exact (congrArg (· • w y) hy).trans (one_smul ℝ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

/-- The energies of a connection on a part of a compact set, for the metrics of a family, are
multiples of each other. -/
private theorem MetricFrame.IsSmoothFamily.eventually_setIntegral_le [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K) (s₀ : P) : ∀ᶠ s in 𝓝 s₀,
      ∀ A, F.IsConnection A → ∀ U ⊆ K, MeasurableSet U →
        ∫ x in U, (F.stretch (G s₀)).energyDensity ((G s₀).components A) x
            ∂(T.stretch (G s₀)).volume ≤
          8 * ∫ x in U, (F.stretch (G s)).energyDensity ((G s).components A) x
            ∂(T.stretch (G s)).volume := by
  filter_upwards [hG.eventually_energyDensity_le F hK s₀, hG.eventually_volume_le hK s₀]
    with s h1 h2 A hA U hU hUm
  have h3 (t : P) : Continuous ((F.stretch (G t)).energyDensity ((G t).components A)) :=
    QuaternionBundle.continuous_energyDensity ((F.isConnection_components (G t)).2 hA)
  have h4 (t t' : P) : IntegrableOn ((F.stretch (G t)).energyDensity ((G t).components A)) U
      (T.stretch (G t')).volume :=
    ((h3 t).continuousOn.integrableOn_compact hK).mono_set hU
  calc ∫ x in U, (F.stretch (G s₀)).energyDensity ((G s₀).components A) x
        ∂(T.stretch (G s₀)).volume
      ≤ ∫ x in U, 4 * (F.stretch (G s)).energyDensity ((G s).components A) x
        ∂(T.stretch (G s₀)).volume := setIntegral_mono_on (h4 s₀ s₀) ((h4 s s₀).const_mul 4) hUm
          fun x hx => (h1 x (hU hx) A (hA.1.isSmoothAt x)).2
    _ = 4 * ∫ x in U, (F.stretch (G s)).energyDensity ((G s).components A) x
        ∂(T.stretch (G s₀)).volume := integral_const_mul _ _
    _ ≤ 4 * (2 * ∫ x in U, (F.stretch (G s)).energyDensity ((G s).components A) x
        ∂(T.stretch (G s)).volume) := by
      refine mul_le_mul_of_nonneg_left ((integral_mono_measure (h2 U hU hUm).2
        (.of_forall fun x => (F.stretch (G s)).energyDensity_nonneg _ x)
          ((h4 s s).smul_measure (by norm_num))).trans_eq ?_) (by norm_num)
      rw [integral_smul_measure]
      norm_num
    _ = _ := by ring

namespace LatitudeSum

variable {D : LatitudeSum W} {r : ℝ}

/-- The tube lies on the side of the plane. -/
private theorem latitudeMap_mem_source (D : LatitudeSum W) {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain (D.sum.radius 0) (2 * D.width)) :
    latitudeMap (1 / 2) v ∈ D.sum.inner.source := by
  have h0 := D.sum.radius_pos
  have h1 : (D.tube 0).core (D.sum.radius 0) =
      latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ D.sum.radius 0} := congrArg (· '' _) (D.map_tube 0)
  rw [D.sum.source_inner, ← h1, ← congrFun (D.map_tube 0) v, mem_compl_iff,
    (D.tube 0).map_mem_core_iff neg_one_lt_zero (hv.1.trans hv.2)
      ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv.2⟩]
  exact hv.1.not_ge

/-- Near the axis of the tube there is no term. -/
private theorem term_inner_eq_zero (hr : 0 < r) (s : ℝ) {A : M → FormSpace}
    (hA : F.IsConnection A) {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain (D.sum.radius 0) (D.width / 2)) :
    (D.family r).term s A (D.sum.inner (latitudeMap (1 / 2) v)) = 0 := by
  have h02 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have h0 := D.sum.radius_pos
  have hw := D.radius_lt
  obtain ⟨X, hX, hXA⟩ := (D.isSplit hr s).exists_inner (D.map_tube s) one_ne_zero h02
    (by linarith) hA
  have h1 (σ : ℝ) : (D.tube s).core σ = latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ σ} :=
    congrArg (· '' _) (D.map_tube s)
  have hv' : v ∈ tubeDomain (-1) (2 * D.width) :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv.2.trans (by linarith)⟩
  have h2 : (D.tube s).map v = latitudeMap (1 / 2) v := congrFun (D.map_tube s) v
  rw [(D.isSplit hr s).term_inner hA hX (fun p hp => ((hXA p (h1 _ ▸ hp)).eq_of_nhds).symm)]
  · refine (congrArg (latitudeScale s.sigmoid • ·) (FlatTube.circleTerm_of_notMem _ _ ?_)).trans
      (smul_zero _)
    rintro ⟨w, hw, hwv⟩
    rw [← h2, (D.tube s).map_eq_iff ⟨neg_one_lt_zero.trans_le (norm_nonneg _),
      hw.2.trans_lt (by linarith)⟩ hv'] at hwv
    exact hv.2.not_ge (hwv.1 ▸ hw.1)
  · exact D.latitudeMap_mem_source ⟨hv.1, hv'.2⟩

variable [I.Boundaryless]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] in
/-- The equation at a point does not see the derivatives of the metric. -/
private theorem equation_congr_metric {G G' : T.Stretch} {A : M → FormSpace} {x : M}
    (hA : F.forms.IsSmoothAt A x) (h : G.toFun x = G'.toFun x) :
    F.theory.equation G A x = F.theory.equation G' A x := by
  have h1 (i : Fin 3) : (F.stretch G).selfDualCurvature (G.components A) i x =
      (F.stretch G').selfDualCurvature (G'.components A) i x := by
    simp only [QuaternionBundle.selfDualCurvature, F.curvature_stretch G hA,
      F.curvature_stretch G' hA, h]
  exact congrArg (fun f : Fin 3 → ℍ[ℝ] => (WithLp.toLp 2 (Fin.cons 0 f) : FormSpace)) (funext h1)

/-- **Variations in the tube.**  There the equation does not depend on the parameter, so a variation
in the kernel of the linearised equation is anti-self-dual. -/
private theorem deformation_inner_eq_zero (hr : 0 < r) {s l : ℝ} {A : M → FormSpace}
    (hA : F.IsConnection A)
    {L : ℝ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((D.family r).problem fun _ _ => ()).IsLinearization (s, A) L)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hLJ : (L (l, J)).1 = 0) {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain (D.sum.radius 0) (D.width / 2)) :
    (F.stretch (D.metric s)).deformation ((D.metric s).components A)
      ((D.metric s).components fun y => toForm (w y)) (D.sum.inner (latitudeMap (1 / 2) v)) =
        0 := by
  set G := D.metric s
  set a : M → FormSpace := fun y => toForm (w y)
  have ha : F.IsConnection a := QuaternionBundle.isConnection_toForm hJ.isSmooth
  have hA' := (F.isConnection_components G).2 hA
  have ha' := (F.isConnection_components G).2 ha
  have h1 (v) (hv : v ∈ tubeDomain (D.sum.radius 0) (D.width / 2)) (t : ℝ) :
      ((D.family r).problem fun _ _ => ()).sliceEquation (s, A) (t • (l, a))
          (D.sum.inner (latitudeMap (1 / 2) v)) =
        F.theory.equation G A (D.sum.inner (latitudeMap (1 / 2) v)) +
          t • (F.stretch G).deformation (G.components A) (G.components a)
            (D.sum.inner (latitudeMap (1 / 2) v)) + (t * t) • ((1 / 2 : ℝ) •
              PropertyP.formBracket (G.components a (D.sum.inner (latitudeMap (1 / 2) v)))
                (G.components a (D.sum.inner (latitudeMap (1 / 2) v)))) := by
    set x := D.sum.inner (latitudeMap (1 / 2) v)
    have hAa : F.IsConnection (A + t • a) := hA.add (ha.const_smul t)
    have h2 : ((D.family r).problem fun _ _ => ()).sliceEquation (s, A) (t • (l, a)) x =
        F.theory.equation ((D.family r).metric (s + t • l)) (A + t • a) x +
          (D.family r).term (s + t • l) (A + t • a) x +
            F.theory.fixing ((D.family r).metric s) A (t • a) x := rfl
    rw [h2, term_inner_eq_zero hr _ hAa hv, add_zero, D.metric_family r,
      equation_congr_metric (hAa.1.isSmoothAt x) (D.metric_inner_eq ⟨hv.1, hv.2.trans ?_⟩ _ s),
      QuaternionBundle.equation_add_fixing _ (hA.1.isSmoothAt x) ((ha.const_smul t).1.isSmoothAt x),
      G.components_smul, QuaternionBundle.deformation_const_smul _ _ (ha'.1.isDiffAt x),
      Pi.smul_apply, map_smul, map_smul, _root_.smul_apply]
    · module
    · linarith [hv.1.trans hv.2, D.sum.radius_pos]
  have hw : 0 < D.width := by linarith [hv.1.trans hv.2, D.sum.radius_pos]
  have hO : IsOpen (D.sum.inner ''
      ((D.tube s).map '' tubeDomain (D.sum.radius 0) (D.width / 2))) := by
    refine D.sum.inner.isOpen_image_of_subset_source ((D.tube s).isOpen_image one_ne_zero
      (isOpen_tubeDomain _ _) fun v hv =>
        ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv.2.trans (by linarith)⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [D.map_tube]
    exact D.latitudeMap_mem_source ⟨hv.1, hv.2.trans (by linarith)⟩
  have h2 : Continuous fun x =>
      ‖(F.stretch G).deformation (G.components A) (G.components a) x‖ :=
    (MetricBundle.isSmooth_iff.2 fun x => QuaternionBundle.isSmoothAt_deformation
      (hA'.1.isSmoothAt x) (ha'.1.isSmoothAt x)).continuous_norm
  refine norm_eq_zero.1 (Measure.eqOn_open_of_ae_eq (μ := T.volume) (g := fun _ => (0 : ℝ))
    ((ae_restrict_iff' hO.measurableSet).2 ?_) hO h2.continuousOn continuousOn_const
      ⟨_, ⟨v, hv, rfl⟩, by rw [D.map_tube]⟩)
  filter_upwards [(hL l J w hJ).1, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx h0
  rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [D.map_tube] at hx h0 ⊢
  have h3 := (((hasDerivAt_id (0 : ℝ)).smul_const ((F.stretch G).deformation (G.components A)
    (G.components a) (D.sum.inner (latitudeMap (1 / 2) v)))).const_add
      (F.theory.equation G A (D.sum.inner (latitudeMap (1 / 2) v)))).add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const ((1 / 2 : ℝ) •
      PropertyP.formBracket (G.components a (D.sum.inner (latitudeMap (1 / 2) v)))
        (G.components a (D.sum.inner (latitudeMap (1 / 2) v)))))
  have h4 : toForm ((L (l, J)).1 (D.sum.inner (latitudeMap (1 / 2) v))) = 0 := by
    rw [hLJ, h0]
    exact map_zero _
  simpa using ((h3.congr_of_eventuallyEq (.of_forall (h1 v hv))).unique hx).trans h4

omit [I.Boundaryless] in
variable (D) in
/-- The tubes for all parameters consist of the same points. -/
theorem core_eq (s σ : ℝ) : (D.tube s).core σ = latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ σ} :=
  congrArg (· '' _) (D.map_tube s)

omit [I.Boundaryless] in
/-- The ends do not meet the side of the plane. -/
private theorem time_inner_le (D : LatitudeSum W) {p : ProjectivePlane}
    (hp : p ∈ D.sum.inner.source) : W.time (D.sum.inner p) ≤ 0 := by
  refine not_lt.1 fun h => ?_
  obtain ⟨q, hq, hqp⟩ := (D.isSplit one_pos 0).mem_cylinderPart h
  exact D.sum.outer_notMem hq (hqp ▸ D.sum.inner.map_source hp)

omit [I.Boundaryless] in
private theorem compl_core_subset (s : ℝ) {σ : ℝ} (hσ : D.sum.radius 0 ≤ σ) :
    ((D.tube s).core σ)ᶜ ⊆ D.sum.inner.source := by
  rw [D.sum.source_inner, compl_subset_compl, core_eq]
  exact image_mono fun v hv => le_trans hv hσ

omit [I.Boundaryless] in
variable (D) in
/-- Between the sides of the sum the time is at most `0`. -/
private theorem between_subset (s : ℝ) : (D.sum.cylinderPart ∪
    D.sum.inner '' ((D.tube s).core (D.width / 4))ᶜ)ᶜ ⊆ {x | W.time x ≤ 0} :=
  fun _ hx => not_lt.1 fun h => hx (.inl ((D.isSplit one_pos 0).mem_cylinderPart h))

omit [I.Boundaryless] in
variable (D) in
/-- The points of the tube are between the sides. -/
private theorem inner_notMem_sides (s : ℝ) {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : D.sum.radius 0 < ‖v.2‖) (hv' : ‖v.2‖ ≤ D.width / 4) :
    D.sum.inner (latitudeMap (1 / 2) v) ∉
      D.sum.cylinderPart ∪ D.sum.inner '' ((D.tube s).core (D.width / 4))ᶜ := by
  have h := D.latitudeMap_mem_source ⟨hv, by linarith [D.sum.radius_pos]⟩
  rintro (⟨q, hq, hqp⟩ | ⟨p, hp, hpv⟩)
  · exact D.sum.outer_notMem hq (hqp ▸ D.sum.inner.map_source h)
  · refine hp ?_
    rw [D.sum.inner.injOn (D.compl_core_subset s (by linarith) hp) h hpv, core_eq]
    exact ⟨v, hv', rfl⟩

omit [I.Boundaryless] in
variable (D) in
private theorem measurableSet_between (s : ℝ) : MeasurableSet (D.sum.cylinderPart ∪
    D.sum.inner '' ((D.tube s).core (D.width / 4))ᶜ)ᶜ := by
  have hw := D.radius_lt
  have h02 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have h00 := D.sum.radius_pos
  exact (D.sum.isOpen_cylinderPart.union (D.sum.inner.isOpen_image_of_subset_source
    ((D.tube s).isCompact_core Real.pi_pos neg_one_lt_zero (by linarith)).isClosed.isOpen_compl
      (D.compl_core_subset s (by linarith)))).measurableSet.compl

/-- Forms in the tube do not see the parameter. -/
private theorem covExtDeriv_inner_eq {A a a' : M → FormSpace} (hA : F.IsConnection A)
    (ha : F.IsConnection a) (ha' : F.IsConnection a') {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain (D.sum.radius 0) (D.width / 2))
    (h : a' =ᶠ[𝓝 (D.sum.inner (latitudeMap (1 / 2) v))] a) (s s' : ℝ) :
    (∀ i j, (F.stretch (D.metric s')).covExtDeriv ((D.metric s').components A)
        ((D.metric s').components a') i j (D.sum.inner (latitudeMap (1 / 2) v)) =
      (F.stretch (D.metric s)).covExtDeriv ((D.metric s).components A)
        ((D.metric s).components a) i j (D.sum.inner (latitudeMap (1 / 2) v))) ∧
    (D.metric s').components a' (D.sum.inner (latitudeMap (1 / 2) v)) =
      (D.metric s).components a (D.sum.inner (latitudeMap (1 / 2) v)) := by
  have h1 := D.metric_inner_eq ⟨hv.1, hv.2.trans (by linarith [hv.1.trans hv.2, D.sum.radius_pos])⟩
    s' s
  refine ⟨fun i j => ?_, ?_⟩
  · rw [QuaternionBundle.covExtDeriv_stretch _ hA ha', QuaternionBundle.covExtDeriv_stretch _ hA ha,
      h1]
    refine congrArg (fun f : Fin 4 → Fin 4 → ℍ[ℝ] => PropertyP.rotated _ f i j)
      (funext₂ fun m n => ?_)
    rw [QuaternionBundle.covExtDeriv, QuaternionBundle.covExtDeriv, MetricBundle.extDeriv,
      MetricBundle.extDeriv, MetricBundle.deriv_congr_of_eventuallyEq h,
      MetricBundle.deriv_congr_of_eventuallyEq h, h.eq_of_nhds]
  · simp only [MetricFrame.Stretch.components, h1, h.eq_of_nhds]

variable [T2Space M] [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]

variable (D) in
/-- The energy of the connection `A` off the side of the plane is at most `C * ε`, and on the side
of the plane the connection is near to `B'`. -/
private structure IsNear (r₁ s C ε : ℝ) (A : M → FormSpace) (B' : ProjectivePlane → FormSpace) :
    Prop where
  energy_le : ∀ R > 0, (∫ x in {x | W.time x ≤ R} ∩ D.sum.cylinderPart,
      ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume) +
    ∫ x in (D.sum.cylinderPart ∪ D.sum.inner '' ((D.tube s).core (D.width / 4))ᶜ)ᶜ,
      (F.stretch (D.metric s)).energyDensity ((D.metric s).components A) x
        ∂(T.stretch (D.metric s)).volume ≤ C * ε
  exists_inner : ∃ X, (D.side s).IsConnection X ∧
    (∀ p ∉ (D.tube s).core r₁, X p = (D.metric s).components A (D.sum.inner p)) ∧
    ∃ g ∈ (D.side s).gaugeGroup, ∫ p in ((D.tube s).core (16 * r₁))ᶜ,
      ‖(D.side s).gaugeTransform g X p - B' p‖ ^ 4
        ∂(D.frame.stretch (D.planeMetric s)).volume ≤ C * ε ^ 2

variable (D) in
/-- The estimate for approximate solutions on the sum. -/
private theorem exists_energy_add_le {r₁ η C : ℝ} (hr₁ : D.sum.radius 0 < r₁)
    (hr₁' : r₁ ≤ D.sum.radius 2) (hη : 0 < η)
    (hκ : r₁ ≤ thinRatio (𝓡 4) ProjectivePlane η C * (D.width / 4)) : ∃ δ > 0, ∃ C' : ℝ,
      ∀ {r s' h ε R : ℝ} {A a : M → FormSpace} {B' : ProjectivePlane → FormSpace}, 0 < r →
      (D.tube s').IsRigid (D.side s') (D.sideTerm r s') B' (D.width / 4) η C →
      F.IsConnection A → F.IsConnection a → HasCompactSupport a →
      (∀ v : ℝ × EuclideanSpace ℝ (Fin 3), r₁ < ‖v.2‖ → ‖v.2‖ ≤ D.width / 4 →
        (∀ i j, F.curvature A i j (D.sum.inner (latitudeMap (1 / 2) v)) = 0) ∧
        (∀ i, selfDual (fun j k => (F.stretch (D.metric s')).covExtDeriv
          ((D.metric s').components A) ((D.metric s').components a) j k
            (D.sum.inner (latitudeMap (1 / 2) v))) i = 0) ∧
        ‖(D.metric s').components a (D.sum.inner (latitudeMap (1 / 2) v))‖ ≤ R) →
      0 ≤ ε → ε ≤ δ → Real.pi / r₁ * ((1 * (D.width / 4)) ^ 2 * R ^ 2) ^ 2 * h ^ 4 ≤ ε →
      Integrable (fun x => ∑ i : Fin 3, ‖((D.family r).problem fun _ _ => ()).equation
        (s', A + h • a) x i.succ‖ ^ 2) (T.stretch (D.metric s')).volume →
      ∫ x, ∑ i : Fin 3, ‖((D.family r).problem fun _ _ => ()).equation
        (s', A + h • a) x i.succ‖ ^ 2 ∂(T.stretch (D.metric s')).volume ≤ ε →
      (∀ᶠ R in atTop, W.energy A R ≤
        ∫ p, (D.side s').chargeDensity B' p ∂(D.frame.stretch (D.planeMetric s')).volume) →
      D.IsNear r₁ s' C' ε (A + h • a) B' := by
  have hw := D.radius_lt
  have hw' := D.width_lt
  have h02 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have h00 := D.sum.radius_pos
  have hπ := Real.pi_gt_three
  obtain ⟨δ, hδ, C', hC'⟩ := CircleSum.exists_energy_add_le W (𝓡 4) ProjectivePlane η C hη
  refine ⟨δ, hδ, C', ?_⟩
  intro r s' h ε R A a B' hr hB' hA ha hc htube hε hεδ hεh hi hint hE
  refine (fun h => ⟨h.1, h.2⟩) (hC' (D.isSplit hr s') (D.map_tube s') hB' (by linarith) one_pos
    (by linarith) hr₁ hr₁' hw.le hκ hA ha (fun p hp hp' => ?_) hε hεδ hεh ?_ ?_ ?_)
  · rw [core_eq] at hp hp'
    obtain ⟨v, hv, rfl⟩ := hp
    obtain ⟨h1, h2, h3⟩ := htube v (not_le.1 fun h => hp' ⟨v, h, rfl⟩) hv
    exact ⟨h1, h2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) (sq_nonneg _)⟩
  · rw [← D.metric_family r] at hi ⊢
    exact hi
  · rw [← D.metric_family r] at hint ⊢
    exact hint
  · filter_upwards [W.eventually_energy_add_eq hA (ha.const_smul h)
      (hc.smul_left (f := fun _ => h)), hE] with R h7 h8
    exact h7.trans_le (h8.trans (le_add_of_nonneg_right hε))

omit [I.Boundaryless] [T2Space M] in
/-- Nearness is seen on compact sets. -/
private theorem IsNear.of_eventuallyEq {r₁ s C ε : ℝ} {A : M → FormSpace}
    {B' : ProjectivePlane → FormSpace} (hr₁ : D.sum.radius 0 < r₁) (h : ∀ R, ∃ A',
      (∀ x, W.time x ≤ max R 0 → A' =ᶠ[𝓝 x] A) ∧ D.IsNear r₁ s C ε A' B') :
    D.IsNear r₁ s C ε A B' := by
  constructor
  · intro R hR
    obtain ⟨A', hA', h2⟩ := h R
    refine Eq.trans_le (congrArg₂ (· + ·) (setIntegral_congr_fun
      ((isClosed_le W.isEndSystem.contMDiff.continuous continuous_const).measurableSet.inter
        D.sum.isOpen_cylinderPart.measurableSet) fun x hx => ?_)
      (setIntegral_congr_fun (D.measurableSet_between s) fun x hx => ?_)) (h2.energy_le R hR)
    · simp only [QuaternionBundle.curvature_congr (hA' x (le_max_of_le_left hx.1))]
    · have h1 : (D.metric s).components A' =ᶠ[𝓝 x] (D.metric s).components A :=
        (hA' x ((D.between_subset s hx).trans (le_max_right _ _))).mono fun y hy => by
          simp only [MetricFrame.Stretch.components, hy]
      simp only [QuaternionBundle.energyDensity, QuaternionBundle.curvature_congr h1]
  · obtain ⟨A', hA', h2⟩ := h 0
    obtain ⟨X, hX, hXA, hg⟩ := h2.exists_inner
    refine ⟨X, hX, fun p hp => (hXA p hp).trans ?_, hg⟩
    simp only [MetricFrame.Stretch.components,
      (hA' _ ((D.time_inner_le (D.compl_core_subset s hr₁.le hp)).trans
        (le_max_right _ _))).eq_of_nhds]

/-- Along a variation in the kernel of the linearised equation the connections are near to those on
the plane. -/
private theorem IsLow.eventually_isNear {r₁ η C : ℝ} (hr₁ : D.sum.radius 0 < r₁)
    (hr₁' : r₁ ≤ D.sum.radius 2) (hη : 0 < η)
    (hκ : r₁ ≤ thinRatio (𝓡 4) ProjectivePlane η C * (D.width / 4)) (hr : 0 < r) {s l : ℝ}
    {A : M → FormSpace} {B' : ℝ → ProjectivePlane → FormSpace}
    (hB' : ∀ᶠ s in 𝓝 s, (D.tube s).IsRigid (D.side s) (D.sideTerm r s) (B' s) (D.width / 4) η C ∧
      ∫ p, (D.side s).chargeDensity (B' s) p ∂(D.frame.stretch (D.planeMetric s)).volume =
        Real.pi ^ 2 / 2)
    (hz : D.IsLow r (s, A)) (h0 : ∀ x ∉ D.sum.cylinderPart ∪
      D.sum.inner '' ((D.tube s).core (D.width / 4))ᶜ, ∀ i j, F.curvature A i j x = 0)
    {L : ℝ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((D.family r).problem fun _ _ => ()).IsLinearization (s, A) L)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hLJ : (L (l, J)).1 = 0) : ∃ C' K, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      D.IsNear r₁ (s + h * l) C' (K * h ^ 4) (A + h • fun y => toForm (w y)) (B' (s + h * l)) := by
  have hw := D.radius_lt
  have h00 := D.sum.radius_pos
  have : SigmaCompactSpace M := ⟨⟨fun m => {x | W.time x ≤ m}, fun m =>
    W.isEndSystem.isCompact_le m, eq_univ_of_forall fun x =>
      mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
  set a : M → FormSpace := fun y => toForm (w y)
  have ha : F.IsConnection a := QuaternionBundle.isConnection_toForm hJ.isSmooth
  have hA : F.IsConnection A := hz.isSolution.isField.1
  obtain ⟨C₀, hC₀⟩ : ∃ C, F.imaginaryForms.IsEmbedded C :=
    let ⟨_, h⟩ := W.isEndSystem.exists_isSobolevPiece_univ
    ⟨_, F.imaginaryForms.isEmbedded h⟩
  obtain ⟨K₀, hK₀⟩ := (D.family r).exists_integral_equation_le
    (F.theory.isCondition_of_subsingleton fun (_ : ℝ) _ => ()) hz.isSolution hC₀ hL (l := l)
      (J := J) (by
        rw [hLJ]
        filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx i
        rw [hx]
        exact congrArg (fun a : FormSpace => a i.succ) (map_zero toForm))
  obtain ⟨δ, hδ, C', hC'⟩ := D.exists_energy_add_le hr₁ hr₁' hη hκ
  obtain ⟨R₀, hR₀⟩ := (W.isEndSystem.isCompact_le 0).exists_bound_of_continuousOn
    ((F.isConnection_components (D.metric s)).2 ha).1.continuous_norm.continuousOn
  set K₁ : ℝ := |K₀| + Real.pi / r₁ * ((1 * (D.width / 4)) ^ 2 * R₀ ^ 2) ^ 2
  have hr₁0 : 0 < r₁ := h00.trans hr₁
  have hK₁ : 0 ≤ K₁ := by positivity
  have ht : Tendsto (fun h : ℝ => s + h * l) (𝓝[>] 0) (𝓝 s) := by
    have h1 : Continuous fun h : ℝ => s + h * l := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hδ' : Tendsto (fun h : ℝ => K₁ * h ^ 4) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((continuous_pow 4).const_mul K₁).tendsto' 0 0 (by simp))
  refine ⟨C', K₁, hK₁, ?_⟩
  filter_upwards [hK₀, ht.eventually hB', hδ'.eventually_le_const hδ, self_mem_nhdsWithin]
    with h h1 ⟨h2, h2'⟩ h3 hh
  refine IsNear.of_eventuallyEq hr₁ fun R => ?_
  obtain ⟨J', w', hJ', hJJ', hc, hw'w⟩ :=
    hJ.exists_hasCompactSupport W.isEndSystem.isExhaustion hh (max R 0)
  have ha' : F.IsConnection fun y => toForm (w' y) :=
    QuaternionBundle.isConnection_toForm hJ'.isSmooth
  have h6 (x) (hx : W.time x ≤ max R 0) : (fun y => toForm (w' y)) =ᶠ[𝓝 x] a :=
    (hw'w x hx).fun_comp toForm
  obtain ⟨h7, h8⟩ := h1 J' w' hJ' hJJ'
  refine ⟨A + h • fun y => toForm (w' y), fun x hx => .add .rfl ((h6 x hx).const_smul h),
    hC' (R := R₀) hr h2 hA ha' (hc.comp_left (map_zero toForm)) (fun v hv hv' => ?_) (by positivity)
      h3 ?_ ?_ ?_ (hz.energy_le.mono fun R h => h.trans_eq h2'.symm)⟩
  · have hv₂ : v ∈ tubeDomain (D.sum.radius 0) (D.width / 2) := ⟨hr₁.trans hv, by linarith⟩
    have hv₃ := D.inner_notMem_sides s hv₂.1 hv'
    have h9 := D.between_subset s hv₃
    obtain ⟨h10, h11⟩ := covExtDeriv_inner_eq (D := D) hA ha ha' hv₂
      (h6 _ (h9.trans (le_max_right _ _))) s (s + h * l)
    refine ⟨h0 _ hv₃, fun i => ?_, ?_⟩
    · simp only [h10]
      exact congrArg (fun a : FormSpace => a i.succ) (deformation_inner_eq_zero hr hA hL hJ hLJ hv₂)
    · rw [h11]
      simpa using hR₀ _ h9
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)
  · rw [← D.metric_family r]
    exact h7
  · rw [← D.metric_family r]
    exact h8.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity))

/-- **Approximate solutions near a solution of low energy.**  Along a variation in the kernel of the
linearised equation the energy off the side of the plane is of fourth order, and on the side of the
plane the connections stay near the solutions there. -/
theorem IsLow.exists_eventually_le {r₁ η C : ℝ} (hr₁ : D.sum.radius 0 < r₁)
    (hr₁' : r₁ ≤ D.sum.radius 2) (hη : 0 < η)
    (hκ : r₁ ≤ thinRatio (𝓡 4) ProjectivePlane η C * (D.width / 4)) (hr : 0 < r) {s l : ℝ}
    {A : M → FormSpace} {B' : ℝ → ProjectivePlane → FormSpace}
    (hB' : ∀ᶠ s in 𝓝 s, (D.tube s).IsRigid (D.side s) (D.sideTerm r s) (B' s) (D.width / 4) η C ∧
      ∫ p, (D.side s).chargeDensity (B' s) p ∂(D.frame.stretch (D.planeMetric s)).volume =
        Real.pi ^ 2 / 2)
    (hz : D.IsLow r (s, A)) (h0 : ∀ x ∉ D.sum.cylinderPart ∪
      D.sum.inner '' ((D.tube s).core (D.width / 4))ᶜ, ∀ i j, F.curvature A i j x = 0)
    {L : ℝ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((D.family r).problem fun _ _ => ()).IsLinearization (s, A) L)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hLJ : (L (l, J)).1 = 0) : ∃ K, ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∀ R > 0, ∫ x in {x | W.time x ≤ R} ∩ D.sum.cylinderPart,
          ∑ i : Fin 3, ‖F.curvature (A + h • fun y => toForm (w y)) 0 i.succ x‖ ^ 2 ∂T.volume ≤
            K * h ^ 4 ∧
        ∫ x in (D.sum.cylinderPart ∪ D.sum.inner '' ((D.tube s).core (D.width / 4))ᶜ)ᶜ,
          (F.stretch (D.metric s)).energyDensity
            ((D.metric s).components (A + h • fun y => toForm (w y))) x
              ∂(T.stretch (D.metric s)).volume ≤ K * h ^ 4) ∧
      ∃ X, (D.side (s + h * l)).IsConnection X ∧ (∀ p ∉ (D.tube (s + h * l)).core r₁,
          X p = (D.metric (s + h * l)).components (A + h • fun y => toForm (w y))
            (D.sum.inner p)) ∧
        ∃ g ∈ (D.side (s + h * l)).gaugeGroup,
          ∫ p in ((D.tube (s + h * l)).core (16 * r₁))ᶜ,
            ‖(D.side (s + h * l)).gaugeTransform g X p - B' (s + h * l) p‖ ^ 4
              ∂(D.frame.stretch (D.planeMetric (s + h * l))).volume ≤ K * h ^ 8 := by
  have : SigmaCompactSpace M := ⟨⟨fun m => {x | W.time x ≤ m}, fun m =>
    W.isEndSystem.isCompact_le m, eq_univ_of_forall fun x =>
      mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
  obtain ⟨C', K, hK, h1⟩ := hz.eventually_isNear hr₁ hr₁' hη hκ hr hB' h0 hL hJ hLJ
  have ht : Tendsto (fun h : ℝ => s + h * l) (𝓝[>] 0) (𝓝 s) := by
    have h1 : Continuous fun h : ℝ => s + h * l := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hG : MetricFrame.IsSmoothFamily D.metric := D.metric_family r ▸
    (D.family r).isSmoothFamily_metric
  refine ⟨8 * (|C'| * max K (K ^ 2)), ?_⟩
  filter_upwards [h1, ht.eventually (hG.eventually_setIntegral_le (F := F)
    (W.isEndSystem.isCompact_le 0) s)] with h h2 h3
  have hA : F.IsConnection (A + h • fun y => toForm (w y)) := hz.isSolution.isField.1.add
    ((QuaternionBundle.isConnection_toForm hJ.isSmooth).const_smul h)
  have h4 : C' * (K * h ^ 4) ≤ |C'| * max K (K ^ 2) * h ^ 4 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) (le_max_left _ _) hK
      (abs_nonneg _)) (by positivity)
  have h5 : 0 ≤ |C'| * max K (K ^ 2) * h ^ 4 := by positivity
  refine ⟨fun R hR => ?_, ?_⟩
  · have h6 := h2.energy_le R hR
    have h7 : 0 ≤ ∫ x in {x | W.time x ≤ R} ∩ D.sum.cylinderPart,
        ∑ i : Fin 3, ‖F.curvature (A + h • fun y => toForm (w y)) 0 i.succ x‖ ^ 2 ∂T.volume :=
      integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
    have h8 := h3 _ hA _ (D.between_subset (s + h * l)) (D.measurableSet_between _)
    have h9 : 0 ≤ ∫ x in (D.sum.cylinderPart ∪
        D.sum.inner '' ((D.tube (s + h * l)).core (D.width / 4))ᶜ)ᶜ,
          (F.stretch (D.metric (s + h * l))).energyDensity
            ((D.metric (s + h * l)).components (A + h • fun y => toForm (w y))) x
              ∂(T.stretch (D.metric (s + h * l))).volume :=
      integral_nonneg fun x => (F.stretch _).energyDensity_nonneg _ x
    rw [D.core_eq s, ← D.core_eq (s + h * l)]
    constructor <;> linarith
  · obtain ⟨X, hX, hXA, g, hg, h6⟩ := h2.exists_inner
    refine ⟨X, hX, hXA, g, hg, h6.trans ?_⟩
    have h7 : C' * (K * h ^ 4) ^ 2 ≤ |C'| * max K (K ^ 2) * h ^ 8 := by
      rw [show C' * (K * h ^ 4) ^ 2 = C' * K ^ 2 * h ^ 8 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) (le_max_right _ _) (sq_nonneg _)
        (abs_nonneg _)) (by positivity)
    have h8 : 0 ≤ |C'| * max K (K ^ 2) * h ^ 8 := by positivity
    linarith

end LatitudeSum

end FurtherProofs.InstantonKnot
