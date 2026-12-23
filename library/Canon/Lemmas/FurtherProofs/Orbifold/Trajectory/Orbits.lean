/-
The numbers of the orbits of trajectories.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StaticAction
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Clocks

/-!
# Orbits of trajectories

Gauge transformations and translations act on the trajectories of index one between two critical
classes.  There are finitely many orbits, each has a sign, and the sums of the signs are the numbers
of trajectories.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.isolatedTrajectories`: the trajectories of index one between
  two classes.
* `FurtherProofs.Orbifold.SliceDatum.IsOrbitMap e`: the map `e` tells the orbits apart.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsVelocitySign.eq`,
  `FurtherProofs.Orbifold.SliceDatum.IsVelocitySign.gaugeTransform`: the sign of a trajectory
  is unique and depends on its orbit only.
* `FurtherProofs.Orbifold.SliceDatum.IsOrbitMap.exists_isCount`: **the numbers of orbits.**
-/

open scoped Manifold ContDiff Quaternion
open Set Filter MeasureTheory Module
open FurtherProofs.InstantonKnot (IsTransition carried clock corner corner_carried
  eventually_forall_exists_clock_eq isInvertible_carried lineSign mapForm pathForm pathVelocity
  toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

section Operators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Two isomorphisms which consist of one operator and of one further equation each are joined by
such isomorphisms if both equations are positive on the same solution of the operator. -/
private theorem isInvertible_segment {S S' : X × (Fin 0 → ℝ) →L[ℝ] Y × (Fin 1 → ℝ)}
    (hc : corner S' = corner S) (hS : S.IsInvertible) {x : X} (h : (S (x, 0)).1 = 0)
    (h0 : 0 < (S (x, 0)).2 0) (h1 : 0 < (S' (x, 0)).2 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    corner (S + t • (S' - S)) = corner S ∧ (S + t • (S' - S)).IsInvertible := by
  obtain ⟨e, he⟩ := hS
  set R := S + t • (S' - S)
  have hR (z : X × (Fin 0 → ℝ)) : (R z).1 = (S z).1 := by
    have h2 : (S' z).1 = (S z).1 := by
      have h3 : z = (z.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
      rw [h3]
      exact congrArg (fun D : X →L[ℝ] Y => D z.1) hc
    simp [R, h2]
  have hx : (R (x, 0)).1 = 0 := (hR _).trans h
  have hx0 : 0 < (R (x, 0)).2 0 := by
    have h2 : (R (x, 0)).2 0 = (1 - t) * (S (x, 0)).2 0 + t * (S' (x, 0)).2 0 := by
      simp [R]
      ring
    rw [h2]
    rcases eq_or_lt_of_le ht.1 with rfl | h3
    · simpa using h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) h0.le) (mul_pos h3 h1)
  have key (z : X × (Fin 0 → ℝ)) (hz : (R z).1 = 0) : ∃ c : ℝ, z = c • (x, 0) := by
    refine ⟨(S z).2 0 / (S (x, 0)).2 0, e.injective ?_⟩
    rw [map_smul, ← ContinuousLinearEquiv.coe_coe, he]
    refine Prod.ext ?_ (funext fun i => ?_)
    · rw [← hR z, hz, Prod.smul_fst, h, smul_zero]
    · rw [Subsingleton.elim i 0, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ h0.ne']
  refine ⟨ContinuousLinearMap.ext fun y => hR (y, 0), .ofBijective R
    ((Submodule.eq_bot_iff _).2 fun z hz => ?_) (LinearMap.range_eq_top.2 fun y => ?_),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · have hz' : R z = 0 := hz
    obtain ⟨c, rfl⟩ := key z (congrArg Prod.fst hz')
    rw [map_smul] at hz'
    have h2 := congrFun (congrArg Prod.snd hz') 0
    rw [Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at h2
    rw [(mul_eq_zero.1 h2).resolve_right hx0.ne', zero_smul]
  · refine ⟨e.symm y + ((y.2 0 - (R (e.symm y)).2 0) / (R (x, 0)).2 0) • (x, 0), ?_⟩
    have h2 : (R (e.symm y)).1 = y.1 := by
      rw [hR, ← he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
    show R _ = y
    rw [map_add, map_smul]
    refine Prod.ext ?_ (funext fun i => ?_)
    · rw [Prod.fst_add, Prod.smul_fst, hx, smul_zero, add_zero, h2]
    · rw [Subsingleton.elim i 0, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, div_mul_cancel₀ _ hx0.ne', add_sub_cancel]

/-- Two isomorphisms which consist of one operator and of one further equation each are joined by
such isomorphisms if both equations are positive on the same solution of the operator. -/
private theorem exists_path {S S' : X × (Fin 0 → ℝ) →L[ℝ] Y × (Fin 1 → ℝ)}
    (hc : corner S' = corner S) (hS : S.IsInvertible) {x : X} (h : (S (x, 0)).1 = 0)
    (h0 : 0 < (S (x, 0)).2 0) (h1 : 0 < (S' (x, 0)).2 0) :
    ∃ R : Icc (0 : ℝ) 1 → X × (Fin 0 → ℝ) →L[ℝ] Y × (Fin 1 → ℝ), Continuous R ∧
      R ⟨0, by simp⟩ = S ∧ R ⟨1, by simp⟩ = S' ∧
        ∀ t, corner (R t) = corner S ∧ (R t).IsInvertible :=
  ⟨fun t => S + (t : ℝ) • (S' - S), by fun_prop, by simp, by simp,
    fun t => isInvertible_segment hc hS h h0 h1 t.2⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem carried_apply {X' Y' U W : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (a : X ≃L[ℝ] X') (b : Y ≃L[ℝ] Y')
    (S : X × U →L[ℝ] Y × W) (x : X) : carried a b S (a x, 0) = (b (S (x, 0)).1, (S (x, 0)).2) :=
  congrArg (fun x => (b (S (x, 0)).1, (S (x, 0)).2)) (a.symm_apply_apply x)

end Operators

namespace SliceDatum

open FurtherProofs.InstantonKnot (conjugate imaginaryPart)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {a a' : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The sign of a trajectory** is unique. -/
theorem IsVelocitySign.eq {K : Set (ℝ × N.Slice → FormSpace)} {o : (N.family Unit).Signs K}
    {σ σ' : ℤ} (h : IsVelocitySign o a σ) (h' : IsVelocitySign o a σ') : σ = σ' := by
  obtain ⟨j, S, hS, hK, rfl⟩ := h 0
  obtain ⟨j', S', hS', -, rfl⟩ := h' 0
  obtain rfl : j = j' := Subtype.ext (hS.isJet.eq hS'.isJet)
  obtain ⟨R, hR, h0, h1, h2⟩ := exists_path (hS'.corner_eq.trans hS.corner_eq.symm)
    hS.isInvertible hS.apply_eq_zero hS.pos hS'.pos
  have h3 := o.sign_eq_of_continuous (f := fun _ : Icc (0 : ℝ) 1 => ⟨((), _), hK⟩) continuous_const
    hR (fun t => (h2 t).1.trans hS.corner_eq) (fun t => (h2 t).2) ⟨0, by simp⟩ ⟨1, by simp⟩
  rwa [h0, h1] at h3

/-- The sign of a translate. -/
theorem IsVelocitySign.comp_add {K : Set (ℝ × N.Slice → FormSpace)} {o : (N.family Unit).Signs K}
    {σ : ℤ} (h : IsVelocitySign o a σ) (c : ℝ) : IsVelocitySign o (fun t => a (t + c)) σ :=
  fun d => by simpa only [add_assoc] using h (d + c)

omit [J.Boundaryless] in
/-- The velocity of a transform. -/
private theorem pathVelocity_gaugeTransform {g : N.Slice → ℍ[ℝ]} (ha : N.bundle.IsConnectionPath a)
    (t : ℝ) (y : N.Slice) (i : Fin 3) :
    pathVelocity (fun t => N.bundle.gaugeTransform g (a t)) t y i =
      (g y)⁻¹ * pathVelocity a t y i * g y := by
  let L : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    (mapForm 3 (LinearMap.mulLeft ℝ (g y)⁻¹ ∘ₗ LinearMap.mulRight ℝ (g y))).toContinuousLinearMap
  have h1 : HasDerivAt (fun t => a t y) (pathVelocity a t y) t :=
    (MetricBundle.hasDerivAt_cylinder (ha.isSmooth.isDiffAt (t, y))).differentiableAt.hasDerivAt
  have h2 := (L.hasFDerivAt.comp_hasDerivAt t h1).add_const
    (WithLp.toLp 2 fun i => (g y)⁻¹ * N.bundle.deriv i g y)
  have h3 : (fun t => N.bundle.gaugeTransform g (a t) y) = fun t => L (a t y) +
      WithLp.toLp 2 fun i => (g y)⁻¹ * N.bundle.deriv i g y := funext fun t => PiLp.ext fun i =>
    congrArg (· + _) (mul_assoc _ _ _)
  refine (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i)
    ((congrArg (fun f => _root_.deriv f t) h3).trans h2.deriv)).trans ?_
  exact (mul_assoc _ _ _).symm

/-- The linearised equation at a transform. -/
private theorem operator_gaugeTransform {g : N.Slice → ℍ[ℝ]} (hg : g ∈ N.bundle.gaugeGroup)
    (ha : N.bundle.cylinder.theory.IsField (pathForm a))
    (ha' : N.bundle.cylinder.theory.IsField (pathForm fun t => N.bundle.gaugeTransform g (a t))) :
    N.operator (pathForm fun t => N.bundle.gaugeTransform g (a t)) =
      (QuaternionBundle.conjugateLp (N.constantGauge (⟨g, hg⟩⁻¹ : N.bundle.gaugeGroup)).1
        ).toContinuousLinearEquiv.toContinuousLinearMap ∘L N.operator (pathForm a) ∘L
          (QuaternionBundle.conjugateJets (N.constantGauge
            (⟨g, hg⟩⁻¹ : N.bundle.gaugeGroup))).symm.toContinuousLinearMap := by
  set γ := N.constantGauge (⟨g, hg⟩⁻¹ : N.bundle.gaugeGroup)
  have h0 : (fun p => (γ.1.1 p)⁻¹) = fun p : ℝ × N.Slice => g p.2 := funext fun p => inv_inv _
  have h1 : N.bundle.cylinder.gaugeTransform (fun p => (γ.1.1 p)⁻¹) (pathForm a) =
      pathForm fun t => N.bundle.gaugeTransform g (a t) := by
    rw [h0, QuaternionBundle.gaugeTransform_pathForm hg]
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hc : N.bundle.cylinder.theory.IsCondition fun (_ : Unit) _ => () :=
    N.bundle.cylinder.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (P := N.family Unit) (z := ((), pathForm a)) hc ha
    (N.bundle.cylinder.imaginaryForms.isEmbedded hC₀)
  have h2 := hL.gaugeTransform ((N.family Unit).isGaugeInvariant_problem hc) ha γ
  rw [← h1] at ha' ⊢
  rw [operator, operator, hL.fieldOperator_eq ha, h2.fieldOperator_eq ha']
  rfl

/-- **Gauge transformations** keep the sign of a trajectory. -/
theorem IsVelocitySign.gaugeTransform (hE : finrank ℝ E = 3) {X Y : {B // N.term.IsCritical B}}
    (ha : N.term.IsTrajectory X.1 Y.1 a) {o : N.Signs} (ho : (o (limits ⟦X⟧ ⟦Y⟧)).IsInvariant)
    {σ : ℤ} (h : IsVelocitySign (o (limits ⟦X⟧ ⟦Y⟧)) a σ) {g : N.Slice → ℍ[ℝ]}
    (hg : g ∈ N.bundle.gaugeGroup) : IsVelocitySign (o (limits ⟦X⟧ ⟦Y⟧))
      (fun t => N.bundle.gaugeTransform g (a t)) σ := by
  intro c
  obtain ⟨j, S, hS, hK, rfl⟩ := h c
  let γ := N.constantGauge (⟨g, hg⟩⁻¹ : N.bundle.gaugeGroup)
  have h0 : (fun p => (γ.1.1 p)⁻¹) = fun p : ℝ × N.Slice => g p.2 := funext fun p => inv_inv _
  have h1 : N.bundle.cylinder.gaugeTransform (fun p => (γ.1.1 p)⁻¹) (pathForm fun t => a (t + c)) =
      pathForm fun t => N.bundle.gaugeTransform g (a (t + c)) := by
    rw [h0, QuaternionBundle.gaugeTransform_pathForm hg]
  have hc := ha.comp_add c
  have h2 := hc.gaugeTransform hg
  let X' : {B // N.term.IsCritical B} := ⟨_, (h2.exists_orderSize_left_le hE).1⟩
  let Y' : {B // N.term.IsCritical B} := ⟨_, (h2.exists_orderSize_right_le hE).1⟩
  have hX : (⟦X'⟧ : N.CriticalClass) = ⟦X⟧ :=
    (Quotient.sound (s := N.term.criticalSetoid) ⟨g, hg, rfl⟩).symm
  have hY : (⟦Y'⟧ : N.CriticalClass) = ⟦Y⟧ :=
    (Quotient.sound (s := N.term.criticalSetoid) ⟨g, hg, rfl⟩).symm
  have h3 : (pathForm fun t => N.bundle.gaugeTransform g (a (t + c))) ∈
      N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧) := by
    have h3 := pathForm_mem_withLimits hE (X := X') (Y := Y') h2
    rwa [hX, hY] at h3
  have h4 : (fun p => conjugate γ.1.1 p (imaginaryPart (pathForm
      (pathVelocity fun t => a (t + c)) p))) = fun p => imaginaryPart (pathForm
        (pathVelocity fun t => N.bundle.gaugeTransform g (a (t + c))) p) := by
    refine funext fun p => congrArg imaginaryPart (PiLp.ext fun i => ?_)
    have hv := hc.isFlowLine.isConnectionPath.velocity.isConnection_pathForm
    refine (congrArg (fun v => PropertyP.twistForm γ.1.1 p v i)
      (toForm_imaginaryPart (hv.2 p))).trans ?_
    rw [PropertyP.twistForm_apply]
    show (g p.2)⁻¹ * _ * ((g p.2)⁻¹)⁻¹ = _
    rw [inv_inv]
    cases i using Fin.cases with
    | zero => exact (congrArg (· * g p.2) (mul_zero _)).trans (zero_mul _)
    | succ i => exact (pathVelocity_gaugeTransform hc.isFlowLine.isConnectionPath p.1 p.2 i).symm
  have h5 := QuaternionBundle.isJet_conjugateJets γ hS.isJet
  rw [h4] at h5
  have h6 := carried_apply (QuaternionBundle.conjugateJets γ)
    (QuaternionBundle.conjugateLp γ.1).toContinuousLinearEquiv S j
  refine ⟨QuaternionBundle.conjugateJets γ j, carried (QuaternionBundle.conjugateJets γ)
    (QuaternionBundle.conjugateLp γ.1).toContinuousLinearEquiv S, ⟨h5, ?_, isInvertible_carried
      hS.isInvertible, ?_, ?_⟩, h3, ?_⟩
  · rw [corner_carried, hS.corner_eq]
    exact (operator_gaugeTransform hg (isField_pathForm hE hc) (isField_pathForm hE h2)).symm
  · exact (congrArg Prod.fst h6).trans ((congrArg _ hS.apply_eq_zero).trans (map_zero _))
  · exact hS.pos.trans_eq (congrFun (congrArg Prod.snd h6) 0).symm
  · have h7 : N.bundle.cylinder.theory.IsField (pathForm fun t => a (t + c)) :=
      isField_pathForm hE hc
    exact ho γ ⟨((), pathForm fun t => a (t + c)), hK⟩ ⟨((), _), h3⟩ h7 (Prod.ext rfl h1.symm)
      hS.corner_eq hS.isInvertible

variable (N) in
/-- The trajectories of index one from the class `s` to the class `t`. -/
def isolatedTrajectories (s t : N.CriticalClass) :
    Set (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
  {a | (N.operator (pathForm a)).toLinearMap.index = 1 ∧
    ∃ X Y : {B // N.term.IsCritical B}, ⟦X⟧ = s ∧ ⟦Y⟧ = t ∧ N.term.IsTrajectory X.1 Y.1 a}

/-- **The degrees at the ends** of a trajectory of index one differ. -/
theorem degree_add_degree_eq_one (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)))
    (o : N.Signs) {s t : N.CriticalClass} (ha : a ∈ N.isolatedTrajectories s t) :
    d s + d t = 1 := by
  obtain ⟨h1, X, Y, rfl, rfl, ha⟩ := ha
  obtain ⟨σ, hσ⟩ := exists_isVelocitySign_of_mem hE hN ⟨h1, Y, rfl, ha⟩ o
  obtain ⟨j, S, hS, hK, -⟩ := hσ 0
  exact (hd (z := ((), _)) hK hS.corner_eq hS.isInvertible).symm

/-- **The signs of trajectories** which differ by a gauge transformation and a translation. -/
private theorem IsVelocitySign.eq_of_orbit (hE : finrank ℝ E = 3) {o : N.Signs}
    (hi : ∀ x, (o x).IsInvariant) {s t s' t' : N.CriticalClass}
    (ha : a ∈ N.isolatedTrajectories s t) (ha' : a' ∈ N.isolatedTrajectories s' t')
    {g : N.Slice → ℍ[ℝ]} (hg : g ∈ N.bundle.gaugeGroup) {c : ℝ}
    (h : a' = fun t => N.bundle.gaugeTransform g (a (t + c))) {σ σ' : ℤ}
    (hσ : IsVelocitySign (o (limits s t)) a σ) (hσ' : IsVelocitySign (o (limits s' t')) a' σ') :
    σ = σ' := by
  obtain ⟨-, X, Y, rfl, rfl, ha⟩ := ha
  obtain ⟨-, X', Y', rfl, rfl, ha'⟩ := ha'
  subst h
  have h1 := (ha.comp_add c).gaugeTransform hg
  have hX : (⟦X'⟧ : N.CriticalClass) = ⟦X⟧ := (Quotient.sound (s := N.term.criticalSetoid)
    ⟨g, hg, funext fun y => tendsto_nhds_unique (h1.tendsto_atBot y) (ha'.tendsto_atBot y)⟩).symm
  have hY : (⟦Y'⟧ : N.CriticalClass) = ⟦Y⟧ := (Quotient.sound (s := N.term.criticalSetoid)
    ⟨g, hg, funext fun y => tendsto_nhds_unique (h1.tendsto_atTop y) (ha'.tendsto_atTop y)⟩).symm
  rw [hX, hY] at hσ'
  exact ((hσ.comp_add c).gaugeTransform hE (ha.comp_add c) (hi _) hg).eq hσ'

variable (N) in
/-- The map `e` tells the orbits of paths of connections under gauge transformations and
translations apart. -/
def IsOrbitMap {β : Type*} (e : (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → β) : Prop :=
  ∀ a a', N.bundle.IsConnectionPath a → N.bundle.IsConnectionPath a' → (e a = e a' ↔
    ∃ g ∈ N.bundle.gaugeGroup, ∃ c : ℝ, a' = fun t => N.bundle.gaugeTransform g (a (t + c)))

variable (N) in
/-- **The orbits** tell themselves apart. -/
theorem isOrbitMap : N.IsOrbitMap fun a => {a' | ∃ g ∈ N.bundle.gaugeGroup, ∃ c : ℝ,
    a' = fun t => N.bundle.gaugeTransform g (a (t + c))} := fun a a' _ _ => by
  refine ⟨fun h => h.symm.subset ⟨1, one_mem _, 0, funext fun t => ?_⟩, ?_⟩
  · rw [add_zero, QuaternionBundle.gaugeTransform_one]
  · rintro ⟨g, hg, c, rfl⟩
    refine Set.ext fun b => ⟨?_, ?_⟩
    · rintro ⟨u, hu, d, rfl⟩
      let γ : N.bundle.gaugeGroup := ⟨g, hg⟩⁻¹ * ⟨u, hu⟩
      have h1 : g * γ.1 = u := congrArg Subtype.val
        (mul_inv_cancel_left (⟨g, hg⟩ : N.bundle.gaugeGroup) ⟨u, hu⟩)
      refine ⟨γ.1, γ.2, d - c, funext fun t => ?_⟩
      dsimp only
      rw [← QuaternionBundle.gaugeTransform_mul hg γ.2, h1, add_assoc, sub_add_cancel]
    · rintro ⟨u, hu, d, rfl⟩
      refine ⟨g * u, mul_mem hg hu, d + c, funext fun t => ?_⟩
      dsimp only
      rw [QuaternionBundle.gaugeTransform_mul hg hu, add_assoc]

variable {β : Type*} {e : (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → β} (he : N.IsOrbitMap e)

include he

private theorem IsOrbitMap.gaugeTransform (ha : N.bundle.IsConnectionPath a) {g : N.Slice → ℍ[ℝ]}
    (hg : g ∈ N.bundle.gaugeGroup) : e (fun t => N.bundle.gaugeTransform g (a t)) = e a := by
  have h1 : N.bundle.IsConnectionPath fun t => N.bundle.gaugeTransform g (a t) :=
    ha.gaugeTransform (u := fun p => g p.2) ⟨hg.1.comp_snd, fun p => hg.2 p.2⟩
  exact ((he a _ ha h1).2 ⟨g, hg, 0, funext fun t => by rw [add_zero]⟩).symm

omit [J.Boundaryless] in
private theorem IsOrbitMap.comp_add (ha : N.bundle.IsConnectionPath a) (τ : ℝ) :
    e (fun θ => a (θ + τ)) = e a :=
  ((he _ _ ha (ha.comp_add τ)).2 ⟨1, one_mem _, τ, funext fun _ =>
    (QuaternionBundle.gaugeTransform_one _).symm⟩).symm

/-- The orbits of trajectories which start at one connection. -/
theorem IsOrbitMap.image_isolatedTrajectories (hE : finrank ℝ E = 3) (hM : N.IsMorse)
    (X : {B // N.term.IsCritical B}) (t : N.CriticalClass) :
    e '' N.isolatedTrajectories ⟦X⟧ t = e '' N.rigidTrajectories X t := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ⟨h1, X', Y, hX, rfl, ha⟩, rfl⟩
    obtain ⟨g, hg, hgX⟩ := Quotient.exact (s := N.term.criticalSetoid) hX
    have := hM.connectedSpace
    have h2 := ha.gaugeTransform hg
    have h3 : N.bundle.gaugeTransform g X'.1 = X.1 := hgX
    rw [h3] at h2
    have h4 := (FloerAnalysis.isFredholm_equiv_comp (ha.isFredholm_operator hE hM.isRegular)
      (QuaternionBundle.conjugateJets (N.constantGauge (⟨g, hg⟩⁻¹ : N.bundle.gaugeGroup))).symm
        (QuaternionBundle.conjugateLp (N.constantGauge (⟨g, hg⟩⁻¹ : N.bundle.gaugeGroup)).1
          ).toContinuousLinearEquiv).2
    rw [← operator_gaugeTransform hg (isField_pathForm hE ha) (isField_pathForm hE h2)] at h4
    exact ⟨_, ⟨h4.trans h1,
      ⟨_, (h2.exists_orderSize_right_le hE).1⟩, (Quotient.sound (s := N.term.criticalSetoid)
        ⟨g, hg, rfl⟩).symm, h2⟩, he.gaugeTransform ha.isFlowLine.isConnectionPath hg⟩
  · rintro _ ⟨a, ⟨h1, Y, hY, ha⟩, rfl⟩
    exact ⟨a, ⟨h1, X, Y, rfl, hY, ha⟩, rfl⟩

/-- **Finitely many orbits.** -/
theorem IsOrbitMap.finite_image_rigidTrajectories (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (hS : ∀ t, ∃ S, N.IsClock S t)
    (X : {B // N.term.IsCritical B}) (t : N.CriticalClass) :
    (e '' N.rigidTrajectories X t).Finite := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  rcases eq_or_ne (⟦X⟧ : N.CriticalClass) t with rfl | hX
  · rw [rigidTrajectories_self hE hM, image_empty]
    exact finite_empty
  -- a clock which shows one value exactly once
  obtain ⟨S, hS'⟩ := hS t
  obtain ⟨r, hr⟩ := exists_forall_isTransition hE hN hS' hS'.isIndicator (s := ⟦X⟧)
  have h0 := eventually_forall_clock hE hN hS Quotient.out_eq (n := 0)
    (Q := fun s t f _ => ((N.family Unit).problem fun _ => f).IsRegularTo
      {z | z.2 ∈ N.cylinder.withLimits (limits s t)} 0)
    (fun s t f hf h0 => (number_eq_zero_of_forall_ne hE hM hf h0 1).1) (fun s t f c hf hc => by
      have h1 := hc.isRegularTo hE hN hf
      rwa [s.out_eq] at h1) hS'.isIndicator
  obtain ⟨ρ, h1, h2⟩ := (h0.and
    (eventually_forall_exists_clock_eq r (u := 1) (v := 0) (.inl ⟨rfl, rfl⟩))).exists
  let C (_ : Unit) (A : ℝ × N.Slice → FormSpace) : ℝ :=
    N.cylinder.clock (k := .inr 0) S ρ (ρ + 1) A - ρ
  have hC : N.bundle.cylinder.theory.IsCondition C :=
    (N.cylinder.isCondition_clock (k := .inr 0) S (lt_add_one ρ) Unit).comp
      (f := fun p => p.2 - ρ) (contDiff_snd.sub contDiff_const)
  have h3 : (N.family Unit).IsRegularOver N.cylinder C univ 0 := by
    refine hM.isRegularOver hN.isCylindrical (fun x => ⟨x (.inl 0), x (.inr 0), congrArg _ ?_⟩) hC
      fun s t => (h1 ρ ⟨by linarith, by linarith⟩ (ρ + 1) (lt_add_one ρ) s t).1
    exact funext fun k => by rcases k with k | k <;> rw [Subsingleton.elim k 0] <;> rfl
  obtain ⟨-, R, hR, hR'⟩ := h3.isCounted_one (x := limits ⟦X⟧ t) le_rfl
    (fun k => by rcases k with k | k <;> exact hM) N.hasIndexStep.prod N.exists_time_pos
      (by rw [finrank_self]; norm_num)
  have key (b : β) (hb : b ∈ e '' N.rigidTrajectories X t) : ∃ z ∈ R, ∃ a ∈ N.rigidTrajectories X t,
      e a = b ∧ N.bundle.cylinder.IsGaugeEquivalent z.2 (pathForm a) := by
    obtain ⟨a, ha, rfl⟩ := hb
    have h4 : IsTransition r 1 0 fun τ => S.function (a τ) := by
      obtain ⟨h5, Y, hY, ha⟩ := ha
      have h6 := hr X Y a rfl hY ha h5.le
      rwa [indicator_of_mem (show (⟦X⟧ : N.CriticalClass) ∈ ({t}ᶜ : Set N.CriticalClass) from hX),
        indicator_of_notMem (by simp)] at h6
    obtain ⟨τ, hτ, -, -⟩ := h2 _ h4 ρ ⟨by linarith, by linarith⟩ (ρ + 1)
    obtain ⟨h5, Y, hY, h6⟩ := mem_rigidTrajectories_translate hE hM ha (τ - 1)
    have h7 : C () (pathForm fun θ => a (θ + (τ - 1))) = 0 := by
      refine sub_eq_zero.2 (Eq.trans ?_ hτ)
      show clock ρ (ρ + 1) (fun θ => S.function (a (1 * θ + 1 + (τ - 1)))) = _
      exact congrArg _ (funext fun θ => congrArg (fun t => S.function (a t)) (by ring))
    have h8 := hasDimension_pathForm hE hM hC h6
    rw [h5, sub_self] at h8
    have h9 := pathForm_mem_withLimits hE h6
    rw [hY] at h9
    have h10 : ((), pathForm fun θ => a (θ + (τ - 1))) ∈ ((N.family Unit).problem C).solutions
        {z | z.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ t) ∧ z.1 ∈ univ} := by
      have h11 := (pathForm_mem_solutions hE h6).1
      exact ⟨⟨h11.isField, h11.equation_eq_zero, h7⟩, h9, mem_univ _⟩
    obtain ⟨z, ⟨hz, -, hz'⟩, -⟩ := hR' _ h10 ((h3.isRegularTo _).isRegular
      ⟨h10.1, h9, subset_closure (mem_univ _)⟩ h8 le_rfl)
    obtain ⟨-, Y', -, ha⟩ := ha
    exact ⟨z, hz, _, ⟨h5, Y, hY, h6⟩, he.comp_add ha.isFlowLine.isConnectionPath _, hz'⟩
  choose! z hz a ha hab hza using key
  refine Set.Finite.of_finite_image (f := z) (R.finite_toSet.subset ?_) fun b hb b' hb' h => ?_
  · rintro _ ⟨b, hb, rfl⟩
    exact hz b hb
  · rw [← hab b hb, ← hab b' hb']
    obtain ⟨-, Y, -, h4⟩ := ha b hb
    obtain ⟨-, Y', -, h5⟩ := ha b' hb'
    exact congrArg e (eq_of_isGaugeEquivalent_pathForm hM.isRegular h4 h5
      ((hza b hb).symm.trans (h ▸ hza b' hb')))

/-- Trajectories of one orbit which start at one connection are translates. -/
theorem IsOrbitMap.apply_eq_iff (hM : N.IsMorse) {X : {B // N.term.IsCritical B}}
    {t : N.CriticalClass} (ha : a ∈ N.rigidTrajectories X t) (ha' : a' ∈ N.rigidTrajectories X t) :
    e a = e a' ↔ ∃ τ : ℝ, a' = fun θ => a (θ + τ) := by
  obtain ⟨-, Y, -, ha⟩ := ha
  obtain ⟨-, Y', -, ha'⟩ := ha'
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨g, hg, c, rfl⟩ :=
      (he _ _ ha.isFlowLine.isConnectionPath ha'.isFlowLine.isConnectionPath).1 h
    exact ⟨c, (eq_of_isGaugeEquivalent_pathForm hM.isRegular (ha.comp_add c) ha' ⟨_,
      ⟨hg.1.comp_snd, fun p => hg.2 p.2⟩, QuaternionBundle.gaugeTransform_pathForm hg _⟩).symm⟩
  · rintro ⟨τ, rfl⟩
    exact (he.comp_add ha.isFlowLine.isConnectionPath τ).symm

/-- The orbits of trajectories have signs. -/
private theorem exists_orbitSign (hE : finrank ℝ E = 3) {o : N.Signs}
    (hi : ∀ x, (o x).IsInvariant) : ∃ ε : β → ℤ, ∀ s t, ∀ a ∈ N.isolatedTrajectories s t, ∀ σ,
      IsVelocitySign (o (limits s t)) a σ → ε (e a) = -lineSign * σ := by
  have h (b : β) : ∃ ε : ℤ, ∀ s t, ∀ a ∈ N.isolatedTrajectories s t, e a = b → ∀ σ,
      IsVelocitySign (o (limits s t)) a σ → ε = -lineSign * σ := by
    by_cases h : ∃ σ s t a, a ∈ N.isolatedTrajectories s t ∧ e a = b ∧
      IsVelocitySign (o (limits s t)) a σ
    · obtain ⟨σ, s, t, a, ha, hab, hσ⟩ := h
      refine ⟨-lineSign * σ, fun s' t' a' ha' hab' σ' hσ' => congrArg _ ?_⟩
      obtain ⟨X, Y, -, -, h1⟩ := ha.2
      obtain ⟨X', Y', -, -, h2⟩ := ha'.2
      obtain ⟨g, hg, c, h3⟩ := (he _ _ h1.isFlowLine.isConnectionPath
        h2.isFlowLine.isConnectionPath).1 (hab.trans hab'.symm)
      exact hσ.eq_of_orbit hE hi ha ha' hg h3 hσ'
    · exact ⟨0, fun s t a ha hab σ hσ => (h ⟨σ, s, t, a, ha, hab, hσ⟩).elim⟩
  choose ε hε using h
  exact ⟨ε, fun s t a ha σ hσ => hε _ s t a ha rfl σ hσ⟩

/-- **The numbers of orbits.**  Each orbit of trajectories of index one has a sign, and the sums of
the signs are the numbers of trajectories. -/
theorem IsOrbitMap.exists_isCount (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (hS : ∀ t, ∃ S, N.IsClock S t)
    {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)))
    {o : N.Signs} (hi : ∀ x, (o x).IsInvariant) :
    ∃ ε : β → ℤ, (∀ s t, (e '' N.isolatedTrajectories s t).Finite) ∧
      (∀ s t, ∀ a ∈ N.isolatedTrajectories s t, ∀ σ, IsVelocitySign (o (limits s t)) a σ →
        ε (e a) = -lineSign * σ) ∧
      IsCount o fun s t => ∑ᶠ O ∈ e '' N.isolatedTrajectories s t, ε O := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  obtain ⟨ε, hε⟩ := exists_orbitSign he hE hi
  have hX (s : N.CriticalClass) : (⟦s.out⟧ : N.CriticalClass) = s := s.out_eq
  have hI (s t : N.CriticalClass) :
      e '' N.isolatedTrajectories s t = e '' N.rigidTrajectories s.out t := by
    have h1 := he.image_isolatedTrajectories hE hM s.out t
    rwa [hX] at h1
  have h1 := isCount hE hN hS hi hX (e := e) (R := fun _ _ O σ => σ = ε O)
    (fun s t a ha a' ha' => he.apply_eq_iff hM ha ha') fun s t a ha σ hσ σ' => by
      obtain ⟨h1, Y, hY, ha⟩ := ha
      rw [hε s t a ⟨h1, s.out, Y, hX s, hY, ha⟩ σ hσ]
  have h2 (s t : N.CriticalClass) : InstantonFloer.Closed.signedSum
      (e '' N.rigidTrajectories s.out t) (fun O σ => σ = ε O) =
        ∑ᶠ O ∈ e '' N.isolatedTrajectories s t, ε O := by
    rw [hI]
    refine finsum_mem_congr rfl fun O _ => ?_
    have h3 : ∃! σ, σ = ε O := ⟨_, rfl, fun _ h => h⟩
    exact (dif_pos h3).trans h3.choose_spec.1
  refine ⟨ε, fun s t => ?_, hε, ?_⟩
  · by_cases hst : s = t
    · subst hst
      refine Set.Finite.subset finite_empty ?_
      rintro _ ⟨a, ha, rfl⟩
      have h3 := degree_add_degree_eq_one hE hN hd o ha
      rw [CharTwo.add_self_eq_zero] at h3
      exact zero_ne_one h3
    · rw [hI]
      exact he.finite_image_rigidTrajectories hE hN hS _ _
  · simpa only [h2] using h1

end SliceDatum

end FurtherProofs.Orbifold
