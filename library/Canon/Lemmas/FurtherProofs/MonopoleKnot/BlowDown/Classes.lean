/-
The classes of critical points and the moduli spaces when no critical point is reducible.
-/
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Manifold.Orientation
import Canon.MonopoleFloer.Count
import Canon.MonopoleFloer.FloerComplex
import Canon.MonopoleFloer.Orientation
import Canon.MonopoleFloer.Perturbation

/-!
# Monopole Floer theory without reducible critical points

When the first Chern class is not torsion, a regular perturbation has no reducible critical
points.  Then the classes of critical points are the monopoles up to gauge, the trajectories are
the flow lines of pairs, and the complex of monopole Floer homology is the free module on the
classes with the matrix of the irreducible counts.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsIrreducible he u q`: no critical point is reducible.

## Main results

* `FurtherProofs.MonopoleKnot.isRepresentedBy_blowUp_iff`: classes are monopoles up to gauge.
* `FurtherProofs.MonopoleKnot.nonempty_linearEquiv_matrixModuleHomology`: the complex.
* `FurtherProofs.MonopoleKnot.isTrajectory_iff`: trajectories are flow lines.
* `FurtherProofs.MonopoleKnot.isConstantModuloGauge_blowUp_iff`: the constant ones.
* `FurtherProofs.MonopoleKnot.gaugeOrbit_blowUp_eq_iff`,
  `FurtherProofs.MonopoleKnot.unparametrisedOrbit_blowUp_eq_iff`: points of the moduli spaces.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Polynomial
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The classes of two elements under an equivalence relation. -/
theorem setOf_eq_setOf_iff {A : Type*} {r : A → A → Prop} (h : Equivalence r) {a b : A} :
    {c | r a c} = {c | r b c} ↔ r a b :=
  ⟨fun h1 => h1.superset (h.refl b), fun h1 => Set.ext fun _ =>
    ⟨h.trans (h.symm h1), h.trans h1⟩⟩

/-- A path in a normed space with a limit, whose velocity has a limit too, comes to rest. -/
theorem eq_zero_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hf : ∀ t, HasDerivAt f (f' t) t) {a b : E} (h : Tendsto f atBot (𝓝 a))
    (h' : Tendsto f' atBot (𝓝 b)) : b = 0 := by
  have h1 : Tendsto (fun t => f (t + 1) - f t) atBot (𝓝 0) := by
    simpa using (h.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)).sub h
  refine tendsto_nhds_unique (Metric.tendsto_nhds.2 fun ε hε => ?_) h1
  obtain ⟨T, hT⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h' (ε / 2) (half_pos hε))
  filter_upwards [eventually_le_atBot (T - 1)] with t ht
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => f s - s • b)
    (f' := fun s => f' s - (1 : ℝ) • b) (a := t) (b := t + 1) (C := ε / 2)
    (fun s _ => ((hf s).sub ((hasDerivAt_id s).smul_const b)).hasDerivWithinAt)
    (fun s hs => by
      rw [one_smul, ← dist_eq_norm]
      exact (hT s (by linarith [hs.2])).le) (t + 1) ⟨by linarith, le_rfl⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  calc ‖f (t + 1) - f t - b‖ = ‖f (t + 1) - (t + 1) • b - (f t - t • b)‖ := by
        rw [add_smul, one_smul]; congr 1; abel
    _ ≤ ε / 2 := by simpa using h2

/-- A bijection of the generators carries the endomorphism of a matrix to that of the matrix with
the new names. -/
theorem domLCongr_matrixEndomorphism {R G G' : Type*} [CommRing R] (σ : G ≃ G') {k : G → G → R}
    {k' : G' → G' → R} (h : ∀ x y, k x y = k' (σ x) (σ y)) (v : G →₀ R) :
    (Finsupp.domLCongr σ : (G →₀ R) ≃ₗ[R] (G' →₀ R)) (matrixEndomorphism k v) =
      matrixEndomorphism k' ((Finsupp.domLCongr σ : (G →₀ R) ≃ₗ[R] (G' →₀ R)) v) := by
  set e : (G →₀ R) ≃ₗ[R] (G' →₀ R) := Finsupp.domLCongr σ with he
  refine LinearMap.congr_fun (f := e.toLinearMap ∘ₗ matrixEndomorphism k)
    (g := matrixEndomorphism k' ∘ₗ e.toLinearMap)
    (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_) v
  have h1 := e.toAddEquiv.map_finsum fun y => Finsupp.single y (k x y)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, matrixEndomorphism,
    LinearEquiv.coe_coe, he, Finsupp.domLCongr_single, Finsupp.linearCombination_single, one_smul]
  refine h1.trans ((finsum_congr fun y => ?_).trans (finsum_comp_equiv σ))
  simp [h, he]

/-- Without reducible classes the homology is that of the matrix of the irreducible counts,
with `U` acting by the matrix of the cut counts.  The classes may have other names. -/
theorem nonempty_linearEquiv_matrixModuleHomology {A B : Type*} (φ : B ≃ A) {O S U : Set A}
    (hO : O = univ) (hS : S = ∅) (hU : U = ∅) (n nb m mb : A → A → ℤ) :
    Nonempty (matrixModuleHomology (checkMatrix O S U n nb) (checkMapMatrix O S U n nb m mb)
      ≃ₗ[ℤ[X]] matrixModuleHomology (fun a b => n (φ a) (φ b)) fun a b => m (φ a) (φ b)) := by
  subst hO hS hU
  have h0 (x : A) : x ∈ (univ ∪ ∅ : Set A) := Or.inl trivial
  exact FloerAnalysis.nonempty_polynomialHomology_equiv
    (Finsupp.domLCongr ((Equiv.subtypeUnivEquiv h0).trans φ.symm))
    (domLCongr_matrixEndomorphism _ fun x y => (if_pos trivial).trans (by simp))
    (domLCongr_matrixEndomorphism _ fun x y => (if_pos trivial).trans (by simp))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- Gauge transformations compose by the product. -/
theorem gaugeField_gaugeField (hu0 : ∀ y, u y ≠ 0) {g h : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (hh : h ∈ gaugeGroup Y) (x : MonopoleFloer.Field Y) :
    gaugeField he u g (gaugeField he u h x) = gaugeField he u (fun y => h y * g y) x := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y =>
    spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) _ _ _)
  have hg0 : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
  have hh0 : h y ≠ 0 := norm_ne_zero_iff.1 (by simp [hh.2 y])
  have h1 : (h y * g y)⁻¹ * frameDeriv e k (fun z => h z * g z) y =
      (g y)⁻¹ * frameDeriv e k g y + (h y)⁻¹ * frameDeriv e k h y := by
    rw [frameDeriv_fun_mul e k (hh.1.mdifferentiableAt (by simp))
      (hg.1.mdifferentiableAt (by simp))]
    field_simp
  simp only [gaugeField, h1, Complex.add_im]
  ring

/-- The gauge transformation `1` acts trivially. -/
theorem gaugeField_one (x : MonopoleFloer.Field Y) : gaugeField he u (fun _ => 1) x = x := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_) <;>
    simp [gaugeField, frameDeriv_fun_const, spinorSMul]

/-- The inverse of a gauge transformation undoes it. -/
theorem gaugeField_inv_gaugeField (hu0 : ∀ y, u y ≠ 0) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (x : MonopoleFloer.Field Y) :
    gaugeField he u (fun y => (g y)⁻¹) (gaugeField he u g x) = x := by
  have h (y) : g y * (g y)⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 y]))
  simp only [gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hg) hg, h, gaugeField_one]

/-- Gauge transformations of points of the blow-up compose by the product. -/
theorem gauge_gauge_point (hu0 : ∀ y, u y ≠ 0) {g h : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (hh : h ∈ gaugeGroup Y) (c : BlownUp Y) :
    (c.gauge (e := e) he u h).gauge (e := e) he u g = c.gauge (e := e) he u fun y => h y * g y :=
  have h1 := gaugeField_gaugeField (he := he) hu0 hg hh (c.form, c.spinor)
  BlownUp.ext (congrArg Prod.fst h1) rfl (congrArg Prod.snd h1)

/-- Families of points of the blow-up that differ by one gauge transformation and a shift of the
parameters in a subgroup are equivalent. -/
theorem equivalence_gauge (hu0 : ∀ y, u y ≠ 0) (S : AddSubgroup ℝ) :
    Equivalence fun γ γ' : ℝ → BlownUp Y => ∃ s ∈ S, ∃ g ∈ gaugeGroup Y,
      γ' = fun t => (γ (t + s)).gauge (e := e) he u g := by
  have hone : ∀ c : BlownUp Y, c.gauge (e := e) he u (fun _ => 1) = c := fun c =>
    have h1 := gaugeField_one (he := he) (u := u) (c.form, c.spinor)
    BlownUp.ext (congrArg Prod.fst h1) rfl (congrArg Prod.snd h1)
  refine ⟨fun γ => ⟨0, S.zero_mem, _, const_mem_gaugeGroup norm_one, funext fun t => ?_⟩, ?_, ?_⟩
  · rw [add_zero, hone]
  · rintro γ _ ⟨s, hs, g, hg, rfl⟩
    refine ⟨-s, S.neg_mem hs, _, inv_mem_gaugeGroup hg, funext fun t => ?_⟩
    have h1 : (fun y => g y * (g y)⁻¹) = fun _ => 1 := funext fun y =>
      mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 y]))
    rw [gauge_gauge_point hu0 (inv_mem_gaugeGroup hg) hg, h1, hone, neg_add_cancel_right]
  · rintro γ _ _ ⟨s, hs, g, hg, rfl⟩ ⟨r, hr, h, hh, rfl⟩
    refine ⟨r + s, S.add_mem hr hs, _, mul_mem_gaugeGroup hg hh, funext fun t => ?_⟩
    rw [gauge_gauge_point hu0 hh hg, add_assoc]

/-- Gauge equivalence is an equivalence relation. -/
theorem equivalence_areGaugeEquivalent (hu0 : ∀ y, u y ≠ 0) :
    Equivalence (AreGaugeEquivalent (e := e) he u) := by
  have h := (equivalence_gauge (he := he) hu0 ⊥).comap fun (c : BlownUp Y) (_ : ℝ) => c
  refine (funext fun c => funext fun c' => propext ?_ : AreGaugeEquivalent (e := e) he u = _) ▸ h
  simp [AreGaugeEquivalent, funext_iff, Function.onFun]

variable [MeasurableSpace Y] [BorelSpace Y]

variable (he u q) in
/-- No critical point of the perturbed functional is reducible. -/
def IsIrreducible : Prop := ∀ c, IsCriticalPoint he u q c → c.radius ≠ 0

/-- A regular perturbation has no reducible critical points if the first Chern class is not
torsion. -/
theorem isIrreducible_of_isAdmissiblePerturbation (h : IsAdmissiblePerturbation he u q)
    (h' : ¬ HasFlatConnection he u) : IsIrreducible he u q :=
  h.2.2 h'

/-- All classes are irreducible. -/
theorem irreducibleClasses_eq_univ (h : IsIrreducible he u q) :
    irreducibleClasses he u q = univ :=
  eq_univ_of_forall fun a => Quot.inductionOn a fun c =>
    ⟨c.1, ⟨c.2, rfl⟩, c.2.1.2.1.lt_of_ne (h c.1 c.2).symm⟩

/-- There are no boundary stable classes. -/
theorem stableClasses_eq_empty (h : IsIrreducible he u q) : stableClasses he u q = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨c, ⟨hc, _⟩, hr, _⟩ => h c hc hr

/-- There are no boundary unstable classes. -/
theorem unstableClasses_eq_empty (h : IsIrreducible he u q) : unstableClasses he u q = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨c, ⟨hc, _⟩, hr, _⟩ => h c hc hr

/-- The points of a class have one radius. -/
theorem radius_eq_of_isRepresentedBy {a : CriticalClass he u q} {c c' : BlownUp Y}
    (hc : a.IsRepresentedBy he u q c) (hc' : a.IsRepresentedBy he u q c') :
    c.radius = c'.radius := by
  obtain ⟨_, rfl⟩ := hc
  obtain ⟨_, h⟩ := hc'
  exact (congrArg (Quot.lift (fun c => c.1.radius)
    fun _ _ ⟨_, _, h⟩ => (congrArg BlownUp.radius h).symm) h).symm

/-- A pair below a critical point is a monopole if the critical point lies over it. -/
theorem isMonopole_of_isCriticalPoint {x : MonopoleFloer.Field Y}
    (h : IsCriticalPoint he u q (blowUp e x)) : IsMonopole he u q x := by
  have hr : √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) ≠ 0 := fun h0 =>
    spinor_ne_zero h.1 (by simp [blowUp, h0])
  have h1 := (isCriticalPoint_iff h.1 hr).1 h
  rwa [show (blowUp e x).blowDown = x from
    Prod.ext rfl (by simp [BlownUp.blowDown, blowUp, smul_smul, hr])] at h1

/-- Every class is that of a monopole, which is unique up to gauge. -/
theorem exists_isMonopole (h : IsIrreducible he u q) (a : CriticalClass he u q) :
    ∃ x, IsMonopole he u q x ∧ a.IsRepresentedBy he u q (blowUp e x) := by
  refine Quot.inductionOn a fun ⟨c, hc⟩ => ?_
  have hr := h c hc
  refine ⟨c.blowDown, (isCriticalPoint_iff hc.1 hr).1 hc, ?_⟩
  rw [blowUp_blowDown hc.1 hr]
  exact ⟨hc, rfl⟩

variable [CompactSpace Y]

/-- Monopoles represent the same class when they are gauge equivalent. -/
theorem isRepresentedBy_blowUp_iff (hu0 : ∀ x, u x ≠ 0) {a : CriticalClass he u q}
    {x x' : MonopoleFloer.Field Y} (hx : IsMonopole he u q x) (hx' : IsMonopole he u q x')
    (ha : a.IsRepresentedBy he u q (blowUp e x)) :
    a.IsRepresentedBy he u q (blowUp e x') ↔ ∃ g ∈ gaugeGroup Y, x' = gaugeField he u g x := by
  obtain ⟨h, rfl⟩ := ha
  have hc := isConfiguration_blowUp he hx.smooth hx.spinor_ne_zero
  have hc' := isConfiguration_blowUp he hx'.smooth hx'.spinor_ne_zero
  have h1 := areGaugeEquivalent_iff (u := u) (he := he) hu0 hc.1 hc.2.ne' hc'.1 hc'.2.ne'
  rw [blowDown_blowUp he hx.smooth hx.spinor_ne_zero,
    blowDown_blowUp he hx'.smooth hx'.spinor_ne_zero] at h1
  have h2 : Equivalence fun c c' : {c : BlownUp Y // IsCriticalPoint he u q c} =>
      AreGaugeEquivalent he u c.1 c'.1 := (equivalence_areGaugeEquivalent hu0).comap Subtype.val
  rw [← h1]
  refine ⟨fun ⟨h', h3⟩ => ?_, fun h3 => ⟨hx'.isCriticalPoint, Quot.sound (h2.symm h3)⟩⟩
  exact h2.symm (h2.eqvGen_iff.1 (Quot.eqvGen_exact h3))

variable [T2Space Y]

/-- Gauge transforms of zeros of the gradient are zeros of the gradient. -/
protected theorem IsStationary.gaugeField (hq : IsTame he u q) (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {x : MonopoleFloer.Field Y} (hx : IsStationary he u q x) :
    IsStationary he u q (MonopoleFloer.gaugeField he u g x) := by
  refine ⟨isSmoothField_gaugeField hn hg hx.smooth, ?_⟩
  rw [gradient_gaugeField hq hu0 hn hg hx.smooth, hx.gradient_eq_zero]
  exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])

/-- Gauge transforms of monopoles are monopoles. -/
protected theorem IsMonopole.gaugeField (hq : IsTame he u q) (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {x : MonopoleFloer.Field Y} (hx : IsMonopole he u q x) :
    IsMonopole he u q (MonopoleFloer.gaugeField he u g x) where
  toIsStationary := hx.toIsStationary.gaugeField hq hu0 hn hg
  spinor_ne_zero h := hx.spinor_ne_zero <| funext fun y => norm_eq_zero.1 <|
    (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) (x.2 y)).symm.trans
      (norm_eq_zero.2 (congrFun h y))

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {x y x' y' : MonopoleFloer.Field Y} {z z' : ℝ → MonopoleFloer.Field Y}

include hu hu0 hq in
/-- A flow line whose points are all gauge equivalent to one of them is constant. -/
theorem IsFlowLine.eq_of_forall_gaugeField (hz : IsFlowLine he u q x y z)
    (h : ∀ t, ∃ g ∈ gaugeGroup Y, z t = gaugeField he u g (z 0)) (t : ℝ) : z t = z 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hs := isSmoothField_slice hz.smooth
  set v : MonopoleFloer.Field Y := -gradient he u q (z 0) with hv
  choose g hg hz0 using h
  -- the velocity is turned with the pairs
  have hvel : ∀ t, timeDeriv 1 z t = turnField he u (g t) v := fun t => by
    have h1 := gradient_gaugeField hq hu0 hn (hg t) (hs 0)
    rw [hz.flow, hz0 t, h1]
    refine Prod.ext rfl (funext fun p => ?_)
    simp [turnField, hv, spinorSMul]
  have hd := fun p t => hasDerivAt_timeDeriv hz.smooth t p
  have hconst : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E},
      (∀ t, HasDerivAt f 0 t) → f t = f 0 := fun hf =>
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) t 0
  refine Prod.ext (funext fun p => hconst (f := fun s => (z s).1 p) fun t => ?_)
    (funext fun p => hconst (f := fun s => (z s).2 p) fun t => ?_)
  · have h1 : ∀ t, HasDerivAt (fun s => (z s).1 p) (v.1 p) t := fun t => by
      simpa [hvel, turnField] using (hd p t).1
    rw [← eq_zero_of_tendsto_deriv h1 (tendsto_of_tendsSmoothly hz.tendsto_atBot.1 p)
      tendsto_const_nhds]
    exact h1 t
  · -- the spinor moves by a constant quaternion
    by_cases h0 : (z 0).2 p = 0
    · have h1 : ∀ s, (z s).2 p = 0 := fun s => by
        rw [hz0 s]
        simp [gaugeField, h0, spinorSMul]
      simpa [h1] using hasDerivAt_const t (0 : ℍ[ℝ])
    · have h1 : ∀ t, HasDerivAt (fun s => (z s).2 p) (v.2 p * ((z 0).2 p)⁻¹ * (z t).2 p) t :=
        fun t => by
          refine (hd p t).2.congr_deriv ?_
          rw [hvel, hz0 t]
          simp only [turnField, gaugeField, spinorSMul]
          rw [mul_assoc, inv_mul_cancel_left₀ h0]
      have h2 := tendsto_of_tendsSmoothly hz.tendsto_atBot.2 p
      have h3 := eq_zero_of_tendsto_deriv h1 h2 (h2.const_mul _)
      have h4 : ∀ s, ‖(z s).2 p‖ = ‖(z 0).2 p‖ := fun s => by
        rw [hz0 s]
        exact norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 p)) ((hg s).2 p) _
      have h5 : x.2 p ≠ 0 := fun h => by
        have := tendsto_nhds_unique h2.norm (by simpa only [h4] using tendsto_const_nhds)
        rw [h, norm_zero] at this
        exact h0 (norm_eq_zero.1 this.symm)
      have h6 := (mul_eq_zero.1 h3).resolve_right h5
      simpa [h6] using h1 t

omit [T2Space Y] in
/-- The pair below a gauge transform of the point over another pair. -/
theorem eq_gaugeField_of_blowUp {w w' : MonopoleFloer.Field Y} (hw : IsSmoothField w)
    (h0 : w.2 ≠ 0) (hw' : IsSmoothField w') (h0' : w'.2 ≠ 0) {g : Y → ℂ}
    (h : blowUp e w' = (blowUp e w).gauge (e := e) he u g) : w' = gaugeField he u g w := by
  rw [← blowDown_blowUp he hw' h0', h, blowDown_gauge, blowDown_blowUp he hw h0]

include hu hu0 hq in
/-- A flow line which is constant up to gauge is constant: its energy is zero. -/
theorem isConstantModuloGauge_blowUp_iff (hz : IsFlowLine he u q x y z) (hx : x.2 ≠ 0) :
    IsConstantModuloGauge (e := e) he u (fun t => blowUp e (z t)) ↔ ∀ t, z t = z 0 := by
  have h0 := hz.spinor_ne_zero hu hu0 hq hx
  have hs := isSmoothField_slice hz.smooth
  refine ⟨fun h => hz.eq_of_forall_gaugeField hu hu0 hq fun t => ?_, fun h t =>
    ⟨_, const_mem_gaugeGroup norm_one, ?_⟩⟩
  · obtain ⟨g, hg, h1⟩ := h t
    exact ⟨g, hg, eq_gaugeField_of_blowUp (hs 0) (h0 0) (hs t) (h0 t) h1⟩
  · exact (congrArg (blowUp e) (h t)).trans
      (by rw [← blowUp_gaugeField hu0 (const_mem_gaugeGroup norm_one), gaugeField_one])

include hu hu0 hq in
/-- Points of the moduli spaces are flow lines up to gauge. -/
theorem gaugeOrbit_blowUp_eq_iff (hz : IsFlowLine he u q x y z) (hx : x.2 ≠ 0)
    (hz' : IsFlowLine he u q x' y' z') (hx' : x'.2 ≠ 0) :
    gaugeOrbit (e := e) he u (fun t => blowUp e (z t)) =
        gaugeOrbit (e := e) he u (fun t => blowUp e (z' t)) ↔
      ∃ g ∈ gaugeGroup Y, ∀ t, z' t = gaugeField he u g (z t) := by
  have h := setOf_eq_setOf_iff (equivalence_gauge (he := he) hu0 ⊥)
    (a := fun t => blowUp e (z t)) (b := fun t => blowUp e (z' t))
  simp only [AddSubgroup.mem_bot, exists_eq_left, add_zero] at h
  refine h.trans (exists_congr fun g => and_congr_right fun hg => ?_)
  refine ⟨fun h1 t => eq_gaugeField_of_blowUp (isSmoothField_slice hz.smooth t)
    (hz.spinor_ne_zero hu hu0 hq hx t) (isSmoothField_slice hz'.smooth t)
    (hz'.spinor_ne_zero hu hu0 hq hx' t) (congrFun h1 t), fun h1 => funext fun t => ?_⟩
  rw [h1 t, blowUp_gaugeField hu0 hg]

include hu hu0 hq in
/-- Points of the moduli spaces of unparametrised trajectories are flow lines up to gauge and
translation. -/
theorem unparametrisedOrbit_blowUp_eq_iff (hz : IsFlowLine he u q x y z) (hx : x.2 ≠ 0)
    (hz' : IsFlowLine he u q x' y' z') (hx' : x'.2 ≠ 0) :
    unparametrisedOrbit (e := e) he u (fun t => blowUp e (z t)) =
        unparametrisedOrbit (e := e) he u (fun t => blowUp e (z' t)) ↔
      ∃ s, ∃ g ∈ gaugeGroup Y, ∀ t, z' t = gaugeField he u g (z (t + s)) := by
  have h := setOf_eq_setOf_iff (equivalence_gauge (he := he) hu0 ⊤)
    (a := fun t => blowUp e (z t)) (b := fun t => blowUp e (z' t))
  simp only [AddSubgroup.mem_top, true_and] at h
  refine h.trans (exists_congr fun s => exists_congr fun g => and_congr_right fun hg => ?_)
  refine ⟨fun h1 t => eq_gaugeField_of_blowUp (isSmoothField_slice hz.smooth (t + s))
    (hz.spinor_ne_zero hu hu0 hq hx (t + s)) (isSmoothField_slice hz'.smooth t)
    (hz'.spinor_ne_zero hu hu0 hq hx' t) (congrFun h1 t), fun h1 => funext fun t => ?_⟩
  rw [h1 t, blowUp_gaugeField hu0 hg]

include hu hu0 hq in
/-- Every trajectory between irreducible classes is the one over a flow line. -/
theorem isTrajectory_iff {a b : CriticalClass he u q} (ha : a ∈ irreducibleClasses he u q)
    (hb : b ∈ irreducibleClasses he u q) {γ : ℝ → BlownUp Y} : IsTrajectory he u q a b γ ↔
      ∃ x y z, IsMonopole he u q x ∧ IsMonopole he u q y ∧
        a.IsRepresentedBy he u q (blowUp e x) ∧ b.IsRepresentedBy he u q (blowUp e y) ∧
          IsFlowLine he u q x y z ∧ γ = fun t => blowUp e (z t) := by
  constructor
  · intro hγ
    obtain ⟨c, hca, h1⟩ := hγ.2.2.2.1
    obtain ⟨c', hcb, h2⟩ := hγ.2.2.2.2
    obtain ⟨_, ha, hr⟩ := ha
    obtain ⟨_, hb, hr'⟩ := hb
    rw [radius_eq_of_isRepresentedBy ha hca] at hr
    rw [radius_eq_of_isRepresentedBy hb hcb] at hr'
    have hc := hca.choose
    have hc' := hcb.choose
    refine ⟨_, _, _, (isCriticalPoint_iff hc.1 hr.ne').1 hc, (isCriticalPoint_iff hc'.1 hr'.ne').1
      hc', ?_, ?_, isFlowLine_blowDown hu hu0 hq hγ hc.1 hc'.1 h1 h2, funext fun t => ?_⟩
    · rwa [blowUp_blowDown hc.1 hr.ne']
    · rwa [blowUp_blowDown hc'.1 hr'.ne']
    · exact (blowUp_blowDown (hγ.2.1 t)
        (radius_pos_of_isTrajectory hu hu0 hq hγ hc.1 hr.ne' h1 t).ne').symm
  · rintro ⟨x, y, z, hx, hy, ha, hb, hz, rfl⟩
    exact isTrajectory_blowUp hu hu0 hq hz hx hy ha hb

end FurtherProofs.MonopoleKnot
