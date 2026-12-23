/-
Isomorphisms of spin-c structures on whole four-manifolds.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeIdentification
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Forms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Pull
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Rephase
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.PairAction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Isometries

/-!
# Isomorphisms on whole four-manifolds

An isomorphism of spin-c structures along an isometry of two Riemannian four-manifolds carries the
pairs of a one-form and a spinor over one of them to those over the other, with the Seiberg-Witten
equations.  The connections differ by a one-form, which is subtracted.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.IsGlobalIso S' S j c θ`: such isomorphisms.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.exists_isGlobalIso`: isomorphisms along isometries
  which are defined everywhere and onto.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsGlobalIso.fixing_eq`,
  `FurtherProofs.MonopoleKnot.SpincBundle.IsGlobalIso.gauge_eq`: gauge fixing and gauge
  transformations.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsGlobalIso.exists_jetEquiv`,
  `FurtherProofs.MonopoleKnot.SpincBundle.IsGlobalIso.exists_lpEquiv`: spaces of sections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology NNReal ENNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The action of a number of length one on pairs at a point. -/
def turnIsometry (z : Circle) : PairSpace ≃ₗᵢ[ℝ] PairSpace where
  toLinearEquiv :=
    { (turnPair z).toLinearMap with
      invFun := turnPair (z⁻¹ : Circle)
      left_inv := turnPair_inv_turnPair z
      right_inv := turnPair_turnPair_inv z }
  norm_map' := norm_turnPair_apply z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}

/-- The function `c` is an isomorphism of the spin-c structures along the isometry `j`, which is
defined everywhere and onto.  The connections differ by the form `θ`. -/
structure SpincBundle.IsGlobalIso (S' : SpincBundle T') (S : SpincBundle T)
    (j : OpenPartialHomeomorph N M) (c : N → Circle) (θ : N → PiLp 2 fun _ : Fin 4 => ℝ) : Prop
    extends S'.IsIso S j fun x => c x where
  source_eq : j.source = univ
  target_eq : j.target = univ
  isSmooth_form : (MetricBundle.trivial T' ℝ).forms.IsSmooth θ
  deriv_plus {φ : M → ℍ[ℝ]} {x : N} : S.plus.IsDiffAt φ (j x) → ∀ i,
    S'.plus.deriv i (fun y => phase (c y) (φ (j y))) x =
      phase (c x) (S.plus.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x)))
  equation_eq {u : M → PairSpace} {x : N} : S.pairs.IsSmoothAt u (j x) →
    S'.equation (fun y => turnPair (c y) (u (j y)) - toLp 2 (θ y, 0)) x =
      turnPair (c x) (S.equation u (j x))

/-- Isomorphisms along isometries which are defined everywhere and onto. -/
theorem SpincBundle.IsIso.exists_isGlobalIso [BoundarylessManifold I M] [BoundarylessManifold I' N]
    {S' : SpincBundle T'} {S : SpincBundle T} {j : OpenPartialHomeomorph N M} {c : N → Circle}
    (h : S'.IsIso S j fun x => c x) (hs : j.source = univ) (ht : j.target = univ) :
    ∃ θ, S'.IsGlobalIso S j c θ := by
  obtain ⟨θ, h1, h2, h3⟩ := h.exists_form
  have hx (x : N) : x ∈ j.source := hs ▸ mem_univ x
  refine ⟨θ, h, hs, ht, MetricBundle.isSmooth_iff.2 fun x => h1 x (hx x),
    fun h4 => h2 _ _ (hx _) h4, fun {u x} hu => Eq.trans ?_ (h3 u x (hx x) hu)⟩
  refine congrArg (S'.equation · x) (funext fun y => ?_)
  exact ofLp_injective 2 (Prod.ext rfl (sub_zero _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Smooth sections of bundles which are identified everywhere. -/
private theorem isSmooth_comp_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F : MetricBundle T V}
    {j : OpenPartialHomeomorph N M} (h : F'.IsIdentification F j) (hs : j.source = univ)
    (ht : j.target = univ) {f : M → V} : F'.IsSmooth (fun x => f (j x)) ↔ F.IsSmooth f := by
  rw [MetricBundle.isSmooth_iff, MetricBundle.isSmooth_iff]
  have hx (x : N) : x ∈ j.source := hs ▸ mem_univ x
  refine ⟨fun h1 y => ?_, fun h1 x => (h.isSmoothAt_comp_iff (hx x)).2 (h1 _)⟩
  have hy : y ∈ j.target := ht ▸ mem_univ y
  have h2 := (h.isSmoothAt_comp_iff (hx _)).1 (h1 (j.symm y))
  rwa [j.right_inv hy] at h2

namespace SpincBundle.IsGlobalIso

variable {S' : SpincBundle T'} {S : SpincBundle T} {j : OpenPartialHomeomorph N M} {c : N → Circle}
  {θ : N → PiLp 2 fun _ : Fin 4 => ℝ} (h : S'.IsGlobalIso S j c θ) {u v w : M → PairSpace} {x : N}
include h

theorem mem_source (x : N) : x ∈ j.source := h.source_eq ▸ mem_univ x

/-- **Smooth pairs** correspond to each other. -/
theorem isSmooth_pairs_iff :
    S'.pairs.IsSmooth (fun x => turnPair (c x) (w (j x))) ↔ S.pairs.IsSmooth w := by
  rw [MetricBundle.isSmooth_prod, MetricBundle.isSmooth_prod]
  refine and_congr (isSmooth_comp_iff h.trivial.forms h.source_eq h.target_eq
    (f := fun y => (w y).fst)) ?_
  rw [MetricBundle.isSmooth_iff, MetricBundle.isSmooth_iff]
  refine ⟨fun h1 y => ?_, fun h1 x => (h.isSmoothAt_iff _ x (h.mem_source x)).2 (h1 _)⟩
  have hy : y ∈ j.target := h.target_eq ▸ mem_univ y
  have h2 := (h.isSmoothAt_iff (fun y => (w y).snd) _ (h.mem_source _)).1 (h1 (j.symm y))
  rwa [j.right_inv hy] at h2

/-- Smooth values of the equations correspond to each other. -/
theorem isSmooth_targets_iff :
    S'.targets.IsSmooth (fun x => turnPair (c x) (w (j x))) ↔ S.targets.IsSmooth w := by
  rw [MetricBundle.isSmooth_prod, MetricBundle.isSmooth_prod]
  refine and_congr (isSmooth_comp_iff h.trivial.values h.source_eq h.target_eq
    (f := fun y => (w y).fst)) ?_
  rw [MetricBundle.isSmooth_iff, MetricBundle.isSmooth_iff]
  refine ⟨fun h1 y => ?_, fun h1 x => (h.isSmoothAt_minus_iff _ (h.mem_source x)).2 (h1 _)⟩
  have hy : y ∈ j.target := h.target_eq ▸ mem_univ y
  have h2 := (h.isSmoothAt_minus_iff (fun y => (w y).snd) (h.mem_source _)).1 (h1 (j.symm y))
  rwa [j.right_inv hy] at h2

/-- **The gauge fixing** at corresponding pairs. -/
theorem fixing_eq (hv : S.pairs.IsDiffAt v (j x)) :
    fixing T' (fun y => turnPair (c y) (u (j y)) - toLp 2 (θ y, 0))
      (fun y => turnPair (c y) (v (j y))) x = fixing T u v (j x) := by
  have h1 := h.trivial.divergence_comp (h.mem_source x) (MetricBundle.isDiffAt_prod.1 hv).1
  have h2 : (turnPair (c x) (u (j x)) - toLp 2 (θ x, 0)).snd = phase (c x) (u (j x)).snd :=
    sub_zero _
  have h3 : ⟪phase Complex.I (phase (c x) (u (j x)).snd), phase (c x) (v (j x)).snd⟫ =
      ⟪phase Complex.I (u (j x)).snd, (v (j x)).snd⟫ := by
    rw [phase_comm, inner_phase_phase (c x).norm_coe]
  rw [fixing, fixing, h2]
  exact congrArg (fun a : ℝ => (toLp 2 (toLp 2 (Fin.cons a 0), 0) : PairSpace))
    (congrArg₂ (· + ·) h1 h3)

private theorem gaugeForm_comp {g : M → ℂ} (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g (j x)) :
    gaugeForm T' (fun y => g (j y)) x = gaugeForm T g (j x) :=
  PiLp.ext fun i => congrArg (fun z => ((g (j x))⁻¹ * z).im)
    (h.toIsIdentification.frameDeriv_comp (h.mem_source x) i hg)

/-- **Gauge transformations** of corresponding pairs. -/
theorem gauge_eq {g : M → ℂ} (hg : MDifferentiable I 𝓘(ℝ, ℂ) g) (u : M → PairSpace) :
    gauge T' (fun x => g (j x)) (fun x => turnPair (c x) (u (j x)) - toLp 2 (θ x, 0)) =
      fun x => turnPair (c x) (gauge T g u (j x)) - toLp 2 (θ x, 0) := by
  funext x
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact (congrArg ((u (j x)).fst - θ x - ·) (h.gaugeForm_comp (hg _))).trans
      (sub_right_comm _ _ _)
  · exact (congrArg (phase (g (j x))) (sub_zero _)).trans
      ((phase_comm _ _ _).trans (sub_zero _).symm)

/-- **Gauge equivalence** of corresponding pairs. -/
theorem isGaugeEquivalent_iff : IsGaugeEquivalent T'
    (fun x => turnPair (c x) (u (j x)) - toLp 2 (θ x, 0))
    (fun x => turnPair (c x) (v (j x)) - toLp 2 (θ x, 0)) ↔ IsGaugeEquivalent T u v := by
  constructor
  · rintro ⟨g, hg, h1, h2⟩
    have hy (y : M) : j (j.symm y) = y := j.right_inv (h.target_eq ▸ mem_univ y)
    have hx (x : N) : j.symm (j x) = x := j.left_inv (h.mem_source x)
    have h3 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => g (j.symm y) :=
      hg.comp (contMDiffOn_univ.1 (h.target_eq ▸ h.contMDiffOn_symm))
    refine ⟨fun y => g (j.symm y), h3, fun y => h1 _, funext fun y => ?_⟩
    have h4 := h.gauge_eq (h3.mdifferentiable (by simp)) u
    simp only [hx] at h4
    have h5 := congrFun (h4.symm.trans h2) (j.symm y)
    rw [sub_left_inj] at h5
    rw [← turnPair_inv_turnPair (c (j.symm y)) (v y), ← turnPair_inv_turnPair (c (j.symm y))
      (gauge T (fun y => g (j.symm y)) u y)]
    rw [hy] at h5
    rw [h5]
  · rintro ⟨g, hg, h1, rfl⟩
    exact ⟨fun x => g (j x), hg.comp (contMDiffOn_univ.1 (h.source_eq ▸ h.contMDiffOn)),
      fun x => h1 _, h.gauge_eq (hg.mdifferentiable (by simp)) u⟩

/-- **The derivative** of a pair which is carried along. -/
private theorem deriv_eq (hw : S.pairs.IsSmooth w) (x : N) (i : Fin 4) :
    S'.pairs.deriv i (fun y => turnPair (c y) (w (j y))) x =
      turnPair (c x) (S.pairs.deriv i w (j x) +
        θ x i • toLp 2 (0, phase Complex.I (w (j x)).snd)) := by
  obtain ⟨h1, h2⟩ := MetricBundle.isDiffAt_prod.1 (hw.isDiffAt (j x))
  have h3 := h.trivial.forms.deriv_comp (h.mem_source x) h1 i
  rw [MetricBundle.deriv_prod ((h.isSmooth_pairs_iff.2 hw).isDiffAt x),
    MetricBundle.deriv_prod (hw.isDiffAt (j x))]
  refine ofLp_injective 2 (Prod.ext (h3.trans ?_) (h.deriv_plus h2 i))
  exact ((congrArg _ (smul_zero (θ x i))).trans (add_zero _)).symm

/-- The size of the derivative of a pair which is carried along. -/
private theorem abs_norm_gradient_sub_le (hw : S.pairs.IsSmooth w) (x : N) :
    |‖S'.pairs.gradient (fun y => turnPair (c y) (w (j y))) x‖ - ‖S.pairs.gradient w (j x)‖| ≤
      ‖θ x‖ * ‖w (j x)‖ := by
  set q : PairSpace := turnPair (c x) (toLp 2 (0, phase Complex.I (w (j x)).snd))
  set b : PiLp 2 fun _ : Fin 4 => PairSpace := toLp 2 fun i =>
    turnPair (c x) (S.pairs.gradient w (j x) i)
  have h2 : S'.pairs.gradient (fun y => turnPair (c y) (w (j y))) x =
      b + toLp 2 fun i => θ x i • q := PiLp.ext fun i =>
    (h.deriv_eq hw x i).trans ((map_add _ _ _).trans (congrArg _ (map_smul _ _ _)))
  have h3 : ‖b‖ = ‖S.pairs.gradient w (j x)‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp only [b, norm_turnPair_apply]
  have h4 : ‖(toLp 2 fun i => θ x i • q : PiLp 2 fun _ : Fin 4 => PairSpace)‖ = ‖θ x‖ * ‖q‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [PiLp.toLp_apply, norm_smul, mul_pow]
  have h5 : ‖q‖ ≤ ‖w (j x)‖ := by
    rw [norm_turnPair_apply, norm_toLp_snd, norm_phase, Complex.norm_I, mul_one]
    exact WithLp.norm_snd_le _ (w (j x))
  rw [h2, ← h3]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left, h4]
  exact mul_le_mul_of_nonneg_left h5 (norm_nonneg _)

theorem isLocalDiffeomorph : IsLocalDiffeomorph I' I ∞ j := fun x =>
  isLocalDiffeomorphAt_of_symm_contMDiffOn j h.contMDiffOn h.contMDiffOn_symm (h.mem_source x)

/-- The metrics correspond to each other. -/
private theorem frame_pull : (T.pull h.isLocalDiffeomorph).frame = T'.frame := by
  funext i x
  refine (h.toIsIdentification.isInvertible_mfderiv (h.mem_source x)).injective ?_
  exact (T.mfderiv_frame_pull h.isLocalDiffeomorph i x).trans
    (h.mfderiv_frame i x (h.mem_source x)).symm

/-- The pairs over the first manifold are identified with pairs for the pulled back structure. -/
private theorem isIdentification_pairs :
    (S.pull h.isLocalDiffeomorph).pairs.IsIdentification S.pairs j :=
  (T.isIdentification_pull h.isLocalDiffeomorph fun _ _ => rfl).trivial.forms.prod
    (S.plus.isIdentification_pull h.isLocalDiffeomorph fun _ _ => rfl)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]

omit [BorelSpace M] [MeasurableSpace M] [BorelSpace E] [MeasurableSpace E] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- Sections of the pulled back structure. -/
private theorem pull_iff {u : N → PairSpace} :
    S'.pairs.IsSmooth (fun x => turnPair (c x) (u x)) ↔
      (S.pull h.isLocalDiffeomorph).pairs.IsSmooth u := by
  have h1 : u = fun x => u (j.symm (j x)) :=
    funext fun x => congrArg u (j.left_inv (h.mem_source x)).symm
  have h2 := isSmooth_comp_iff h.isIdentification_pairs h.source_eq h.target_eq
    (f := fun y => u (j.symm y))
  have h3 := h.isSmooth_pairs_iff (w := fun y => u (j.symm y))
  rw [← h2] at h3
  exact h1 ▸ h3

omit [BorelSpace M] [MeasurableSpace M] [BorelSpace E] [MeasurableSpace E] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
private theorem abs_norm_gradient_pull_sub_le {u : N → PairSpace}
    (hu : (S.pull h.isLocalDiffeomorph).pairs.IsSmooth u) (x : N) :
    |‖S'.pairs.gradient (fun y => turnPair (c y) (u y)) x‖ -
      ‖(S.pull h.isLocalDiffeomorph).pairs.gradient u x‖| ≤ ‖θ x‖ * ‖u x‖ := by
  have h1 : u = fun x => u (j.symm (j x)) :=
    funext fun x => congrArg u (j.left_inv (h.mem_source x)).symm
  have h2 := isSmooth_comp_iff h.isIdentification_pairs h.source_eq h.target_eq
    (f := fun y => u (j.symm y))
  have h3 : S.pairs.IsSmooth fun y => u (j.symm y) := h2.1 (h1 ▸ hu)
  have h4 := h.abs_norm_gradient_sub_le h3 x
  have h5 : (S.pull h.isLocalDiffeomorph).pairs.gradient (fun x => u (j.symm (j x))) x =
      S.pairs.gradient (fun y => u (j.symm y)) (j x) :=
    PiLp.ext fun i => h.isIdentification_pairs.deriv_comp (h.mem_source x) (h3.isDiffAt _) i
  rw [← h5] at h4
  exact h1 ▸ h4

omit [BorelSpace M] [MeasurableSpace M] [BorelSpace E] [MeasurableSpace E] in
private theorem volume_pull : (T.pull h.isLocalDiffeomorph).volume = T'.volume :=
  congrArg (fun e : Fin 4 → (x : N) → TangentSpace I' x => frameVolume e) h.frame_pull

omit [BorelSpace M] [MeasurableSpace M] [BorelSpace E] [MeasurableSpace E] in
/-- The sizes of sections of class `L²_1` of the pulled back structure. -/
private theorem isJetField {D : ℝ≥0} (hD : ∀ x, ‖θ x‖ ≤ D) :
    MetricBundle.IsJetField (S.pull h.isLocalDiffeomorph).pairs S'.pairs
      (fun x => turnPair (c x)) (1 + D) where
  volume_le := by
    rw [h.volume_pull]
    refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply]
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 le_self_add)
  one_le := le_self_add
  isSmooth := h.pull_iff.2
  norm_le x := (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p =>
    (norm_turnPair_apply (c x) p).trans_le (one_mul _).ge).trans (mod_cast le_self_add)
  norm_gradient_le {u} x hu := by
    have h1 := (abs_le.1 (h.abs_norm_gradient_pull_sub_le hu x)).2
    have h2 := mul_le_mul_of_nonneg_right (hD x) (norm_nonneg (u x))
    push_cast
    nlinarith [norm_nonneg (u x), mul_nonneg D.coe_nonneg
      (norm_nonneg ((S.pull h.isLocalDiffeomorph).pairs.gradient u x))]

omit [BorelSpace M] [MeasurableSpace M] [BorelSpace E] [MeasurableSpace E] in
/-- The same for the inverse. -/
private theorem isJetField_symm {D : ℝ≥0} (hD : ∀ x, ‖θ x‖ ≤ D) :
    MetricBundle.IsJetField S'.pairs (S.pull h.isLocalDiffeomorph).pairs
      (fun x => turnPair (c⁻¹ x : Circle)) (1 + D) := by
  have h0 (u : N → PairSpace) : (fun x => turnPair (c x) (turnPair (c⁻¹ x : Circle) (u x))) = u :=
    funext fun x => turnPair_turnPair_inv _ _
  have h3 {u : N → PairSpace} (hu : S'.pairs.IsSmooth u) :
      (S.pull h.isLocalDiffeomorph).pairs.IsSmooth fun x => turnPair (c⁻¹ x : Circle) (u x) :=
    h.pull_iff.1 ((h0 u).symm ▸ hu)
  refine ⟨?_, le_self_add, h3, fun x => (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p =>
    (norm_turnPair_apply (c⁻¹ x) p).trans_le (one_mul _).ge).trans (mod_cast le_self_add),
    fun {u} x hu => ?_⟩
  · rw [h.volume_pull]
    refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply]
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 le_self_add)
  · have h1 := (abs_le.1 (h.abs_norm_gradient_pull_sub_le (h3 hu) x)).1
    rw [h0, norm_turnPair_apply] at h1
    have h2 := mul_le_mul_of_nonneg_right (hD x) (norm_nonneg (u x))
    push_cast
    nlinarith [norm_nonneg (u x), mul_nonneg D.coe_nonneg (norm_nonneg (S'.pairs.gradient u x))]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N]

/-- **Pairs of class `L²_1`** correspond to each other. -/
theorem exists_jetEquiv {D : ℝ} (hD : ∀ x, ‖θ x‖ ≤ D) : ∃ Φ : S.pairs.jets ≃L[ℝ] S'.pairs.jets,
    ∀ (J : S.pairs.jets) (w : M → PairSpace),
      S'.pairs.IsJet (Φ J).1 (fun x => turnPair (c x) (w (j x))) ↔ S.pairs.IsJet J.1 w := by
  have hD' (x : N) : ‖θ x‖ ≤ D.toNNReal := (hD x).trans (Real.le_coe_toNNReal D)
  obtain ⟨Φ, -, -, h1, h2, -⟩ := (h.isJetField hD').exists_jetEquiv (h.isJetField_symm hD')
    (fun x p => turnPair_inv_turnPair _ p) fun x p => turnPair_turnPair_inv _ p
  have hi := h.isIdentification_pairs
  have hj (w : M → PairSpace) : (fun x => w (j x)) ∘ j.symm = w :=
    funext fun y => congrArg w (j.right_inv (h.target_eq ▸ mem_univ y))
  have h3 (J : S.pairs.jets) : hi.symm.jetEquiv h.target_eq h.source_eq
      (hi.jetEquiv h.source_eq h.target_eq J) = J := by
    refine MetricBundle.jets_induction (P := fun J => hi.symm.jetEquiv h.target_eq h.source_eq
      (hi.jetEquiv h.source_eq h.target_eq J) = J)
      (isClosed_eq (by fun_prop) continuous_id) (fun J w _ hJ => Subtype.ext (MetricBundle.IsJet.eq
        ?_ hJ)) J
    exact hj w ▸ hi.symm.isJet_jetEquiv h.target_eq h.source_eq
      (hi.isJet_jetEquiv h.source_eq h.target_eq hJ)
  refine ⟨(hi.jetEquiv h.source_eq h.target_eq).toContinuousLinearEquiv.trans Φ,
    fun J w => ⟨fun hJ => ?_, fun hJ => h1 _ _ (hi.isJet_jetEquiv h.source_eq h.target_eq hJ)⟩⟩
  have h4 := h2 _ _ hJ
  have h5 : (fun x => turnPair (c⁻¹ x : Circle) (turnPair (c x) (w (j x)))) = fun x => w (j x) :=
    funext fun x => turnPair_inv_turnPair _ _
  simp only [h5, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply] at h4
  have h6 := hi.symm.isJet_jetEquiv h.target_eq h.source_eq h4
  rw [hj] at h6
  exact congrArg Subtype.val (h3 J) ▸ h6

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N] in
private theorem measurable : Measurable fun x => (c x : ℂ) := by
  obtain ⟨f, hf, -, h1, -⟩ := h.exists_measurable isOpen_univ h.target_eq.ge
  have h2 : (fun x => (c x : ℂ)) = fun x => f (j x) := funext fun x => by
    rw [h1 _ (mem_univ _), j.left_inv (h.mem_source x)]
  have hj : Continuous j := continuousOn_univ.1 (h.source_eq ▸ j.continuousOn)
  borelize M
  rw [h2]
  exact (BorelSpace.measurable_eq (α := ℂ) ▸ hf).comp hj.measurable

omit [T2Space M] [T2Space N] in
/-- **Square integrable values** correspond to each other. -/
theorem exists_lpEquiv : ∃ Φ : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume,
    ∀ f, ∀ᵐ x ∂T'.volume, Φ f x = turnPair (c x) (f (j x)) := by
  have h1 : StronglyMeasurable fun x => turnPair (c x) :=
    continuous_turnPair.comp_stronglyMeasurable h.measurable.stronglyMeasurable
  obtain ⟨e, he⟩ := exists_lpEquiv_of_isometry (U := fun x => turnIsometry (c x)) T'.volume
    fun p => (ContinuousLinearMap.apply ℝ PairSpace p).continuous.comp_stronglyMeasurable h1
  refine ⟨(h.toIsIdentification.lpEquiv PairSpace h.source_eq
    h.target_eq).toContinuousLinearEquiv.trans e, fun f => ?_⟩
  filter_upwards [he (h.toIsIdentification.lpEquiv PairSpace h.source_eq h.target_eq f),
    h.toIsIdentification.coeFn_lpEquiv h.source_eq h.target_eq f] with x h3 h4
  exact h3.trans (congrArg _ h4)

end SpincBundle.IsGlobalIso

end FurtherProofs.MonopoleKnot
