/-
Connections which are the only solutions off a tube, for a multiple of the Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.OnlySolution

/-!
# The only solution for a multiple of the metric

If the frames of a closed four-manifold are multiplied by a number, then the components of
one-forms are multiplied by it, too, and the curvature by its square.  The holonomy around the
parallel circles of a flat tube and the charge do not change.  So a connection which is the only
solution off the tube remains so, if the term of the equation is multiplied by the square.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.IsOnlySolution.exists_of_smul`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem norm_sq_smul_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : ℝ)
    (p : V) : ‖a ^ 2 • p‖ ^ 2 = a ^ 4 * ‖p‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (sq_nonneg a)]
  ring

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {a : ℝ}

/-- The coefficients of a tangent vector in a frame whose fields are multiplied by a number. -/
private theorem coeff_of_smul {e e' : Fin n → (x : M) → TangentSpace I x} {u : Set M}
    (he : IsLocalFrameOn I E ∞ e u) (he' : IsLocalFrameOn I E ∞ e' u) {x : M} (hx : x ∈ u)
    (ha : a ≠ 0) (h : ∀ i, e' i x = a • e i x) (m : Fin n) (v : TangentSpace I x) :
    he'.coeff m x v = a⁻¹ * he.coeff m x v := by
  refine LinearMap.congr_fun (g := a⁻¹ • he.coeff m x) ((he.toBasisAt hx).ext fun j => ?_) v
  have h1 := he'.coeff_self hx m j
  rw [h, map_smul, smul_eq_mul] at h1
  rw [IsLocalFrameOn.toBasisAt_coe, LinearMap.smul_apply, smul_eq_mul, he.coeff_self hx, ← h1,
    inv_mul_cancel_left₀ ha]

variable {T : MetricFrame I M n} {G G' : T.Stretch} (hG : ∀ x, G'.toFun x = a • G.toFun x)
include hG

/-- The frames. -/
private theorem frame_stretch_smul (i : Fin n) (x : M) :
    (T.stretch G').frame i x = a • (T.stretch G).frame i x := by
  have h : ∑ j, G'.toFun x i j • T.frame j x = a • ∑ j, G.toFun x i j • T.frame j x := by
    simp only [hG, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  exact h

/-- The frames of the gauges. -/
private theorem gauge_stretch_smul (k : T.Index) (i : Fin n) (x : M) :
    (T.stretch G').gauge k i x = a • (T.stretch G).gauge k i x := by
  have h : ∑ j, T.turn k x i j • (T.stretch G').frame j x =
      a • ∑ j, T.turn k x i j • (T.stretch G).frame j x := by
    simp only [frame_stretch_smul hG, Finset.smul_sum, smul_comm a]
  exact h

/-- The coefficients of tangent vectors. -/
private theorem coeff_stretch_smul (ha : a ≠ 0) (i : Fin n) (x : M) (v : TangentSpace I x) :
    (T.stretch G').coeff i x v = a⁻¹ * (T.stretch G).coeff i x v := by
  have h1 (m : Fin n) : ((T.stretch G').isLocalFrameOn (T.index x)).coeff m x v =
      a⁻¹ * ((T.stretch G).isLocalFrameOn (T.index x)).coeff m x v :=
    coeff_of_smul _ _ (T.mem_source_index x) ha (fun i => gauge_stretch_smul hG (T.index x) i x) m v
  have h2 (G : T.Stretch) : (T.stretch G).coeff i x v = ∑ m, T.turn (T.index x) x m i *
      ((T.stretch G).isLocalFrameOn (T.index x)).coeff m x v :=
    LinearMap.sum_apply _ _ _
  rw [h2, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [h1, mul_left_comm]

/-- Connections along curves. -/
private theorem alongCurve_stretch_smul [CompleteSpace E] (ha : a ≠ 0) (F : QuaternionBundle T)
    (k : T.Index) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (γ : ℝ → M) :
    (F.stretch G').alongCurve k (a • A) γ = (F.stretch G).alongCurve k A γ := by
  funext s
  have h1 (i : Fin n) : (F.stretch G').potential k i (γ s) =
      a • (F.stretch G).potential k i (γ s) := by
    rw [F.potential_stretch, F.potential_stretch]
    simp only [hG, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have h2 (i : Fin n) : (F.stretch G').turn k (γ s) ((a • A) (γ s) i) =
      a • (F.stretch G).turn k (γ s) (A (γ s) i) := map_smul (F.turn k (γ s)) a _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_stretch_smul hG ha, h1, h2, ← smul_add, smul_smul, mul_right_comm, inv_mul_cancel₀ ha,
    one_mul]

end Frames

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {G G' : T.Stretch} {a : ℝ} {A : M → FormSpace} (hG : ∀ x, G'.toFun x = a • G.toFun x)
include hG

omit [FiniteDimensional ℝ E] in
/-- A multiple of a one-form has the components of the same one-form. -/
private theorem components_inv_smul (A : M → FormSpace) :
    G'.components (G.inv.components A) = a • A := by
  conv_rhs => rw [← G.components_components_inv A]
  funext x
  ext i : 1
  simp only [G'.components_apply, Pi.smul_apply, PiLp.smul_apply, G.components_apply, hG,
    Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Connections. -/
private theorem isConnection_stretch_smul :
    (F.stretch G').IsConnection (a • A) ↔ (F.stretch G).IsConnection A := by
  rw [← components_inv_smul hG A, F.isConnection_components, ← F.isConnection_components G,
    G.components_components_inv]

omit [FiniteDimensional ℝ E] in
/-- Transforms of connections. -/
private theorem gaugeTransform_stretch_smul (u : M → ℍ[ℝ]) :
    (F.stretch G').gaugeTransform u (a • A) = a • (F.stretch G).gaugeTransform u A := by
  rw [← components_inv_smul hG A, F.gaugeTransform_components, ← components_inv_smul hG,
    ← G.components_inv (F.gaugeTransform u (G.inv.components A)), ← F.gaugeTransform_components,
    G.components_components_inv]

/-- The curvature. -/
private theorem curvature_stretch_smul (hA : (F.stretch G).IsConnection A) (i j : Fin 4) (x : M) :
    (F.stretch G').curvature (a • A) i j x = a ^ 2 • (F.stretch G).curvature A i j x := by
  have h : F.IsConnection (G.inv.components A) := by
    rwa [← F.isConnection_components G, G.components_components_inv]
  have h1 := F.curvature_stretch G (h.1.isSmoothAt x) i j
  rw [G.components_components_inv] at h1
  rw [← components_inv_smul hG A, F.curvature_stretch G' (h.1.isSmoothAt x), h1]
  simp only [PropertyP.rotated, hG, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring_nf

/-- The self-dual part of the curvature. -/
private theorem selfDualCurvature_stretch_smul (hA : (F.stretch G).IsConnection A) (i : Fin 3)
    (x : M) : (F.stretch G').selfDualCurvature (a • A) i x =
      a ^ 2 • (F.stretch G).selfDualCurvature A i x := by
  simp only [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, curvature_stretch_smul hG hA,
    smul_add]

/-- The density of the charge. -/
private theorem chargeDensity_stretch_smul (hA : (F.stretch G).IsConnection A) (x : M) :
    (F.stretch G').chargeDensity (a • A) x = a ^ 4 * (F.stretch G).chargeDensity A x := by
  simp only [QuaternionBundle.chargeDensity, curvature_stretch_smul hG hA, real_inner_smul_left,
    real_inner_smul_right, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  ring

/-- The volume. -/
private theorem volume_stretch_smul [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] (ha : 0 < a) :
    (T.stretch G').volume = ENNReal.ofReal (a ^ 4)⁻¹ • (T.stretch G).volume := by
  have h : (fun x => ENNReal.ofReal (G'.toFun x).det⁻¹) =
      ENNReal.ofReal (a ^ 4)⁻¹ • fun x => ENNReal.ofReal (G.toFun x).det⁻¹ := by
    funext x
    rw [hG, Matrix.det_smul, Fintype.card_fin, mul_inv, ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [G'.volume_stretch, G.volume_stretch, h, withDensity_smul' _ _ ENNReal.ofReal_ne_top]

end Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {G G' : T.Stretch} {ℓ c σ ρ R r r₀ r₁ η C θ a : ℝ} {B : M → FormSpace}

namespace FlatTube

omit [FiniteDimensional ℝ E] in
/-- A flat tube for the other metric. -/
private def scaled (U : FlatTube (T.stretch G) ℓ c σ ρ) (ha : a ≠ 0)
    (hG : ∀ x, G'.toFun x = a • G.toFun x) : FlatTube (T.stretch G') ℓ (c / a) σ ρ where
  gauge := U.gauge
  map := U.map
  contMDiffOn_map := U.contMDiffOn_map
  map_mem := U.map_mem
  map_eq_iff := U.map_eq_iff
  mfderiv_map {v} i hv := (U.mfderiv_map i hv).trans <| .symm <| by
    refine (congrArg ((c / a) • ·) (gauge_stretch_smul hG U.gauge i (U.map v))).trans ?_
    rw [smul_smul, div_mul_cancel₀ c ha]

/-- The holonomy around the parallel circles. -/
private theorem holonomy_scaled (U : FlatTube (T.stretch G) ℓ c σ ρ) (ha : a ≠ 0)
    (hG : ∀ x, G'.toFun x = a • G.toFun x) (A : M → FormSpace) :
    (U.scaled ha hG).holonomy (F.stretch G') (a • A) = U.holonomy (F.stretch G) A :=
  funext fun _ => congrArg (PropertyP.transport · ℓ) (alongCurve_stretch_smul hG ha F _ A _)

/-- The term of the parallel circles. -/
private theorem circleTerm_scaled (U : FlatTube (T.stretch G) ℓ c σ ρ) (ha : a ≠ 0)
    (hG : ∀ x, G'.toFun x = a • G.toFun x) (A : M → FormSpace) :
    (U.scaled ha hG).circleTerm (F.stretch G') R r (a • A) =
      U.circleTerm (F.stretch G) R r A := by
  rw [circleTerm, holonomy_scaled]
  rfl

end FlatTube

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- **The only solution for a multiple of the metric.** -/
theorem FlatTube.IsOnlySolution.exists_of_smul {U : FlatTube (T.stretch G) ℓ c (-1) ρ}
    (h : U.IsOnlySolution (F.stretch G) (U.circleTerm (F.stretch G) R r) B r₀ r₁ η C θ)
    (ha : 0 < a) (hG : ∀ x, G'.toFun x = a • G.toFun x) :
    ∃ U' : FlatTube (T.stretch G') ℓ (c / a) (-1) ρ, U'.map = U.map ∧ U'.gauge = U.gauge ∧
      U'.IsOnlySolution (F.stretch G') (fun A x => a ^ 2 • U'.circleTerm (F.stretch G') R r A x)
        (a • B) r₀ r₁ η C θ := by
  have h0 : a ≠ 0 := ha.ne'
  have h1 (A : M → FormSpace) : ∃ A', A = a • A' := ⟨a⁻¹ • A, (smul_inv_smul₀ h0 A).symm⟩
  have h2 (f : M → ℝ) (s : Set M) : ∫ x in s, a ^ 4 * f x ∂(T.stretch G').volume =
      ∫ x in s, f x ∂(T.stretch G).volume := by
    rw [volume_stretch_smul hG ha, Measure.restrict_smul, integral_smul_measure,
      integral_const_mul, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      inv_mul_cancel_left₀ (pow_ne_zero 4 h0)]
  have h2' (f : M → ℝ) : ∫ x, a ^ 4 * f x ∂(T.stretch G').volume =
      ∫ x, f x ∂(T.stretch G).volume := by
    simpa only [setIntegral_univ] using h2 f univ
  have h3 (A : M → FormSpace) := circleTerm_scaled (F := F) (R := R) (r := r) U h0 hG A
  have h4 {A : M → FormSpace} (hA : (F.stretch G).IsConnection A) (i : Fin 3) (x : M) :
      (F.stretch G').selfDualCurvature (a • A) i x +
        (a ^ 2 • (U.scaled h0 hG).circleTerm (F.stretch G') R r (a • A) x) i.succ =
      a ^ 2 • ((F.stretch G).selfDualCurvature A i x +
        U.circleTerm (F.stretch G) R r A x i.succ) := by
    rw [selfDualCurvature_stretch_smul hG hA, h3, PiLp.smul_apply, smul_add]
  have h5 {A : M → FormSpace} (hA : (F.stretch G').IsConnection (a • A)) :
      (F.stretch G).IsConnection A := (isConnection_stretch_smul hG).1 hA
  have h6 {A : M → FormSpace} (hA : (F.stretch G).IsConnection A) (s : Set M) :
      ∫ x in s, (F.stretch G').chargeDensity (a • A) x ∂(T.stretch G').volume =
        ∫ x in s, (F.stretch G).chargeDensity A x ∂(T.stretch G).volume := by
    simp only [chargeDensity_stretch_smul hG hA, h2]
  have h7 : ∫ x, (F.stretch G').chargeDensity (a • B) x ∂(T.stretch G').volume =
      Real.pi ^ 2 / 2 := by
    rw [← setIntegral_univ, h6 h.isConnection, setIntegral_univ, h.integral_chargeDensity]
  have h8 (u : M → ℍ[ℝ]) (A A' : M → FormSpace) (x : M) :
      (F.stretch G').gaugeTransform u (a • A) x - (a • A') x =
        a • ((F.stretch G).gaugeTransform u A x - A' x) := by
    rw [gaugeTransform_stretch_smul hG, Pi.smul_apply, Pi.smul_apply, smul_sub]
  refine ⟨U.scaled h0 hG, rfl, rfl, {
    isConnection := (isConnection_stretch_smul hG).2 h.isConnection
    curvature_eq_zero := fun hx i j => by
      rw [curvature_stretch_smul hG h.isConnection, h.curvature_eq_zero hx, smul_zero]
    isSmooth_term := fun {A} hA => by
      obtain ⟨A, rfl⟩ := h1 A
      rw [h3]
      exact (h.isSmooth_term (h5 hA)).const_smul (a ^ 2)
    term_apply_zero := fun {A} hA x => by
      obtain ⟨A, rfl⟩ := h1 A
      rw [h3, PiLp.smul_apply, h.term_apply_zero (h5 hA), smul_zero]
    term_eq_zero := fun {A} hA x hx => by
      obtain ⟨A, rfl⟩ := h1 A
      rw [h3, h.term_eq_zero (h5 hA) hx, smul_zero]
    term_congr := fun {A A'} hA => by
      obtain ⟨A, rfl⟩ := h1 A
      obtain ⟨A', rfl⟩ := h1 A'
      rw [h3, h3, h.term_congr fun x hx => smul_right_injective _ h0 (hA x hx)]
    integral_norm_term_sq_le := fun {A} hA => by
      obtain ⟨A, rfl⟩ := h1 A
      refine le_of_eq_of_le ?_ (h.integral_norm_term_sq_le (h5 hA))
      rw [← h2']
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [h3, norm_sq_smul_sq]
    integral_chargeDensity_le := h7.le
    exists_gaugeTransform := fun {A} hA {ε} hε h' => by
      obtain ⟨A, rfl⟩ := h1 A
      have hA := h5 hA
      simp only [h4 hA, norm_sq_smul_sq, ← Finset.mul_sum, h2'] at h'
      obtain ⟨u, hu, h9, h10⟩ := h.exists_gaugeTransform hA hε h'
      refine ⟨u, hu, ?_, ?_⟩
      · simpa only [gaugeTransform_stretch_smul hG, curvature_stretch_smul hG
          (hA.gaugeTransform hu), curvature_stretch_smul hG h.isConnection, ← smul_sub,
          norm_sq_smul_sq, ← Finset.mul_sum, h2'] using h9
      · have h11 (x : M) : ‖(F.stretch G').gaugeTransform u (a • A) x - (a • B) x‖ ^ 4 =
            a ^ 4 * ‖(F.stretch G).gaugeTransform u A x - B x‖ ^ 4 := by
          rw [h8, norm_smul, mul_pow, Real.norm_of_nonneg ha.le]
        simpa only [h11, h2'] using h10
    equation_eq_zero := fun x i => by
      rw [h4 h.isConnection, h.equation_eq_zero, smul_zero]
    integral_chargeDensity := h7
    isDetermined := fun {r} hr hr' A hA h9 h10 => by
      obtain ⟨A, rfl⟩ := h1 A
      have hA := h5 hA
      obtain ⟨h11, h12, u, hu, h13⟩ := h.isDetermined hr hr' A hA (fun x hx i =>
        (smul_eq_zero.1 ((h4 hA i x).symm.trans (h9 x hx i))).resolve_left (pow_ne_zero 2 h0))
          (h10.trans_eq (h6 hA _))
      refine ⟨(h6 hA _).trans h11, fun x hx hx' i j => ?_, u, hu, fun x hx => ?_⟩
      · rw [curvature_stretch_smul hG hA, h12 x hx hx', smul_zero]
      · rw [gaugeTransform_stretch_smul hG, Pi.smul_apply, h13 x hx, Pi.smul_apply]
    re_holonomy := fun hv => by
      rw [holonomy_scaled]
      exact h.re_holonomy hv
    exists_extension := fun hσ hσ' hσ₀ hw => by
      obtain ⟨g, hg, h9, h10⟩ := h.exists_extension hσ hσ' hσ₀ fun v hv =>
        ⟨(hw v hv).1, (hw v hv).2.1, smul_right_injective _ h0 (by
          have h9 := (hw v hv).2.2
          rwa [gaugeTransform_stretch_smul hG] at h9)⟩
      exact ⟨g, hg, by rw [gaugeTransform_stretch_smul hG, h9], h10⟩ }⟩

end FurtherProofs.InstantonKnot
