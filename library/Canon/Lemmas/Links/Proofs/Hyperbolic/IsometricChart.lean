import Canon.Lemmas.Hyperbolic.Rigidity.RiemannianChart
import Canon.Published.Hyperbolic.IsometricChart

/-!
# Isometric charts in the hyperboloid and in its coordinates

An isometric chart of a hyperbolic manifold of dimension `n` has its values in hyperbolic `n`-space.
In `Published.Hyperbolic.IsIsometricChart` this is the upper sheet of the hyperboloid in `ℝⁿ⁺¹` with
the metric of the Lorentz form. In `Hyperbolic.IsMetricChart` it is the space `ℝⁿ` of the first `n`
coordinates on the sheet, with the metric written in these coordinates. The coordinates are an
isometry between the two, so that the two notions of chart agree.

## Main definitions

* `Published.Links.IsometricChart.sheetCoord`: the first `n` coordinates on the upper sheet.
* `Published.Links.IsometricChart.sheetDiffeomorph`: the same coordinates as a diffeomorphism of the
  upper sheet with `ℝⁿ`.

## Main results

* `Published.Links.IsometricChart.metric_sheetDiffeomorph`: the coordinates carry one metric to the
  other.
* `Published.Links.IsometricChart.isMetricChart_iff`: the two notions of isometric chart agree.
-/

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle Hyperbolic.HyperboloidCoord

namespace Published.Links.IsometricChart

variable {n : ℕ}

/-- The point of the hyperboloid over the vector `v`, with last coordinate `√(1 + |v|²)`. -/
def sheetPoint (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v.ofLp (time v))

@[simp]
theorem sheetPoint_castSucc (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sheetPoint v i.castSucc = v i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) (time v) v.ofLp i

@[simp]
theorem sheetPoint_last (v : EuclideanSpace ℝ (Fin n)) : sheetPoint v (Fin.last n) = time v :=
  Fin.snoc_last (α := fun _ => ℝ) (time v) v.ofLp

/-- The point over a vector lies on the upper sheet of the hyperboloid. -/
theorem sheetPoint_mem (v : EuclideanSpace ℝ (Fin n)) : sheetPoint v ∈ SpaceForm.upperSheet n := by
  refine ⟨?_, ?_⟩
  · rw [SpaceForm.lorentzForm_apply, sheetPoint_last, ← sq, time_sq, EuclideanSpace.real_norm_sq_eq]
    simp only [sheetPoint_castSucc, ← sq]
    ring
  · rw [sheetPoint_last]
    exact time_pos v

/-- The first `n` coordinates on the upper sheet of the hyperboloid in `ℝⁿ⁺¹`. They determine the
last one and take every value. -/
def sheetCoord : SpaceForm.upperSheet n ≃ EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i => x.1 i.castSucc
  invFun v := ⟨sheetPoint v, sheetPoint_mem v⟩
  left_inv x := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [sheetPoint_last, time, EuclideanSpace.real_norm_sq_eq]
      change √(1 + ∑ i : Fin n, x.1 i.castSucc ^ 2) = _
      rw [SpaceForm.sum_sq_of_mem x.2, add_sub_cancel, Real.sqrt_sq x.2.2.le]
    · rw [sheetPoint_castSucc]
  right_inv v := by
    ext i
    simp

/-- The coordinates on the upper sheet in terms of its central projection. -/
theorem sheetCoord_eq (x : SpaceForm.upperSheet n) :
    sheetCoord x = (√(1 - ‖SpaceForm.centralChart n x‖ ^ 2))⁻¹ • SpaceForm.centralChart n x := by
  ext i
  change x.1 i.castSucc = (√(1 - ‖SpaceForm.centralProj x.1‖ ^ 2))⁻¹ * SpaceForm.centralProj x.1 i
  conv_lhs => rw [← SpaceForm.sheetParam_centralProj x.2]
  rw [SpaceForm.sheetParam, PiLp.smul_apply, ← Fin.succAbove_last_apply,
    FinRealProjectiveSpace.affineLift_apply_succAbove, smul_eq_mul]

/-- The point of the upper sheet with given coordinates in terms of its central projection. -/
theorem sheetCoord_symm_eq (v : EuclideanSpace ℝ (Fin n)) :
    sheetCoord.symm v = (SpaceForm.centralChart n).symm (klein v) := by
  have h : SpaceForm.centralChart n (sheetCoord.symm v) = klein v := by
    ext i
    change sheetPoint v i.castSucc / sheetPoint v (Fin.last n) = (time v)⁻¹ * v i
    rw [sheetPoint_castSucc, sheetPoint_last, div_eq_inv_mul]
  rw [← h, (SpaceForm.centralChart n).left_inv (Set.mem_univ _)]

/-- The first `n` coordinates are a diffeomorphism of the upper sheet of the hyperboloid with
`ℝⁿ`. -/
def sheetDiffeomorph (n : ℕ) : SpaceForm.upperSheet n ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n) where
  toEquiv := sheetCoord
  contMDiff_toFun x := by
    have h0 : 0 < 1 - ‖SpaceForm.centralChart n x‖ ^ 2 := by
      have : ‖SpaceForm.centralChart n x‖ < 1 := SpaceForm.norm_centralProj_lt x.2
      nlinarith [norm_nonneg (SpaceForm.centralChart n x)]
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (SpaceForm.centralChart n) x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
        (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)
    have h2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => (√(1 - ‖y‖ ^ 2))⁻¹ • y)
        (SpaceForm.centralChart n x) :=
      (((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h0.ne').inv
        (Real.sqrt_pos.2 h0).ne').smul contDiffAt_id
    exact (h2.contMDiffAt.comp x h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall sheetCoord_eq)
  contMDiff_invFun := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (SpaceForm.centralChart n).symm
        (SpaceForm.centralChart n).target :=
      contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (sheetCoord.symm (0 : EuclideanSpace ℝ (Fin n))))
    have h2 : ContDiff ℝ ∞ (klein : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
      (contDiff_time.inv fun v => (time_pos v).ne').smul contDiff_id
    exact (h1.comp_contMDiff h2.contMDiff fun v => mem_ball_zero_iff.2 (norm_klein_lt_one v)).congr
      sheetCoord_symm_eq

/-- The derivative of the map that sends a vector to the point of the hyperboloid over it. -/
theorem hasFDerivAt_sheetPoint (v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt sheetPoint (SpaceForm.insertZero (Fin.last n) +
      ((time v)⁻¹ • innerSL ℝ v).smulRight (EuclideanSpace.single (Fin.last n) (1 : ℝ))) v := by
  have h : (sheetPoint : EuclideanSpace ℝ (Fin n) → _) = fun v =>
      SpaceForm.insertZero (Fin.last n) v +
        time v • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
    funext v
    ext i
    rcases Fin.eq_self_or_eq_succAbove (Fin.last n) i with rfl | ⟨i, rfl⟩
    · simp
    · rw [PiLp.add_apply, SpaceForm.insertZero_apply_succAbove]
      simp
  rw [h]
  exact (SpaceForm.insertZero (Fin.last n)).hasFDerivAt.add ((hasFDerivAt_time v).smul_const _)

/-- The Lorentz form on the tangent vectors of the hyperboloid that have the first `n` coordinates
`a` and `b`. -/
theorem lorentzForm_deriv (v a b : EuclideanSpace ℝ (Fin n)) :
    SpaceForm.lorentzForm n
      ((SpaceForm.insertZero (Fin.last n) +
        ((time v)⁻¹ • innerSL ℝ v).smulRight (EuclideanSpace.single (Fin.last n) (1 : ℝ))) a)
      ((SpaceForm.insertZero (Fin.last n) +
        ((time v)⁻¹ • innerSL ℝ v).smulRight (EuclideanSpace.single (Fin.last n) (1 : ℝ))) b) =
      metric v a b := by
  have hl : ∀ a, ((SpaceForm.insertZero (Fin.last n) +
      ((time v)⁻¹ • innerSL ℝ v).smulRight (EuclideanSpace.single (Fin.last n) (1 : ℝ))) a)
        (Fin.last n) = (time v)⁻¹ * ⟪v, a⟫ := fun a => by simp
  have hi : ∀ a (i : Fin n), ((SpaceForm.insertZero (Fin.last n) +
      ((time v)⁻¹ • innerSL ℝ v).smulRight (EuclideanSpace.single (Fin.last n) (1 : ℝ))) a)
        i.castSucc = a i := fun a i => by
    rw [← Fin.succAbove_last_apply, add_apply, PiLp.add_apply,
      SpaceForm.insertZero_apply_succAbove]
    simp
  have hs : ∑ i, a i * b i = ⟪a, b⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [SpaceForm.lorentzForm_apply, metric_apply, hl, hl, ← time_sq]
  simp only [hi]
  rw [hs]
  ring

/-- In the first `n` coordinates the metric of hyperbolic space is the metric
`Hyperbolic.HyperboloidCoord.metric`. -/
theorem metric_sheetDiffeomorph (p : SpaceForm.upperSheet n) (u w : EuclideanSpace ℝ (Fin n)) :
    metric (sheetDiffeomorph n p) (mfderiv (𝓡 n) (𝓡 n) (sheetDiffeomorph n) p u)
      (mfderiv (𝓡 n) (𝓡 n) (sheetDiffeomorph n) p w) = SpaceForm.hyperbolicMetric p u w := by
  have h : (Subtype.val : SpaceForm.upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) =
      sheetPoint ∘ sheetDiffeomorph n :=
    funext fun q => congrArg Subtype.val (sheetCoord.symm_apply_apply q).symm
  have hL := hasFDerivAt_sheetPoint (sheetDiffeomorph n p)
  have hd : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : SpaceForm.upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) p =
      (SpaceForm.insertZero (Fin.last n) +
        ((time (sheetDiffeomorph n p))⁻¹ • innerSL ℝ (sheetDiffeomorph n p)).smulRight
          (EuclideanSpace.single (Fin.last n) (1 : ℝ))).comp
      (mfderiv (𝓡 n) (𝓡 n) (sheetDiffeomorph n) p) := by
    rw [h]
    refine HasMFDerivAt.mfderiv (HasMFDerivAt.comp p hL.hasMFDerivAt ?_)
    exact ((sheetDiffeomorph n).contMDiff.mdifferentiable (by simp) p).hasMFDerivAt
  rw [SpaceForm.hyperbolicMetric, SpaceForm.pullbackForm, hd]
  exact (lorentzForm_deriv _ _ _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- A chart of a Riemannian manifold in the upper sheet of the hyperboloid satisfies
`Published.Hyperbolic.IsIsometricChart` exactly when its first `n` coordinates satisfy
`Hyperbolic.IsMetricChart`. -/
theorem isIsometricChart_iff
    (φ : OpenPartialHomeomorph M (SpaceForm.model .neg n).carrier) :
    Published.Hyperbolic.IsIsometricChart g φ ↔ _root_.Hyperbolic.IsMetricChart g
      (φ.transHomeomorph (sheetDiffeomorph n).toHomeomorph) := by
  set c := sheetDiffeomorph n
  have key : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ φ.source → ∀ p ∈ φ.source, ∀ v w : TangentSpace (𝓡 n) p,
      metric (c (φ p)) (mfderiv (𝓡 n) (𝓡 n) (c ∘ φ) p v) (mfderiv (𝓡 n) (𝓡 n) (c ∘ φ) p w) =
        (SpaceForm.model .neg n).metric (φ p) (mfderiv (𝓡 n) (𝓡 n) φ p v)
          (mfderiv (𝓡 n) (𝓡 n) φ p w) := fun h p hp v w => by
    rw [mfderiv_comp p (c.contMDiff.mdifferentiable (by simp) _)
      ((h.contMDiffAt (φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp))]
    exact metric_sheetDiffeomorph (φ p) _ _
  constructor
  · intro h
    exact ⟨c.contMDiff.comp_contMDiffOn h.contMDiffOn,
      h.contMDiffOn_symm.comp c.symm.contMDiff.contMDiffOn fun v hv => hv,
      fun p hp v w => (key h.contMDiffOn p hp v w).trans (h.metric_mfderiv p hp v w)⟩
  · intro h
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ φ.source :=
      (c.symm.contMDiff.comp_contMDiffOn h.contMDiffOn).congr fun x _ =>
        (c.symm_apply_apply _).symm
    refine ⟨h1, (h.contMDiffOn_symm.comp c.contMDiff.contMDiffOn fun x hx => ?_).congr
      fun x _ => congrArg φ.symm (c.symm_apply_apply x).symm,
      fun p hp v w => (key h1 p hp v w).symm.trans (h.metric_eq p hp v w)⟩
    change c.symm (c x) ∈ φ.target
    rwa [c.symm_apply_apply]

/-- **The two notions of isometric chart agree.** A chart `Ξ` of a Riemannian manifold with values
in `ℝⁿ` satisfies `Hyperbolic.IsMetricChart` exactly when the chart in the upper sheet of the
hyperboloid that has the first `n` coordinates `Ξ` satisfies
`Published.Hyperbolic.IsIsometricChart`. -/
theorem isMetricChart_iff (Ξ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    _root_.Hyperbolic.IsMetricChart g Ξ ↔ Published.Hyperbolic.IsIsometricChart g
      (Ξ.transHomeomorph (sheetDiffeomorph n).symm.toHomeomorph) := by
  rw [isIsometricChart_iff]
  have h : (Ξ.transHomeomorph (sheetDiffeomorph n).symm.toHomeomorph).transHomeomorph
      (sheetDiffeomorph n).toHomeomorph = Ξ :=
    OpenPartialHomeomorph.ext _ _ (fun x => (sheetDiffeomorph n).apply_symm_apply (Ξ x))
      (fun v => congrArg Ξ.symm ((sheetDiffeomorph n).apply_symm_apply v)) rfl
  exact iff_of_eq (congrArg _ h.symm)

end Published.Links.IsometricChart
