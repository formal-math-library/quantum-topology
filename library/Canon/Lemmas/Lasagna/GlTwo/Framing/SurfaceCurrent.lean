/-
Maps of compact oriented surfaces into four-space as currents.
-/
import Canon.Lemmas.Lasagna.Decomposition.ImmersionComparison
import Canon.Lemmas.Lasagna.GlTwo.Framing.Approximation
import Canon.Lemmas.Lasagna.GlTwo.Framing.Square
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.Integral.Loops
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Surface currents

A smooth map of a compact oriented surface into `ℝ⁴` integrates the two-forms `g dxᵢ ∧ dxⱼ`.
The boundary of this current is given by Stokes' theorem: it is the sum of the images of loops
that run once round the boundary, each with the sign of its direction.

## Main definitions

* `Lasagna.GlTwo.areaForm`: the two-form `dxᵢ ∧ dxⱼ`.
* `Lasagna.GlTwo.surfaceCurrent`: the current.
* `Lasagna.GlTwo.IsBoundaryLoops`: loops round the boundary with their signs.

## Main results

* `Lasagna.GlTwo.hasBoundary_surfaceCurrent`: Stokes for a surface.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Module MeasureTheory Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lasagna.GlTwo

/-- The one-form `dxⱼ`. -/
def lineForm (j : Fin 4) : R4 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ R4 ℝ (0 : Fin 1) (EuclideanSpace.proj j)

theorem lineForm_apply (j : Fin 4) (v : Fin 1 → R4) : lineForm j v = v 0 j := rfl

/-- The two-form `dxᵢ ∧ dxⱼ`. -/
def areaForm (i j : Fin 4) : R4 [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (lineForm i) (lineForm j)

theorem areaForm_apply (i j : Fin 4) (v : Fin 2 → R4) :
    areaForm i j v = v 0 i * v 1 j - v 1 i * v 0 j := by
  refine (ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply (E := R4) _
    (lineForm i) (lineForm j) v).trans ?_
  simp [Fin.sum_univ_two, lineForm_apply, Fin.removeNth]
  ring

/-- The exterior derivative of `g dxⱼ`. -/
theorem extDeriv_smul_lineForm {g : R4 → ℝ} {g' : Fin 4 → ℝ} {x : R4}
    (hg : HasFDerivAt g (∑ i, g' i • EuclideanSpace.proj (𝕜 := ℝ) i) x) (j : Fin 4) :
    extDeriv (fun y => g y • lineForm j) x = ∑ i, g' i • areaForm i j := by
  ext v
  rw [extDeriv_apply (hg.differentiableAt.smul_const _)]
  have e : ∀ w : Fin 1 → R4, ∀ u : R4,
      fderiv ℝ (fun y => g y * lineForm j w) x u = (∑ i, g' i * u i) * w 0 j := by
    intro w u
    rw [(hg.mul_const (lineForm j w)).fderiv, lineForm_apply]
    simp [Finset.mul_sum, mul_comm]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, e,
    ContinuousAlternatingMap.sum_apply, areaForm_apply]
  simp [Fin.sum_univ_two, Fin.sum_univ_four, Fin.removeNth]
  ring

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  (oS : Manifold.Orientation (𝓡∂ 2) S)

/-- The pull-back of `dxᵢ ∧ dxⱼ` to the surface. -/
def areaPullback (F : S → R4) (i j : Fin 4) :
    (s : S) → TangentSpace (𝓡∂ 2) s [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡∂ 2) (𝓡 4) F fun _ => areaForm i j

omit [T2Space S] [CompactSpace S] in
theorem isSmoothForm_areaPullback {F : S → R4} (hF : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ F) (i j : Fin 4) :
    Manifold.IsSmoothForm (𝓡∂ 2) (areaPullback F i j) :=
  Manifold.IsSmoothForm.pullback ((Manifold.isSmoothForm_self_iff _).2 contDiff_const) hF

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
theorem continuousInCharts_smul [IsManifold (𝓡∂ 2) ∞ S] {u : S → ℝ} (hu : Continuous u)
    {α : (s : S) → TangentSpace (𝓡∂ 2) s [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡∂ 2) α) :
    Manifold.ContinuousInCharts (𝓡∂ 2) fun s => u s • α s := fun c v =>
  hu.continuousOn.smul (hα c v)

omit [CompactSpace S] in
theorem integral_const_smul [CompactSpace S] (c : ℝ)
    (α : (s : S) → TangentSpace (𝓡∂ 2) s [⋀^Fin 2]→L[ℝ] ℝ) :
    Manifold.integral (𝓡∂ 2) oS (fun s => c • α s) = c * Manifold.integral (𝓡∂ 2) oS α := by
  unfold Manifold.integral
  rw [dif_pos finrank_euclideanSpace_fin.symm, dif_pos finrank_euclideanSpace_fin.symm]
  exact Manifold.chartSum_smul (𝓡∂ 2) oS c α finrank_euclideanSpace_fin.symm
    (finBasis ℝ (EuclideanSpace ℝ (Fin 2))) (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).addHaar
    (fun i => ⇑((Manifold.chartPartition (𝓡∂ 2) S).1 i)) id

/-- The integral of a continuous multiple of a form is bounded by the multiplier. -/
theorem exists_bound_integral_smul {α : (s : S) → TangentSpace (𝓡∂ 2) s [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡∂ 2) α) :
    ∃ C, ∀ (u : S → ℝ) (M : ℝ), Continuous u → (∀ s, |u s| ≤ M) →
      |Manifold.integral (𝓡∂ 2) oS (fun s => u s • α s)| ≤ C * M := by
  classical
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  set b := finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  set ρ := (Manifold.chartPartition (𝓡∂ 2) S).1
  set D := Manifold.formDensity (𝓡∂ 2) oS α hk b
  set K := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have hD : ∀ c, IntegrableOn (fun y => ((ρ c) ((extChartAt (𝓡∂ 2) c).symm y) *
      Manifold.chartJac (𝓡∂ 2) c ((extChartAt (𝓡∂ 2) c).symm y)) •
      D ((extChartAt (𝓡∂ 2) c).symm y)) (extChartAt (𝓡∂ 2) c).target b.addHaar := fun c =>
    Manifold.integrableOn_chart (𝓡∂ 2) b.addHaar (HasCompactSupport.of_compactSpace D)
      (Manifold.isContinuousDensity_formDensity (𝓡∂ 2) oS hα hk b) c (ρ c).contMDiff.continuous
      (Manifold.chartPartition_isSubordinate (𝓡∂ 2) c)
  refine ⟨∑ c ∈ K, ∫ y in (extChartAt (𝓡∂ 2) c).target,
    ‖((ρ c) ((extChartAt (𝓡∂ 2) c).symm y) *
      Manifold.chartJac (𝓡∂ 2) c ((extChartAt (𝓡∂ 2) c).symm y)) •
      D ((extChartAt (𝓡∂ 2) c).symm y)‖ ∂b.addHaar, fun u M hu hM => ?_⟩
  have e : Manifold.integral (𝓡∂ 2) oS (fun s => u s • α s) =
      ∑ c ∈ K, Manifold.chartIntegral (𝓡∂ 2) b.addHaar
        (Manifold.formDensity (𝓡∂ 2) oS (fun s => u s • α s) hk b) c (ρ c) := by
    rw [show Manifold.integral (𝓡∂ 2) oS (fun s => u s • α s) =
        Manifold.chartSum (𝓡∂ 2) oS (fun s => u s • α s) hk b b.addHaar
          (fun i => ⇑(ρ.toPartitionOfUnity i)) id by
      rw [Manifold.integral, dif_pos hk]
      rfl, Manifold.chartSum_eq_finsum_chartIntegral]
    refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
    simp only [K, Finite.coe_toFinset, mem_ofPred_eq]
    by_contra hne
    exact hc (Manifold.chartIntegral_eq_zero (𝓡∂ 2) _ _ _ _ fun x =>
      Or.inl (by_contra fun hx => hne ⟨x, hx⟩))
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [← MeasureTheory.integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hD c).norm.mul_const M) (ae_of_all _ fun y => ?_)
  set x := (extChartAt (𝓡∂ 2) c).symm y
  have ed : Manifold.formDensity (𝓡∂ 2) oS (fun s => u s • α s) hk b x = u x • D x := by
    simp only [D, Manifold.formDensity]
    exact smul_comm _ _ _
  rw [ed, smul_comm, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

open scoped Classical in
/-- The current of a map of a surface, zero unless it is smooth. -/
def surfaceCurrent (F : S → R4) : Current₂ := fun i j =>
  if hF : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ F then
    LinearMap.mkContinuousOfExistsBound
      { toFun := fun g => Manifold.integral (𝓡∂ 2) oS fun s => g (F s) • areaPullback F i j s
        map_add' := fun g g' => by
          simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, add_smul]
          exact Manifold.integral_add_of_continuousInCharts (𝓡∂ 2) oS
            (continuousInCharts_smul (g.continuous.comp hF.continuous)
              (isSmoothForm_areaPullback hF i j).continuousInCharts)
            (continuousInCharts_smul (g'.continuous.comp hF.continuous)
              (isSmoothForm_areaPullback hF i j).continuousInCharts)
            finrank_euclideanSpace_fin.symm
        map_smul' := fun c g => by
          simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, RingHom.id_apply, mul_smul]
          exact integral_const_smul oS c _ }
      (by
        obtain ⟨C, hC⟩ := exists_bound_integral_smul oS
          (isSmoothForm_areaPullback hF i j).continuousInCharts
        exact ⟨C, fun g => hC _ _ (g.continuous.comp hF.continuous)
          fun s => g.norm_coe_le_norm (F s)⟩)
  else 0

theorem surfaceCurrent_apply {F : S → R4} (hF : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ F) (i j : Fin 4)
    (g : R4 →ᵇ ℝ) : surfaceCurrent oS F i j g =
      Manifold.integral (𝓡∂ 2) oS fun s => g (F s) • areaPullback F i j s := by
  rw [surfaceCurrent, dif_pos hF]
  rfl

/-- The current is carried by the image. -/
theorem isCarried_surfaceCurrent (F : S → R4) : IsCarried₂ (surfaceCurrent oS F) (range F) := by
  intro i j g hg
  by_cases hF : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ F
  · rw [surfaceCurrent_apply oS hF]
    obtain ⟨C, hC⟩ := exists_bound_integral_smul oS
      (isSmoothForm_areaPullback hF i j).continuousInCharts
    have := hC (fun s => g (F s)) 0 (g.continuous.comp hF.continuous)
      fun s => by rw [hg _ (mem_range_self s), abs_zero]
    rw [mul_zero] at this
    exact abs_nonpos_iff.1 this
  · simp [surfaceCurrent, hF]

/-- Loops that run once round the boundary of the surface, the sign of each being `1` where
(outward vector, velocity) is positive and `-1` where it is negative. -/
structure IsBoundaryLoops {m : ℕ} (G : Fin m → ℝ → S) (ε : Fin m → ℝ) : Prop where
  /-- They are differentiable, with non-zero velocity. -/
  velocity : ∀ k t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t ∧
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0
  /-- They are periodic. -/
  periodic : ∀ k, Periodic (G k) (2 * Real.pi)
  /-- They cover the boundary, and it alone. -/
  range_eq : ⋃ k, range (G k) = (𝓡∂ 2).boundary S
  /-- They meet only as a loop meets itself after full periods. -/
  injective : ∀ k l t u, G k t = G l u → k = l ∧ ∃ n : ℤ, u = t + n * (2 * Real.pi)
  /-- The signs are signs. -/
  sign_cases : ∀ k, ε k = 1 ∨ ε k = -1
  /-- They are the signs of the directions. -/
  orientation : ∀ k t (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (G k t))),
    Manifold.IsOutwardPointing (𝓡∂ 2) (G k t) (b 0) →
      b 1 = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t (1 : ℝ) →
        (b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (G k t))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun (G k t)) ↔ ε k = 1)

omit [T2Space S] [CompactSpace S] in
/-- The sign of a loop is the boundary sign of its velocity. -/
theorem IsBoundaryLoops.frameSign_eq {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {oN : Manifold.Orientation (𝓡 1) N} {j : N → S} (hj : oN.IsBoundary j oS) {m : ℕ}
    {G : Fin m → ℝ → S} {ε : Fin m → ℝ} (hG : IsBoundaryLoops oS G ε) {k : Fin m} {t : ℝ}
    {q : N} (hq : j q = G k t) (v : TangentSpace (𝓡 1) q)
    (hv : (mfderiv (𝓡 1) (𝓡∂ 2) j q v : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) :
    Manifold.frameSign (oN.toFun q) (fun _ => v) = ε k := by
  obtain ⟨hjd, -, hrange, hinj, hd, hor⟩ := hj
  set V : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t (1 : ℝ)
  have hv0 : (v : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h =>
    (hG.velocity k t).2 (hv.symm.trans ((congrArg _ h).trans (map_zero _)))
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : Unique (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := (finCongr h1).unique
  have hbd : (𝓡∂ 2).IsBoundaryPoint (j q) :=
    show j q ∈ (𝓡∂ 2).boundary S from hrange ▸ mem_range_self q
  obtain ⟨w, hw⟩ := Manifold.exists_isOutwardPointing (I := 𝓡∂ 2) hbd
  have hV0 : V 0 = 0 := by
    rw [show V = (mfderiv (𝓡 1) (𝓡∂ 2) j q v : EuclideanSpace ℝ (Fin 2)) from hv.symm]
    exact Manifold.mfderiv_apply_zero_eq_zero (hjd.mdifferentiableAt one_ne_zero)
      BoundarylessManifold.isInteriorPoint hbd v
  have hw0 : (show EuclideanSpace ℝ (Fin 2) from w) 0 < 0 :=
    ((Manifold.isOutwardPointing_iff_apply_zero_neg (j q) w).1 hw).2
  -- the basis (outward, velocity)
  let W : EuclideanSpace ℝ (Fin 2) := w
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![W, V]
  have hli : LinearIndependent ℝ c := LinearIndependent.pair_iff.2 fun s r hsr => by
    have e' : s * W 0 = 0 := by
      simpa [hV0] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hsr
    obtain rfl : s = 0 := (mul_eq_zero.1 e').resolve_right hw0.ne
    refine ⟨rfl, ?_⟩
    have hsr' : r • V = 0 := by simpa [c] using hsr
    exact (smul_eq_zero.1 hsr').resolve_right (hG.velocity k t).2
  let cB₀ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let cB : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (j q)) := cB₀
  have hcB : ⇑cB = c := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  let v₁ : EuclideanSpace ℝ (Fin 1) := v
  have hv₁ : LinearIndependent ℝ fun _ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) => v₁ :=
    linearIndependent_unique_iff.2 hv0
  let bN₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    basisOfLinearIndependentOfCardEqFinrank hv₁ (Fintype.card_fin _)
  let bN : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) q) := bN₀
  have hbN : ⇑bN = fun _ => v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hout : Manifold.IsOutwardPointing (𝓡∂ 2) (j q)
      ((cB.reindex (finCongr h2.symm)) (Fin.cast hd 0)) := by
    have : (cB.reindex (finCongr h2.symm)) (Fin.cast hd 0) = w := by
      rw [Basis.reindex_apply, hcB, show (finCongr h2.symm).symm (Fin.cast hd 0) = 0 from
        Fin.ext rfl]
      rfl
    rw [this]
    exact hw
  have hiff := hor q bN (cB.reindex (finCongr h2.symm)) hout fun i => by
    rw [Basis.reindex_apply, hcB, hbN, show (finCongr h2.symm).symm (Fin.cast hd i.succ) = 1 from
      Fin.ext (by simp [Unique.eq_default i])]
    exact hv.symm
  have hG' := hG.orientation k t (hq ▸ cB)
  have key : ∀ (s : S) (e : j q = s) (c' : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      c' = e ▸ cB → (c'.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ↔
      (cB.reindex (finCongr h2.symm)).orientation = oS.toFun (j q)) := by
    rintro s rfl c' rfl
    rw [Basis.orientation_reindex]
    have hre : ∀ {n n' : ℕ} (a : n = n') (a' : n' = n)
        (o : _root_.Orientation ℝ (TangentSpace (𝓡∂ 2) (j q)) (Fin n)),
        _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (j q)) (finCongr a')
          (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (j q)) (finCongr a) o) = o := by
      rintro n _ rfl a' o
      simp
    constructor
    · intro h
      rw [h]
      exact hre _ _ _
    · intro h
      rw [← h]
      exact (hre _ _ _).symm
  have hsign : bN.orientation = oN.toFun q ↔ ε k = 1 := by
    rw [hiff, ← key _ hq _ rfl]
    refine hG' ?_ ?_
    · have : ∀ (s : S) (e : j q = s), Manifold.IsOutwardPointing (𝓡∂ 2) s ((e ▸ cB) 0) := by
        rintro s rfl
        rw [hcB]
        exact hw
      exact this _ hq
    · have : ∀ (s : S) (e : j q = s), ((e ▸ cB) 1 : EuclideanSpace ℝ (Fin 2)) = V := by
        rintro s rfl
        rw [hcB]
        rfl
      exact this _ hq
  rw [show (fun _ => v) = ⇑bN from hbN.symm]
  by_cases h : bN.orientation = oN.toFun q
  · rw [Manifold.frameSign_basis_of_eq h, hsign.1 h]
  · rw [Manifold.frameSign_basis_of_ne h]
    exact ((hG.sign_cases k).resolve_left fun h' => h (hsign.2 h')).symm

/-- **Stokes for a surface.** -/
theorem hasBoundary_surfaceCurrent {F : S → R4} (hF : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ F) {m : ℕ}
    {G : Fin m → ℝ → S} {ε : Fin m → ℝ} (hG : IsBoundaryLoops oS G ε)
    (hγ : ∀ k, ContDiff ℝ 1 fun t => F (G k t)) :
    HasBoundary (surfaceCurrent oS F) (∑ k, ε k • loopCurrent fun t => F (G k t)) := by
  have hanti : ∀ i j, surfaceCurrent oS F j i = -surfaceCurrent oS F i j := by
    intro i j
    refine ContinuousLinearMap.ext fun g => ?_
    rw [neg_apply, surfaceCurrent_apply oS hF, surfaceCurrent_apply oS hF,
      ← neg_one_mul (Manifold.integral _ _ _), ← integral_const_smul]
    congr 1
    funext s
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, areaPullback,
      smul_eq_mul]
    erw [areaForm_apply, areaForm_apply]
    ring
  refine HasBoundary.of_contDiff hanti fun g g' hg hs j => ?_
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  let η : R4 → R4 [⋀^Fin 1]→L[ℝ] ℝ := fun x => g x • lineForm j
  have hη : Manifold.IsSmoothForm (𝓡 4) (M := R4) η :=
    (Manifold.isSmoothForm_self_iff _).2 (hs.smul contDiff_const)
  -- the left side is the integral of the derivative
  have hcic : ∀ i, Manifold.ContinuousInCharts (𝓡∂ 2) fun s =>
      g' i (F s) • areaPullback F i j s := fun i =>
    continuousInCharts_smul ((g' i).continuous.comp hF.continuous)
      (isSmoothForm_areaPullback hF i j).continuousInCharts
  have hadd : ∀ {α β : (s : S) → TangentSpace (𝓡∂ 2) s [⋀^Fin 2]→L[ℝ] ℝ},
      Manifold.ContinuousInCharts (𝓡∂ 2) α → Manifold.ContinuousInCharts (𝓡∂ 2) β →
      Manifold.ContinuousInCharts (𝓡∂ 2) fun s => α s + β s := fun ha hb c v =>
    (ha c v).add (hb c v)
  have eL : ∑ i, surfaceCurrent oS F i j (g' i) =
      Manifold.integral (𝓡∂ 2) oS (Manifold.extDeriv (𝓡∂ 2)
        (Manifold.pullback (𝓡∂ 2) (𝓡 4) F η)) := by
    rw [Manifold.extDeriv_pullback hη hF, Fin.sum_univ_four]
    simp only [surfaceCurrent_apply oS hF]
    rw [← Manifold.integral_add_of_continuousInCharts _ oS (hcic 0) (hcic 1) hk,
      ← Manifold.integral_add_of_continuousInCharts _ oS (hadd (hcic 0) (hcic 1)) (hcic 2) hk,
      ← Manifold.integral_add_of_continuousInCharts _ oS
        (hadd (hadd (hcic 0) (hcic 1)) (hcic 2)) (hcic 3) hk]
    congr 1
    funext s
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      areaPullback, Manifold.pullback_apply]
    erw [Manifold.extDeriv_self, extDeriv_smul_lineForm (hg.hasFDerivAt (F s)) j]
    simp [Fin.sum_univ_four]
    rfl
  rw [eL]
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S
  obtain ⟨oN, hoN⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 1) hcs oS
  have hcomp : IsCompact ((𝓡∂ 2).boundary S) :=
    hG.range_eq ▸ isCompact_iUnion fun k => (hG.periodic k).compact_of_continuous
      Real.two_pi_pos.ne' (continuous_iff_continuousAt.2 fun t => (hG.velocity k t).1.continuousAt)
  have : CompactSpace ((𝓡∂ 2).boundary S) := isCompact_iff_compactSpace.1 hcomp
  have hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S → S) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2) _ hcs
  rw [hoN.integral_extDeriv_eq hj (hη.pullback hF)]
  have hmem : ∀ k t, G k t ∈ (𝓡∂ 2).boundary S := fun k t =>
    hG.range_eq ▸ mem_iUnion.2 ⟨k, mem_range_self t⟩
  let Γ : Fin m → ℝ → (𝓡∂ 2).boundary S := fun k t => ⟨G k t, hmem k t⟩
  have hΓd : ∀ k t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (Γ k) t ∧
      (mfderiv (𝓡 1) (𝓡∂ 2) Subtype.val (Γ k t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Γ k) t (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t (1 : ℝ) := fun k t => by
    have hc : ContinuousAt (Γ k) t :=
      ((hG.velocity k t).1.continuousAt).codRestrict (hmem k)
    have := Manifold.mdifferentiableAt_of_comp_eventuallyEq (Φ := Γ k) hc
      ((hj _).mdifferentiableAt (by simp)) (hG.velocity k t).1 (hoN.2.2.2.1 _)
      (Filter.Eventually.of_forall fun _ => rfl)
    exact ⟨this.1, this.2 1⟩
  have hf (k) : Continuous fun t => ε k * (g (F (G k t)) * deriv (fun t => F (G k t)) t j) :=
    continuous_const.mul ((g.continuous.comp (hγ k).continuous).mul
      ((continuous_coord j).comp (hγ k).continuous_deriv_one))
  rw [Manifold.integral_eq_sum_loops oN ((hη.pullback hF).pullback hj).continuousInCharts
    Real.two_pi_pos (γ := Γ) (fun k t => (hΓd k t).1) (fun k t => Subtype.ext (hG.periodic k t))
    (fun q => ?_) (fun k l t u h => hG.injective k l t u (congrArg Subtype.val h)) hf fun k t => ?_]
  · simp only [Finset.sum_apply, Pi.smul_apply, FunLike.coe_sum, smul_apply, smul_eq_mul,
      loopCurrent_apply (hγ _), intervalIntegral.integral_const_mul]
  · obtain ⟨k, t, ht⟩ := mem_iUnion.1 (hG.range_eq.symm ▸ q.2 : (q : S) ∈ ⋃ k, range (G k))
    exact ⟨k, t, Subtype.ext ht⟩
  · rw [hG.frameSign_eq oS hoN (k := k) (t := t) rfl _ (hΓd k t).2, Manifold.pullback_apply]
    erw [(hΓd k t).2]
    let u : R4 := mfderiv (𝓡∂ 2) (𝓡 4) F (G k t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t (1 : ℝ))
    have hu : deriv (fun t => F (G k t)) t = u := by
      have := mfderiv_comp (g := F) (f := G k) t (hF.mdifferentiable (by simp) (G k t))
        (hG.velocity k t).1
      rw [mfderiv_eq_fderiv] at this
      rw [← fderiv_apply_one_eq_deriv]
      exact congrArg (fun T => T (1 : ℝ)) this
    show ε k * (g (F (G k t)) * u j) = _
    rw [hu]

end Lasagna.GlTwo

end
