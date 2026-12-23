/-
The surface that moving curves sweep out in time and the 3-sphere, with its almost complex structure
and orbifold metric.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.ExactStructure
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeSmooth

/-!
# The surface of moving curves as an almost complex submanifold

When the times of a system of tubes are smooth functions of one time, the curves sweep out a surface
in `ℝ × S³`.

## Main definitions and results

* `TubeSystem.surface τ`: the surface.
* `TubeSystem.isAlmostComplex`: the complex structures of the system are an almost complex structure
  for which the surface is a complex curve.
* `TubeSystem.isOrbifoldMetricAlong`: the metrics of the system are an orbifold metric along it.
-/

open Set Filter Topology SingularInstanton Matrix
open scoped Quaternion ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.SingularCube.TubeSystem

variable {ι κ : Type*} [Fintype ι] (T : TubeSystem ι κ)

/-- The surface that the curves sweep out in `ℝ × S³` for the times `τ t`. -/
def surface (τ : ℝ → ι → ℝ) : Set (ℝ × ℍ[ℝ]) :=
  {p | ‖p.2‖ = 1 ∧ ∃ j, (T.curve j).zeta (τ p.1) (T.chart p.2) = 0}

/-- The times `τ t` are smooth, and the rates of the curves are the derivatives of their equations
along them. -/
def IsMotion (τ : ℝ → ι → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧ ∀ (j : κ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
    HasDerivAt (fun s => (T.curve j).equation (τ s) x) ((T.curve j).rate (τ t) x) t

variable {T} {τ : ℝ → ι → ℝ}

/-- In the tubes the chart is valid. -/
theorem imK_lt_of_zeta_lt {j : κ} {σ : ι → ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h : ‖(T.curve j).zeta σ (T.chart x)‖ ^ 2 < T.size) : x.imK < capHeight (T.radius + 1) := by
  refine lt_trans (not_le.1 fun h1 => ?_) (capHeight_lt_capHeight T.radius_nonneg (lt_add_one _))
  have := (T.far _ (le_norm_sphereChart (lt_add_one _).le hx h1)).2 j σ
  linarith

/-- The derivative of the complex equation of a curve. -/
theorem fderiv_zeta (hτ : T.IsMotion τ) (j : κ) (t : ℝ) (p w : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (T.curve j).zeta (τ q.1) q.2) (t, p) (a, w) =
      (T.curve j).zetaDeriv (τ t) p a w := by
  set C := T.curve j
  -- the equation as a function of time and place
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => C.equation (τ q.1) q.2 :=
    (T.contDiff_equation j).comp ((hτ.1.comp contDiff_fst).prodMk contDiff_snd)
  have h2 := (h1.differentiable (by simp) (t, Diagram.vertProj p)).hasFDerivAt
  have h3 : fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => C.equation (τ q.1) q.2)
      (t, Diagram.vertProj p) (a, Diagram.vertProj w) =
        fderiv ℝ (C.equation (τ t)) (Diagram.vertProj p) (Diagram.vertProj w) +
          C.rate (τ t) (Diagram.vertProj p) * a := by
    have e0 : HasDerivAt (fun s : ℝ => (s, Diagram.vertProj p)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    have e1 : HasDerivAt (fun s => C.equation (τ s) (Diagram.vertProj p)) (fderiv ℝ
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => C.equation (τ q.1) q.2) (t, Diagram.vertProj p)
          (1, 0)) t := HasFDerivAt.comp_hasDerivAt
        (l := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => C.equation (τ q.1) q.2) t h2 e0
    have e2 := (h2.comp (Diagram.vertProj p) ((hasFDerivAt_const t _).prodMk
      (hasFDerivAt_id (Diagram.vertProj p)))).fderiv
    have e3 : (a, Diagram.vertProj w) =
        a • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) + ((0 : ℝ), Diagram.vertProj w) := by simp
    rw [e3, map_add, map_smul, e1.unique (hτ.2 j t _), smul_eq_mul, mul_comm, add_comm]
    congr 1
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => A (Diagram.vertProj w)) e2).symm
  have hp : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Diagram.vertProj q.2)
      (Diagram.vertProjL.comp (ContinuousLinearMap.snd ℝ _ _)) (t, p) :=
    (Diagram.vertProjL.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt
  have h4 := Complex.equivRealProdCLM.symm.hasFDerivAt.comp (t, p)
    ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt.sub
        ((T.contDiff_height j).differentiable (by simp) _ |>.hasFDerivAt.comp (t, p) hp)).prodMk
          ((h2.comp (t, p) (hasFDerivAt_fst.prodMk hp)).neg))
  refine (congrArg (fun A : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => A (a, w)) h4.fderiv).trans ?_
  rw [PlaneCurve.zetaDeriv, ← h3]
  rfl

/-- The derivative of the complex equation in the left-invariant frame. -/
theorem surfaceDeriv_zeta (hτ : T.IsMotion τ) (j : κ) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h : x.imK < capHeight (T.radius + 1)) (c : Fin 4 → ℝ) :
    surfaceDeriv (fun t x => (T.curve j).zeta (τ t) (T.chart x)) (t, x) c =
      T.zetaForm j (τ t) x c := by
  have h1 : ContDiff ℝ ∞
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (T.curve j).zeta (τ q.1) q.2 :=
    (T.contDiff_zeta j).comp ((hτ.1.comp contDiff_fst).prodMk contDiff_snd)
  exact (surfaceDeriv_comp_sphereChart (h1.differentiable (by simp) _) hx h c).trans
    (fderiv_zeta hτ j t _ _ _)

variable (T) in
/-- The part of `ℝ × S³` near the curve `j`. -/
def near (τ : ℝ → ι → ℝ) (j : κ) : Set (ℝ × ℍ[ℝ]) :=
  {p | p.2.imK < capHeight (T.radius + 1)} ∩
    (fun p => 2 * ‖(T.curve j).zeta (τ p.1) (T.chart p.2)‖ ^ 2) ⁻¹' Iio T.size

variable (T) in
/-- The part of `ℝ × S³` away from all curves. -/
def apart (τ : ℝ → ι → ℝ) : Set (ℝ × ℍ[ℝ]) :=
  ⋂ j, {p | p.2 ≠ 0} ∩ (fun p => T.weight 4 j (τ p.1) (T.chart (‖p.2‖⁻¹ • p.2))) ⁻¹' Iio 1

/-- The coordinates are smooth below the height. -/
private theorem contDiffOn_zeta (hτ : T.IsMotion τ) (j : κ) : ContDiffOn ℝ ∞
    (fun p : ℝ × ℍ[ℝ] => (T.curve j).zeta (τ p.1) (T.chart p.2))
      {p | p.2.imK < capHeight (T.radius + 1)} := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => T.chart p.2)
      {p | p.2.imK < capHeight (T.radius + 1)} := fun p hp =>
    (ContDiffAt.comp (g := T.chart) p (contDiffAt_sphereChart hp) contDiffAt_snd).contDiffWithinAt
  exact (T.contDiff_zeta j).comp_contDiffOn ((hτ.1.comp contDiff_fst).contDiffOn.prodMk h1)

/-- The part near a curve is open. -/
theorem isOpen_near (hτ : T.IsMotion τ) (j : κ) : IsOpen (T.near τ j) := by
  have h1 : IsOpen {p : ℝ × ℍ[ℝ] | p.2.imK < capHeight (T.radius + 1)} :=
    isOpen_lt (Quaternion.continuous_imK.comp continuous_snd) continuous_const
  have h2 := (contDiffOn_zeta hτ j).continuousOn.norm
  exact ContinuousOn.isOpen_inter_preimage (continuousOn_const.mul (h2.pow 2)) h1 isOpen_Iio

/-- The part away from the curves is open. -/
theorem isOpen_apart [Finite κ] (hτ : T.IsMotion τ) : IsOpen (T.apart τ) := by
  have h1 : IsOpen {p : ℝ × ℍ[ℝ] | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => (τ p.1, p.2) :=
    (hτ.1.comp contDiff_fst).prodMk contDiff_snd
  refine isOpen_iInter_of_finite fun j => ?_
  have h3 := (T.contDiffOn_weight (m := 4) (by norm_num) j).comp h2.contDiffOn
    (s := {p : ℝ × ℍ[ℝ] | p.2 ≠ 0}) fun p hp => hp
  exact h3.continuousOn.isOpen_inter_preimage h1 isOpen_Iio

/-- Near a curve its complex equation is an equation of the surface. -/
theorem isSurfaceFunctionOn_near [Fintype κ] (hτ : T.IsMotion τ) (j : κ) :
    IsSurfaceFunctionOn (T.surface τ) (T.near τ j)
      fun t x => (T.curve j).zeta (τ t) (T.chart x) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} :=
    contDiff_fst.contDiffOn.prodMk (((contDiff_snd.contDiffOn.norm ℝ fun p hp => hp).inv
      fun p (hp : p.2 ≠ 0) => norm_ne_zero_iff.2 hp).smul contDiff_snd.contDiffOn)
  refine ⟨isOpen_near hτ j, (contDiffOn_zeta hτ j).comp (h1.mono fun p hp => hp.1)
    fun p hp => hp.2.1, fun t x hx h => ⟨fun h0 => ⟨hx, j, h0⟩, ?_⟩, ?_⟩
  · rintro ⟨-, k, hk⟩
    have h2 : 2 * ‖(T.curve j).zeta (τ t) (T.chart x)‖ ^ 2 < T.size := h.2
    have h3 := T.eq_of_lt (τ t) (T.chart x) k j (by simpa [hk] using T.size_pos)
      (by linarith [T.size_pos])
    exact h3 ▸ hk
  · rintro ⟨t, x⟩ ⟨hS, hU⟩ z
    obtain ⟨c, hc⟩ := surjective_zetaForm hU.2.out.le z
    exact ⟨c, (surfaceDeriv_zeta hτ j hS.1 hU.1 c).trans hc⟩

/-- Away from the curves the surface has the constant equation `1`. -/
theorem isSurfaceFunctionOn_apart [Finite κ] (hτ : T.IsMotion τ) :
    IsSurfaceFunctionOn (T.surface τ) (T.apart τ) fun _ _ => 1 := by
  have h (t : ℝ) (x : ℍ[ℝ]) (hU : (t, x) ∈ T.apart τ) : (t, x) ∉ T.surface τ := by
    rintro ⟨hx : ‖x‖ = 1, j, hj : (T.curve j).zeta (τ t) (T.chart x) = 0⟩
    have h1 : T.weight 4 j (τ t) (T.chart (‖x‖⁻¹ • x)) < 1 := (mem_iInter.1 hU j).2
    rw [hx, inv_one, one_smul, weight_of_le (by simpa [hj] using T.size_pos.le)] at h1
    exact lt_irrefl _ h1
  exact ⟨isOpen_apart hτ, contDiffOn_const, fun t x _ hU => by simp [h t x hU],
    fun p hp => (h p.1 p.2 hp.2 hp.1).elim⟩

/-- Each point is near a curve or away from all of them. -/
theorem mem_near_or_mem_apart (τ : ℝ → ι → ℝ) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (∃ j, (t, x) ∈ T.near τ j) ∨ (t, x) ∈ T.apart τ := by
  by_cases h : ∃ j, 2 * ‖(T.curve j).zeta (τ t) (T.chart x)‖ ^ 2 < T.size
  · obtain ⟨j, hj⟩ := h
    exact .inl ⟨j, imK_lt_of_zeta_lt hx (by
      linarith [T.size_pos, sq_nonneg ‖(T.curve j).zeta (τ t) (T.chart x)‖]), hj⟩
  · refine .inr (mem_iInter.2 fun j => ⟨norm_ne_zero_iff.1 (hx ▸ one_ne_zero), ?_⟩)
    show T.weight 4 j (τ t) (T.chart (‖x‖⁻¹ • x)) < 1
    have h1 := not_lt.1 fun h' => h ⟨j, h'⟩
    rw [hx, inv_one, one_smul, weight_of_ge (by linarith)]
    exact one_pos

/-- **The complex structures of a system of tubes** are an almost complex structure on `ℝ × S³` for
which the surface of the curves is a complex curve. -/
theorem isAlmostComplex [Fintype κ] (hτ : T.IsMotion τ) :
    IsAlmostComplex (T.surface τ) fun t => T.complex (τ t) := by
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => (τ p.1, p.2) :=
    (hτ.1.comp contDiff_fst).prodMk contDiff_snd
  refine isAlmostComplex_of_equation (fun p hp => hp.1) (fun μ ν => ?_)
    (fun t x _ => frameStructure_mul_self (det_frame_pos _ x).ne' (direction_dotProduct _ x))
    (fun t x _ => isPositive_frameStructure (det_frame_pos _ x) (direction_dotProduct _ x))
    fun t₀ x₀ hx₀ => ?_
  · have h3 := (T.contDiffOn_complex μ ν).comp h2.contDiffOn (s := {p : ℝ × ℍ[ℝ] | p.2 ≠ 0})
      fun p hp => hp
    exact h3
  · rcases T.mem_near_or_mem_apart τ t₀ hx₀ with ⟨j, hj⟩ | h
    · refine ⟨_, _, hj, isSurfaceFunctionOn_near hτ j, fun t x hx hU c => ?_⟩
      rw [surfaceDeriv_zeta hτ j hx hU.1, surfaceDeriv_zeta hτ j hx hU.1,
        zetaForm_complex hU.2.out.le]
    · refine ⟨_, _, h, isSurfaceFunctionOn_apart hτ, fun t x hx hU c => ?_⟩
      simp [surfaceDeriv, frameDeriv]

/-- **The metrics of a system of tubes** are an orbifold metric on `ℝ × S³` along the surface of the
curves. -/
theorem isOrbifoldMetricAlong [Fintype κ] (hτ : T.IsMotion τ) :
    IsOrbifoldMetricAlong (T.surface τ) fun t => T.metric (τ t) := by
  have h1 (t : ℝ) (x : ℍ[ℝ]) :
      (productGram ((T.frame (τ t) x)ᵀ * T.frame (τ t) x)).PosDef := by
    have h := PosDef.conjTranspose_mul_self (productGram (T.frame (τ t) x))
      (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by
        rw [det_productGram]
        exact isUnit_iff_ne_zero.2 (det_frame_pos _ x).ne')))
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_productGram, ← productGram_mul] at h
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => (τ p.1, p.2) :=
    (hτ.1.comp contDiff_fst).prodMk contDiff_snd
  have h3 (i k : Fin 3) : ContDiffOn ℝ ∞
      (fun p : ℝ × ℍ[ℝ] => T.frame (τ p.1) (‖p.2‖⁻¹ • p.2) i k) {p | p.2 ≠ 0} := by
    have h4 := (T.contDiffOn_frame i k).comp h2.contDiffOn (s := {p : ℝ × ℍ[ℝ] | p.2 ≠ 0})
      fun p hp => hp
    exact h4
  have h4 (μ ν : Fin 4) : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => productGram
      ((T.frame (τ p.1) (‖p.2‖⁻¹ • p.2))ᵀ * T.frame (τ p.1) (‖p.2‖⁻¹ • p.2)) μ ν)
        {p | p.2 ≠ 0} :=
    contDiffOn_productGram (contDiffOn_mul_apply (fun i k => h3 k i) h3) μ ν
  refine isOrbifoldMetricAlong_of_cone fun t₀ x₀ hx₀ => ?_
  rcases T.mem_near_or_mem_apart τ t₀ hx₀ with ⟨j, hj⟩ | h
  · refine ⟨_, _, fun t x => productGram ((T.frame (τ t) x)ᵀ * T.frame (τ t) x),
      fun t x => T.weight 8 j (τ t) (T.chart x), hj, isSurfaceFunctionOn_near hτ j,
      fun μ ν => (h4 μ ν).mono fun p hp => hp.1, ?_, fun t x hx hU => ⟨h1 t x, ?_, ?_, ?_⟩⟩
    · have h5 := (T.contDiffOn_weight (m := 8) (by norm_num) j).comp h2.contDiffOn
        (s := {p : ℝ × ℍ[ℝ] | p.2 ≠ 0}) fun p hp => hp
      exact h5.mono fun p hp => hp.1
    · exact Real.smoothTransition.nonneg _
    · intro hS
      have h5 : (T.curve j).zeta (τ t) (T.chart x) = 0 :=
        ((isSurfaceFunctionOn_near hτ j).2.2.1 t x hx hU).2 hS
      exact one_pos.trans_eq (weight_of_le (by simpa [h5] using T.size_pos.le)).symm
    · intro _
      have h5 : 2 * ‖(T.curve j).zeta (τ t) (T.chart x)‖ ^ 2 < T.size := hU.2
      have h6 : surfaceConeForm (fun t x => (T.curve j).zeta (τ t) (T.chart x)) t x =
          T.coneGram j (τ t) x := by
        ext μ ν
        simp only [surfaceConeForm, coneGram, Matrix.of_apply, surfaceDeriv_zeta hτ j hx hU.1]
      rw [metric, h6, sum_weight_smul (m := 8) (by norm_num) (fun k => T.coneGram k (τ t) x)
        (j := j) (by linarith [T.size_pos])]
  · refine ⟨_, _, fun t x => productGram ((T.frame (τ t) x)ᵀ * T.frame (τ t) x), fun _ _ => 0, h,
      isSurfaceFunctionOn_apart hτ, fun μ ν => (h4 μ ν).mono fun p hp => hp.1, contDiffOn_const,
      fun t x hx hU => ⟨h1 t x, le_rfl, fun hS => ?_, fun _ => ?_⟩⟩
    · exact (one_ne_zero (((isSurfaceFunctionOn_apart hτ).2.2.1 t x hx hU).2 hS)).elim
    · have h5 (j : κ) : T.weight 8 j (τ t) (T.chart x) = 0 := by
        have h6 : T.weight 4 j (τ t) (T.chart (‖x‖⁻¹ • x)) < 1 := (mem_iInter.1 hU j).2
        rw [hx, inv_one, one_smul] at h6
        have h7 := not_le.1 fun h' => h6.ne (weight_of_le h')
        exact weight_of_ge (by linarith)
      simp [metric, h5]

end FurtherProofs.SingularCube.TubeSystem
