/-
The sphere cut along a parallel.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.LevelShell
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Discs
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.PolarChart
import Canon.Lemmas.SingularCohomology.One

/-!
# The sphere cut along a parallel

The sphere marked at its poles is the glueing of two such spheres: the collapse stretches the two
caps beyond and before a parallel over the sphere without one of its poles.

## Main definitions and results

* `LevelVacua.colatitude`: the colatitude of a point.
* `LevelVacua.exists_parallelGlueing`: the glueing.
-/

open scoped Manifold ContDiff Topology
open Manifold Filter BordismB BordismB.SphereTorus BordismB.MarkedSurface Set Metric Function
open FarTopology.ConformalBlocks.StandardSpheres FarTopology.ConformalBlocks.CurveGlueing
open AlgebraicTopology

noncomputable section

namespace LevelVacua

private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The derivatives of two coordinates which agree up to a change of the radius. -/
private theorem mfderiv_polar_one {f g : E₂ → Sphere2} (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f)
    (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g)
    (h : ∀ t, f (polar t 0) = g (polar (2 / Real.pi * Real.arctan (t / 2)) 0)) :
    (mfderiv (𝓡 2) (𝓡 2) f 0 (polar 1 0) : E₂) =
      Real.pi⁻¹ • (mfderiv (𝓡 2) (𝓡 2) g 0 (polar 1 0) : E₂) := by
  have key : ∀ {k : E₂ → Sphere2} {u : ℝ → ℝ} {u' : ℝ}, ContMDiff (𝓡 2) (𝓡 2) ∞ k →
      HasDerivAt u u' 0 → u 0 = 0 → (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => k (polar (u t) 0)) 0 1 : E₂) =
        u' • (mfderiv (𝓡 2) (𝓡 2) k 0 (polar 1 0) : E₂) := by
    intro k u u' hk hu h0
    have hd : HasFDerivAt (fun t => polar (u t) 0) (ContinuousLinearMap.toSpanSingleton ℝ
        (u' • polar 1 0)) (0 : ℝ) := by
      rw [show (fun t => polar (u t) 0) = fun t => u t • polar 1 0 from
        funext fun t => by rw [smul_polar, mul_one]]
      exact (hu.smul_const (polar 1 0)).hasFDerivAt
    have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓡 2) (x := (0 : ℝ))
      (f := fun t => polar (u t) 0) (g := k) (y := 0) (hk.mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt (by rw [h0]; ext i; fin_cases i <;> simp [polar]) 1
    have h2 : fderiv ℝ (fun t => polar (u t) 0) 0 1 = u' • polar 1 0 := by
      rw [hd.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [mfderiv_eq_fderiv] at h1
    exact h1.trans ((congrArg (mfderiv (𝓡 2) (𝓡 2) k 0) h2).trans (map_smul _ _ _))
  have h1 := key hf (hasDerivAt_id 0) rfl
  have h2 := key (u := fun t => 2 / Real.pi * Real.arctan (t / 2)) (u' := Real.pi⁻¹) hg ?_ (by simp)
  · rw [one_smul] at h1
    rw [← h1, ← h2]
    exact congrArg (fun k : ℝ → Sphere2 => (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k 0 1 : E₂)) (funext h)
  · refine (((hasDerivAt_id (0 : ℝ)).div_const 2).arctan.const_mul (2 / Real.pi)).congr_deriv ?_
    simp only [id, zero_div]
    field_simp
    simp

/-- A ray of the marked sphere at a pole by polar coordinates. -/
private theorem ray_eq_of_polar {f g : E₂ → Sphere2} {F : E₂ ≃ₗ[ℝ] E₂}
    (hF : ∀ v, F v = mfderiv (𝓡 2) (𝓡 2) f 0 v) (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f)
    (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g)
    (h : ∀ t, f (polar t 0) = g (polar (2 / Real.pi * Real.arctan (t / 2)) 0)) {D : E₂ ≃ₗ[ℝ] E₂}
    {a : ℝ} (ha : 0 < a) (hD : D (polar 1 0) = a • (mfderiv (𝓡 2) (𝓡 2) g 0 (polar 1 0) : E₂)) :
    Module.Ray.map D (planeRay 0) = Module.Ray.map F (planeRay 0) := by
  rw [planeRay, Module.Ray.map_apply, Module.Ray.map_apply]
  refine (ray_eq_iff _ _).2 ?_
  rw [hD, hF, mfderiv_polar_one hf hg h]
  exact ((SameRay.refl _).pos_smul_left ha).pos_smul_right (inv_pos.2 Real.pi_pos)
/-- The derivative of coordinates after a homothety. -/
private theorem mfderiv_comp_smul {A : Type} [TopologicalSpace A] [ChartedSpace E₂ A]
    {k : E₂ → A} (hk : MDifferentiableAt (𝓡 2) (𝓡 2) k 0) (a : ℝ) (v : E₂) :
    (mfderiv (𝓡 2) (𝓡 2) (k ∘ fun v => a • v) 0 v : E₂) = a • (mfderiv (𝓡 2) (𝓡 2) k 0 v : E₂) := by
  have hd : HasFDerivAt (fun w : E₂ => a • w) (a • ContinuousLinearMap.id ℝ E₂) 0 :=
    (ContinuousLinearMap.id ℝ E₂).hasFDerivAt.const_smul a
  have h := mfderiv_comp_apply_of_eq (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 2) (x := (0 : E₂))
    (f := fun w : E₂ => a • w) hk hd.differentiableAt.mdifferentiableAt (smul_zero a) v
  rw [mfderiv_eq_fderiv, hd.fderiv] at h
  exact h.trans ((mfderiv (𝓡 2) (𝓡 2) k 0).map_smul a v)

/-- The derivatives of the two discs at the poles of the cut sphere. -/
private theorem mfderiv_disc {f : E₂ → Sphere2} (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (a : ℝ) (v : E₂) :
    (mfderiv (𝓡 2) (𝓡 2) ((Sum.inl : Sphere2 → Sphere2 ⊕ Sphere2) ∘ f ∘ fun v => a • v) 0 v : E₂) =
        a • (mfderiv (𝓡 2) (𝓡 2) f 0 v : E₂) ∧
      (mfderiv (𝓡 2) (𝓡 2) ((Sum.inr : Sphere2 → Sphere2 ⊕ Sphere2) ∘ f ∘ fun v => a • v) 0 v :
        E₂) = a • (mfderiv (𝓡 2) (𝓡 2) f 0 v : E₂) := by
  have h := mfderiv_comp_smul (hf.mdifferentiableAt (x := 0) (by simp)) a v
  exact ⟨(DFunLike.congr_fun (mfderiv_inl_comp _ 0) v).trans h,
    (DFunLike.congr_fun (mfderiv_inr_comp _ 0) v).trans h⟩

/-- A map which stretches polar coordinates at a pole keeps the ray there. -/
private theorem ray_map_of_stretch {f g : E₂ → Sphere2} {F : E₂ ≃ₗ[ℝ] E₂}
    (hF : ∀ v, F v = mfderiv (𝓡 2) (𝓡 2) f 0 v) (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f)
    (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g)
    (h : ∀ t, f (polar t 0) = g (polar (2 / Real.pi * Real.arctan (t / 2)) 0))
    {p : Sphere2} (hp : g 0 = p) {k : Sphere2 → Sphere2 ⊕ Sphere2}
    (hk : MDifferentiableAt (𝓡 2) (𝓡 2) k p) {a : ℝ} (ha : 0 < a)
    (he : k ∘ g =ᶠ[𝓝 0] Sum.inl ∘ g ∘ (fun v => a • v) ∨
      k ∘ g =ᶠ[𝓝 0] Sum.inr ∘ g ∘ fun v => a • v) {D : E₂ ≃ₗ[ℝ] E₂}
    (hD : ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) k p v) :
    Module.Ray.map D (Module.Ray.map F (planeRay 0)) = Module.Ray.map F (planeRay 0) := by
  subst hp
  have h1 : ∀ v, (D (mfderiv (𝓡 2) (𝓡 2) g 0 v) : E₂) = a • (mfderiv (𝓡 2) (𝓡 2) g 0 v : E₂) :=
    fun v => by
      refine (hD _).trans ((mfderiv_comp_apply (I' := 𝓡 2) (0 : E₂) hk
        (hg.mdifferentiableAt (by simp)) v).symm.trans ?_)
      rcases he with he | he
      · exact (DFunLike.congr_fun he.mfderiv_eq v).trans (mfderiv_disc hg a v).1
      · exact (DFunLike.congr_fun he.mfderiv_eq v).trans (mfderiv_disc hg a v).2
  refine Eq.trans ?_ (ray_eq_of_polar hF hf hg h (D := F.trans D) (a := Real.pi⁻¹ * a)
    (mul_pos (inv_pos.2 Real.pi_pos) ha) ?_)
  · induction planeRay 0 using Module.Ray.ind with
    | h v hv => rfl
  · rw [LinearEquiv.trans_apply, hF, mfderiv_polar_one hf hg h, mul_smul]
    exact (D.map_smul _ _).trans (congrArg (fun u : E₂ => Real.pi⁻¹ • u) (h1 _))

section Colatitude

/-- The colatitude of a point of the sphere, divided by `π`. -/
def colatitude (x : Sphere2) : ℝ :=
  Real.arccos (height x) / Real.pi

theorem colatitude_sphPt {z : E₂} (h0 : 0 ≤ z 0) (h1 : z 0 ≤ 1) : colatitude (sphPt z) = z 0 := by
  rw [colatitude, height_sphPt, Real.arccos_cos (by positivity)
    (mul_le_of_le_one_right Real.pi_pos.le h1), mul_div_cancel_left₀ _ Real.pi_ne_zero]

theorem colatitude_polarChart {v : E₂} (hv : ‖v‖ ≤ 1) : colatitude (polarChart v) = ‖v‖ := by
  obtain ⟨θ, hθ⟩ := exists_polar_eq v
  conv_lhs => rw [hθ, polarChart_polar]
  exact colatitude_sphPt (norm_nonneg v) hv

theorem colatitude_southPolarChart {v : E₂} (hv : ‖v‖ ≤ 1) :
    colatitude (southPolarChart v) = 1 - ‖v‖ := by
  obtain ⟨θ, hθ⟩ := exists_polar_eq v
  conv_lhs => rw [hθ, southPolarChart_polar]
  exact colatitude_sphPt (sub_nonneg.2 hv) (sub_le_self _ (norm_nonneg v))

/-- Every point has spherical coordinates. -/
theorem exists_sphPt_colatitude (x : Sphere2) :
    0 ≤ colatitude x ∧ colatitude x ≤ 1 ∧ ∃ s, sphPt !₂[colatitude x, s] = x := by
  obtain ⟨z, h0, h1, rfl⟩ : ∃ z : E₂, 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ sphPt z = x := by
    by_cases hN : x = north
    · exact ⟨0, le_rfl, zero_le_one, (sphPt_of_fst_eq_zero rfl).trans hN.symm⟩
    by_cases hS : x = south
    · exact ⟨!₂[1, 0], zero_le_one, le_rfl, (sphPt_of_fst_eq_one rfl).trans hS.symm⟩
    obtain ⟨z, h0, h1, h⟩ := exists_sphPt_eq x hN hS
    exact ⟨z, h0.le, h1.le, h⟩
  rw [colatitude_sphPt h0 h1]
  exact ⟨h0, h1, z 1, congrArg sphPt (by ext i; fin_cases i <;> rfl)⟩

theorem exists_polarChart_eq (x : Sphere2) : ∃ v, ‖v‖ = colatitude x ∧ polarChart v = x := by
  obtain ⟨h0, -, s, hs⟩ := exists_sphPt_colatitude x
  exact ⟨polar (colatitude x) (2 * Real.pi * s), norm_polar h0 _,
    (polarChart_polar_two_pi !₂[colatitude x, s]).trans hs⟩

/-- Spherical coordinates by the polar chart at the south pole. -/
theorem southPolarChart_polar_two_pi (r s : ℝ) :
    southPolarChart (polar r (2 * Real.pi * s)) = sphPt !₂[1 - r, s] := by
  rw [southPolarChart_polar, mul_div_cancel_left₀ _ (by positivity)]

theorem exists_southPolarChart_eq (x : Sphere2) :
    ∃ v, ‖v‖ = 1 - colatitude x ∧ southPolarChart v = x := by
  obtain ⟨-, h1, s, hs⟩ := exists_sphPt_colatitude x
  refine ⟨polar (1 - colatitude x) (2 * Real.pi * s), norm_polar (sub_nonneg.2 h1) _, ?_⟩
  rw [southPolarChart_polar_two_pi, sub_sub_cancel, hs]

end Colatitude

/-- The coordinates of a shell round the parallel of colatitude `π c`. -/
private def parallelShell (c δ : ℝ) (x : E₂) : Sphere2 :=
  sphPt !₂[c + δ * Real.log ‖x‖, Complex.arg ⟨x 0, x 1⟩ / (2 * Real.pi)]

private theorem parallelShell_polar (c δ r θ : ℝ) :
    parallelShell c δ (polar (Real.exp r) θ) = sphPt !₂[c + δ * r, θ / (2 * Real.pi)] := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (circleExp_arg_polar_exp r θ)
  refine sphPt_eq_of_sub_eq_intCast (by simp [norm_polar (Real.exp_pos r).le]) m ?_
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hm]
  field_simp
  ring

private theorem isLocalDiffeomorphAt_parallelShell {c δ : ℝ} (hδ : δ ≠ 0) {x : E₂} (hx : x ≠ 0)
    (h0 : 0 < c + δ * Real.log ‖x‖) (h1 : c + δ * Real.log ‖x‖ < 1) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (parallelShell c δ) x := by
  obtain ⟨θ, hθ⟩ := exists_polar_eq x
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hx' : x = polar (Real.exp (Real.log ‖x‖)) θ := by rw [Real.exp_log hn, ← hθ]
  let A : ℝ × ℝ → E₂ := fun q => !₂[c + δ * q.1, q.2 / (2 * Real.pi)]
  have hA : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ A (Real.log ‖x‖, θ) := by
    let L : ℝ × ℝ →ₗ[ℝ] E₂ :=
      { toFun := fun q => !₂[δ * q.1, q.2 / (2 * Real.pi)]
        map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add, add_div]
        map_smul' := fun a q => by
          ext i
          fin_cases i
          · simp [mul_left_comm]
          · simp [mul_div_assoc] }
    have hAL : A = fun q => LinearMap.toContinuousLinearMap L q + !₂[c, 0] := by
      funext q
      ext i
      fin_cases i <;> simp [A, L, add_comm]
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun q hq => by
      have h1 : δ * q.1 = 0 := congrArg (fun w : E₂ => w 0) hq
      have h2 : q.2 / (2 * Real.pi) = 0 := congrArg (fun w : E₂ => w 1) hq
      exact Prod.ext ((mul_eq_zero.1 h1).resolve_left hδ)
        ((div_eq_zero_iff.1 h2).resolve_right (by positivity))
    have hLs : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hL
    have hd := fun q : ℝ × ℝ => (LinearMap.toContinuousLinearMap L).hasFDerivAt (x := q).add_const
      (!₂[c, 0] : E₂)
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun q => ?_) ?_
    · rw [hAL]
      exact ((LinearMap.toContinuousLinearMap L).contDiff.add contDiff_const).contMDiff q
    · rw [mfderiv_eq_fderiv, hAL, (hd _).fderiv]
      exact ⟨hL, hLs⟩
  rw [hx']
  refine isLocalDiffeomorphAt_of_comp_right (j := fun q : ℝ × ℝ => polar (Real.exp q.1) q.2)
    (w := (Real.log ‖x‖, θ)) (isLocalDiffeomorph_polar_exp _) ?_
  rw [show parallelShell c δ ∘ (fun q : ℝ × ℝ => polar (Real.exp q.1) q.2) = sphPt ∘ A from
    funext fun q => parallelShell_polar c δ q.1 q.2]
  exact hA.comp (𝓡 2) Sphere2 (isLocalDiffeomorphAt_sphPt ⟨h0, h1⟩)

section Collapse

variable {c : ℝ}

/-- The collapse of the parallel of colatitude `π c`: the two caps are stretched over spheres. -/
private def parallelCollapse (c : ℝ) (x : Sphere2) : Sphere2 ⊕ Sphere2 :=
  if colatitude x < c then Sum.inr (polarChart (c⁻¹ • invFunOn polarChart (ball 0 1) x))
  else if c < colatitude x then
    Sum.inl (southPolarChart ((1 - c)⁻¹ • invFunOn southPolarChart (ball 0 1) x))
  else Sum.inl north

private theorem parallelCollapse_polarChart (h1 : c < 1) {v : E₂} (hv : ‖v‖ < c) :
    parallelCollapse c (polarChart v) = Sum.inr (polarChart (c⁻¹ • v)) := by
  have hv1 := hv.trans h1
  rw [parallelCollapse, if_pos (by rwa [colatitude_polarChart hv1.le]),
    injOn_polarChart.leftInvOn_invFunOn (mem_ball_zero_iff.2 hv1)]

private theorem parallelCollapse_southPolarChart (h0 : 0 < c) {v : E₂} (hv : ‖v‖ < 1 - c) :
    parallelCollapse c (southPolarChart v) = Sum.inl (southPolarChart ((1 - c)⁻¹ • v)) := by
  have hv1 : ‖v‖ < 1 := by linarith
  have hc := colatitude_southPolarChart hv1.le
  rw [parallelCollapse, if_neg (by rw [hc]; linarith), if_pos (by rw [hc]; linarith),
    injOn_southPolarChart.leftInvOn_invFunOn (mem_ball_zero_iff.2 hv1)]

private theorem parallelCollapse_of_eq {x : Sphere2} (hx : colatitude x = c) :
    parallelCollapse c x = Sum.inl north := by
  rw [parallelCollapse, if_neg hx.not_lt, if_neg hx.not_gt]

/-- A homothety of the plane is a diffeomorphism which preserves the orientation. -/
private theorem homothety {a : ℝ} (ha : 0 < a) (v : E₂) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun w : E₂ => a • w) v ∧
      (Orientation.euclidean 2).PreservesAt (Orientation.euclidean 2) (fun w => a • w) v := by
  refine ⟨(ContinuousLinearEquiv.smulLeft (Units.mk0 a ha.ne')).toDiffeomorph.isLocalDiffeomorph v,
    ?_⟩
  have hd : fderiv ℝ (fun w : E₂ => a • w) v = a • ContinuousLinearMap.id ℝ E₂ :=
    ((ContinuousLinearMap.id ℝ E₂).hasFDerivAt.const_smul a).fderiv
  rw [Orientation.euclidean_preservesAt_iff_det_pos, hd, Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, ha]

/-- A map which stretches coordinates is a local diffeomorphism and preserves orientations which
the coordinates preserve. -/
private theorem stretch {A : Type} [TopologicalSpace A] [ChartedSpace E₂ A]
    [IsManifold (𝓡 2) ∞ A] {oA : Manifold.Orientation (𝓡 2) A}
    {o : Manifold.Orientation (𝓡 2) Sphere2} {f : E₂ → Sphere2} {g : E₂ → A} {k : Sphere2 → A}
    {a : ℝ} (ha : 0 < a) {v : E₂} (hv : ‖v‖ < a) (hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f v)
    (hfo : (Orientation.euclidean 2).PreservesAt o f v)
    (hg : ∀ w, ‖w‖ < 1 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g w)
    (hgo : ∀ w, ‖w‖ < 1 → (Orientation.euclidean 2).PreservesAt oA g w)
    (hk : ∀ w, ‖w‖ < a → k (f w) = g (a⁻¹ • w)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k (f v) ∧ o.PreservesAt oA k (f v) := by
  have hv' : ‖a⁻¹ • v‖ < 1 := by
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_lt_one₀ ha]
  obtain ⟨h1, h2⟩ := homothety (inv_pos.2 ha) v
  have hev : (fun w => g (a⁻¹ • w)) =ᶠ[𝓝 v] k ∘ f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv)] with w hw
      using (hk w (mem_ball_zero_iff.1 hw)).symm
  have hl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k (f v) :=
    isLocalDiffeomorphAt_of_comp_right hf (isLocalDiffeomorphAt_congr_of_eventuallyEq
      (h1.comp (𝓡 2) A (hg _ hv')) hev)
  exact ⟨hl, hfo.of_comp_right (((hgo _ hv').comp h2 ((hg _ hv').mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev)
      (hl.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))⟩

private theorem parallelCollapse_of_lt (h0 : 0 < c) (h1 : c < 1) {t : ℝ} (ht : c < t)
    (ht1 : t ≤ 1) (s : ℝ) :
    parallelCollapse c (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[(t - c) / (1 - c), s]) := by
  have hc : 1 - c ≠ 0 := (sub_pos.2 h1).ne'
  have h := parallelCollapse_southPolarChart h0 (v := polar (1 - t) (2 * Real.pi * s))
    (by rw [norm_polar (sub_nonneg.2 ht1)]; linarith)
  rw [southPolarChart_polar_two_pi, smul_polar, southPolarChart_polar_two_pi,
    sub_sub_cancel] at h
  rw [h, show 1 - (1 - c)⁻¹ * (1 - t) = (t - c) / (1 - c) by field_simp; ring]

private theorem parallelCollapse_of_gt (h1 : c < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < c) (s : ℝ) :
    parallelCollapse c (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[t / c, s]) := by
  have h := parallelCollapse_polarChart h1 (v := polar t (2 * Real.pi * s))
    (by rwa [norm_polar ht0])
  have e : ∀ r : ℝ, polarChart (polar r (2 * Real.pi * s)) = sphPt !₂[r, s] := fun r =>
    polarChart_polar_two_pi !₂[r, s]
  rw [e, smul_polar, e, ← div_eq_inv_mul] at h
  exact h

/-- The two discs at the poles. -/
private def parallelDiscs (c δ : ℝ) : Bool → E₂ → Sphere2 ⊕ Sphere2
  | true => Sum.inl ∘ polarChart ∘ fun v => (δ / (1 - c)) • v
  | false => Sum.inr ∘ southPolarChart ∘ fun v => (δ / c) • v

private theorem image_parallelShell (h0 : 0 < c) (h1 : c < 1) (δ : ℝ) :
    parallelShell c δ '' sphere 0 1 = {x | colatitude x = c} := by
  have h : ∀ θ : ℝ, parallelShell c δ (polar 1 θ) = sphPt !₂[c, θ / (2 * Real.pi)] := fun θ => by
    have h := parallelShell_polar c δ 0 θ
    rwa [Real.exp_zero, mul_zero, add_zero] at h
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_polar_eq v
    rw [mem_sphere_zero_iff_norm.1 hv] at hθ
    rw [hθ, h]
    exact colatitude_sphPt h0.le h1.le
  · rintro rfl
    obtain ⟨-, -, s, hs⟩ := exists_sphPt_colatitude x
    refine ⟨polar 1 (2 * Real.pi * s), mem_sphere_zero_iff_norm.2 (norm_polar zero_le_one _), ?_⟩
    rw [h, mul_div_cancel_left₀ _ (by positivity), hs]

private theorem isCutAlong_parallel (h0 : 0 < c) (h1 : c < 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ0 : 4 * δ ≤ c) (hδ1 : 4 * δ ≤ 1 - c) :
    IsCutAlong (sphereOrientation 2) (parallelShell c δ)
      ((sphereOrientation 2).sum (sphereOrientation 2)) (parallelDiscs c δ) 2 1
      (parallelCollapse c) := by
  have hc1 : 0 < 1 - c := sub_pos.2 h1
  have ht : 0 < δ / (1 - c) := by positivity
  have hf : 0 < δ / c := by positivity
  have hball : ∀ {a : ℝ} {v : E₂}, 0 < a → 4 * δ ≤ a → v ∈ ball (0 : E₂) 2 →
      ‖(δ / a) • v‖ < 1 := fun {a v} ha hda hv => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_one ha]
    nlinarith [mem_ball_zero_iff.1 hv]
  have hside : ∀ {x : Sphere2}, colatitude x ≠ c → (∃ v, ‖v‖ < c ∧ polarChart v = x) ∨
      ∃ v, ‖v‖ < 1 - c ∧ southPolarChart v = x := fun {x} hx => by
    rcases hx.lt_or_gt with h | h
    · obtain ⟨v, hv, hvx⟩ := exists_polarChart_eq x
      exact Or.inl ⟨v, hv ▸ h, hvx⟩
    · obtain ⟨v, hv, hvx⟩ := exists_southPolarChart_eq x
      exact Or.inr ⟨v, by linarith, hvx⟩
  have hmain : ∀ y, colatitude y ≠ c → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (parallelCollapse c) y ∧
      (sphereOrientation 2).PreservesAt ((sphereOrientation 2).sum (sphereOrientation 2))
        (parallelCollapse c) y := by
    intro y hy
    rcases hside hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact stretch h0 hv (isLocalDiffeomorphAt_polarChart (hv.trans h1))
        (preservesAt_polarChart (hv.trans h1)) (g := Sum.inr ∘ polarChart)
        (fun w hw => (isLocalDiffeomorphAt_polarChart hw).comp (𝓡 2) _ (isLocalDiffeomorphAt_inr _))
        (fun w hw => (Orientation.preservesAt_inr_comp_iff _ _ _ _ _).2 (preservesAt_polarChart hw))
        fun w hw => parallelCollapse_polarChart h1 hw
    · have hv1 : ‖v‖ < 1 := by linarith
      have h := stretch hc1 hv (isLocalDiffeomorphAt_southPolarChart hv1)
        (preservesAt_southPolarChart hv1) (g := Sum.inl ∘ southPolarChart)
        (fun w hw => (isLocalDiffeomorphAt_southPolarChart hw).comp (𝓡 2) _
          (isLocalDiffeomorphAt_inl _))
        (fun w hw => (Orientation.preservesAt_inl_comp_iff _ (-sphereOrientation 2) _ _ _).2
          (preservesAt_southPolarChart hw))
        fun w hw => parallelCollapse_southPolarChart h0 hw
      refine ⟨h.1, Orientation.preservesAt_neg_neg_iff.1 ?_⟩
      rw [Orientation.neg_sum]
      exact h.2
  have hcirc := image_parallelShell h0 h1 δ
  have htrue : parallelDiscs c δ true 0 = Sum.inl north := by
    simp [parallelDiscs, polarChart_zero]
  have hfalse : parallelDiscs c δ false 0 = Sum.inr south := by
    simp [parallelDiscs, southPolarChart_zero]
  obtain ⟨w, hw⟩ : ∃ w, Orientation.ofModel (𝓡 2) w = Orientation.euclidean 2 := ⟨_, rfl⟩
  refine ⟨two_pos, one_pos, ?_, ?_, ⟨w, fun x hx => hw ▸ ⟨?_, ?_⟩⟩, ?_, ?_,
    fun y hy => (hmain y (by rwa [hcirc] at hy)).1, fun y hy => (hmain y (by rwa [hcirc] at hy)).2,
    fun r θ hr hr1 => ?_, fun r θ hr1 hr => ?_⟩
  · rintro (_ | _) x hx
    · exact ((homothety hf x).1.comp (𝓡 2) _ (isLocalDiffeomorphAt_southPolarChart
        (hball h0 hδ0 hx))).comp (𝓡 2) _ (isLocalDiffeomorphAt_inr _)
    · exact ((homothety ht x).1.comp (𝓡 2) _ (isLocalDiffeomorphAt_polarChart
        (hball hc1 hδ1 hx))).comp (𝓡 2) _ (isLocalDiffeomorphAt_inl _)
  · rintro ⟨_ | _, x⟩ ⟨-, hx⟩ ⟨_ | _, y⟩ ⟨-, hy⟩ h
    · exact Prod.ext rfl (smul_right_injective E₂ hf.ne' (injOn_southPolarChart
        (mem_ball_zero_iff.2 (hball h0 hδ0 hx)) (mem_ball_zero_iff.2 (hball h0 hδ0 hy))
          (Sum.inr_injective h)))
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inl_ne_inr
    · exact Prod.ext rfl (smul_right_injective E₂ ht.ne' (injOn_polarChart
        (mem_ball_zero_iff.2 (hball hc1 hδ1 hx)) (mem_ball_zero_iff.2 (hball hc1 hδ1 hy))
          (Sum.inl_injective h)))
  · have h := hball hc1 hδ1 hx
    exact (Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2 ((preservesAt_polarChart h).comp
      (homothety ht x).2 ((isLocalDiffeomorphAt_polarChart h).mdifferentiableAt (by simp))
        ((homothety ht x).1.mdifferentiableAt (by simp)))
  · have h := hball h0 hδ0 hx
    rw [Orientation.neg_sum]
    exact (Orientation.preservesAt_inr_comp_iff _ _ _ _ _).2 ((preservesAt_southPolarChart h).comp
      (homothety hf x).2 ((isLocalDiffeomorphAt_southPolarChart h).mdifferentiableAt (by simp))
        ((homothety hf x).1.mdifferentiableAt (by simp)))
  · rw [hcirc]
    exact fun y hy => (parallelCollapse_of_eq hy).trans htrue.symm
  · rw [hcirc, htrue, hfalse]
    have hin : ∀ {a : ℝ} {v : E₂}, 0 < a → ‖v‖ < a → a⁻¹ • v ∈ ball (0 : E₂) 1 :=
      fun {a v} ha hv => by
        rwa [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_lt_one₀ ha]
    have hout : ∀ {a : ℝ} {v : E₂}, 0 < a → v ∈ ball (0 : E₂) 1 → ‖a • v‖ < a :=
      fun {a v} ha hv => by
        rw [norm_smul, Real.norm_of_nonneg ha.le]
        exact mul_lt_of_lt_one_right ha (mem_ball_zero_iff.1 hv)
    refine ⟨fun y hy => ?_, fun y hy z hz h => ?_, fun y hy => ?_⟩
    · rcases hside hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · rw [parallelCollapse_polarChart h1 hv]
        rintro (h | h)
        · exact Sum.inr_ne_inl h
        · exact image_polarChart.subset (mem_image_of_mem _ (hin h0 hv)) (Sum.inr_injective h)
      · rw [parallelCollapse_southPolarChart h0 hv]
        rintro (h | h)
        · exact image_southPolarChart.subset (mem_image_of_mem _ (hin hc1 hv))
            (Sum.inl_injective h)
        · exact Sum.inl_ne_inr h
    · rcases hside hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
        rcases hside hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · rw [parallelCollapse_polarChart h1 hv, parallelCollapse_polarChart h1 hu] at h
        rw [smul_right_injective E₂ (inv_ne_zero h0.ne')
          (injOn_polarChart (hin h0 hv) (hin h0 hu) (Sum.inr_injective h))]
      · rw [parallelCollapse_polarChart h1 hv, parallelCollapse_southPolarChart h0 hu] at h
        exact absurd h Sum.inr_ne_inl
      · rw [parallelCollapse_southPolarChart h0 hv, parallelCollapse_polarChart h1 hu] at h
        exact absurd h Sum.inl_ne_inr
      · rw [parallelCollapse_southPolarChart h0 hv, parallelCollapse_southPolarChart h0 hu] at h
        rw [smul_right_injective E₂ (inv_ne_zero hc1.ne')
          (injOn_southPolarChart (hin hc1 hv) (hin hc1 hu) (Sum.inl_injective h))]
    · rcases y with y | y
      · obtain ⟨v, hv, rfl⟩ := image_southPolarChart.superset
          (show y ∈ ({north}ᶜ : Set Sphere2) from fun h => hy (Or.inl (congrArg Sum.inl h)))
        have hn := hout hc1 hv
        refine ⟨southPolarChart ((1 - c) • v), fun h => ?_, ?_⟩
        · rw [mem_ofPred_eq, colatitude_southPolarChart (by linarith)] at h
          linarith
        · rw [parallelCollapse_southPolarChart h0 hn, inv_smul_smul₀ hc1.ne']
      · obtain ⟨v, hv, rfl⟩ := image_polarChart.superset
          (show y ∈ ({south}ᶜ : Set Sphere2) from fun h => hy (Or.inr (congrArg Sum.inr h)))
        have hn := hout h0 hv
        refine ⟨polarChart (c • v), fun h => ?_, ?_⟩
        · rw [mem_ofPred_eq, colatitude_polarChart (by linarith)] at h
          linarith
        · rw [parallelCollapse_polarChart h1 hn, inv_smul_smul₀ h0.ne']
  · rw [parallelShell_polar, parallelCollapse_of_lt h0 h1 (by nlinarith) (by nlinarith)]
    change _ = Sum.inl (polarChart ((δ / (1 - c)) • polar r θ))
    rw [smul_polar, polarChart_polar, add_sub_cancel_left, mul_div_right_comm]
  · rw [parallelShell_polar, parallelCollapse_of_gt h1 (by nlinarith) (by nlinarith)]
    change _ = Sum.inr (southPolarChart ((δ / c) • polar (-r) θ))
    rw [smul_polar, southPolarChart_polar, show 1 - δ / c * -r = (c + δ * r) / c by
      field_simp; ring]

private theorem abs_log_lt {r : ℝ} (h : 2⁻¹ < r) (h' : r < 2) :
    -1 < Real.log r ∧ Real.log r < 1 := by
  have h2 := Real.log_lt_log (by norm_num) h
  have h3 := Real.log_lt_log (by linarith) h'
  rw [Real.log_inv] at h2
  have h4 : Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos two_pos (by norm_num)
  constructor <;> linarith

private theorem injOn_parallelShell (h0 : 0 < c) (h1 : c < 1) {δ : ℝ} (hδ : 0 < δ) (hδ0 : 4 * δ ≤ c)
    (hδ1 : 4 * δ ≤ 1 - c) : InjOn (parallelShell c δ) {x | (2 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 2} := by
  intro x hx y hy h
  obtain ⟨θ, hθ⟩ := exists_polar_eq x
  obtain ⟨θ', hθ'⟩ := exists_polar_eq y
  have hx0 : 0 < ‖x‖ := (by norm_num : (0 : ℝ) < 2⁻¹).trans hx.1
  have hy0 : 0 < ‖y‖ := (by norm_num : (0 : ℝ) < 2⁻¹).trans hy.1
  rw [← Real.exp_log hx0] at hθ
  rw [← Real.exp_log hy0] at hθ'
  obtain ⟨h2, h3⟩ := abs_log_lt hx.1 hx.2
  obtain ⟨h4, h5⟩ := abs_log_lt hy.1 hy.2
  rw [hθ, hθ', parallelShell_polar, parallelShell_polar] at h
  obtain ⟨e, n, hn⟩ := eq_of_sphPt_eq (z := !₂[c + δ * Real.log ‖x‖, θ / (2 * Real.pi)])
    (w := !₂[c + δ * Real.log ‖y‖, θ' / (2 * Real.pi)]) (show 0 < c + δ * Real.log ‖x‖ by nlinarith)
    (show c + δ * Real.log ‖x‖ < 1 by nlinarith) (show 0 < c + δ * Real.log ‖y‖ by nlinarith)
    (show c + δ * Real.log ‖y‖ < 1 by nlinarith) h
  have e' : Real.log ‖y‖ = Real.log ‖x‖ := mul_left_cancel₀ hδ.ne' (add_left_cancel e)
  have hn' : θ' = θ + n * (2 * Real.pi) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hn
    field_simp at hn
    linarith
  rw [hθ, hθ', e', hn', polar, polar, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

end Collapse

/-- **The sphere is the glueing of two spheres along a parallel.** -/
theorem exists_parallelGlueing {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∃ (k : _) (G : (poleSphere.union poleSphere).Glueing
        (sumInl poleSphere poleSphere (northPoint 0 ∅ _))
        (sumInr poleSphere poleSphere (southPoint 0 ∅ _)) k poleSphere),
      range G.seam = {x | ∃ s, x = sphPt !₂[c, s]} ∧
      (∀ t s, c < t → t ≤ 1 →
        G.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[(t - c) / (1 - c), s])) ∧
      ∀ t s, 0 ≤ t → t < c → G.collapse (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[t / c, s]) := by
  obtain ⟨δ, hδ, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ c ∧ 4 * δ ≤ 1 - c :=
    ⟨min c (1 - c) / 4, div_pos (lt_min h0 (sub_pos.2 h1)) (by norm_num),
      by linarith [min_le_left c (1 - c)], by linarith [min_le_right c (1 - c)]⟩
  have hc : IsCutAlong poleSphere.surface.orientation (parallelShell c δ)
    (poleSphere.union poleSphere).surface.orientation (parallelDiscs c δ) 2 1
    (parallelCollapse c) := isCutAlong_parallel h0 h1 hδ hδ0 hδ1
  have hshell : ∀ x : E₂, (2 : ℝ)⁻¹ < ‖x‖ → ‖x‖ < 2 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (parallelShell c δ) x := fun x h2 h2' => by
    obtain ⟨h3, h4⟩ := abs_log_lt h2 h2'
    exact isLocalDiffeomorphAt_parallelShell hδ.ne' (norm_pos_iff.1 (by linarith)) (by nlinarith)
      (by nlinarith)
  have hcirc := image_parallelShell h0 h1 δ
  have h00 : (0 : E₂) ∈ ball (0 : E₂) 2 := mem_ball_self two_pos
  obtain ⟨i, hi⟩ : ∃ i : Bool → E₂ → (poleSphere.union poleSphere).surface.carrier,
    i = parallelDiscs c δ := ⟨_, rfl⟩
  obtain ⟨k, hkc⟩ : ∃ k : poleSphere.surface.carrier →
    (poleSphere.union poleSphere).surface.carrier, k = parallelCollapse c := ⟨_, rfl⟩
  rw [← hi, ← hkc] at hc
  have hp : i true 0 = sumInl poleSphere poleSphere (northPoint 0 ∅ _) := by
    rw [hi]
    exact congrArg Sum.inl ((congrArg polarChart (smul_zero _)).trans polarChart_zero)
  have hq : i false 0 = sumInr poleSphere poleSphere (southPoint 0 ∅ _) := by
    rw [hi]
    exact congrArg Sum.inr ((congrArg southPolarChart (smul_zero _)).trans southPolarChart_zero)
  have hpole : ∀ x : Sphere2, x ∈ poleSphere.points ↔ x = north ∨ x = south := fun x =>
    (mem_points_markedPoleSphere 0 ∅ _).trans
      ((or_iff_left (Finset.notMem_empty x)).trans mem_poles)
  have hcn : k north = Sum.inr north := by
    have h := parallelCollapse_polarChart h1 (v := 0) (by rwa [norm_zero])
    rw [smul_zero, polarChart_zero] at h
    exact hkc ▸ h
  have hcs : k south = Sum.inl south := by
    have h := parallelCollapse_southPolarChart h0 (v := 0) (by rw [norm_zero]; linarith)
    rw [smul_zero, southPolarChart_zero] at h
    exact hkc ▸ h
  have hN : ∀ t, northChart (polar t 0) =
      polarChart (polar (2 / Real.pi * Real.arctan (t / 2)) 0) := fun t => by
    rw [northChart_polar, polarChart_polar]
  have hS : ∀ t, southChart (polar t 0) =
      southPolarChart (polar (2 / Real.pi * Real.arctan (t / 2)) 0) := fun t => by
    have h := southChart_polar t 0
    rwa [neg_zero, ← southPolarChart_polar] at h
  have hk : Continuous fun y => pinchMap
      (sumInl poleSphere poleSphere (northPoint 0 ∅ _) :
        (poleSphere.union poleSphere).surface.carrier)
      (sumInr poleSphere poleSphere (southPoint 0 ∅ _)) (k y) := by
    rw [← hp, ← hq]
    exact hc.continuous_pinch fun x hx => hshell x (by rw [mem_sphere_zero_iff_norm.1 hx]; norm_num)
      (by rw [mem_sphere_zero_iff_norm.1 hx]; norm_num)
  obtain ⟨Dp, hDp⟩ : ∃ D : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (sumInl poleSphere poleSphere
      (northPoint 0 ∅ _) : (poleSphere.union poleSphere).surface.carrier),
      ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (i true) 0 v :=
    ⟨((hc.isLocalDiffeomorphAt_disc true 0 h00).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv, fun v => rfl⟩
  obtain ⟨Dq, hDq⟩ : ∃ D : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (sumInr poleSphere poleSphere
      (southPoint 0 ∅ _) : (poleSphere.union poleSphere).surface.carrier),
      ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (i false) 0 v :=
    ⟨((hc.isLocalDiffeomorphAt_disc false 0 h00).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv, fun v => rfl⟩
  have hrp : Module.Ray.map Dp (planeRay 0) =
      (poleSphere.union poleSphere).ray (sumInl poleSphere poleSphere (northPoint 0 ∅ _)) := by
    refine (ray_eq_of_polar northFrame_apply contMDiff_northChart contMDiff_polarChart hN
      (a := δ / (1 - c)) (div_pos hδ (sub_pos.2 h1)) ?_).trans (ray_northPoint 0 ∅ _).symm
    refine (hDp _).trans ?_
    subst hi
    exact (mfderiv_disc contMDiff_polarChart _ _).1
  have hrq : Module.Ray.map Dq (planeRay 0) =
      (poleSphere.union poleSphere).ray (sumInr poleSphere poleSphere (southPoint 0 ∅ _)) := by
    refine (ray_eq_of_polar southFrame_apply contMDiff_southChart contMDiff_southPolarChart hS
      (a := δ / c) (by positivity) ?_).trans (ray_southPoint 0 ∅ _).symm
    refine (hDq _).trans ?_
    subst hi
    exact (mfderiv_disc contMDiff_southPolarChart _ _).2
  have hoff : ∀ y : poleSphere.surface.carrier, y ∈ poleSphere.points →
      y ∉ parallelShell c δ '' sphere 0 1 := fun y hy hy' => by
    have hy'' : colatitude y = c := hcirc.subset hy'
    rcases (hpole y).1 hy with rfl | rfl
    · rw [← polarChart_zero, colatitude_polarChart (by simp), norm_zero] at hy''
      exact h0.ne hy''
    · rw [← southPolarChart_zero, colatitude_southPolarChart (by simp), norm_zero, sub_zero] at hy''
      exact h1.ne' hy''
  have hpts : ∀ y : poleSphere.surface.carrier, y ∈ poleSphere.points ↔
      y ∉ parallelShell c δ '' sphere 0 1 ∧
        k y ∈ (poleSphere.union poleSphere).points := fun y => by
    refine ⟨fun hy => ⟨hoff y hy, ?_⟩, fun ⟨hy, hky⟩ => ?_⟩
    · rcases (hpole y).1 hy with rfl | rfl
      · exact hcn ▸ Finset.inr_mem_disjSum.2 ((hpole north).2 (Or.inl rfl))
      · exact hcs ▸ Finset.inl_mem_disjSum.2 ((hpole south).2 (Or.inr rfl))
    · have hne := hc.bijOn_collapse.mapsTo hy
      rcases hv : k y with a | a <;> rw [hv] at hky hne
      · rcases (hpole a).1 (Finset.inl_mem_disjSum.1 hky) with rfl | rfl
        · exact absurd (Or.inl hp.symm) hne
        · have hs := (hpole south).2 (Or.inr rfl)
          exact hc.bijOn_collapse.injOn (hoff _ hs) hy (hcs.trans hv.symm) ▸ hs
      · rcases (hpole a).1 (Finset.inr_mem_disjSum.1 hky) with rfl | rfl
        · have hs := (hpole north).2 (Or.inl rfl)
          exact hc.bijOn_collapse.injOn (hoff _ hs) hy (hcn.trans hv.symm) ▸ hs
        · exact absurd (Or.inr hq.symm) hne
  have hray : ∀ (y : poleSphere.points) (x : (poleSphere.union poleSphere).points),
      k y = x → ∃ D : TangentSpace (𝓡 2) (y : poleSphere.surface.carrier) ≃ₗ[ℝ]
          TangentSpace (𝓡 2) (x : (poleSphere.union poleSphere).surface.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) k y v) ∧
          Module.Ray.map D (poleSphere.ray y) = (poleSphere.union poleSphere).ray x := by
    rintro ⟨y, hy⟩ ⟨x, hx⟩ hyx
    obtain ⟨D, hD⟩ : ∃ D : E₂ ≃ₗ[ℝ] E₂, ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) k y v :=
      ⟨((hc.isLocalDiffeomorphAt_collapse y (hoff y hy)).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv, fun v => rfl⟩
    have hd := (hc.isLocalDiffeomorphAt_collapse y (hoff y hy)).mdifferentiableAt (by simp)
    obtain rfl : k y = x := hyx
    refine ⟨D, hD, ?_⟩
    subst hkc
    rcases (hpole y).1 hy with rfl | rfl
    · have hx' : ∀ x (hx : x ∈ (poleSphere.union poleSphere).points), x = Sum.inr north →
          (poleSphere.union poleSphere).ray ⟨x, hx⟩ = Module.Ray.map northFrame (planeRay 0) := by
        rintro _ _ rfl
        exact ray_northPoint 0 ∅ _
      refine Eq.trans ?_ (hx' _ hx hcn).symm
      refine Eq.trans (congrArg (Module.Ray.map D) (ray_northPoint 0 ∅ _)) ?_
      refine ray_map_of_stretch northFrame_apply contMDiff_northChart contMDiff_polarChart hN
        polarChart_zero hd (inv_pos.2 h0) (Or.inr ?_) hD
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : E₂)) h0)] with v hv
        using parallelCollapse_polarChart h1 (mem_ball_zero_iff.1 hv)
    · have hx' : ∀ x (hx : x ∈ (poleSphere.union poleSphere).points), x = Sum.inl south →
          (poleSphere.union poleSphere).ray ⟨x, hx⟩ = Module.Ray.map southFrame (planeRay 0) := by
        rintro _ _ rfl
        exact ray_southPoint 0 ∅ _
      have h1' := sub_pos.2 h1
      refine Eq.trans ?_ (hx' _ hx hcs).symm
      refine Eq.trans (congrArg (Module.Ray.map D) (ray_southPoint 0 ∅ _)) ?_
      refine ray_map_of_stretch southFrame_apply contMDiff_southChart contMDiff_southPolarChart hS
        southPolarChart_zero hd (inv_pos.2 h1') (Or.inl ?_) hD
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : E₂)) h1')] with v hv
        using parallelCollapse_southPolarChart h0 (mem_ball_zero_iff.1 hv)
  obtain ⟨G, hGc, hGs⟩ := IsCutAlong.exists_glueing_of (S := poleSphere.union poleSphere)
    (S' := poleSphere) hc (by norm_num) (fun x => hshell x x.2.1 x.2.2)
    (injOn_parallelShell h0 h1 hδ hδ0 hδ1) hp hq hDp hrp hDq hrq hpts hray hk <| by
      have : Subsingleton (singularCohomologyB ℤ poleSphere.surface.carrier ℤ 1) :=
        subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
      exact Subsingleton.elim _ _
  refine ⟨_, G, hGs.trans (hcirc.trans ?_), fun t s h h' => ?_, fun t s h h' => ?_⟩
  · ext x
    constructor
    · rintro rfl
      obtain ⟨-, -, s, hs⟩ := exists_sphPt_colatitude x
      exact ⟨s, hs.symm⟩
    · rintro ⟨s, rfl⟩
      exact colatitude_sphPt (z := !₂[c, s]) h0.le h1.le
  · exact (congrFun (hGc.trans hkc) _).trans (parallelCollapse_of_lt h0 h1 h h' s)
  · exact (congrFun (hGc.trans hkc) _).trans (parallelCollapse_of_gt h1 h h' s)

end LevelVacua
