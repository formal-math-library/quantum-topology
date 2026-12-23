/-
The area of a sphere under the curvature form of a circle bundle is an integer.
-/
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.FlatLift

/-!
# Areas of spheres

The curvature form of a circle bundle with connection has an integral area on every sphere.  Here a
sphere is a family of closed curves, the first and the last of which are constant, and the form is
the differential of a function of the parameter of the family times that of the time.

## Main definition

* `Supplements.IsSphere`: spheres with a given area for a two-form.

## Main results

* `Supplements.IsSphere.exists_lift`: the lift of a sphere to a circle bundle with connection.
* `Supplements.IsSphere.exists_int`: the area for the curvature form is an integer.
-/

open Set Topology Filter Metric Module QuantumRep.SUn Disproofs FurtherTheory.Faithful
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PrequantumIntegrality

variable {E F P M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [MulAction Circle P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} {f : V → M} {β : V → V →L[ℝ] ℝ}

omit [MulAction Circle P] in
/-- The restriction of a lift to a line. -/
theorem IsFormLiftAt.comp_line {τ : V → P} {l : ℝ → V} {v : V} {t : ℝ}
    (hτ : IsFormLiftAt π θ f β τ (l t)) (hl : ContDiffAt ℝ ∞ l t) (hlt : HasDerivAt l v t) :
    IsFormLiftAt π θ (fun t => f (l t)) (fun t => .toSpanSingleton ℝ (β (l t) v))
      (fun t => τ (l t)) t := by
  refine ⟨hτ.contMDiffAt.comp t hl.contMDiffAt, hτ.proj_eq, ?_⟩
  refine (pullForm_comp (hτ.contMDiffAt.mdifferentiableAt (by simp)) hlt.differentiableAt).trans ?_
  rw [hτ.form_eq, hlt.hasFDerivAt.fderiv]
  ext
  simp

/-- The closed curves `f (s, ·)` form a sphere of area `a` for the two-form `Ω`: the curves for
`s = 0` and `s = 1` are constant, and the form is `dH ∧ dt` on them for a function `H` of `s` that
grows by `a`. -/
structure _root_.Supplements.IsSphere [TopologicalSpace M] [ChartedSpace E M]
    (Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ) (f : ℝ × ℝ → M) (a : ℝ) :
    Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f
  first_eq : ∀ t, f (0, t) = f (0, 0)
  last_eq : ∀ t, f (1, t) = f (1, 0)
  closed : ∀ s, f (s, 1) = f (s, 0)
  exists_height : ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ H 1 - H 0 = a ∧
    ∀ y v w, pullTwoForm Ω f y v w = deriv H y.1 * (v.1 * w.2 - v.2 * w.1)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ P]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
include h

/-- Two lifts with the same connection form over a connected open set that agree at a point are
equal. -/
theorem IsFormLiftAt.eq_of_isPreconnected (hd : finrank ℝ F = finrank ℝ E + 1) {U : Set V}
    (hU : IsPreconnected U) (hUo : IsOpen U) {τ τ' : V → P}
    (hτ : ∀ y ∈ U, IsFormLiftAt π θ f β τ y) (hτ' : ∀ y ∈ U, IsFormLiftAt π θ f β τ' y) {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : τ x = τ' x) : τ y = τ' y := by
  refine (FurtherTheory.Faithful.eq_of_isPreconnected hU (φ := fun z => τ z = τ' z)
    (fun z hz => ?_) hy hx).mpr hxy
  obtain ⟨k, hk⟩ := IsFormLiftAt.exists_smul h hd (eventually_of_mem (hUo.mem_nhds hz) hτ)
    (eventually_of_mem (hUo.mem_nhds hz) hτ')
  have h1 : ∀ w, τ w = k • τ' w → (τ w = τ' w ↔ k = 1) := fun w hw =>
    ⟨fun h2 => h.eq_one_of_smul_eq _ _ (hw.symm.trans h2), fun h2 => by rw [hw, h2, one_smul]⟩
  exact ⟨_, mem_nhdsWithin_of_mem_nhds hk, fun w hw =>
    propext ((h1 w hw).trans (h1 z hk.self_of_nhds).symm)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The rotations of a point with constant speed. -/
theorem isFormLiftAt_rotation {f : ℝ → M} {β : ℝ → ℝ →L[ℝ] ℝ} {p : P} {c t : ℝ} (hf : f t = π p)
    (hβ : β t = .toSpanSingleton ℝ c) :
    IsFormLiftAt π θ f β (fun t => Circle.exp (c * t) • p) t := by
  have ha : HasDerivAt (fun t => c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
  refine ⟨h.contMDiff_rotation.contMDiffAt.comp t ((ContDiff.contMDiff
    (contDiff_const.mul contDiff_id)).contMDiffAt.prodMk contMDiffAt_const),
    (h.proj_smul _ _).trans hf.symm, ContinuousLinearMap.ext fun v => ?_⟩
  have h1 := h.form_smul (J := 𝓘(ℝ)) ha.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (mdifferentiableAt_const (c := p)) v
  rw [mfderiv_const] at h1
  refine h1.trans ((add_eq_left.2 (map_zero _)).trans ?_)
  rw [ha.hasFDerivAt.hasMFDerivAt.mfderiv, hβ]
  rfl

/-- **The lift of a sphere** to a circle bundle with connection: over the closed curve `f (s, ·)` it
turns with constant speed, from rest at `s = 0` to the area of the sphere at `s = 1`. -/
theorem _root_.Supplements.IsSphere.exists_lift [T2Space P] (hd : finrank ℝ F = finrank ℝ E + 1)
    (hπ : Function.Surjective π)
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    {f : ℝ × ℝ → M} {a : ℝ} (hf : Supplements.IsSphere Ω f a) :
    ∃ τ : ℝ × ℝ → P, ContinuousOn τ (ball 0 2) ∧ (∀ y ∈ ball (0 : ℝ × ℝ) 2, π (τ y) = f y) ∧
      (∀ t ∈ ball (0 : ℝ) 2, τ (0, t) = τ (0, 0)) ∧ (∀ s ∈ ball (0 : ℝ) 2, τ (s, 1) = τ (s, 0)) ∧
      ∀ t ∈ ball (0 : ℝ) 2, τ (1, t) = Circle.exp (-(2 * Real.pi * a) * t) • τ (1, 0) := by
  obtain ⟨H, hH, rfl, hfH⟩ := hf.exists_height
  let g : ℝ × ℝ → ℝ := fun y => -(2 * Real.pi * (H y.1 - H 0))
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul ((hH.comp contDiff_fst).sub contDiff_const)).neg
  have hgd : ∀ y v, fderiv ℝ g y v = -(2 * Real.pi * (deriv H y.1 * v.1)) := fun y v => by
    have e := ((((hH.differentiable (by simp) y.1).hasDerivAt.comp_hasFDerivAt y
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).sub_const (H 0)).const_mul (2 * Real.pi)).neg
    rw [show fderiv ℝ g y = _ from e.fderiv]
    simp
  have hβ : ∀ y v w, fderiv ℝ (fun y => g y • ContinuousLinearMap.snd ℝ ℝ ℝ) y v w =
      fderiv ℝ g y v * w.2 := fun y v w => by
    have e := ((hg.differentiable (by simp) y).hasFDerivAt.smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderiv
    exact DFunLike.congr_fun (DFunLike.congr_fun e v) w
  obtain ⟨τ, hτ⟩ := exists_isFormLiftAt h hd hπ hΩ hf.contMDiff
    (β := fun y => g y • ContinuousLinearMap.snd ℝ ℝ ℝ) (hg.smul contDiff_const)
    (fun y v w => by
      rw [hβ, hβ, hfH, hgd, hgd]
      ring) (R := 2) two_pos
  have hb : ∀ {s t : ℝ}, s ∈ ball (0 : ℝ) 2 → t ∈ ball (0 : ℝ) 2 → (s, t) ∈ ball (0 : ℝ × ℝ) 2 :=
    fun hs ht => ball_prod_same (0 : ℝ) (0 : ℝ) 2 ▸ ⟨hs, ht⟩
  have i0 : (0 : ℝ) ∈ ball (0 : ℝ) 2 := by simp
  have i1 : (1 : ℝ) ∈ ball (0 : ℝ) 2 := by simp
  have hU := (convex_ball (0 : ℝ) 2).isPreconnected
  have hs : ∀ s t : ℝ, HasDerivAt (fun s => (s, t)) ((1 : ℝ), (0 : ℝ)) s := fun s t =>
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have ht : ∀ s t : ℝ, HasDerivAt (fun t => (s, t)) ((0 : ℝ), (1 : ℝ)) t := fun s t =>
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  -- the lifts of the constant curves
  have k1 : ∀ s ∈ ball (0 : ℝ) 2, (∀ t, f (s, t) = f (s, 0)) → ∀ t ∈ ball (0 : ℝ) 2,
      τ (s, t) = Circle.exp (g (s, 0) * t) • τ (s, 0) := fun s hs' hfs t ht' =>
    IsFormLiftAt.eq_of_isPreconnected h hd hU isOpen_ball
      (fun t ht' => (hτ (s, t) (hb hs' ht')).comp_line (by fun_prop) (ht s t))
      (fun t _ => isFormLiftAt_rotation h (p := τ (s, 0)) (c := g (s, 0))
        ((hfs t).trans (hτ (s, 0) (hb hs' i0)).proj_eq.symm) (by simp [g])) i0 ht' (by simp)
  have k0 : ∀ t ∈ ball (0 : ℝ) 2, τ (0, t) = τ (0, 0) := fun t ht' =>
    (k1 0 i0 hf.first_eq t ht').trans (by simp [g])
  -- the lifts of the two equal curves
  have k2 : ∀ t ∈ ball (0 : ℝ) 2, (∀ s, f (s, t) = f (s, 0)) → ∀ s ∈ ball (0 : ℝ) 2,
      IsFormLiftAt π θ (fun s => f (s, 0)) (fun _ => 0) (fun s => τ (s, t)) s :=
    fun t ht' hft s hs' => by
      have e := (hτ (s, t) (hb hs' ht')).comp_line (l := fun s => (s, t)) (by fun_prop) (hs s t)
      exact ⟨e.contMDiffAt, e.proj_eq.trans (hft s), e.form_eq.trans (by ext; simp)⟩
  exact ⟨τ, fun y hy => (hτ y hy).contMDiffAt.continuousAt.continuousWithinAt,
    fun y hy => (hτ y hy).proj_eq, k0, fun s hs' => IsFormLiftAt.eq_of_isPreconnected h hd hU
      isOpen_ball (k2 1 i1 hf.closed) (k2 0 i0 fun _ => rfl) i0 hs' (k0 1 i1), k1 1 i1 hf.last_eq⟩

/-- **The area of a sphere is an integer** for the curvature form of a circle bundle with
connection. -/
theorem _root_.Supplements.IsSphere.exists_int [T2Space P] (hd : finrank ℝ F = finrank ℝ E + 1)
    (hπ : Function.Surjective π)
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    {f : ℝ × ℝ → M} {a : ℝ} (hf : Supplements.IsSphere Ω f a) : ∃ m : ℤ, a = m := by
  obtain ⟨τ, -, -, -, h1, h2⟩ := hf.exists_lift h hd hπ hΩ
  have i1 : (1 : ℝ) ∈ ball (0 : ℝ) 2 := by simp
  have k := h.eq_one_of_smul_eq _ _ ((h2 1 i1).symm.trans (h1 1 i1))
  rw [← Circle.exp_zero, Circle.exp_eq_exp] at k
  obtain ⟨m, hm⟩ := k
  refine ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  push_cast
  linear_combination -hm

end FurtherNotions.PrequantumIntegrality
