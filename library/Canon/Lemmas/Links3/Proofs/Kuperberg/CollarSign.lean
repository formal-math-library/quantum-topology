/-
The sign of a crossing of two curves on a collared Heegaard surface.
-/
import Canon.Bridge.Proofs.Kuperberg.CollarCrossing
import Canon.Lemmas.Checks.Heegaard.CrossingFrame

/-!
# The sign of a crossing on a collared surface

Two transverse curves of an oriented surface cross with a sign, that of the frame of their
velocities.  A collar of the surface in an oriented three-manifold carries the curves to a Heegaard
surface, where they cross with a sign in the sense of Heegaard diagrams.  When the collar keeps
orientation the two signs agree.

## Main results

* `Published3.Links.CollarCode.isPositiveFrame_iff`: frames of the plane and of space.
* `Published3.Links.CollarCode.sign_eq_one_iff`: the sign of a crossing.
-/

open Set Function Module Manifold3
open scoped Manifold ContDiff Real Topology

namespace Published3.Links.CollarCode

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two vectors of a plane followed by the normal of the plane are a positive frame of space exactly
when the two vectors are a positive frame of the plane. -/
theorem isPositiveFrame_iff {o : Orientation ℝ E2 (Fin (finrank ℝ E2))}
    {o' : Orientation ℝ E3 (Fin (finrank ℝ E3))} {A : E2 × ℝ →ₗ[ℝ] E3}
    (hA : Canon.PreservesOrientation A (Canon.prodOrientation o Canon.realOrientation) o')
    (u v : E2) :
    Canon.IsPositiveFrame o'
        (![A (u, 0), A (v, 0), A (0, 1)] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
      Canon.IsPositiveFrame o (![u, v] ∘ Fin.cast finrank_euclideanSpace_fin) := by
  obtain ⟨h, hA⟩ := hA
  let w : Fin (finrank ℝ E2) → E2 := ![u, v] ∘ Fin.cast finrank_euclideanSpace_fin
  have h1 : Canon.IsPositiveFrame Canon.realOrientation fun _ => (1 : ℝ) := by
    refine (Canon.Basis.isPositiveFrame_orientation _).2 ?_
    rw [Basis.det_reindex, Basis.det_apply, Matrix.det_unique]
    simp [Basis.toMatrix_apply]
  have key := (hA (Canon.prodFrame w fun _ => (1 : ℝ))).symm
  rw [Canon.isPositiveFrame_prodOrientation_iff] at key
  refine Iff.trans (iff_of_eq (congrArg _ ?_)) (key.trans ?_)
  · funext i
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = Fin.cast finrank_euclideanSpace_fin.symm j :=
      ⟨Fin.cast finrank_euclideanSpace_fin i, rfl⟩
    have hl : ∀ k : Fin (finrank ℝ E2), Canon.prodFrame w (fun _ => (1 : ℝ))
        (Canon.prodFrameEquiv E2 ℝ (.inl k)) = (w k, 0) := fun k => by
      simp [Canon.prodFrame]
    have hr : ∀ k : Fin (finrank ℝ ℝ), Canon.prodFrame w (fun _ => (1 : ℝ))
        (Canon.prodFrameEquiv E2 ℝ (.inr k)) = (0, 1) := fun k => by
      simp [Canon.prodFrame]
    fin_cases j
    · exact (congrArg A (hl (Fin.cast finrank_euclideanSpace_fin.symm 0))).symm
    · exact (congrArg A (hl (Fin.cast finrank_euclideanSpace_fin.symm 1))).symm
    · refine (congrArg A (hr (Fin.cast (finrank_self ℝ).symm 0))).symm.trans
        (congrArg (fun k => A (Canon.prodFrame w (fun _ => (1 : ℝ)) k)) (Fin.ext ?_))
      simp [Canon.prodFrameEquiv]
  · simp [h1, h1.not_neg, w]

/-- A positive multiple of a positive frame is positive. -/
theorem isPositiveFrame_smul_iff {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (o : Orientation ℝ E ι) (w : ι → E) {k : ℝ} (hk : 0 < k) :
    Canon.IsPositiveFrame o (k • w) ↔ Canon.IsPositiveFrame o w := by
  induction o using Module.Ray.ind with | h f hf =>
  rw [Canon.isPositiveFrame_rayOfNeZero, Canon.isPositiveFrame_rayOfNeZero,
    show f (k • w) = _ from f.map_smul_univ (fun _ => k) w]
  simp [hk]

variable {T : Canon.ClosedOrientedManifold 3} {F : Canon.ClosedOrientedManifold 2}

/-- The velocity of a curve of space, read in the chart at its starting point. -/
theorem hasDerivAt_chart {f : ℝ → T.carrier} {L : ℝ →L[ℝ] E3}
    (hf : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) f 0 L) :
    HasDerivAt (fun θ => chartAt E3 (f 0) (f θ)) (L 1) 0 := by
  have h1 := hf.2
  have h2 : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 3) (0 : ℝ) f = fun θ => chartAt E3 (f 0) (f θ) := by
    funext θ
    simp [chartAt_self_eq]
  rw [h2] at h1
  simp only [mfld_simps] at h1
  have h3 : HasFDerivAt (fun θ => chartAt E3 (f 0) (f θ)) L 0 := hasFDerivWithinAt_univ.1 h1
  exact h3.hasDerivAt

variable {C : F.carrier × ℝ → T.carrier}

/-- The velocity of a curve of a collared surface in space, run once round in the time `2π`. -/
theorem hasDerivAt_curve (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    {a : Canon.SimpleClosedCurve (𝓡 2) F.carrier} {x₀ : ℝ} {α : Circle → T.carrier} {s : Circle}
    (hα : ∀ u : ℝ, α (s * Circle.exp (2 * π * u)) = C (a (x₀ + u), 0)) :
    HasDerivAt (fun θ : ℝ => chartAt E3 (α s) (α (s * Circle.exp θ)))
      ((2 * π)⁻¹ • Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (a x₀, 0) (a.velocity x₀, 0))
      0 := by
  have hf : ∀ θ : ℝ, α (s * Circle.exp θ) = C (a (x₀ + (2 * π)⁻¹ * θ), 0) := fun θ => by
    rw [← hα, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => x₀ + (2 * π)⁻¹ * θ) 0
      ((2 * π)⁻¹ • ContinuousLinearMap.id ℝ ℝ) :=
    (((hasFDerivAt_id (0 : ℝ)).const_mul (2 * π)⁻¹).const_add x₀).hasMFDerivAt
  have h2 := (a.contMDiff_toFun.mdifferentiable (by simp) (x₀ + (2 * π)⁻¹ * 0)).hasMFDerivAt
  have h3 := (hC.mdifferentiable (by simp) (a (x₀ + (2 * π)⁻¹ * 0), (0 : ℝ))).hasMFDerivAt
  let f : ℝ → F.carrier × ℝ := fun θ => (a (x₀ + (2 * π)⁻¹ * θ), (0 : ℝ))
  have h5 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f 0 _ := (h2.comp (0 : ℝ) h1).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) (0 : ℝ))
  have h4 := hasDerivAt_chart (HasMFDerivAt.comp (f := f) (0 : ℝ) h3 h5)
  have hx : x₀ + (2 * π)⁻¹ * 0 = x₀ := by rw [mul_zero, add_zero]
  have hs : α s = (C ∘ f) 0 := by
    have h := hf 0
    rwa [Circle.exp_zero, mul_one] at h
  have hl : (fun θ : ℝ => chartAt E3 (α s) (α (s * Circle.exp θ))) =
      fun θ => chartAt E3 ((C ∘ f) 0) ((C ∘ f) θ) := by
    funext θ
    rw [hs, hf]
    rfl
  rw [hl]
  refine h4.congr_deriv ?_
  rw [← map_smul]
  show Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (a (x₀ + (2 * π)⁻¹ * 0), 0)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) a (x₀ + (2 * π)⁻¹ * 0) ((2 * π)⁻¹ • (1 : ℝ)), (0 : ℝ)) = _
  rw [hx]
  exact congrArg (Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (a x₀, 0))
    (Prod.ext (map_smul _ _ _) (smul_zero (2 * π)⁻¹).symm :
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) a x₀ ((2 * π)⁻¹ • (1 : ℝ)), (0 : ℝ)) =
        (2 * π)⁻¹ • ((a.velocity x₀, (0 : ℝ)) : E2 × ℝ))

/-- **The sign of a crossing on a collared Heegaard surface.**  Two transverse curves of an oriented
surface, read through a collar which keeps orientation and enters the second handlebody in positive
time, cross with the sign `1` exactly when their velocities are a positive frame of the surface. -/
theorem sign_eq_one_iff (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    (hCo : ∀ p, Canon.PreservesOrientation
      (Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0)).toLinearMap
      (Canon.prodOrientation (F.orientation.orient p) Canon.realOrientation)
      (T.orientation.orient (C (p, 0))))
    {H₁ H₂ : Set T.carrier} (h₂ : ∀ p t, 0 ≤ t → C (p, t) ∈ H₂)
    {a b : Canon.SimpleClosedCurve (𝓡 2) F.carrier} (ht : a.IsTransverse b) {x₀ φ₀ : ℝ}
    (h₀ : a x₀ = b φ₀) {α β : Circle → T.carrier} {s t : Circle} {ε : ℤˣ}
    (hα : ∀ u : ℝ, α (s * Circle.exp (2 * π * u)) = C (a (x₀ + u), 0))
    (hβ : ∀ u : ℝ, β (t * Circle.exp (2 * π * u)) = C (b (φ₀ + u), 0))
    (h : IsHeegaardCrossing (Manifold.Orientation.ofOther T.orientation) H₁ H₂ α β s t ε) :
    ε = 1 ↔ Canon.IsPositiveFrame (F.orientation.orient (a x₀))
      (![a.velocity x₀, b.velocity φ₀] ∘ Fin.cast finrank_euclideanSpace_fin) := by
  set D := Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (a x₀, 0) with hD
  have hs : α s = C (a x₀, 0) := by simpa using hα 0
  have hst : β t = α s := by
    have h := hβ 0
    rw [mul_zero, Circle.exp_zero, mul_one, add_zero, ← h₀] at h
    rw [h, hs]
  have hda := hasDerivAt_curve hC hα
  have hdb := hasDerivAt_curve hC hβ
  rw [hst, ← h₀] at hdb
  have hDm := (hC.mdifferentiable (by simp) (a x₀, (0 : ℝ))).hasMFDerivAt
  have hdc : HasDerivAt (fun x : ℝ => chartAt E3 (α s) (C (a x₀, x))) (D (0, 1)) 0 := by
    let f : ℝ → F.carrier × ℝ := fun x => (a x₀, x)
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f 0 _ :=
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (a x₀) (0 : ℝ)).prodMk
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ))
    rw [hs]
    exact hasDerivAt_chart (HasMFDerivAt.comp (f := f) (0 : ℝ) hDm h1)
  have hDb : Surjective D := by
    have h1 := ((hC (a x₀, 0)).mfderivToContinuousLinearEquiv (by simp)).surjective
    rwa [← ContinuousLinearEquiv.coe_coe,
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hC (a x₀, 0)) (by simp)] at h1
  set u : E3 := (2 * π)⁻¹ • D (a.velocity x₀, 0) with hu
  set v : E3 := (2 * π)⁻¹ • D (b.velocity φ₀, 0) with hv
  set w : E3 := D (0, 1) with hw
  have hsp : ⊤ ≤ Submodule.span ℝ (range ![u, v, w]) := by
    rintro x -
    obtain ⟨⟨p, r⟩, rfl⟩ := hDb x
    obtain ⟨k, l, rfl⟩ := Submodule.mem_span_pair.1
      (show p ∈ Submodule.span ℝ {a.velocity x₀, b.velocity φ₀} by rw [ht x₀ φ₀ h₀]; trivial)
    have e : D (k • a.velocity x₀ + l • b.velocity φ₀, r) =
        (2 * π * k) • u + (2 * π * l) • v + r • w := by
      have e1 : ((k • a.velocity x₀ + l • b.velocity φ₀, r) : E2 × ℝ) =
          k • (a.velocity x₀, 0) + l • (b.velocity φ₀, 0) + r • (0, 1) := by
        ext <;> simp
      have hp := Real.two_pi_pos.ne'
      rw [hu, hv, hw, smul_smul, smul_smul, mul_right_comm _ k, mul_right_comm _ l,
        mul_inv_cancel₀ hp, one_mul, one_mul, ← map_smul, ← map_smul, ← map_smul, ← map_add,
        ← map_add]
      exact congrArg D e1
    rw [e]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  let B : Basis (Fin 3) ℝ E3 := basisOfTopLeSpanOfCardEqFinrank ![u, v, w] hsp (by simp)
  have hB : ⇑B = ![u, v, w] := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  have key := Checks.Heegaard.orientation_frame_eq_iff h (c := fun x => C (a x₀, x))
    (hC.contMDiff.continuous.comp (by fun_prop)).continuousAt hs.symm
    (by filter_upwards [self_mem_nhdsWithin] with x hx using h₂ _ x (le_of_lt hx))
    finrank_euclideanSpace_fin.symm B (hda.congr_deriv (congrFun hB 0).symm)
    (hdb.congr_deriv (congrFun hB 1).symm) (hdc.congr_deriv (congrFun hB 2).symm)
  refine key.symm.trans ?_
  have hf : ⇑(B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) =
      ![D ((2 * π)⁻¹ • a.velocity x₀, 0), D ((2 * π)⁻¹ • b.velocity φ₀, 0), D (0, 1)] ∘
        Fin.cast finrank_euclideanSpace_fin := by
    have hk : ∀ y : E2, D ((2 * π)⁻¹ • y, 0) = (2 * π)⁻¹ • D (y, 0) := fun y => by
      rw [← map_smul]
      exact congrArg D (Prod.ext rfl (smul_zero (2 * π)⁻¹).symm)
    funext i
    rw [Basis.reindex_apply, hB, hk, hk]
    rfl
  have hg : ![(2 * π)⁻¹ • a.velocity x₀, (2 * π)⁻¹ • b.velocity φ₀] ∘
      Fin.cast finrank_euclideanSpace_fin = (2 * π)⁻¹ • (![a.velocity x₀, b.velocity φ₀] ∘
        Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = Fin.cast finrank_euclideanSpace_fin.symm j :=
      ⟨Fin.cast finrank_euclideanSpace_fin i, rfl⟩
    fin_cases j <;> rfl
  have h1 : Canon.IsPositiveFrame (T.orientation.orient (α s))
      (![D ((2 * π)⁻¹ • a.velocity x₀, 0), D ((2 * π)⁻¹ • b.velocity φ₀, 0), D (0, 1)] ∘
        Fin.cast finrank_euclideanSpace_fin) ↔
      Canon.IsPositiveFrame (F.orientation.orient (a x₀))
        (![(2 * π)⁻¹ • a.velocity x₀, (2 * π)⁻¹ • b.velocity φ₀] ∘
          Fin.cast finrank_euclideanSpace_fin) := by
    rw [hs]
    exact isPositiveFrame_iff (hCo (a x₀)) _ _
  rw [hg, isPositiveFrame_smul_iff _ _ (by positivity), ← hf, Canon.isPositiveFrame_basis_iff] at h1
  exact eq_comm.trans h1

end Published3.Links.CollarCode
