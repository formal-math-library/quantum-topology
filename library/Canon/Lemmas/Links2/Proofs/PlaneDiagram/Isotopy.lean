/-
Plane isotopy of the plane diagrams of the proofs is plane isotopy of the official plane diagrams.
-/
import Canon.Diagram.PlaneIsotopy
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Knot.Cobordism.FamilyInverse
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.Basic

/-!
# Plane isotopy of diagrams

Under the bijection `Published2.Links.PlaneDiagram.equiv` the plane isotopy of oriented diagrams of
the proofs, `Canon.PlaneDiagram.IsIsotopic`, is the official one,
`Diagram.PlaneDiagram.PlaneIsotopic`.

## Main results

* `Published2.Links.PlaneDiagram.isIsotopic_toPeriodOne_iff`: for two official diagrams with the
  same number of curves.
* `Published2.Links.PlaneDiagram.isIsotopic_iff`: for any two diagrams of the proofs.
-/

noncomputable section

open scoped ContDiff Real Manifold

namespace Published2.Links.PlaneDiagram

/-- The change of parameter of a circle of period `2π` given by one of a circle of period one. -/
def reparamOfPeriodOne (h : Canon.CircleReparam) (t : ℝ) : ℝ :=
  2 * π * h.toFun ((2 * π)⁻¹ * t)

/-- A change of parameter of a circle of period one is one of the circle of period `2π`. -/
theorem isCircleReparam_reparamOfPeriodOne (h : Canon.CircleReparam) :
    Diagram.IsCircleReparam (reparamOfPeriodOne h) := by
  refine ⟨contDiff_const.mul (h.smooth.comp (contDiff_const.mul contDiff_id)), fun t => ?_,
    fun t => ?_⟩
  · rw [reparamOfPeriodOne, mul_add (2 * π)⁻¹, inv_mul_cancel₀ (by positivity), h.map_add_one,
      mul_add, mul_one, reparamOfPeriodOne]
  · have hd := (((h.differentiable _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul ((2 * π)⁻¹))).const_mul (2 * π)).deriv
    change 0 < deriv (fun t => 2 * π * (h.toFun ∘ fun t => (2 * π)⁻¹ * id t) t) t
    rw [hd]
    exact mul_pos (by positivity) (mul_pos (h.deriv_pos _) (by positivity))

/-- A change of parameter of the circle of period `2π`, read with period one. -/
def reparamToPeriodOne {φ : ℝ → ℝ} (h : Diagram.IsCircleReparam φ) : Canon.CircleReparam where
  toFun t := (2 * π)⁻¹ * φ (2 * π * t)
  smooth := contDiff_const.mul (h.1.comp (contDiff_const.mul contDiff_id))
  deriv_pos t := by
    have hd := (((h.1.differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul (2 * π))).const_mul (2 * π)⁻¹).deriv
    change 0 < deriv (fun t => (2 * π)⁻¹ * (φ ∘ fun t => 2 * π * id t) t) t
    rw [hd]
    exact mul_pos (by positivity) (mul_pos (h.2.2 _) (by positivity))
  map_add_one t := by
    rw [mul_add (2 * π), mul_one, h.2.1, mul_add, inv_mul_cancel₀ (by positivity)]

/-- The diffeomorphisms of the Euclidean plane given by an ambient isotopy of `ℝ × ℝ`. -/
def planeDiffeomorph (ψ : Canon.PlaneIsotopy) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) where
  toFun x := planeCoord.symm (ψ.toFun t (planeCoord x))
  invFun x := planeCoord.symm (ψ.invFun t (planeCoord x))
  left_inv x := by simp [ψ.left_inv, -planeCoord_apply, -planeCoord_symm_apply]
  right_inv x := by simp [ψ.right_inv, -planeCoord_apply, -planeCoord_symm_apply]
  contMDiff_toFun := (planeCoord.symm.contDiff.comp (ψ.smooth.comp
    (contDiff_const.prodMk planeCoord.contDiff))).contMDiff
  contMDiff_invFun := (planeCoord.symm.contDiff.comp (ψ.smooth_inv.comp
    (contDiff_const.prodMk planeCoord.contDiff))).contMDiff

/-- The ambient isotopy of `ℝ × ℝ` given by a smooth family of diffeomorphisms of the Euclidean
plane that starts at the identity. -/
def isotopyOfFamily (ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2))
    (h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞) : Canon.PlaneIsotopy where
  toFun t x := planeCoord (ψ t (planeCoord.symm x))
  invFun t x := planeCoord ((ψ t).symm (planeCoord.symm x))
  smooth := planeCoord.contDiff.comp (h.comp
    (contDiff_fst.prodMk (planeCoord.symm.contDiff.comp contDiff_snd)))
  smooth_inv := planeCoord.contDiff.comp ((Knot.contDiff_symm_family ψ h).comp
    (contDiff_fst.prodMk (planeCoord.symm.contDiff.comp contDiff_snd)))
  left_inv t x := by simp [-planeCoord_apply, -planeCoord_symm_apply]
  right_inv t x := by simp [-planeCoord_apply, -planeCoord_symm_apply]
  map_zero x := by simp [h0, -planeCoord_apply, -planeCoord_symm_apply]

variable {n : ℕ}

/-- **Plane isotopy of the proofs is the official plane isotopy**: two official plane diagrams with
the same number of curves are plane isotopic exactly when they are so read with period one. -/
theorem isIsotopic_toPeriodOne_iff {D D' : Diagram.PlaneDiagram n} :
    (toPeriodOne D).IsIsotopic (toPeriodOne D') ↔ D.PlaneIsotopic D' := by
  have hp : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  constructor
  · rintro ⟨e, ψ, h, H⟩
    change Fin n ≃ Fin n at e
    change Fin n → Canon.CircleReparam at h
    have key : ∀ (j : Fin n) t, (h (e.symm j)).toFun ((h (e.symm j)).symm.toFun t) = t :=
      fun j t => (h (e.symm j)).toFun_symm t
    refine ⟨e.symm, fun j => reparamOfPeriodOne (h (e.symm j)).symm,
      fun j => isCircleReparam_reparamOfPeriodOne _, ?_, fun j t => ?_⟩
    · refine ⟨inferInstance, inferInstance, planeDiffeomorph ψ, ?_, ?_, funext fun x => ?_⟩
      · exact Diagram.contMDiff_line_prod_of_contDiff (planeCoord.symm.contDiff.comp
          (ψ.smooth.comp (contDiff_fst.prodMk (planeCoord.contDiff.comp contDiff_snd))))
      · ext1 x
        change planeCoord.symm (ψ.toFun 0 (planeCoord x)) = x
        rw [ψ.map_zero, planeCoord.symm_apply_apply]
      · obtain ⟨j, t⟩ := x
        have H₁ := (H (e.symm j) ((h (e.symm j)).symm.toFun ((2 * π)⁻¹ * t))).1
        change ψ.toFun 1 (planeCoord (D (e.symm j) _)) = planeCoord (D' (e (e.symm j)) _) at H₁
        rw [key, hp, e.apply_symm_apply] at H₁
        change planeCoord.symm (ψ.toFun 1 (planeCoord (D (e.symm j)
          (2 * π * (h (e.symm j)).symm.toFun ((2 * π)⁻¹ * t))))) = D' j t
        rw [H₁, planeCoord.symm_apply_apply]
    · have H₁ := (H (e.symm j) ((h (e.symm j)).symm.toFun ((2 * π)⁻¹ * t))).2
      change D.IsOver (e.symm j) _ ↔ D'.IsOver (e (e.symm j)) _ at H₁
      rw [key, hp, e.apply_symm_apply] at H₁
      exact H₁.symm
  · rintro ⟨σ, φ, hφ, ⟨-, -, ψ, hψ, h0, h1⟩, ho⟩
    have hψ' : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2 := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hψ
      exact hψ.contDiff
    have key : ∀ (i : Fin n) t, φ (σ.symm i)
        (2 * π * (reparamToPeriodOne (hφ (σ.symm i))).symm.toFun t) = 2 * π * t := fun i t =>
      (hp _).symm.trans
        (congrArg (2 * π * ·) ((reparamToPeriodOne (hφ (σ.symm i))).toFun_symm t))
    refine ⟨σ.symm, isotopyOfFamily ψ hψ' h0, fun i => (reparamToPeriodOne (hφ (σ.symm i))).symm,
      fun (i : Fin n) t => ⟨?_, ?_⟩⟩
    · have H₁ := congrFun h1
        (σ.symm i, 2 * π * (reparamToPeriodOne (hφ (σ.symm i))).symm.toFun t)
      change ψ 1 (D (σ (σ.symm i)) (φ (σ.symm i) _)) = D' (σ.symm i) _ at H₁
      rw [σ.apply_symm_apply, key] at H₁
      change planeCoord (ψ 1 (planeCoord.symm (planeCoord (D i (2 * π * t))))) = planeCoord _
      rw [planeCoord.symm_apply_apply, H₁]
      rfl
    · have H₁ := ho (σ.symm i) (2 * π * (reparamToPeriodOne (hφ (σ.symm i))).symm.toFun t)
      change _ ↔ D.IsOver (σ (σ.symm i)) (φ (σ.symm i) _) at H₁
      rw [σ.apply_symm_apply, key] at H₁
      exact H₁.symm

/-- Two diagrams of the proofs with the same number of curves are official diagrams with one
number of curves, read with period one. -/
theorem exists_toPeriodOne_of_numComponents_eq {D D' : Canon.PlaneDiagram}
    (h : D.numComponents = D'.numComponents) :
    ∃ (n : ℕ) (E E' : Diagram.PlaneDiagram n), toPeriodOne E = D ∧ toPeriodOne E' = D' := by
  obtain ⟨⟨n, E⟩, rfl⟩ := equiv.surjective D
  obtain ⟨⟨m, E'⟩, rfl⟩ := equiv.surjective D'
  obtain rfl : n = m := h
  exact ⟨n, E, E', rfl, rfl⟩

/-- **Plane isotopy of the proofs is the official plane isotopy, for any two diagrams**: two plane
diagrams of the proofs are isotopic exactly when they are two plane isotopic official diagrams,
read with period one. -/
theorem isIsotopic_iff {D D' : Canon.PlaneDiagram} :
    D.IsIsotopic D' ↔ ∃ (n : ℕ) (E E' : Diagram.PlaneDiagram n),
      toPeriodOne E = D ∧ toPeriodOne E' = D' ∧ E.PlaneIsotopic E' := by
  constructor
  · intro h
    obtain ⟨n, E, E', rfl, rfl⟩ := exists_toPeriodOne_of_numComponents_eq
      (by simpa using Fintype.card_congr h.choose)
    exact ⟨n, E, E', rfl, rfl, isIsotopic_toPeriodOne_iff.1 h⟩
  · rintro ⟨n, E, E', rfl, rfl, h⟩
    exact isIsotopic_toPeriodOne_iff.2 h

end Published2.Links.PlaneDiagram
