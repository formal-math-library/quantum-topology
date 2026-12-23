import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Manifold.FamilyInverse

/-!
# Isotopies of the two kinds of plane diagrams

An isotopy of the plane carries the curves of one plane diagram onto those of another, in any order
but with their directions and overcrossings.  The official plane diagrams and those of period one
are isotopic at the same time.

## Main results

* `Published3.Links.PlaneDiagram.isIsotopic_toPeriodOne_iff`: the plane isotopies agree.
-/

noncomputable section

open Set Real
open scoped ContDiff Manifold
open SharedLemmasB.PlaneDiagram

namespace Published3.Links.PlaneDiagram

variable {n : ℕ} {D D' : Diagram.PlaneDiagram n}

/-- A change of parameter of period `2π`, read with period one. -/
def reparamPeriodOne (φ : ℝ → ℝ) (h : Diagram.IsCircleReparam φ) : Canon.CircleReparam where
  toFun t := φ (2 * π * t) / (2 * π)
  smooth := (h.1.comp (contDiff_const.mul contDiff_id)).div_const _
  deriv_pos t := by
    have hd : HasDerivAt (fun t => φ (2 * π * t) / (2 * π))
        (deriv φ (2 * π * t) * (2 * π) / (2 * π)) t :=
      ((h.1.differentiable (by simp) _).hasDerivAt.comp t
        (by simpa using (hasDerivAt_id t).const_mul (2 * π))).div_const _
    rw [hd.deriv, mul_div_cancel_right₀ _ (by positivity)]
    exact h.2.2 _
  map_add_one t := by
    rw [mul_add, mul_one, h.2.1, add_div, div_self (by positivity)]

/-- A change of parameter of period one, read with period `2π`. -/
theorem isCircleReparam_ofPeriodOne (h : Canon.CircleReparam) :
    Diagram.IsCircleReparam fun t => 2 * π * h.toFun (t / (2 * π)) := by
  refine ⟨contDiff_const.mul (h.smooth.comp (contDiff_id.div_const _)), fun t => ?_, fun t => ?_⟩
  · dsimp only
    rw [add_div, div_self (by positivity), h.map_add_one, mul_add, mul_one]
  · have hd : HasDerivAt (fun t => 2 * π * h.toFun (t / (2 * π)))
        (2 * π * (deriv h.toFun (t / (2 * π)) * (2 * π)⁻¹)) t := by
      refine HasDerivAt.const_mul _ (HasDerivAt.comp t (h := fun t => t / (2 * π))
        (h.differentiable _).hasDerivAt ?_)
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 * π)⁻¹
    rw [hd.deriv]
    have := h.deriv_pos (t / (2 * π))
    positivity

/-- A smooth family of diffeomorphisms of the plane from the identity, in coordinates. -/
def planeIsotopy (ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl _ _ ∞) : Canon.PlaneIsotopy where
  toFun t x := coordPair (ψ t (coordPair.symm x))
  invFun t x := coordPair ((ψ t).symm (coordPair.symm x))
  smooth := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hψ
    exact coordPair.contDiff.comp (hψ.contDiff.comp
      (contDiff_fst.prodMk (coordPair.symm.contDiff.comp contDiff_snd)))
  smooth_inv := by
    have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (ψ p.1).symm p.2 := fun p =>
      Manifold.contMDiffAt_symm_family hψ BoundarylessManifold.isInteriorPoint
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact coordPair.contDiff.comp (h.contDiff.comp
      (contDiff_fst.prodMk (coordPair.symm.contDiff.comp contDiff_snd)))
  left_inv t x := by simp
  right_inv t x := by simp
  map_zero x := by simp [h0]

/-- The stages of an isotopy in coordinates, as diffeomorphisms of the Euclidean plane. -/
def stage (ψ : Canon.PlaneIsotopy) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) where
  toFun x := coordPair.symm (ψ.toFun t (coordPair x))
  invFun x := coordPair.symm (ψ.invFun t (coordPair x))
  left_inv x := by simp [ψ.left_inv]
  right_inv x := by simp [ψ.right_inv]
  contMDiff_toFun := (coordPair.symm.contDiff.comp
    (ψ.smooth.comp (contDiff_const.prodMk coordPair.contDiff))).contMDiff
  contMDiff_invFun := (coordPair.symm.contDiff.comp
    (ψ.smooth_inv.comp (contDiff_const.prodMk coordPair.contDiff))).contMDiff

/-- **The plane isotopies agree**: two official diagrams are isotopic exactly when they are
isotopic after being read with period one. -/
theorem isIsotopic_toPeriodOne_iff :
    (toPeriodOne D).IsIsotopic (toPeriodOne D') ↔ D.PlaneIsotopic D' := by
  have hc (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t (by positivity)
  refine ⟨fun h => .symm ?_, fun h => ?_⟩
  · obtain ⟨e, ψ, h, H⟩ := h
    have H' (i : Fin n) (t : ℝ) : ψ.toFun 1 (coordPair (D i t)) =
        coordPair (D' (e i) (2 * π * (h i).toFun (t / (2 * π)))) ∧
          (D.IsOver i t ↔ D'.IsOver (e i) (2 * π * (h i).toFun (t / (2 * π)))) := by
      have h1 : ψ.toFun 1 (coordPair (D i (2 * π * (t / (2 * π))))) = _ ∧
        (D.IsOver i (2 * π * (t / (2 * π))) ↔ _) := H i (t / (2 * π))
      rwa [hc] at h1
    refine ⟨e, fun i t => 2 * π * (h i).toFun (t / (2 * π)),
      fun i => isCircleReparam_ofPeriodOne (h i), ?_, fun i t => (H' i t).2⟩
    refine Knot.SmoothAmbientIsotopic.of_family (stage ψ.symm) ?_ ?_ ?_
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (coordPair.symm.contDiff.comp (ψ.smooth_inv.comp
        (contDiff_fst.prodMk (coordPair.contDiff.comp contDiff_snd)))).contMDiff
    · ext1 x
      exact (congrArg coordPair.symm (ψ.symm.map_zero _)).trans (coordPair.symm_apply_apply x)
    · funext x
      have h1 := congrArg (ψ.invFun 1) (H' x.1 x.2).1
      rw [ψ.left_inv] at h1
      exact (congrArg coordPair.symm h1.symm).trans (coordPair.symm_apply_apply _)
  · obtain ⟨σ, φ, hφ, ⟨-, -, ψ, hψ, h0, h1⟩, ho⟩ := h.symm
    refine ⟨σ, (planeIsotopy ψ hψ h0).symm, fun i => reparamPeriodOne (φ i) (hφ i),
      fun i t => ⟨?_, ?_⟩⟩
    · have h2 : ψ 1 (D' (σ i) (φ i (2 * π * t))) = D i (2 * π * t) :=
        congrFun h1 (i, 2 * π * t)
      change coordPair ((ψ 1).symm (coordPair.symm (coordPair (D i (2 * π * t))))) =
        coordPair (D' (σ i) (2 * π * (φ i (2 * π * t) / (2 * π))))
      rw [hc, ← h2, coordPair.symm_apply_apply, Diffeomorph.symm_apply_apply]
    · change D.IsOver i (2 * π * t) ↔ D'.IsOver (σ i) (2 * π * (φ i (2 * π * t) / (2 * π)))
      rw [hc]
      exact ho i (2 * π * t)

end Published3.Links.PlaneDiagram
