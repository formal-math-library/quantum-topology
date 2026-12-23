/-
A frame along a knot is carried along an isotopy of the knot.
-/
import Canon.Lemmas.Knot.RingKnot.Tube
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Frames carried along an isotopy

An isotopy of knots of `ℝ³` is followed by diffeomorphisms of positive determinant, whose
differentials carry a positive frame along the first knot to positive frames along the others.

## Main results

* `Knot.inner_cross_map`: a linear map multiplies triple products by its determinant.
* `Knot.Link.IsotopicB.exists_frame_family`: the family of knots and positive frames.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Knot

/-- A linear map multiplies triple products by its determinant. -/
theorem inner_cross_map (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (x y z : EuclideanSpace ℝ (Fin 3)) :
    ⟪A x, cross (A y) (A z)⟫_ℝ = A.det * ⟪x, cross y z⟫_ℝ := by
  set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hB
  have h : ∀ a b c : EuclideanSpace ℝ (Fin 3), ⟪a, cross b c⟫_ℝ = B.det ![a, b, c] := by
    intro a b c
    simp [hB, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply,
      inner_eq_three, cross]
    ring
  rw [h, h, show ![A x, A y, A z] = (A : _ →ₗ[ℝ] _) ∘ ![x, y, z] from by
    funext i; fin_cases i <;> rfl, Module.Basis.det_comp]

namespace Link

/-- **A positive frame along a knot is carried along an isotopy** to a family of positive frames
along a family of knots that ends at the second knot. -/
theorem IsotopicB.exists_frame_family
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') {e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂) (h₁p : Function.Periodic e₁ (2 * Real.pi))
    (h₂p : Function.Periodic e₂ (2 * Real.pi))
    (hd : ∀ t, 0 < ⟪deriv (K 0) t, cross (e₁ t) (e₂ t)⟫_ℝ) :
    ∃ C E₁ E₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => C p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => E₁ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => E₂ p.1 p.2) ∧
      (∀ u, Function.Periodic (C u) (2 * Real.pi)) ∧
      (∀ u, Function.Periodic (E₁ u) (2 * Real.pi)) ∧
      (∀ u, Function.Periodic (E₂ u) (2 * Real.pi)) ∧
      (∀ u s t, C u s = C u t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ u s, 0 < ⟪deriv (C u) s, cross (E₁ u s) (E₂ u s)⟫_ℝ) ∧
      C 0 = K 0 ∧ E₁ 0 = e₁ ∧ E₂ 0 = e₂ ∧ C 1 = K' 0 := by
  obtain ⟨ψ, hψm, hψ0, hψ1, -⟩ := h.exists_diffeomorph_family
  have hψ := contMDiff_prod_self_iff_contDiff.1 hψm
  have hK : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hsm : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ (ψ p.1) (K 0 p.2) (f p.2) := fun {f} hf => by
    have e : (fun p : ℝ × ℝ => fderiv ℝ (ψ p.1) (K 0 p.2) (f p.2)) = fun p =>
        fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ψ q.1 q.2) (p.1, K 0 p.2) (0, f p.2) := by
      funext p
      rw [SmoothPerturbation.fderiv_comp_prodMk hψ p.1 (K 0 p.2)]
      rfl
    rw [e]
    exact ((hψ.fderiv_right (m := ∞) le_rfl).comp
      (contDiff_fst.prodMk (hK.comp contDiff_snd))).clm_apply
      (contDiff_const.prodMk (hf.comp contDiff_snd))
  refine ⟨fun u t => ψ u (K 0 t), fun u t => fderiv ℝ (ψ u) (K 0 t) (e₁ t),
    fun u t => fderiv ℝ (ψ u) (K 0 t) (e₂ t),
    hψ.comp (contDiff_fst.prodMk (hK.comp contDiff_snd)), hsm h₁, hsm h₂,
    fun u t => by simp only [K.periodic 0 t], fun u t => by simp only [K.periodic 0 t, h₁p t],
    fun u t => by simp only [K.periodic 0 t, h₂p t],
    fun u s t hst => (K.injective ((ψ u).injective hst)).2, fun u s => ?_, ?_, ?_, ?_, ?_⟩
  · have hu : ContDiff ℝ ∞ (ψ u) := contMDiff_iff_contDiff.1 (ψ u).contMDiff
    have hcomp : deriv (fun t => ψ u (K 0 t)) s = fderiv ℝ (ψ u) (K 0 s) (deriv (K 0) s) :=
      ((hu.differentiable hne _).hasFDerivAt.comp_hasDerivAt s
        (hK.differentiable hne s).hasDerivAt).deriv
    rw [hcomp, inner_cross_map]
    exact mul_pos (SmoothPerturbation.det_fderiv_pos_of_family hψ hψ0 u _) (hd s)
  all_goals funext t
  · simp [hψ0]
  · simp [hψ0, show ⇑(Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞) = id from rfl]
  · simp [hψ0, show ⇑(Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞) = id from rfl]
  · exact hψ1 0 t

end Link

end Knot

end
