/-
The inverses of a smooth family of diffeomorphisms depend smoothly on the parameter.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Inverting a smooth family of diffeomorphisms

If the diffeomorphisms `ψ u` of a finite-dimensional space depend smoothly on the real parameter
`u` and the point together, so do their inverses.

## Main results

* `Knot.contDiff_symm_family`.
-/

open scoped Manifold ContDiff Topology
open Filter

namespace Knot

/-- The inverses of a jointly smooth family of diffeomorphisms of a finite-dimensional space are
jointly smooth. -/
theorem contDiff_symm_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ψ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (h : ContDiff ℝ ∞ fun p : ℝ × E => ψ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × E => (ψ p.1).symm p.2 := by
  have hG : ContDiff ℝ ∞ fun p : ℝ × E => (p.1, ψ p.1 p.2) := contDiff_fst.prodMk h
  refine contDiff_iff_contDiffAt.2 fun ⟨u, y⟩ => ?_
  let x := (ψ u).symm y
  let D := fderiv ℝ (fun p : ℝ × E => ψ p.1 p.2) (u, x)
  have hD : HasFDerivAt (fun p : ℝ × E => ψ p.1 p.2) D (u, x) :=
    (h.differentiable (by simp) _).hasFDerivAt
  have hdiff : ∀ v, fderiv ℝ (ψ u) x v = D (0, v) := fun v =>
    DFunLike.congr_fun (hD.comp x ((hasFDerivAt_const u x).prodMk (hasFDerivAt_id x))).fderiv v
  have hleft : ∀ v, fderiv ℝ (ψ u).symm y (fderiv ℝ (ψ u) x v) = v := by
    intro v
    have h1 : HasFDerivAt (ψ u).symm (fderiv ℝ (ψ u).symm y) (ψ u x) := by
      rw [(ψ u).apply_symm_apply]
      exact ((ψ u).symm.contMDiff.contDiff.differentiable (by simp) y).hasFDerivAt
    have h2 := h1.comp x (((ψ u).contMDiff.contDiff.differentiable (by simp)) x).hasFDerivAt
    rw [show ⇑(ψ u).symm ∘ ⇑(ψ u) = id from funext (ψ u).symm_apply_apply] at h2
    exact DFunLike.congr_fun (h2.unique (hasFDerivAt_id x)) v
  let L : ℝ × E →L[ℝ] ℝ × E := (ContinuousLinearMap.fst ℝ ℝ E).prod D
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ hav
    have ha : a = 0 := congrArg Prod.fst hav
    subst ha
    have hv : fderiv ℝ (ψ u) x v = 0 := (hdiff v).trans (congrArg Prod.snd hav)
    have := hleft v
    rw [hv, map_zero] at this
    rw [← this]
    rfl
  let A : (ℝ × E) ≃L[ℝ] ℝ × E :=
    (L.toLinearMap.linearEquivOfInjective hL rfl).toContinuousLinearEquiv
  have hA : HasFDerivAt (fun p : ℝ × E => (p.1, ψ p.1 p.2)) (A : ℝ × E →L[ℝ] ℝ × E) (u, x) :=
    (hasFDerivAt_fst.prodMk hD).congr_fderiv (ContinuousLinearMap.ext fun p => rfl)
  obtain ⟨Γ, hx, -, hΓ, -, hs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_univ
    (Set.mem_univ (u, x)) hG.contDiffOn hA
  have hy : (u, y) ∈ Γ.target := by
    have := Γ.map_source hx
    rwa [hΓ, (ψ u).apply_symm_apply] at this
  have heq : (fun p : ℝ × E => (ψ p.1).symm p.2) =ᶠ[𝓝 (u, y)] fun p => (Γ.symm p).2 := by
    filter_upwards [Γ.open_target.mem_nhds hy] with p hp
    have h1 := Γ.right_inv hp
    rw [hΓ] at h1
    have h2 : ((Γ.symm p).1, ψ (Γ.symm p).1 (Γ.symm p).2) = p := h1
    conv_lhs => rw [← h2]
    exact (ψ _).symm_apply_apply _
  exact ((hs.contDiffAt (Γ.open_target.mem_nhds hy)).snd).congr_of_eventuallyEq heq

end Knot
