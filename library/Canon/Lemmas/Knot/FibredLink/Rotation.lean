/-
Rotations of the 3-sphere carry fibred links to fibred links.
-/
import Canon.Lemmas.Checks.FibredKnot

/-!
# Rotated fibred links

A linear isometry of `ℝ⁴` carries the oriented surfaces of a link of the 3-sphere to those of the
image of the link, and so the fibred links to fibred links.

## Main results

* `Knot.Link.IsFibred.IsOrientedSurface.rotate`: the surfaces.
* `Knot.Link.IsFibred.rotate`: the links.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Knot.Link

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Oriented surfaces under rotations.** -/
theorem IsFibred.IsOrientedSurface.rotate {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsFibred.IsOrientedSurface L F)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    IsFibred.IsOrientedSurface (L.rotate A) (Manifold.sphereDiffeomorph (n := 3) A '' F) := by
  obtain ⟨⟨g, hT⟩, hint, hedge, ν, hν, hν1, ho⟩ := h
  obtain ⟨d, hd, hdet⟩ := Checks.FibredKnot.exists_sign_det A
  have hd1 : |d| = 1 := by rcases hd with rfl | rfl <;> simp
  set Ψ := Manifold.sphereDiffeomorph (n := 3) A
  have hc : (L.rotate A).carrier = Ψ '' L.carrier := L.carrier_rotate A
  refine ⟨⟨g, hT.of_homeomorph (Ψ.toHomeomorph.image F)⟩, ?_, ?_,
    fun x => d • A (ν (A.symm x)), (A.contDiff.comp (hν.comp A.symm.contDiff)).const_smul d, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    exact (hint x ⟨hx, fun h => hx' (hc ▸ mem_image_of_mem _ h)⟩).image Ψ (by simp)
  · rw [hc]
    rintro _ ⟨x, hx, rfl⟩
    exact (hedge x hx).image Ψ (by simp)
  · rintro _ ⟨x, hx, rfl⟩
    have e : A.symm (Ψ x : EuclideanSpace ℝ (Fin 4)) = x := A.symm_apply_apply _
    obtain ⟨h1, h2⟩ := hν1 x hx
    beta_reduce
    rw [e, norm_smul, Real.norm_eq_abs, hd1, one_mul, A.norm_map, real_inner_smul_left,
      A.inner_map_eq_flip, e, h2, mul_zero]
    exact ⟨h1, rfl⟩
  · intro γ w hγ hw
    obtain ⟨h1, h2⟩ := ho (fun s => A.symm (γ s)) (A.symm w) (fun s hs => by
        obtain ⟨_, ⟨x, hx, rfl⟩, hxs⟩ := hγ s hs
        exact ⟨x, hx, by rw [← hxs]; exact (A.symm_apply_apply _).symm⟩)
      (A.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hw)
    refine ⟨by rw [real_inner_smul_left, A.inner_map_eq_flip, h1, mul_zero], fun i t hit => ?_⟩
    have hv : deriv (fun s => (L.rotate A i s : EuclideanSpace ℝ (Fin 4))) t =
        A (deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t) :=
      (A.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff_coe_sphere i).differentiable (by simp) t).hasDerivAt).deriv
    have h3 := h2 i t (by rw [hit]; exact A.symm_apply_apply _)
    have h4 := hdet (A.symm (γ 0)) (A.symm w) (ν (A.symm (γ 0)))
      (deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t)
    rw [A.apply_symm_apply, A.apply_symm_apply] at h4
    have h5 : (Matrix.of ![(γ 0).ofLp, w.ofLp, (d • A (ν (A.symm (γ 0)))).ofLp,
        (A (deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t)).ofLp]).det =
          d * (Matrix.of ![(γ 0).ofLp, w.ofLp, (A (ν (A.symm (γ 0)))).ofLp,
            (A (deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t)).ofLp]).det := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [hv, h5, h4, ← mul_assoc, show d * d = 1 by rcases hd with rfl | rfl <;> norm_num, one_mul]
    exact h3

/-- **Fibres under rotations.**  When the closure of a fibre of a map on the complement of a link is
an oriented surface of the link, so is that of the fibre of the rotated map. -/
theorem IsFibred.IsOrientedSurface.rotate_fibre
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)} (hL : L.rotate A = L')
    (hc : L'.carrier = (Manifold.sphereDiffeomorph (n := 3) A).toHomeomorph '' L.carrier)
    {p : ↥(L.carrierᶜ) → Circle} {z : Circle}
    (h : IsFibred.IsOrientedSurface L (closure (Subtype.val '' (p ⁻¹' {z})))) :
    IsFibred.IsOrientedSurface L'
      (closure (Subtype.val '' ((p ∘ (complHomeomorph _ hc).symm) ⁻¹' {z}))) := by
  subst hL
  rw [image_val_preimage_comp_complHomeomorph_symm, ← Homeomorph.image_closure]
  exact h.rotate A

/-- **Rotations carry fibred links to fibred links.** -/
theorem IsFibred.rotate (h : L.IsFibred)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) : (L.rotate A).IsFibred := by
  obtain ⟨p, hp, hS⟩ := h
  have hc : (L.rotate A).carrier =
      (Manifold.sphereDiffeomorph (n := 3) A).toHomeomorph '' L.carrier := L.carrier_rotate A
  refine ⟨p ∘ (complHomeomorph _ hc).symm, fun z => ?_, fun z => (hS z).rotate_fibre rfl hc⟩
  obtain ⟨e, hz⟩ := hp z
  let e' := e.compHomeomorph (complHomeomorph _ hc).symm
  exact ⟨e'.transFiberHomeomorph (e'.preimageSingletonHomeomorph (b := z) hz).symm, hz⟩

end Knot.Link

end
