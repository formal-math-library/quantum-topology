/-
A link of the 3-sphere is fibred exactly when its complement is a smooth bundle over the circle.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.AngleBundle
import Canon.Lemmas.Knot.FibredLink.Proofs.Kernel
import Canon.Lemmas.Knot.FibredLink.Rotation

/-!
# Fibred links have smooth fibrations

The definition of a fibred link asks for a topological bundle whose fibres close up to smooth
surfaces.  The bundle can be chosen smooth.

## Main results

* `Knot.Link.isFibred_iff_exists_smoothBundle`
-/

open scoped Manifold ContDiff
open Metric Set FarFloer.FibredDetection

noncomputable section

namespace Knot.Link

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ}

/-- **Fibred links have smooth fibrations.**  An oriented link of the 3-sphere is fibred exactly
when its complement is the total space of a smooth fibre bundle over the circle whose fibres are the
interiors of Seifert surfaces of the link. -/
theorem isFibred_iff_exists_smoothBundle
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.IsFibred ↔ ∃ p : ↥L.complement → Circle,
      (∀ z, ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
        (_ : IsManifold (𝓡 2) ∞ F) (e : Bundle.Trivialization F p), z ∈ e.baseSet ∧
        ContMDiffOn (𝓡 3) ((𝓡 1).prod (𝓡 2)) ∞ e e.source ∧
        ContMDiffOn ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ e.toOpenPartialHomeomorph.symm e.target) ∧
      ∀ z, IsFibred.IsOrientedSurface L (closure (Subtype.val '' (p ⁻¹' {z}))) := by
  constructor
  · intro h
    have hn := h.pos
    -- a rotation carries a point off the link to the pole
    obtain ⟨q, hq⟩ := h.exists_notMem_carrier
    obtain ⟨A, hA, -⟩ := exists_isometry_pole_forall_isotopic (q : EuclideanSpace ℝ (Fin 4))
      (by simp)
    obtain ⟨k, hk, -⟩ := (L.rotate A.symm).exists_toSphere_eq fun i t hp => hq <| by
      have h1 : A.symm (L i t) = EuclideanSpace.single 3 1 := congrArg Subtype.val hp
      rw [← (Subtype.ext (by rw [← hA, ← h1, A.apply_symm_apply]) : L i t = q)]
      exact L.apply_mem_carrier i t
    have hL : k.toSphere.rotate A = L := by rw [hk, rotate_symm_rotate]
    have hc : L.carrier =
        (Manifold.sphereDiffeomorph (n := 3) A).toHomeomorph '' k.toSphere.carrier := by
      rw [← hL]
      exact carrier_rotate _ A
    obtain ⟨u, hu⟩ := k.isPathConnected_carrier_compl.nonempty
    obtain ⟨Φ, hΦ⟩ := exists_isBindingFunction_of_fg_ker hn ⟨u, hu⟩
      (fg_ker_of_isFibred_toSphere (hk ▸ h.rotate A.symm) ⟨u, hu⟩)
    obtain ⟨p, hp, -, hS⟩ := hΦ.exists_fibration hn
    let Ψ := Manifold.sphereDiffeomorph (n := 3) A
    let c : ↥k.toSphere.complement ≃ₜ ↥L.complement := complHomeomorph Ψ.toHomeomorph hc
    have hcs : ContMDiff (𝓡 3) (𝓡 3) ∞ c :=
      Manifold.contMDiff_opens_iff.2 ((Ψ.contMDiff.of_le le_top).comp contMDiff_subtype_val)
    have hcs' : ContMDiff (𝓡 3) (𝓡 3) ∞ c.symm :=
      Manifold.contMDiff_opens_iff.2 ((Ψ.symm.contMDiff.of_le le_top).comp contMDiff_subtype_val)
    refine ⟨p ∘ c.symm, fun z => ?_, fun z => (hS z).rotate_fibre hL hc⟩
    obtain ⟨F, i₁, i₂, i₃, e, hz, he, he'⟩ := exists_contMDiff_trivialization_angle hΦ.contDiff
      hΦ.fderiv_self hΦ.eq_zero_iff hΦ.surjective hΦ.regular hp z
    exact ⟨F, i₁, i₂, i₃, e.compHomeomorph c.symm, hz, he.comp hcs'.contMDiffOn fun x hx => hx,
      hcs.comp_contMDiffOn he'⟩
  · rintro ⟨p, hp, hS⟩
    refine ⟨p, fun z => ?_, hS⟩
    obtain ⟨F, _, _, _, e, hz, -⟩ := hp z
    exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph hz).symm, hz⟩

end Knot.Link

end
