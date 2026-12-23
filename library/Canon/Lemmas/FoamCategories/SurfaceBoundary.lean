/-
The boundary of a surface in Euclidean space is determined by its points.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.ImmersionFactor

/-!
# The boundary of an embedded surface

Two parametrisations of one set of points as an embedded compact surface in `ℝ⁴` differ by a
diffeomorphism, which carries boundary points to boundary points.  So the set of boundary points
of a surface is determined by its set of points.

## Main results

* `FoamCat.surface_boundary_eq_of_carrier_eq`: equal points give equal boundaries.
-/

open scoped Manifold ContDiff
open Lasagna

noncomputable section

namespace FoamCat

/-- Two surfaces of `ℝ⁴` with the same points have the same boundary points. -/
theorem surface_boundary_eq_of_carrier_eq {S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (h : S.carrier = S'.carrier) : S.boundary = S'.boundary := by
  obtain ⟨T, _, _, _, _, _, _, j, _, hj, hji, hjd, -, -, -, hc, hb, -, -⟩ :=
    S.exists_parametrization'
  obtain ⟨T', _, _, _, _, _, _, j', _, hj', hji', hjd', -, -, -, hc', hb', -, -⟩ :=
    S'.exists_parametrization'
  have hr : Set.range j = Set.range j' := hc.symm.trans (h.trans hc')
  choose Φ hΦ using fun s => hr.subset (Set.mem_range_self s)
  choose Ψ hΨ using fun s => hr.symm.subset (Set.mem_range_self s)
  let D : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T' :=
    { toEquiv :=
        ⟨Φ, Ψ, fun s => hji ((hΨ _).trans (hΦ s)), fun s => hji' ((hΦ _).trans (hΨ s))⟩
      contMDiff_toFun :=
        Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hj' hji' hjd' hj hΦ
      contMDiff_invFun :=
        Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hj hji hjd hj' hΨ }
  have hint : ∀ s : T, (𝓡∂ 2).IsBoundaryPoint (D s) ↔ (𝓡∂ 2).IsBoundaryPoint s := fun s => by
    have h' := Set.ext_iff.1 (D.preimage_boundary (by simp : (∞ : WithTop ℕ∞) ≠ 0)) s
    exact h'
  have hcomp : j = j' ∘ D := funext fun s => (hΦ s).symm
  rw [hb, hb', hcomp, Set.image_comp]
  refine congrArg _ (Set.ext fun t => ⟨?_, fun ht => ⟨D.symm t, (hint _).1 ?_, ?_⟩⟩)
  · rintro ⟨s, hs, rfl⟩
    exact (hint s).2 hs
  · rwa [D.apply_symm_apply]
  · exact D.apply_symm_apply t

end FoamCat

end
