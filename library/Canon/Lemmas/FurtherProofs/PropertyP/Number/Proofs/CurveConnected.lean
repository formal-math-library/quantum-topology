/-
The ordinary points of the covering of the curve of genus two are connected.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveForm
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveLabel

/-!
# The ordinary points of the covering

A hyperelliptic curve has only finitely many branch points and points at infinity.  So the covering
of the curve of genus two stays connected when the points over them are removed.

## Main results

* `FloerAnalysis.Diag.Hyperelliptic.finite_compl_ordinary`
* `FurtherProofs.PropertyP.isPreconnected_preimage_ordinary`
-/

open Set
open scoped Manifold

namespace FloerAnalysis.Diag.Hyperelliptic

/-- Only finitely many points are not ordinary. -/
theorem finite_compl_ordinary (g : ℕ) : (ordinary g)ᶜ.Finite := by
  have h1 : {r : Curve g | r ∈ piece false ∧ (coords false r).2 = 0}.Finite := by
    refine Finite.of_finite_image (f := fun r => (coords false r).1)
      ((finite_range fun j => (root g j : ℂ)).subset ?_) fun r hr r' hr' h =>
        eq_of_coords_eq hr'.1 hr.1 (Prod.ext h (hr.2.trans hr'.2.symm))
    rintro _ ⟨r, hr, rfl⟩
    have h2 := (coords_spec hr.1).1
    rw [hr.2, zero_pow two_ne_zero, eq_comm] at h2
    simp only [poly, form, cond_false, neg_eq_zero, Finset.prod_eq_zero_iff, sub_eq_zero, mul_one,
      Finset.mem_univ, true_and] at h2
    exact h2.imp fun j hj => hj.symm
  have h2 : {r : Curve g | r ∈ piece true ∧ (coords true r).1 = 0}.Finite := by
    rcases eq_empty_or_nonempty {r : Curve g | r ∈ piece true ∧ (coords true r).1 = 0} with h | h
    · rw [h]
      exact finite_empty
    · obtain ⟨r, hr⟩ := h
      exact (toFinite {r, flip r}).subset fun r' hr' =>
        eq_or_eq_flip hr.1 hr'.1 (hr'.2.trans hr.2.symm)
  refine (h1.union h2).subset fun r hr => ?_
  by_cases h : r ∈ piece false
  · exact Or.inl ⟨h, not_not.1 fun h0 => hr ⟨h, h0⟩⟩
  · exact Or.inr (mem_piece_true_of_notMem h)

end FloerAnalysis.Diag.Hyperelliptic

open FloerAnalysis.Diag.Hyperelliptic

namespace FurtherProofs.PropertyP

/-- **The ordinary points of the covering** are connected. -/
theorem isPreconnected_preimage_ordinary : IsPreconnected (curveRoots.proj ⁻¹' ordinary 2) := by
  have h1 : (curveRoots.proj ⁻¹' (ordinary 2)ᶜ).Finite := by
    refine (finite_compl_ordinary 2).preimage' fun r _ => ?_
    obtain ⟨p, rfl⟩ := surjective_proj_curveRoots r
    exact (finite_range fun g : Fin 2 → ℤˣ => g • p).subset fun p' hp' =>
      RootData.proj_eq_iff.1 (mem_singleton_iff.1 hp').symm
  have h2 := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Complex.finrank_real_complex])) isOpen_univ
    isPreconnected_univ (fun p _ => BoundarylessManifold.isInteriorPoint) h1
  rwa [← compl_eq_univ_sdiff, ← preimage_compl, compl_compl] at h2

end FurtherProofs.PropertyP
