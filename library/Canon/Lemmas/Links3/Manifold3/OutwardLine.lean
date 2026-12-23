/-
Vector fields that run straight out of the ends are outward.
-/
import Canon.Lemmas.Links3.Manifold3.EndLine
import Canon.Published3.Manifold3.OutwardField

/-!
# Vector fields that run straight out of the ends

## Main result

* `Published3.TorusEndedManifold.isOutwardField_of_eq_line`: a vector field without zeros that
  follows the lines of the ends near infinity is outward.
-/

open scoped Manifold ContDiff

namespace Published3.TorusEndedManifold

universe u v

/-- A vector field without zeros that follows the lines of the ends near infinity is outward. -/
theorem isOutwardField_of_eq_line {ι : Type v} {M : TorusEndedManifold.{u} ι}
    {v : ∀ x : M.carrier, TangentSpace (𝓡 3) x}
    (h : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier))
    (h0 : ∀ x, v x ≠ 0) (h1 : ∃ c : ℝ, ∀ i p, c ≤ p.2 → v (M.torusEnd i p) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => M.torusEnd i (p.1, t)) p.2 (1 : ℝ)) : M.IsOutwardField v :=
  ⟨h, h0, h1.elim fun c hc => (Filter.eventually_ge_atTop c).mono fun t ht i q =>
    ⟨up (q, t), one_pos, ((hc i (q, t) ht).trans (M.mfderiv_line i (q, t))).symm⟩⟩

end Published3.TorusEndedManifold
