/-
Tubes with the same exterior, composed.
-/
import Canon.Lemmas.Kirby.BraidExterior.Diffeomorph

/-!
# Having the same exterior is transitive

The twists add along the bijection of the components and the diffeomorphisms of the sphere
compose.

* `Knot.Tube.SameExterior.trans`: the composite.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n m p : ℕ} {L : Link (𝓡 3) S3 n} {L' : Link (𝓡 3) S3 m} {L'' : Link (𝓡 3) S3 p}
  {T : Tube L} {T' : Tube L'} {T'' : Tube L''}

/-- **Having the same exterior is transitive.** -/
theorem SameExterior.trans (h : T.SameExterior T') (h' : T'.SameExterior T'') :
    T.SameExterior T'' := by
  obtain ⟨e, k, Φ, hΦo, hΦ⟩ := h
  obtain ⟨e', k', Φ', hΦo', hΦ'⟩ := h'
  refine ⟨e'.trans e, fun x => k x + k' (e.symm x), Φ.trans Φ',
    hΦo'.comp hΦo (Φ'.mdifferentiable (by simp)) (Φ.mdifferentiable (by simp)), fun i t w hw => ?_⟩
  have hw' : ‖Complex.exp (k' (e' i) * (t : ℂ) * Complex.I) * w‖ ≤ 1 := by
    rwa [norm_mul, show (k' (e' i) : ℂ) * (t : ℂ) = ((k' (e' i) * t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← hΦ' i t w hw, twist_apply T', ← hΦ _ t _ hw', twist_apply, twist_apply, ← mul_assoc,
    ← Complex.exp_add]
  show Φ' (Φ (T (e (e' i)) _)) = _
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Int.cast_add]
  ring_nf

end Knot.Tube

end
