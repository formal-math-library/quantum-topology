/-
Parallels of tubes and reversed links.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.TubeFlip

/-!
# Parallels of tubes and reversed links

* `Knot.Clasp.eq_or_of_cos_eq_of_sin_two_mul_eq`: if `cos s = cos t` and `sin 2s = sin 2t`, then `s`
  and `t` differ by a multiple of `2π`, or both cosines vanish and the sines are opposite.
* `Knot.Tube.parallelHomology_eq_one_iff`: the class of the parallel of a tube is trivial exactly
  when a loop that runs once along the parallel `s ↦ T i (2π s, 1)`, in a set written in any way as
  the complement of the component, is trivial in the abelianised fundamental group.
* `Knot.Tube.range_reverse`: the components of the reversed link have the same images.
* `Knot.Tube.isZeroFramed_rev_iff`: the tube `(t, w) ↦ T (-t, conj w)` of the reversed link has the
  parallel of `T` run backwards, so it is zero-framed exactly when the tube is.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Knot

namespace Clasp

/-- If `cos s = cos t` and `sin 2s = sin 2t`, then `s` and `t` differ by a multiple of `2π`, or
both cosines vanish and the sines are opposite. -/
theorem eq_or_of_cos_eq_of_sin_two_mul_eq {s t : ℝ} (hc : cos s = cos t)
    (hs : sin (2 * s) = sin (2 * t)) :
    (∃ k : ℤ, s - t = k * (2 * π)) ∨ (cos t = 0 ∧ sin s = -sin t) := by
  rw [sin_two_mul, sin_two_mul, hc] at hs
  have h : cos t * (sin s - sin t) = 0 := by linarith
  rcases mul_eq_zero.1 h with h0 | h0
  · have h1 : sin s ^ 2 = sin t ^ 2 := by
      have e1 := sin_sq_add_cos_sq s
      have e2 := sin_sq_add_cos_sq t
      rw [hc] at e1
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact Or.inl (exists_int_sub_eq_of_cos_eq_of_sin_eq hc h2)
    · exact Or.inr ⟨h0, h2⟩
  · exact Or.inl (exists_int_sub_eq_of_cos_eq_of_sin_eq hc (sub_eq_zero.1 h0))

end Clasp

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-! ### The symmetries of the solid torus and the framing -/

/-- The class of the parallel of a tube is trivial exactly when a loop that runs once along the
parallel `s ↦ T i (2π s, 1)`, in a set written in any way as the complement of the component, is
trivial in the abelianised fundamental group. -/
theorem parallelHomology_eq_one_iff (T : Tube L) (i : Fin n) {S : Set M}
    (hS : S = (Set.range (L i))ᶜ) {y : S} (γ : Path y y)
    (hγ : ∀ s : unitInterval, (γ s : M) = T i (2 * π * s, 1)) :
    T.parallelHomology i = 1 ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  subst hS
  obtain rfl : y = T.framingBase i := by
    apply Subtype.ext
    have h := hγ 0
    rw [γ.source] at h
    simpa [framingBase] using h
  have e : γ = T.parallelLoop i := by
    ext s
    exact hγ s
  rw [e]
  rfl

/-- The components of the reversed link have the same images. -/
theorem range_reverse (K : Link (𝓡 3) M n) (i : Fin n) :
    Set.range (K.reverse i) = Set.range (K i) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by rw [Link.reverse_apply, neg_neg]⟩

/-- The tube `(t, w) ↦ T (-t, conj w)` of the reversed link has the parallel of `T` run backwards,
so it is zero-framed exactly when the tube is. -/
theorem isZeroFramed_rev_iff (T : Tube L) : T.rev.IsZeroFramed ↔ T.IsZeroFramed := by
  refine forall_congr' fun i => ?_
  have hS : (Set.range (L i))ᶜ = (Set.range (L.reverse i))ᶜ := by rw [range_reverse]
  rw [T.rev.parallelHomology_eq_one_iff i hS (T.parallelLoop i).symm fun s => ?_]
  · rw [Path.Homotopic.Quotient.mk_symm]
    show Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)))⁻¹ = 1 ↔
      T.parallelHomology i = 1
    rw [map_inv, inv_eq_one]
    rfl
  · show T i (2 * π * ((unitInterval.symm s : unitInterval) : ℝ), 1) =
      T i (-(2 * π * s), (starRingEnd ℂ) 1)
    rw [map_one, unitInterval.coe_symm_eq, ← T.periodic i (-(2 * π * s))]
    congr 2
    ring

end Tube

end Knot
