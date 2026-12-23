import Canon.Lemmas.FurtherProofs.Slope.Proofs.Montesinos

/-!
# The slope conjectures for Montesinos knots with three tangles: the part that is left

The slope conjectures for the Montesinos knots `M(e; r₁, r₂, r₃)` have a part on the highest and a
part on the lowest degrees of the coloured Jones polynomials.  The adequate diagrams give each part
for all but one value of `e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋`.  The two exceptional cases are mirror images of
each other, so what is left is a statement about the highest degrees of `M(-1; r₁, r₂, r₃)` with
`0 < rᵢ < 1`.

## Main results

* `FurtherProofs.slope_conjectures_montesinos_of_highest`: the slope conjectures for Montesinos
  knots with three tangles follow from this statement.
* `FurtherProofs.hasDegreeSurfaces_montesinos_of_ne`: they hold outside the two exceptional cases.
-/

noncomputable section

open scoped Manifold
open Diagram Filter

namespace FurtherProofs

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- If the highest degrees of the mirror image of `K` give slopes and linear terms of essential
surfaces, then so do the lowest degrees of `K`. -/
theorem exists_minQDegree_of_sphereMirror
    (h : ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K.sphereMirror →
      ∃ P : QuadraticQuasiPolynomial,
        (∀ᶠ n : ℕ in atTop,
          LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
        ∀ n : ℕ, ∃ m : ℕ, Knot.HasJonesSurface K.sphereMirror (4 * P.a n) (2 * P.b m))
    (D : PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    ∃ Q : QuadraticQuasiPolynomial,
      (∀ᶠ n : ℕ in atTop,
        LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n) ∧
      ∀ n : ℕ, ∃ m : ℕ, Knot.HasJonesSurface K (4 * Q.a n) (-(2 * Q.b m)) := by
  have hK := LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq K
  obtain ⟨P, hP, hS⟩ := h _ _
    (Knot.isDiagramOfSphere_mirror_of_sphereMirror (K := K.sphereMirror) (hK.symm ▸ hD))
  obtain ⟨π, hπ, ha, hb, hc⟩ := P.exists_period
  refine ⟨⟨fun n => -P.a n, fun n => -P.b n, fun n => -P.c n, π, hπ,
    fun n => congrArg Neg.neg (ha n), fun n => congrArg Neg.neg (hb n),
    fun n => congrArg Neg.neg (hc n)⟩, hP.mono fun n hn => ?_, fun n => ?_⟩
  · have hm : LinkPoly.coloredJones D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ n =
        LaurentPolynomial.invert (LinkPoly.coloredJones D o n) :=
      LinkPoly.coloredJonesSum_unit_T_mirror D o _ rfl n
    rw [hm, LinkPoly.maxQDegree_toRatFunc_eq] at hn
    rw [LinkPoly.minQDegree_toRatFunc_eq]
    simp only [Canon.maxQDegree, Canon.minQDegree, QuadraticQuasiPolynomial.eval,
      LaurentPolynomial.involutive_invert _] at hn ⊢
    linarith
  · obtain ⟨m, hm⟩ := hS n
    exact ⟨m, by simpa [hK, mul_neg] using hm.reflected⟩

/-- Unless `e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋` is `-1` or `-2`, the highest and the lowest degrees of the
coloured Jones polynomials of the Montesinos knot `M(e; r₁, r₂, r₃)` are realised by essential
surfaces, so that the knot satisfies the slope conjectures. -/
theorem hasDegreeSurfaces_montesinos_of_ne {e : ℤ} {r₁ r₂ r₃ : ℚ}
    (hK : Knot.IsMontesinos K e [r₁, r₂, r₃]) (h₁ : e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ ≠ -1)
    (h₂ : e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ ≠ -2) :
    Knot.HasMaxDegreeSurfaces K ∧ Knot.HasMinDegreeSurfaces K :=
  ⟨hasMaxDegreeSurfaces_of_isMontesinosLink (isMontesinosLink_of hK) (le_refl 3)
      (by simpa [← add_assoc] using h₁),
    hasMinDegreeSurfaces_of_isMontesinosLink (isMontesinosLink_of hK) (le_refl 3)
      (by simpa [← add_assoc] using h₂)⟩

/-- A Montesinos knot `M(e; r₁, r₂, r₃)` with `e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ = -1` is the Montesinos knot
of `-1` and the fractional parts of `r₁`, `r₂`, `r₃`. -/
theorem isMontesinos_fract {e : ℤ} {r₁ r₂ r₃ : ℚ} (hK : Knot.IsMontesinos K e [r₁, r₂, r₃])
    (h : e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ = -1) :
    Knot.IsMontesinos K (-1) [Int.fract r₁, Int.fract r₂, Int.fract r₃] := by
  have hden := (isMontesinosLink_of hK).2.1
  obtain ⟨h0, h1, h2⟩ := isMontesinosLink_of_invariants_eq (e' := -1)
    (r' := [Int.fract r₁, Int.fract r₂, Int.fract r₃]) (isMontesinosLink_of hK) (by simp)
    (fun x hx => by
      have hf : ∀ y : ℚ, (Int.fract y).den = y.den := fun y => by
        rw [← den_fract_add y 0, Int.cast_zero, add_zero]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rw [hf] <;> exact hden _ (by simp))
    (by
      have h' : (e : ℚ) + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ = -1 := by exact_mod_cast h
      have hf := fun y : ℚ => Int.floor_add_fract y
      simp only [List.sum_cons, List.sum_nil]
      push_cast
      linarith [hf r₁, hf r₂, hf r₃])
    (.inl (by simp [List.IsRotated.refl]))
  exact ⟨h0, fun x hx => by have := h1 x hx; omega, h2⟩

/-- **Reduction of the slope conjectures for Montesinos knots with three rational tangles.**
Suppose that for every Montesinos knot `M(-1; r₁, r₂, r₃)` with `0 < rᵢ < 1` the highest degrees of
the coloured Jones polynomials are, for large `n`, a quadratic quasi-polynomial, every slope of
which is that of an essential surface whose Euler characteristic gives a linear term.  Then the
slope conjectures hold for all Montesinos knots with three rational tangles. -/
theorem slope_conjectures_montesinos_of_highest
    (h : ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (r₁ r₂ r₃ : ℚ),
      (0 < r₁ ∧ r₁ < 1) → (0 < r₂ ∧ r₂ < 1) → (0 < r₃ ∧ r₃ < 1) →
      Knot.IsMontesinos K (-1) [r₁, r₂, r₃] →
      ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      ∃ P : QuadraticQuasiPolynomial,
        (∀ᶠ n : ℕ in atTop,
          LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
        ∀ n : ℕ, ∃ m : ℕ, Knot.HasJonesSurface K (4 * P.a n) (2 * P.b m))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (e : ℤ) (r₁ r₂ r₃ : ℚ) (hK : Knot.IsMontesinos K e [r₁, r₂, r₃]) :
    (∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
    ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
    ∃ P Q : QuadraticQuasiPolynomial,
    (∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
    (∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n) ∧
    (∀ n : ℕ,
      (∃ a b : ℤ, b ≠ 0 ∧ 4 * P.a n = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ∧
      ∃ a b : ℤ, b ≠ 0 ∧ 4 * Q.a n = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ∧
    (∀ (n : ℕ) (a b : ℤ), IsCoprime a b → 0 < b → 4 * P.a n = a / b →
      ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
        Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S a b ∧
        (∀ x : ↥S, IsEmpty
          (↥(connectedComponent x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        ∃ m : ℕ, (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
          ((Surface.numBoundaryComponents ↥S : ℚ) * b) =
            2 * P.b m) ∧
    ∀ (n : ℕ) (a b : ℤ), IsCoprime a b → 0 < b → 4 * Q.a n = a / b →
      ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
        Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S a b ∧
        (∀ x : ↥S, IsEmpty
          (↥(connectedComponent x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        ∃ m : ℕ, -(AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
          ((Surface.numBoundaryComponents ↥S : ℚ) * b) =
            2 * Q.b m := by
  -- the highest degrees of all these knots
  have hmax : ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (e : ℤ)
      (r₁ r₂ r₃ : ℚ), Knot.IsMontesinos K e [r₁, r₂, r₃] →
      ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      ∃ P : QuadraticQuasiPolynomial,
        (∀ᶠ n : ℕ in atTop,
          LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
        ∀ n : ℕ, ∃ m : ℕ, Knot.HasJonesSurface K (4 * P.a n) (2 * P.b m) := by
    intro K e r₁ r₂ r₃ hK D o hD
    by_cases hs : e + ⌊r₁⌋ + ⌊r₂⌋ + ⌊r₃⌋ = -1
    · have hden := (isMontesinosLink_of hK).2.1
      exact h K _ _ _ (fract_mem (hden _ (by simp))) (fract_mem (hden _ (by simp)))
        (fract_mem (hden _ (by simp))) (isMontesinos_fract hK hs) D o hD
    · obtain ⟨P, hP, hS⟩ := hasMaxDegreeSurfaces_of_isMontesinosLink (isMontesinosLink_of hK)
        (le_refl 3) (by simpa [← add_assoc] using hs) D o hD
      exact ⟨P, hP, fun n => ⟨n, hS n⟩⟩
  refine ⟨⟨_, hK.2.2⟩, fun D o hD => ?_⟩
  obtain ⟨P, hP, hPS⟩ := hmax K e r₁ r₂ r₃ hK D o hD
  -- the lowest degrees are the highest ones of the mirror image
  obtain ⟨h0, hden, hm⟩ := isMontesinosLink_sphereMirror (isMontesinosLink_of hK)
  obtain ⟨Q, hQ, hQS⟩ := exists_minQDegree_of_sphereMirror (hmax _ _ (-r₁) (-r₂) (-r₃)
    ⟨h0, fun x hx => by have := hden x hx; omega, hm⟩) D o hD
  refine ⟨P, Q, hP, hQ, fun n => ⟨?_, ?_⟩, fun n a b hab hb hn => ?_, fun n a b hab hb hn => ?_⟩
  · obtain ⟨m, hm⟩ := hPS n
    exact exists_isBoundarySlope_of_hasJonesSurface hm
  · obtain ⟨m, hm⟩ := hQS n
    exact exists_isBoundarySlope_of_hasJonesSurface hm
  · obtain ⟨m, hm⟩ := hPS n
    obtain ⟨T, S, h1, h2, h3, h4⟩ := exists_surface_of_hasJonesSurface hm hab hb hn
    exact ⟨T, S, h1, h2, h3, m, h4⟩
  · obtain ⟨m, hm⟩ := hQS n
    obtain ⟨T, S, h1, h2, h3, h4⟩ := exists_surface_of_hasJonesSurface hm hab hb hn
    exact ⟨T, S, h1, h2, h3, m, by rw [neg_div, h4, neg_neg]⟩

end FurtherProofs

end
