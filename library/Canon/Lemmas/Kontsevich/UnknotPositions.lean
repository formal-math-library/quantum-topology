/-
Three positions of the unknot and the Kontsevich integral: the circle of the horizontal plane
and the knots drawn along the curve of the hump.
-/
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.HumpCurve
import Canon.Knot.Standard

/-!
# Positions of the unknot

The term of degree `m ≥ 1` of the Kontsevich integral is an integral over `m` regular levels of
the link, heights strictly between its lowest and its highest point. A link that lies in a
horizontal plane has no regular level, so its Kontsevich integral is the series `1`: there is
nothing to integrate. The circle of the horizontal plane is such a knot; it is not a Morse knot
(`Knot.not_isMorse_unknot`), and the number of its critical points is read as zero.

A knot drawn along the curve of the hump is a Morse knot, and it is isotopic to the circle of the
horizontal plane. These facts are stated for any knot with that curve, so that they apply to
every copy of the hump.

## Main results

* `Kontsevich.integral_eq_one_of_forall_not_isRegularLevel`: the integral of a knot without
  regular levels is `1`.
* `Kontsevich.integral_unknot`, `Kontsevich.numCritical_unknot`: the circle of the horizontal
  plane.
* `Kontsevich.isMorse_of_height_eq_humpHeight`, `Kontsevich.unknot_isotopicB_of_eq_humpCurve`:
  knots drawn along the curve of the hump.
-/

open scoped Manifold

namespace Kontsevich

open ChordDiagram MeasureTheory

/-- The Kontsevich integral of a knot that has no regular level is the series `1`: in every
degree `m ≥ 1` the domain of integration is empty. -/
theorem integral_eq_one_of_forall_not_isRegularLevel
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ τ : ℝ, ¬ integral.IsRegularLevel K τ) : integral K = 1 := by
  funext m
  apply Subtype.ext
  rw [Completed.one_apply]
  rcases m with _ | m
  · rw [if_pos rfl]
    exact integral_knot_apply_zero K
  · rw [if_neg (Nat.succ_ne_zero m)]
    have hempty : {τ : Fin (m + 1) → ℝ |
        StrictAnti τ ∧ ∀ j, integral.IsRegularLevel K (τ j)} = ∅ := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ hreg => h (τ 0) (hreg 0)
    have hcoef : ∀ D : OnCircles 1, integral.coefficient K (m + 1) D = 0 := by
      intro D
      unfold integral.coefficient
      rw [hempty, Measure.restrict_empty, integral_zero_measure, mul_zero]
    change integral.term K (m + 1) = 0
    unfold integral.term
    simp only [hcoef, zero_smul, finsum_zero]

/-- The circle of the horizontal plane has no regular level: the height is zero on it. -/
theorem not_isRegularLevel_unknot (τ : ℝ) : ¬ integral.IsRegularLevel Knot.unknot τ := by
  rintro ⟨⟨p, q, hp, hq⟩, -⟩
  have hh : ∀ (i : Fin 1) (s : ℝ), Knot.unknot.height i s = 0 := fun _ _ => rfl
  rw [hh] at hp hq
  exact lt_irrefl _ (hp.trans hq)

/-- The Kontsevich integral of the circle of the horizontal plane is the series `1`. -/
theorem integral_unknot : integral Knot.unknot = 1 :=
  integral_eq_one_of_forall_not_isRegularLevel _ not_isRegularLevel_unknot

/-- On the circle of the horizontal plane every parameter is critical for the height, and the
number of critical points is read as zero. -/
theorem numCritical_unknot : numCritical Knot.unknot 0 = 0 := by
  have hh : Knot.unknot.height 0 = fun _ => 0 := rfl
  unfold numCritical
  rw [hh]
  have hset : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (fun _ : ℝ => (0 : ℝ)) s = 0}
      = Set.Ico 0 (2 * Real.pi) := by
    ext s
    simp
  rw [hset]
  exact (Set.Ico_infinite Real.two_pi_pos).ncard

/-- A knot whose height is that of the hump is a Morse knot. -/
theorem isMorse_of_height_eq_humpHeight
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ i, K.height i = humpHeight) : K.IsMorse := by
  intro i s hs
  rw [h i] at hs ⊢
  exact deriv_deriv_humpHeight_ne_zero hs

/-- A knot drawn along the curve of the hump is isotopic to the circle of the horizontal
plane. -/
theorem unknot_isotopicB_of_eq_humpCurve
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ i s, K i s = humpCurve s) : Knot.unknot.IsotopicB K := by
  refine ⟨fun u => Knot.Link.ofContDiff (fun _ => humpFamily u)
    (fun _ => contDiff_humpFamily_right u) (fun _ => periodic_humpFamily u)
    (fun _ => deriv_humpFamily_ne_zero u)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, humpFamily_injective h⟩), ?_, ?_, ?_⟩
  · intro i
    have h := contDiff_humpFamily.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  · apply Knot.Link.ext
    intro i s
    change humpFamily 0 s = Knot.unknotCurve s
    rw [humpFamily_zero]
  · apply Knot.Link.ext
    intro i s
    change humpFamily 1 s = K i s
    rw [humpFamily_one, h i s]

end Kontsevich
