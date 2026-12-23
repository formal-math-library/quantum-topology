/-
The Kontsevich integrals of the mirror image of a knot and of an amphicheiral knot.
-/
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Kontsevich.KnotInvariant
import Canon.Lemmas.Kontsevich.MirrorImage
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo

/-!
# The Kontsevich integral and the mirror image

Let `R` be the operation on series of chord diagrams that multiplies the term of degree `d` by
`(-1) ^ d` (`Kontsevich.degreeSign`, a ring homomorphism of the completed algebra of chord
diagrams on a circle). The Kontsevich integral of the mirror image of a link is `R` of the
Kontsevich integral of the link (`Kontsevich.integral_mirror_apply`). The hump and its mirror
image are isotopic Morse knots with the same number of critical points, so their final integrals
agree and `R (Z(H)) = Z(H)`: the Kontsevich integral of the hump has only terms of even degree.
Hence the final and the normalised integral commute with `R` as well:

* `Kontsevich.finalIntegral_mirror_apply`, `Kontsevich.normalizedIntegral_mirror_apply`: the term
  of degree `m` of the integral of the mirror image of a knot is `(-1) ^ m` times that of the knot;
* `Kontsevich.finalIntegral_apply_eq_zero_of_isotopic_mirror`,
  `Kontsevich.normalizedIntegral_apply_eq_zero_of_isotopic_mirror`,
  `Kontsevich.integral_apply_eq_zero_of_isotopic_mirror`: the integrals of a knot isotopic to its
  mirror image have only terms of even degree; the figure-eight knot is such a knot
  (`Knot.figureEight_isotopic_mirror`).
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The operation `R` on the completed algebra of chord diagrams on a circle: the term of degree
`d` of a series is multiplied by `(-1) ^ d`. It is a homomorphism of rings, because the degrees of
the terms add in a product. -/
def degreeSign : Completed ℂ 1 →+* Completed ℂ 1 where
  toFun x := fun d => (-1 : ℂ) ^ d • x d
  map_one' := by
    funext d
    apply Subtype.ext
    change (-1 : ℂ) ^ d • ((1 : Completed ℂ 1) d : ReducedSpace ℂ 1) = _
    rw [Completed.one_apply]
    split_ifs with h
    · rw [h, pow_zero, one_smul]
    · rw [smul_zero]
  map_mul' x y := by
    funext d
    apply Subtype.ext
    refine Eq.trans ?_ (Completed.mul_apply (fun d => (-1 : ℂ) ^ d • x d)
      (fun d => (-1 : ℂ) ^ d • y d) d).symm
    change (-1 : ℂ) ^ d • ((x * y) d : ReducedSpace ℂ 1) = _
    rw [Completed.mul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    change _ = ((-1 : ℂ) ^ p.1 • (x p.1 : ReducedSpace ℂ 1)) *
      ((-1 : ℂ) ^ p.2 • (y p.2 : ReducedSpace ℂ 1))
    rw [smul_mul_smul_comm, ← pow_add, hp]
  map_zero' := by
    funext d
    exact smul_zero _
  map_add' x y := by
    funext d
    exact smul_add _ _ _

/-- The term of degree `d` of `R x` is `(-1) ^ d` times the term of degree `d` of `x`. -/
theorem degreeSign_apply (x : Completed ℂ 1) (d : ℕ) :
    (degreeSign x d : ReducedSpace ℂ 1) = (-1 : ℂ) ^ d • (x d : ReducedSpace ℂ 1) :=
  rfl

/-- The operation `R` commutes with the inverse of an invertible series. -/
theorem degreeSign_inverse {x : Completed ℂ 1} (hx : IsUnit x) :
    degreeSign (Ring.inverse x) = Ring.inverse (degreeSign x) := by
  have h1 : degreeSign x * degreeSign (Ring.inverse x) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel x hx, map_one]
  calc degreeSign (Ring.inverse x)
      = Ring.inverse (degreeSign x) * degreeSign x * degreeSign (Ring.inverse x) := by
        rw [Ring.inverse_mul_cancel _ (hx.map degreeSign), one_mul]
    _ = Ring.inverse (degreeSign x) := by rw [mul_assoc, h1, mul_one]

/-- A series fixed by `R` has only terms of even degree. -/
theorem apply_eq_zero_of_degreeSign_eq {x : Completed ℂ 1} (h : degreeSign x = x) {m : ℕ}
    (hm : Odd m) : (x m : ReducedSpace ℂ 1) = 0 := by
  have h1 : (degreeSign x m : ReducedSpace ℂ 1) = (x m : ReducedSpace ℂ 1) := by rw [h]
  rw [degreeSign_apply, hm.neg_one_pow, neg_one_smul] at h1
  have h2 : (2 : ℂ) • (x m : ReducedSpace ℂ 1) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The Kontsevich integral of the mirror image of a knot is `R` of the Kontsevich integral of
the knot. -/
theorem integral_mirror
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    integral K.mirror = degreeSign (integral K) := by
  funext d
  apply Subtype.ext
  exact integral_mirror_apply K d

/-- The mirror image of the hump is isotopic to the hump: both are trivial knots. -/
theorem mirror_hump_isotopic_hump : hump.mirror.IsotopicB hump := by
  have h : Knot.unknot.mirror.IsotopicB hump.mirror :=
    Invariance.unknot_isotopic_hump.map _ _ _ _
  rw [Knot.mirror_unknot_eq] at h
  exact h.symm.trans Invariance.unknot_isotopic_hump

/-- The Kontsevich integral of the hump is fixed by `R`. -/
theorem degreeSign_integral_hump : degreeSign (integral hump) = integral hump := by
  have hm : hump.mirror.IsMorse := (Knot.Link.isMorse_mirror hump).2 Invariance.isMorse_hump
  have h1 := Invariance.finalIntegral_eq_of_isotopic hm Invariance.isMorse_hump
    mirror_hump_isotopic_hump
  rw [Invariance.finalIntegral_knot hm, Invariance.finalIntegral_knot Invariance.isMorse_hump,
    numCritical_mirror, integral_mirror] at h1
  exact ((isUnit_integral hump).ringInverse.pow _).mul_left_injective h1

/-- **The Kontsevich integral of the hump has only terms of even degree.** -/
theorem integral_hump_apply_of_odd {m : ℕ} (hm : Odd m) :
    (integral hump m : ReducedSpace ℂ 1) = 0 :=
  apply_eq_zero_of_degreeSign_eq degreeSign_integral_hump hm

/-- The final integral of the mirror image of a Morse knot is `R` of the final integral of the
knot. -/
theorem finalIntegral_mirror_of_isMorse
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) : finalIntegral K.mirror = degreeSign (finalIntegral K) := by
  rw [Invariance.finalIntegral_knot ((Knot.Link.isMorse_mirror K).2 hK),
    Invariance.finalIntegral_knot hK, numCritical_mirror, integral_mirror, map_mul, map_pow,
    degreeSign_inverse (isUnit_integral hump), degreeSign_integral_hump]

/-- The final integral of the mirror image of a knot, Morse or not, is `R` of the final integral
of the knot. -/
theorem finalIntegral_mirror
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    finalIntegral K.mirror = degreeSign (finalIntegral K) := by
  obtain ⟨K', h, hK'⟩ := K.exists_isotopic_isMorse
  have h' : K.mirror.IsotopicB K'.mirror := h.map _ _ _ _
  rw [finalIntegral_eq_of_isotopicB h', finalIntegral_eq_of_isotopicB h,
    finalIntegral_mirror_of_isMorse hK']

/-- **The final integral of the mirror image.** The term of degree `m` of the final Kontsevich
integral of the mirror image of a knot is `(-1) ^ m` times that of the knot. -/
theorem finalIntegral_mirror_apply
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ) :
    (finalIntegral K.mirror m : ReducedSpace ℂ 1) =
      (-1 : ℂ) ^ m • (finalIntegral K m : ReducedSpace ℂ 1) := by
  rw [finalIntegral_mirror]
  rfl

/-- The normalised integral of the mirror image of a knot is `R` of the normalised integral of
the knot. -/
theorem normalizedIntegral_mirror
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    normalizedIntegral K.mirror = degreeSign (normalizedIntegral K) := by
  rw [normalizedIntegral_eq_integral_hump_mul, normalizedIntegral_eq_integral_hump_mul,
    finalIntegral_mirror, map_mul, degreeSign_integral_hump]

/-- **The normalised integral of the mirror image.** The term of degree `m` of the normalised
Kontsevich integral of the mirror image of a knot is `(-1) ^ m` times that of the knot. -/
theorem normalizedIntegral_mirror_apply
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ) :
    (normalizedIntegral K.mirror m : ReducedSpace ℂ 1) =
      (-1 : ℂ) ^ m • (normalizedIntegral K m : ReducedSpace ℂ 1) := by
  rw [normalizedIntegral_mirror]
  rfl

/-- **The final integral of an amphicheiral knot has only terms of even degree.** -/
theorem finalIntegral_apply_eq_zero_of_isotopic_mirror
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K.mirror) {m : ℕ} (hm : Odd m) :
    (finalIntegral K m : ReducedSpace ℂ 1) = 0 :=
  apply_eq_zero_of_degreeSign_eq
    ((finalIntegral_mirror K).symm.trans (finalIntegral_eq_of_isotopicB h).symm) hm

/-- **The normalised integral of an amphicheiral knot has only terms of even degree.** -/
theorem normalizedIntegral_apply_eq_zero_of_isotopic_mirror
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K.mirror) {m : ℕ} (hm : Odd m) :
    (normalizedIntegral K m : ReducedSpace ℂ 1) = 0 :=
  apply_eq_zero_of_degreeSign_eq
    ((normalizedIntegral_mirror K).symm.trans (normalizedIntegral_eq_of_isotopicB h).symm) hm

/-- **The Kontsevich integral of an amphicheiral Morse knot has only terms of even degree.** -/
theorem integral_apply_eq_zero_of_isotopic_mirror
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) (h : K.IsotopicB K.mirror) {m : ℕ} (hm : Odd m) :
    (integral K m : ReducedSpace ℂ 1) = 0 := by
  have hm' : K.mirror.IsMorse := (Knot.Link.isMorse_mirror K).2 hK
  have h1 := Invariance.finalIntegral_eq_of_isotopic hK hm' h
  rw [Invariance.finalIntegral_knot hK, Invariance.finalIntegral_knot hm',
    numCritical_mirror, integral_mirror] at h1
  exact apply_eq_zero_of_degreeSign_eq
    (((isUnit_integral hump).ringInverse.pow _).mul_left_injective h1).symm hm

end Kontsevich
