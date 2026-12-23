/-
The grading of the rational functions by the holes: lemmas.
-/
import Canon.Published2.HoleGrading

/-!
# The grading by the holes: lemmas

## Main results

* `Published2.HoleGrading.rescale_coord`: the rescaling multiplies a coordinate by the numbers of
  the two holes on the sides of the edge.
* `Published2.HoleGrading.isHomogeneous_monomial`: a Laurent monomial is homogeneous of its degree.
* `Published2.HoleGrading.IsHomogeneous.unique`: the degree of a non-zero function is unique.
* `Published2.HoleGrading.IsHomogeneous.mul`, `Published2.HoleGrading.IsHomogeneous.add`: products
  and sums.
-/

namespace Published2.HoleGrading

open FockGoncharov

variable {E : Type*} [Fintype E] (Γ : TrivalentRibbonGraph E)

/-- The rescaling multiplies the coordinate of an edge by the numbers of the two holes on its
sides. -/
theorem rescale_coord (c : Γ.Hole → ℚˣ) (e : E) :
    rescale Γ c (coord e) =
      ((c (Γ.hole (e, false)) * c (Γ.hole (e, true)) : ℚˣ) : ℚ) * coord e :=
  (IsFractionRing.lift_algebraMap _ _).trans (MvPolynomial.aeval_X _ _)

variable [DecidableEq E]

/-- A character of the torus at the degree of a monomial. -/
theorem prod_zpow_monomialDegree (c : Γ.Hole → ℚˣ) (m : E → ℤ) :
    ∏ p, c p ^ monomialDegree Γ m p =
      ∏ e, (c (Γ.hole (e, false)) * c (Γ.hole (e, true))) ^ m e := by
  have h (a : ℚˣ) (s : Finset (E × Bool)) (f : E × Bool → ℤ) :
      a ^ ∑ d ∈ s, f d = ∏ d ∈ s, a ^ f d :=
    map_sum (zpowersHom ℚˣ a).toAdditiveRight f s
  calc ∏ p, c p ^ monomialDegree Γ m p
      = ∏ p, ∏ d : E × Bool with Γ.hole d = p, c (Γ.hole d) ^ m d.1 := by
        refine Finset.prod_congr rfl fun p _ => (h _ _ _).trans ?_
        refine Finset.prod_congr rfl fun d hd => ?_
        rw [(Finset.mem_filter.1 hd).2]
    _ = ∏ d : E × Bool, c (Γ.hole d) ^ m d.1 := Finset.prod_fiberwise _ _ _
    _ = ∏ e, (c (Γ.hole (e, false)) * c (Γ.hole (e, true))) ^ m e := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [Fintype.prod_bool, mul_comm, mul_zpow]

/-- A Laurent monomial in the coordinates is homogeneous of its degree. -/
theorem isHomogeneous_monomial (m : E → ℤ) :
    IsHomogeneous Γ (monomialDegree Γ m) (∏ e, coord e ^ m e) := by
  have := charZero E
  intro c
  rw [prod_zpow_monomialDegree, map_prod, Units.coe_prod, Rat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [map_zpow₀, rescale_coord, mul_zpow, Units.val_zpow_eq_zpow_val, Rat.cast_zpow]

/-- The coordinate of an edge is homogeneous of its degree. -/
theorem isHomogeneous_coord (e : E) :
    IsHomogeneous Γ (monomialDegree Γ (Pi.single e 1)) (coord e) := by
  have h := isHomogeneous_monomial Γ (Pi.single e 1)
  rwa [Finset.prod_eq_single e (fun f _ hf => by rw [Pi.single_eq_of_ne hf, zpow_zero])
    fun he => (he (Finset.mem_univ e)).elim, Pi.single_eq_same, zpow_one] at h

variable {Γ}

/-- The degree of a non-zero function is unique. -/
theorem IsHomogeneous.unique {D D' : Γ.Hole → ℤ} {f : FractionRing (MvPolynomial E ℤ)}
    (h : IsHomogeneous Γ D f) (h' : IsHomogeneous Γ D' f) (hf : f ≠ 0) : D = D' := by
  have := charZero E
  funext p
  let c : Γ.Hole → ℚˣ := Function.update 1 p (Units.mk0 2 two_ne_zero)
  have h1 (D : Γ.Hole → ℤ) : ((∏ p, c p ^ D p : ℚˣ) : ℚ) = 2 ^ D p := by
    rw [Finset.prod_eq_single p]
    · simp [c]
    · intro q _ hq
      simp [c, hq]
    · simp
  have h2 := mul_right_cancel₀ hf ((h c).symm.trans (h' c))
  rw [h1, h1, Rat.cast_inj] at h2
  exact zpow_right_injective₀ two_pos (by norm_num) h2

/-- Degrees add up in a product. -/
theorem IsHomogeneous.mul {D D' : Γ.Hole → ℤ} {f g : FractionRing (MvPolynomial E ℤ)}
    (h : IsHomogeneous Γ D f) (h' : IsHomogeneous Γ D' g) : IsHomogeneous Γ (D + D') (f * g) := by
  have := charZero E
  intro c
  rw [map_mul, h c, h' c, mul_mul_mul_comm, ← Rat.cast_mul, ← Units.val_mul,
    ← Finset.prod_mul_distrib]
  simp only [Pi.add_apply, zpow_add]

/-- Sums of functions of the same degree. -/
theorem IsHomogeneous.add {D : Γ.Hole → ℤ} {f g : FractionRing (MvPolynomial E ℤ)}
    (h : IsHomogeneous Γ D f) (h' : IsHomogeneous Γ D g) : IsHomogeneous Γ D (f + g) := by
  intro c
  rw [map_add, h c, h' c, mul_add]

end Published2.HoleGrading
