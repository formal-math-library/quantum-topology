/-
The class of a framed link in the completed skein is not zero.
-/
import Canon.Lemmas.Homfly.PlaneValue.Map
import Canon.Lemmas.FurtherProofs.SkeinCount.EmptyOrder
import Canon.Lemmas.FurtherProofs.SkeinCount.Separation

/-!
# Links are not zero in the completed skein

For `v⁻¹ - v = z` all links have the HOMFLY polynomial `1`, so for the generic parameters of the
skein of curve counts the value of a framed link in the plane is not zero.

## Main results

* `SkeinCount.planeInvariant_eq_zpow`: the values for `v⁻¹ - v = z`.
* `SkeinCount.planeInvariant_ne_zero`: the values for the parameters of curve counts.
* `SkeinCount.exists_linkClass_notMem_orderSubgroup`: no link has order at least `N` for all `N`.
-/

noncomputable section

namespace SkeinCount

open Set Function Homfly
open LaurentPolynomial (T C)

/-- For `v⁻¹ - v = z` the value of a framed link is `x v⁻¹` to the power of the writhe. -/
theorem planeInvariant_eq_zpow {R : Type*} [CommRing R] (x v : Rˣ) {z : R} (hz : IsUnit z)
    (h : ((v⁻¹ : Rˣ) : R) - v = z) {F : Set ℂ} (L : ClosedLink F) :
    planeInvariant x v hz L = ((x * v⁻¹) ^ L.1.writhe : Rˣ) := by
  have h1 : ∀ {n : ℕ} (K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) n), linkValue v hz K = 1 := fun {n} K => by
    cases n with
    | zero => rw [show K = Knot.unlink 0 from Knot.Link.ext fun i => i.elim0, linkValue_unlink_zero]
    | succ k =>
      rw [linkValue_eq_mul_homfly v hz (P := fun _ _ => 1) ⟨fun _ _ _ _ => rfl, rfl,
        fun _ _ _ _ _ _ => by rw [inv_inv, mul_one, mul_one, mul_one, h], hz.isRegular.left⟩,
        one_mul, h]
      exact hz.mul_val_inv
  rw [planeInvariant, h1, mul_one]

/-- Evaluation of Laurent polynomials at a transcendental unit is injective. -/
theorem eval₂_injective {R : Type*} [CommRing R] {S : Subring R} {v : Rˣ}
    (hv : Transcendental S (v : R)) : Injective (LaurentPolynomial.eval₂ S.subtype v) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have h1 : q = 0 := transcendental_iff.1 hv q (by
    rw [Polynomial.aeval_def, ← zero_mul (LaurentPolynomial.eval₂ S.subtype v (T n)), ← hp,
      ← map_mul, ← hq, LaurentPolynomial.eval₂_toLaurent]
    rfl)
  rw [h1, map_zero] at hq
  have h2 := congrArg (· * T (-n : ℤ)) hq
  beta_reduce at h2
  rw [zero_mul, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    mul_one] at h2
  exact h2.symm

/-- The value of a framed link in the plane is not zero, when `v` is transcendental over a ring with
`s` for `z = s - s⁻¹`. -/
theorem planeInvariant_ne_zero_of_transcendental {R : Type*} [CommRing R] [Nontrivial R]
    {S : Subring R} {v s : Rˣ} {z' : R} (hs : (s : R) ∈ S) (hs' : ((s⁻¹ : Rˣ) : R) ∈ S)
    (hz' : z' ∈ S) (hsz : ((s : R) - ((s⁻¹ : Rˣ) : R)) * z' = 1) (hv : Transcendental S (v : R))
    (hz : IsUnit ((s : R) - ((s⁻¹ : Rˣ) : R))) {F : Set ℂ} (L : ClosedLink F) :
    planeInvariant 1 v hz L ≠ 0 := fun h0 => by
  let sS : Sˣ := ⟨⟨s, hs⟩, ⟨_, hs'⟩, Subtype.ext s.mul_inv, Subtype.ext s.inv_mul⟩
  have hzS : IsUnit ((sS : S) - ((sS⁻¹ : Sˣ) : S)) :=
    IsUnit.of_mul_eq_one ⟨z', hz'⟩ (Subtype.ext hsz)
  let vA : (LaurentPolynomial S)ˣ := ⟨T 1, T (-1), by rw [← LaurentPolynomial.T_add]; rfl,
    by rw [← LaurentPolynomial.T_add]; rfl⟩
  have hzA := hzS.map (C : S →+* LaurentPolynomial S)
  have h1 := map_planeInvariant 1 vA hzA (LaurentPolynomial.eval₂ S.subtype v)
    (x' := 1) (v' := v) hz (map_one (LaurentPolynomial.eval₂ S.subtype v))
    ((LaurentPolynomial.eval₂_T _ _ _).trans (by rw [zpow_one]))
    (LaurentPolynomial.eval₂_C _ _ _) L
  have h2 := map_planeInvariant 1 vA hzA (LaurentPolynomial.eval₂ (RingHom.id S) sS⁻¹)
    (x' := 1) (v' := sS⁻¹) hzS (map_one (LaurentPolynomial.eval₂ (RingHom.id S) sS⁻¹))
    ((LaurentPolynomial.eval₂_T _ _ _).trans (by rw [zpow_one]))
    (LaurentPolynomial.eval₂_C _ _ _) L
  rw [h0, map_eq_zero_iff _ (eval₂_injective hv)] at h1
  rw [h1, map_zero, planeInvariant_eq_zpow _ _ _ (by rw [inv_inv])] at h2
  exact Units.ne_zero _ h2.symm

/-- The powers of `z` have rational coefficients. -/
theorem single_mem_constantSeries (k : ℤ) : HahnSeries.single k 1 ∈ constantSeries := fun n => by
  by_cases h : n = k
  · rw [h, HahnSeries.coeff_single_same]
    exact one_mem _
  · rw [HahnSeries.coeff_single_of_ne h]
    exact zero_mem _

/-- **The value of a framed link in the plane is not zero.** -/
theorem planeInvariant_ne_zero {F : Set ℂ} (L : ClosedLink F) :
    planeInvariant 1 framingVar⁻¹ isUnit_rootVar_sub_inv L ≠ 0 := by
  refine planeInvariant_ne_zero_of_transcendental rootVar_mem_constantSeries ?_
    (single_mem_constantSeries (-1)) ?_ transcendental_framingVar_inv _ L
  · rw [← sub_sub_cancel (rootVar : Scalars) ((rootVar⁻¹ : Scalarsˣ) : Scalars), rootVar_sub_inv]
    exact sub_mem rootVar_mem_constantSeries (single_mem_constantSeries 1)
  · rw [rootVar_sub_inv, HahnSeries.single_mul_single]
    simp

/-- No link has order at least `N` for all `N`. -/
theorem exists_linkClass_notMem_orderSubgroup {F : Set ℂ} (L : ClosedLink F) :
    ∃ N, linkClass L ∉ orderSubgroup F N := by
  by_contra! h
  refine planeInvariant_ne_zero L (eq_zero_of_forall_mem_weightGroup fun N => ?_)
  rw [← planeValue_mk]
  exact planeValue_mem_weightGroup (h N)

end SkeinCount
