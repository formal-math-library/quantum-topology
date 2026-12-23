/-
The order in `z` of multiples of the empty link.
-/
import Canon.Lemmas.Homfly.PlaneValue.Equiv
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.FurtherProofs.SkeinCount.PlaneMultiple
import Canon.Lemmas.FurtherProofs.SkeinCount.Weights

/-!
# The order of multiples of the empty link

The skein of the plane consists of the multiples of the empty link. As a circle is the multiple
`(a - a⁻¹) / z`, the order in `z` of a multiple is not the order of its coefficient, but the weight.

## Main results

* `SkeinCount.planeValue_mem_weightGroup`: a sum of links with coefficients in
  `z ^ N ℚ[a^±][[z]]` has a value of weight at least `N` in the plane.
* `SkeinCount.smul_empty_mem_closure_iff`: the multiples of the empty link in the plane that are
  such sums.
-/

noncomputable section

namespace SkeinCount

open Set Homfly Homfly.AnnulusLoop
open Braid (BraidGroup)

/-- The class of a link over the plane is a multiple of weight at least zero of the empty link. -/
theorem exists_mem_weightRing_linkClass_eq (L : ClosedLink (univ : Set ℂ)) :
    ∃ c ∈ weightRing, linkClass L = c • linkClass (ClosedLink.empty univ) := by
  have hC : ∀ r : LaurentPolynomial ℚ, (HahnSeries.C r : Scalars) ∈ weightRing := fun r =>
    mem_weightGroup_of_forall_lt fun n hn => HahnSeries.coeff_single_of_ne hn.ne
  refine exists_mem_mk_eq_smul_empty (one_mem _) ?_ (hC _) (hC _) ?_ ?_ isUnit_rootVar_sub_inv
    rootVar_sub_inv_mul_single L
  · rw [inv_one]
    exact one_mem _
  · rw [rootVar_sub_inv]
    exact mem_weightGroup_of_forall_lt fun n hn => HahnSeries.coeff_single_of_ne (by omega)
  · show _ ∈ weightGroup 0
    rw [← pow_one circleNumerator, single_mem_weightGroup_iff]
    rfl

variable {F : Set ℂ} {N : ℤ}

/-- The value in the plane of a sum of links with coefficients in `z ^ N ℚ[a^±][[z]]` has weight at
least `N`. -/
theorem planeValue_mem_weightGroup {y : CountSkein F} (h : y ∈ AddSubgroup.closure
      {y | ∃ (L : ClosedLink F) (r : Scalars), (∀ n < N, r.coeff n = 0) ∧ y = r • linkClass L}) :
    planeValue 1 framingVar⁻¹ isUnit_rootVar_sub_inv y ∈ weightGroup N := by
  induction h using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨L, r, hr, rfl⟩ := hy
    let L' : ClosedLink univ := ⟨L.1, L.2.1, L.2.2.1, L.2.2.2.1, L.2.2.2.2.1, L.2.2.2.2.2.1,
      fun _ _ _ => by simp [thickening], fun _ _ => by simp [thickening], L.2.2.2.2.2.2.2.2⟩
    obtain ⟨c, hc, hL⟩ := exists_mem_weightRing_linkClass_eq L'
    have h1 : planeInvariant 1 framingVar⁻¹ isUnit_rootVar_sub_inv L = c := by
      have h2 := congrArg (planeValue 1 framingVar⁻¹ isUnit_rootVar_sub_inv) hL
      rw [map_smul, planeValue_empty, smul_eq_mul, mul_one, planeValue_mk] at h2
      exact h2
    rw [map_smul, planeValue_mk, h1, smul_eq_mul, ← add_zero N]
    exact mul_mem_weightGroup (mem_weightGroup_of_forall_lt hr) hc
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha

/-- The closure in the plane of `n` straight strands is the multiple `δ ^ n` of the empty link, for
the value `δ` of a circle. -/
theorem proj_braidClass_one {R : Type*} [CommRing R] {x v : Rˣ} {z δ : R} (hz : IsUnit z)
    (hδ : z * δ = ((v⁻¹ : Rˣ) : R) - v) (n : ℕ) :
    ClosedSkein.proj univ x v z
        (Finsupp.single (braidClass mem_interior_univ (1 : BraidGroup n)) 1) =
      δ ^ n • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
  induction n with
  | zero => rw [proj_braidClass_zero, pow_zero, one_smul]
  | succ n ih =>
    obtain ⟨u, rfl⟩ := hz
    refine (smul_left_cancel_iff u).1 ?_
    have h := smul_proj_braidClass_inclSucc x v (u : R) (1 : BraidGroup n)
    rw [map_one] at h
    rw [Units.smul_def, Units.smul_def, h, ih, smul_smul, smul_smul, pow_succ', ← mul_assoc, hδ]

/-- The class of `n` circles in the plane. -/
theorem exists_circles (n : ℕ) : ∃ L : ClosedLink (univ : Set ℂ), linkClass L =
    (HahnSeries.single (-n : ℤ) (circleNumerator ^ n) : Scalars) •
      linkClass (ClosedLink.empty univ) := by
  obtain ⟨L, hL⟩ := Quot.exists_rep (braidClass mem_interior_univ (1 : BraidGroup n))
  refine ⟨L, ?_⟩
  have h := proj_braidClass_one (x := 1) isUnit_rootVar_sub_inv rootVar_sub_inv_mul_single n
  rw [← hL, HahnSeries.single_pow, nsmul_eq_mul, mul_neg_one] at h
  exact h

/-- Every element of the skein of the plane is a multiple of the empty link. -/
theorem exists_smul_empty_eq (y : CountSkein univ) :
    ∃ r : Scalars, r • linkClass (ClosedLink.empty univ) = y := by
  obtain ⟨H, hH, -⟩ := exists_planeEquiv_of_linearMap 1 framingVar⁻¹ isUnit_rootVar_sub_inv
    isUnit_rootVar_sub_inv.val_inv_mul _ (planeValue_mk 1 framingVar⁻¹ isUnit_rootVar_sub_inv)
  exact ⟨H y, H.injective (by rw [map_smul, hH, planeInvariant_empty, smul_eq_mul, mul_one])⟩

/-- **The order of a multiple of the empty link** in the plane is its weight. -/
theorem smul_empty_mem_closure_iff {r : Scalars} : r • linkClass (ClosedLink.empty univ) ∈
    AddSubgroup.closure {y : CountSkein univ | ∃ (L : ClosedLink univ) (r : Scalars),
      (∀ n < N, r.coeff n = 0) ∧ y = r • linkClass L} ↔ r ∈ weightGroup N := by
  set U := AddSubgroup.closure {y : CountSkein univ | ∃ (L : ClosedLink univ) (r : Scalars),
    (∀ n < N, r.coeff n = 0) ∧ y = r • linkClass L}
  have hle : ∀ {r : Scalars}, r • linkClass (ClosedLink.empty univ) ∈ U → r ∈ weightGroup N :=
    fun {r} h => by
    have h1 := planeValue_mem_weightGroup h
    rwa [map_smul, planeValue_empty, smul_eq_mul, mul_one] at h1
  refine ⟨hle, fun h => ?_⟩
  have key : ∀ (K : ℕ) (r : Scalars), r ∈ weightGroup N → (∀ m < N - K, r.coeff m = 0) →
      r • linkClass (ClosedLink.empty univ) ∈ U := fun K => by
    induction K with
    | zero => exact fun r _ hr => AddSubgroup.subset_closure ⟨_, r, by simpa using hr, rfl⟩
    | succ K ih =>
      intro r hr h0
      obtain ⟨p, hp⟩ := hr (K + 1)
      obtain ⟨L, hL⟩ := exists_circles (K + 1)
      set t : Scalars := HahnSeries.single (N - (K + 1 : ℕ)) (r.coeff (N - (K + 1 : ℕ))) with ht
      have h1 : t = HahnSeries.single N p *
          HahnSeries.single (-(K + 1 : ℕ) : ℤ) (circleNumerator ^ (K + 1)) := by
        rw [ht, HahnSeries.single_mul_single, hp, mul_comm p, sub_eq_add_neg]
      have h2 : t • linkClass (ClosedLink.empty univ) ∈ U := by
        rw [h1, mul_smul, ← hL]
        exact AddSubgroup.subset_closure
          ⟨L, _, fun n hn => HahnSeries.coeff_single_of_ne hn.ne, rfl⟩
      have h3 := ih _ (sub_mem hr (hle h2)) fun m hm => by
        rw [HahnSeries.coeff_sub, ht]
        rcases eq_or_ne m (N - (K + 1 : ℕ)) with rfl | hne
        · rw [HahnSeries.coeff_single_same, sub_self]
        · rw [HahnSeries.coeff_single_of_ne hne, h0 m (by push_cast at hne ⊢; omega), sub_zero]
      have h4 := add_mem h3 h2
      rwa [← add_smul, sub_add_cancel] at h4
  refine key (N - r.order).toNat r h fun m hm => HahnSeries.coeff_eq_zero_of_lt_order ?_
  omega

end SkeinCount
