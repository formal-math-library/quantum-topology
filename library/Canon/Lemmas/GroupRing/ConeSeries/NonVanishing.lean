/-
Lemmas only: the classes which do not kill a given element of a group ring.
-/
import Canon.Alexander.GroupRing
import Canon.Lemmas.GroupRing.ConeSeries.Separation

/-!
# Classes which do not kill an element

The non-zero integral classes `φ` of a lattice `L` along which a given element of `ℤ[L]` has a
non-zero image in `ℤ[T;T⁻¹]` form an open cone, not empty when the element is not zero: a
coefficient of the image which is not zero splits, along `N φ + ψ` with `N` large, into
coefficients of which one is not zero.

## Main results

* `GroupRing.isOpenCone_setOf_groupRingHom_ne_zero`: the cone.
* `GroupRing.exists_groupRingHom_ne_zero`: it is not empty.
-/

open Filter
open scoped LaurentPolynomial

namespace GroupRing

variable {L : Type*} [AddCommGroup L]

/-- The coefficients of the image of an element along a class. -/
theorem coeff_groupRingHom (φ : L →+ ℤ) (d : MonoidAlgebra ℤ (Multiplicative L)) (m : ℤ) :
    (Alexander.groupRingHom (AddMonoidHom.toMultiplicative φ) d).coeff m =
      ∑ g ∈ d.coeff.support with φ g.toAdd = m, d.coeff g := by
  show (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] (Multiplicative L)
    (Alexander.tpow (AddMonoidHom.toMultiplicative φ)) d).coeff m = _
  rw [MonoidAlgebra.lift_apply, Finsupp.sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show Alexander.tpow (AddMonoidHom.toMultiplicative φ) g =
    LaurentPolynomial.T (φ g.toAdd) from rfl]
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **The non-zero classes which do not kill an element form an open cone.** -/
theorem isOpenCone_setOf_groupRingHom_ne_zero (d : MonoidAlgebra ℤ (Multiplicative L)) :
    IsOpenCone {φ : L →+ ℤ | φ ≠ 0 ∧
      Alexander.groupRingHom (AddMonoidHom.toMultiplicative φ) d ≠ 0} := by
  classical
  rintro φ ⟨hφ, hd⟩ ψ
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h
    exact hφ (AddMonoidHom.ext fun x => by_contra fun h' => h ⟨x, h'⟩)
  obtain ⟨n, hn⟩ : ∃ n, ∑ g ∈ d.coeff.support with φ g.toAdd = n, d.coeff g ≠ 0 := by
    by_contra h
    refine hd (AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_))
    rw [coeff_groupRingHom]
    simpa using not_not.1 fun h' => h ⟨n, h'⟩
  obtain ⟨m, hm⟩ : ∃ m, ∑ g ∈ {g ∈ d.coeff.support | φ g.toAdd = n} with ψ g.toAdd = m,
      d.coeff g ≠ 0 := by
    by_contra h
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g => ψ g.toAdd)
      (t := {g ∈ d.coeff.support | φ g.toAdd = n}.image fun g => ψ g.toAdd)
      (fun g hg => Finset.mem_image_of_mem _ hg)] at hn
    exact hn (Finset.sum_eq_zero fun m _ => not_not.1 fun h' => h ⟨m, h'⟩)
  filter_upwards [eventually_gt_atTop ((|m| + |ψ x| +
    ∑ g ∈ d.coeff.support, |ψ g.toAdd|).toNat)] with N hN
  have hN' : |m| + |ψ x| + ∑ g ∈ d.coeff.support, |ψ g.toAdd| < (N : ℤ) :=
    lt_of_le_of_lt (Int.self_le_toNat _) (by exact_mod_cast hN)
  have hval : ∀ y, (N • φ + ψ) y = (N : ℤ) * φ y + ψ y := fun y => by simp
  have key : ∀ {u v : ℤ}, (N : ℤ) * u = v → |v| < N → u = 0 := fun {u v} h hv => by
    by_contra hu
    rw [← h, abs_mul, Nat.abs_cast] at hv
    nlinarith [Int.one_le_abs hu]
  have hsum : 0 ≤ ∑ g ∈ d.coeff.support, |ψ g.toAdd| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨fun h => hx ?_, fun h => hm ?_⟩
  · have hx0 := hval x
    rw [h, AddMonoidHom.zero_apply] at hx0
    exact key (v := -ψ x) (by linarith) (by rw [abs_neg]; linarith [abs_nonneg m])
  · have h0 : (Alexander.groupRingHom (AddMonoidHom.toMultiplicative (N • φ + ψ)) d).coeff
        ((N : ℤ) * n + m) = 0 := by rw [h]; rfl
    rw [coeff_groupRingHom] at h0
    refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) h0
    ext g
    simp only [Finset.mem_filter, hval, and_assoc]
    refine and_congr_right fun hg => ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun h1 => ?_⟩
    have hle := Finset.single_le_sum (f := fun g : Multiplicative L => |ψ g.toAdd|)
      (fun _ _ => abs_nonneg _) hg
    have h2 := key (u := φ g.toAdd - n) (v := m - ψ g.toAdd) (by linarith)
      ((abs_sub _ _).trans_lt (by linarith [abs_nonneg (ψ x)]))
    have h3 : φ g.toAdd = n := sub_eq_zero.1 h2
    rw [h3] at h1
    exact ⟨h3, by linarith⟩

/-- **Some non-zero class does not kill a non-zero element.** -/
theorem exists_groupRingHom_ne_zero [Module.Free ℤ L] [Module.Finite ℤ L] [Nontrivial L]
    {d : MonoidAlgebra ℤ (Multiplicative L)} (hd : d ≠ 0) :
    ∃ φ : L →+ ℤ, φ ≠ 0 ∧ Alexander.groupRingHom (AddMonoidHom.toMultiplicative φ) d ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  obtain ⟨φ, hφ⟩ := exists_injOn_addMonoidHom
    (insert 0 (insert x (d.coeff.support.image Multiplicative.toAdd)))
  obtain ⟨g₀, hg₀⟩ : d.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hd (MonoidAlgebra.ext h)
  refine ⟨φ, fun h => hx (hφ (by simp) (by simp) (by simp [h])), fun h => ?_⟩
  have h0 : (Alexander.groupRingHom (AddMonoidHom.toMultiplicative φ) d).coeff
      (φ g₀.toAdd) = 0 := by rw [h]; rfl
  rw [coeff_groupRingHom, Finset.sum_eq_single g₀ (fun g hg hne => ?_) (by simp [hg₀])] at h0
  · exact Finsupp.mem_support_iff.1 hg₀ h0
  · obtain ⟨hg, hgg⟩ := Finset.mem_filter.1 hg
    exact absurd (Multiplicative.toAdd.injective
      (hφ (by simp [hg]) (by simp [hg₀]) hgg)) hne

end GroupRing
