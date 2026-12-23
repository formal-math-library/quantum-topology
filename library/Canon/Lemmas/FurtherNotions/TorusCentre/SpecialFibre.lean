/-
Ideals on the charts of a projective scheme over a local ring.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CommonCharts
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Closed subsets of a projective scheme meet the special fibre

## Main result

* `FurtherNotions.TorusCentre.forall_eq_top_of_special_fibre`: ideals on the charts of a projective
  scheme over a local ring that agree on the common parts are trivial, if they have no zero on the
  special fibre.
-/

universe u

open IsLocalRing
open StatementNotions.GenusOne (chartRing chartRing_le_commonRing commonRing
  isLocalization_commonRing)

namespace FurtherNotions.TorusCentre

variable {R K : Type u} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] {ι : Type} [Finite ι]
  {x : ι → K}

/-- **Closed subsets of a projective scheme over a local ring meet the special fibre**: if ideals on
the charts agree on the common parts and have no common zero in the special fibre, they are
trivial. -/
theorem forall_eq_top_of_special_fibre (hx : ∀ i, x i ≠ 0) (I : ∀ i, Ideal (chartRing R x i))
    (hI : ∀ i j, ∀ a ∈ I i, ∃ (k : ℕ), ∃ b ∈ I j, (b : K) = (x i / x j) ^ k * a)
    (h : ∀ i (z : Ideal (chartRing R x i)), z.IsMaximal →
      z.comap (algebraMap R (chartRing R x i)) = maximalIdeal R → ¬ I i ≤ z) (i : ι) : I i = ⊤ := by
  classical
  by_contra hi
  obtain ⟨n, hn, hin⟩ := Ideal.exists_le_maximal _ hi
  let _ := Ideal.Quotient.field n
  let L := chartRing R x i ⧸ n
  let π := Ideal.Quotient.mk n
  obtain ⟨A, hA, hA'⟩ := exists_factor_valuationRing (π.comp (algebraMap R (chartRing R x i)))
  -- a chart on which the point has a specialisation
  let y (k : ι) : L := π ⟨x k / x i, Algebra.subset_adjoin ⟨k, rfl⟩⟩
  have hyi : y i = 1 := (congrArg π (Subtype.ext (div_self (hx i)))).trans (map_one π)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun k => A.valuation (y k)
  have hyj : y j ≠ 0 := fun h0 => by
    have h1 := hj i
    rw [hyi, h0, map_one, map_zero] at h1
    exact one_ne_zero (le_zero_iff.1 h1)
  -- the values at the point of the functions on this chart
  let t : Finset ι := {i, j}
  have hit : i ∈ t := Finset.mem_insert_self i {j}
  have hjt : j ∈ t := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  let _ := (Subalgebra.inclusion (chartRing_le_commonRing (R := R) x hit)).toAlgebra
  obtain ⟨u, hu, hloc⟩ := isLocalization_commonRing (R := R) hx hit
  have hπu : IsUnit (π u) := by
    have h1 : u = ∏ b ∈ t, (⟨x b / x i, Algebra.subset_adjoin ⟨b, rfl⟩⟩ : chartRing R x i) :=
      Subtype.ext (by rw [hu, SubmonoidClass.coe_finsetProd])
    rw [h1, map_prod, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro b hb
    change y b ≠ 0
    obtain hb | hb := Finset.mem_insert.1 hb
    · rw [hb, hyi]
      exact one_ne_zero
    · rwa [Finset.mem_singleton.1 hb]
  let θ : commonRing R x t →+* L := IsLocalization.Away.lift u hπu
  have hθ (a) : θ (Subalgebra.inclusion (chartRing_le_commonRing x hit) a) = π a :=
    IsLocalization.Away.lift_eq u hπu a
  have hθA (a) (ha : a ∈ chartRing R x j) : θ ⟨a, chartRing_le_commonRing x hjt ha⟩ ∈ A := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨k, rfl⟩ := ha
      have h1 : θ ⟨x k / x j, chartRing_le_commonRing x hjt (Algebra.subset_adjoin ⟨k, rfl⟩)⟩ *
          y j = y k := by
        have hy (k) : θ _ = y k := hθ ⟨x k / x i, Algebra.subset_adjoin ⟨k, rfl⟩⟩
        rw [← hy, ← hy, ← map_mul]
        exact congrArg θ (Subtype.ext (div_mul_div_cancel₀ (hx j)))
      rw [← A.valuation_le_one_iff, eq_div_of_mul_eq hyj h1, map_div₀]
      exact div_le_one_of_le₀ (hj k) zero_le
    | algebraMap r =>
      have h1 := hθ (algebraMap R _ r)
      exact h1 ▸ hA r
    | add a b ha hb hA hA' =>
      have h1 := map_add θ ⟨a, chartRing_le_commonRing x hjt ha⟩
        ⟨b, chartRing_le_commonRing x hjt hb⟩
      exact h1 ▸ add_mem hA hA'
    | mul a b ha hb hA hA' =>
      have h1 := map_mul θ ⟨a, chartRing_le_commonRing x hjt ha⟩
        ⟨b, chartRing_le_commonRing x hjt hb⟩
      exact h1 ▸ mul_mem hA hA'
  let θ' : chartRing R x j →+* A :=
    (θ.comp (Subalgebra.inclusion (chartRing_le_commonRing x hjt)).toRingHom).codRestrict
      A.toSubring fun a => hθA a a.2
  obtain ⟨z, hz, hzA⟩ := Ideal.exists_le_maximal ((maximalIdeal A).comap θ')
    (Ideal.comap_ne_top _ (maximalIdeal.isMaximal A).ne_top)
  refine h j z hz ?_ fun a ha => hzA ?_
  · refine ((maximalIdeal.isMaximal R).eq_of_le (Ideal.comap_ne_top _ hz.ne_top)
      fun r hr => hzA ?_).symm
    have h1 : θ' (algebraMap R _ r) =
        (π.comp (algebraMap R (chartRing R x i))).codRestrict A.toSubring hA r :=
      Subtype.ext (hθ (algebraMap R _ r))
    rw [Ideal.mem_comap, h1, mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hr (isUnit_of_map_unit _ r hu)
  · obtain ⟨k, b, hb, hba⟩ := hI j i a ha
    have h1 : θ' a = 0 := Subtype.ext (by
      have h2 : y j ^ k * θ (Subalgebra.inclusion (chartRing_le_commonRing x hjt) a) = 0 := by
        have hy : θ _ = y j := hθ ⟨x j / x i, Algebra.subset_adjoin ⟨j, rfl⟩⟩
        rw [← hy, ← map_pow, ← map_mul, ← Ideal.Quotient.eq_zero_iff_mem.2 (hin hb)]
        refine Eq.trans ?_ (hθ b)
        exact congrArg θ (Subtype.ext hba.symm)
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero k hyj))
    rw [Ideal.mem_comap, h1]
    exact zero_mem _

end FurtherNotions.TorusCentre
