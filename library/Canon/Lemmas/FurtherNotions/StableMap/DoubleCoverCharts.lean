import Canon.Lemmas.FurtherNotions.StableMap.BranchCharts
import Canon.Lemmas.FurtherNotions.StableMap.ChartJets
import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverRank
import Canon.Lemmas.FurtherNotions.StableMap.GluedCohomology

/-!
# The singularities of a double cover

## Main results

* `FurtherNotions.StableMap.hasAxesChart_doubleCover_iff`: the double cover of the projective line has
  at most nodes if and only if the branch points are at most double.
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace FurtherNotions.StableMap

/-- The reversed polynomial vanishes at the origin to the order that is missing in the degree. -/
theorem reflect_eq_X_pow_mul {R : Type u} [CommRing R] {b : R[X]} {N : ℕ} (hb : b.natDegree ≤ N) :
    b.reflect N = X ^ (N - b.natDegree) * b.reverse := by
  have := reflect_mul b 1 le_rfl (natDegree_one.le.trans (Nat.zero_le (N - b.natDegree)))
  rw [mul_one, reflect_one, Nat.add_sub_cancel' hb] at this
  rw [this, mul_comm]
  rfl

variable {m : ℕ} {b : ℂ[X]} (hb : b.natDegree ≤ 2 * m)

/-- The double cover has a chart at a point if and only if it has one in a chart. -/
theorem hasAxesChart_chart_iff (i : Fin 2) (y : Spec (.of ((doubleCover ℂ hb).A i))) :
    HasAxesChart ((doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom)
        ((doubleCover ℂ hb).chart i y) ↔
      HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ ((doubleCover ℂ hb).A i)))) y := by
  rw [← LineGluing.chart_toLine_hom]
  exact ⟨fun h => h.comap _, fun h => h.map _⟩

/-- There is a point of the affine double cover over each point of the line. -/
theorem exists_mem_asIdeal (c : ℂ[X]) (a : ℂ) :
    ∃ y : Spec (.of (SqrtAlgebra ℂ[X] c)),
      algebraMap ℂ[X] (SqrtAlgebra ℂ[X] c) (X - C a) ∈ y.asIdeal := by
  have := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).2 (prime_X_sub_C a)
  obtain ⟨y, hy⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := SqrtAlgebra ℂ[X] c)
    (⟨Ideal.span {X - C a}, this⟩ : PrimeSpectrum ℂ[X])
  exact ⟨y, (congrArg PrimeSpectrum.asIdeal hy).ge (Ideal.mem_span_singleton_self _)⟩

/-- **The double cover of the projective line has at most nodes if and only if the zeros of the
polynomial are at most double, at infinity as well.** -/
theorem hasAxesChart_doubleCover_iff :
    (∀ x, HasAxesChart ((doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom) x) ↔
      (∀ a, ¬(X - C a) ^ 3 ∣ b) ∧ 2 * m ≤ b.natDegree + 2 := by
  let D := doubleCover ℂ hb
  refine ⟨fun h => ⟨fun a ha => ?_, ?_⟩, fun ⟨h0, h1⟩ x => ?_⟩
  · obtain ⟨y, hy⟩ := exists_mem_asIdeal b a
    exact not_hasAxesChart_sqrt ha hy ((hasAxesChart_chart_iff hb 0 y).1 (h _))
  · by_contra! hm
    obtain ⟨y, hy⟩ := exists_mem_asIdeal (b.reflect (2 * m)) 0
    refine not_hasAxesChart_sqrt ?_ hy ((hasAxesChart_chart_iff hb 1 y).1 (h _))
    rw [reflect_eq_X_pow_mul hb, C_0, sub_zero]
    exact (pow_dvd_pow X (by lia)).mul_right _
  · have hb0 : b ≠ 0 := fun hb0 => h0 0 (hb0 ▸ dvd_zero _)
    have key (y : Spec (.of (D.A 0))) :
        HasAxesChart (D.toLine ≫ (projectiveLine ℂ).hom) (D.chart 0 y) :=
      (hasAxesChart_chart_iff hb 0 y).2 (hasAxesChart_sqrt hb0 (fun a => by
        by_contra! ha
        exact h0 a ((le_rootMultiplicity_iff hb0).1 ha)) y)
    obtain ⟨i, y, rfl⟩ := D.exists_chart_eq x
    fin_cases i
    · exact key y
    · by_cases hy : D.coord 1 ∈ y.asIdeal
      · refine (hasAxesChart_chart_iff hb 1 y).2 (hasAxesChart_sqrt_mul (a := 0)
          (n := 2 * m - b.natDegree) (c := b.reverse) (by lia)
          (by rw [C_0, sub_zero]; exact reflect_eq_X_pow_mul hb) y fun hc => ?_)
        obtain ⟨s, t, hst⟩ := (irreducible_X.coprime_iff_not_dvd (n := b.reverse)).2 (by
          rwa [X_dvd_iff, coeff_zero_reverse, leadingCoeff_eq_zero])
        refine y.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
        have := congrArg (algebraMap ℂ[X] (SqrtAlgebra ℂ[X] (b.reflect (2 * m)))) hst
        rw [map_add, map_mul, map_mul, map_one] at this
        exact this ▸ add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ hc)
      · obtain ⟨z, rfl⟩ := (D.mem_range_incl 1 y).2 hy
        have : D.chart 1 (D.incl 1 z) = D.chart 0 (D.incl 0 z) :=
          congrArg (fun m : Spec (.of D.L) ⟶ D.glued => m z) (D.incl_chart 1 0)
        exact this ▸ key _

end FurtherNotions.StableMap
