import Canon.Lemmas.SUnitEquation.Evertse
import Canon.Published.NumberTheory.UnitEquation

/-!
# Non-degenerate solutions of the unit equation in two versions

`SUnitEquation.IsUnitSolution` is about the equation `∑ xᵢ = 1` over a number field. The sum runs
over a finite set `J` of indices and `x` is zero outside `J`; the set `S` consists of finite places.
`Published.UnitEquation.IsNondegenerateSolution` allows coefficients and any Dedekind domain, and
the set `S` consists of prime ideals. The two agree for coefficients `1` and number fields.

## Main results

* `Published.Links.UnitEquation.isSUnit_iff`: the two notions of an `S`-unit.
* `Published.Links.UnitEquation.isUnitSolution_iff`: the two notions of a non-degenerate solution.
-/

namespace Published.Links.UnitEquation

open NumberField SUnitEquation Published.UnitEquation

variable {K : Type*} [Field K] [NumberField K] (S : Finset (FinitePlace K))

/-- An `S`-unit for a set of finite places is an `S`-unit for the corresponding prime ideals. -/
theorem isSUnit_iff (x : Kˣ) :
    IsSUnit K S x ↔ x ∈ (FinitePlace.maximalIdeal '' (S : Set (FinitePlace K))).unit K := by
  have h : ∀ w : FinitePlace K, w x = 1 ↔ w.maximalIdeal.valuation K (x : K) = 1 := fun w => by
    have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_eq_one,
      WithZeroMulInt.toNNReal_eq_one_iff _ (ne_zero_of_lt h1) h1.ne']
  refine ⟨fun hx v hv => ?_, fun hx => ⟨x.ne_zero, fun w hw => (h w).2 (hx _ ?_)⟩⟩
  · obtain ⟨w, rfl⟩ := FinitePlace.equivHeightOneSpectrum.surjective v
    exact (h w).1 (hx.2 w fun hw => hv ⟨w, hw, rfl⟩)
  · rintro ⟨w', hw', e⟩
    exact hw (FinitePlace.maximalIdeal_injective e ▸ hw')

/-- **Non-degenerate solutions.** A family `x` is a solution `SUnitEquation.IsUnitSolution S J x`
exactly when it is zero outside `J` and its restriction to `J` is a solution
`Published.UnitEquation.IsNondegenerateSolution` of the unit equation with coefficients `1`. -/
theorem isUnitSolution_iff {ι : Type*} (J : Finset ι) (x : ι → K) :
    IsUnitSolution S J x ↔ (∀ i ∉ J, x i = 0) ∧ ∃ y : J → Kˣ, (∀ i, (y i : K) = x i) ∧
      IsNondegenerateSolution (FinitePlace.maximalIdeal '' (S : Set (FinitePlace K)))
        (1 : J → K) y := by
  classical
  constructor
  · rintro ⟨hS, hJ, hsum, hsub⟩
    refine ⟨hJ, fun i => Units.mk0 (x i) (hS i i.2).1, fun i => rfl,
      fun i => (isSUnit_iff S _).1 (hS i i.2), ?_, fun I hI => ?_⟩
    · simpa [Finset.sum_attach J x] using hsum
    · have := hsub (I.map (.subtype _)) (fun i hi => ?_) (hI.map)
      · simpa using this
      · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
        exact j.2
  · rintro ⟨hJ, y, hy, h⟩
    refine ⟨fun i hi => ?_, hJ, ?_, fun I hIJ hI => ?_⟩
    · exact hy ⟨i, hi⟩ ▸ (isSUnit_iff S _).2 (h.mem_unit ⟨i, hi⟩)
    · rw [← h.sum_eq_one, ← Finset.sum_coe_sort J x]
      simp [hy]
    · obtain ⟨i, hi⟩ := hI
      have := h.subsum_ne_zero (I.subtype (· ∈ J)) ⟨⟨i, hIJ hi⟩, by simpa using hi⟩
      simp only [Pi.one_apply, one_mul, hy] at this
      rwa [Finset.sum_subtype_of_mem x hIJ] at this

end Published.Links.UnitEquation
