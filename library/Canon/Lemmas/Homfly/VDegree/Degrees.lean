/-
The lowest and highest powers of `v` for closed braids and the braid index.
-/
import Canon.Homfly.VDegree
import Canon.Knot.BraidIndex
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Homfly.SkeinTripleValues
import Canon.Lemmas.Homfly.VDegree.Extremes
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The lowest and highest powers of `v` for closed braids, and the braid index

The window and the two extreme coefficients of a closed braid in terms of
`Homfly.lowestVDegree` and `Homfly.highestVDegree`, for a link of the 3-sphere that is equivalent
to the closure, and the attainment of `Knot.braidIndex`.
-/

open scoped Manifold

namespace Homfly

/-- The powers of `v` that occur are those with a non-zero coefficient at some power of `z`. -/
theorem mem_vExponents {f : LaurentPolynomial (LaurentPolynomial ℤ)} {i : ℤ} :
    i ∈ vExponents f ↔ ∃ j, (f.coeff j).coeff i ≠ 0 := by
  simp only [vExponents, Finset.mem_biUnion, Finsupp.mem_support_iff]
  refine ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, fun hj => h ?_, h⟩⟩
  rw [hj]
  rfl

variable {n : ℕ} {β : Braid.BraidGroup n} {k : ℕ}
  {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ}

/-- A closure with a component has at least one strand. -/
theorem pos_of_isClosure (h : Braid.IsClosure β L₀) : 1 ≤ n := by
  obtain ⟨w₀, L', -, ⟨f, -⟩, -⟩ := h
  exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f ⟨0, k.succ_pos⟩).elim0

/-- The powers of `v` of a closure lie in the window of the braid. -/
theorem mem_Icc_of_mem_vExponents (h : Braid.IsClosure β L₀) (hL : L₀.toSphere.Equivalent L)
    {i : ℤ} (hi : i ∈ vExponents (polynomial L)) :
    i ∈ Set.Icc (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) - n + 1)
      (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) + n - 1) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (pos_of_isClosure h)
  rw [← polynomial_eq_of_equivalent hL] at hi
  obtain ⟨j, hj⟩ := mem_vExponents.1 hi
  obtain ⟨h1, h2⟩ := exponentSum_sub_le_and_le_add h hj
  exact ⟨by omega, by omega⟩

/-- The lower estimate for the lowest power. -/
theorem le_lowestVDegree (h : Braid.IsClosure β L₀) (hL : L₀.toSphere.Equivalent L) :
    ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) - (n : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
      lowestVDegree (polynomial L) := by
  refine Finset.le_min fun i hi => ?_
  exact WithTop.coe_le_coe.2 (mem_Icc_of_mem_vExponents h hL hi).1

/-- The upper estimate for the highest power. -/
theorem highestVDegree_le (h : Braid.IsClosure β L₀) (hL : L₀.toSphere.Equivalent L) :
    highestVDegree (polynomial L) ≤
      ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) + (n : ℤ) - 1 : ℤ) :
        WithBot ℤ) := by
  refine Finset.max_le fun i hi => ?_
  exact WithBot.coe_le_coe.2 (mem_Icc_of_mem_vExponents h hL hi).2

/-- The span of the powers of `v` is at most twice the number of strands less one. -/
theorem sub_le_two_mul_of_isClosure (h : Braid.IsClosure β L₀) (hL : L₀.toSphere.Equivalent L)
    {e E : ℤ} (he : lowestVDegree (polynomial L) = e) (hE : highestVDegree (polynomial L) = E) :
    E - e ≤ 2 * ((n : ℤ) - 1) := by
  have h1 := le_lowestVDegree h hL
  have h2 := highestVDegree_le h hL
  rw [he, WithTop.coe_le_coe] at h1
  rw [hE, WithBot.coe_le_coe] at h2
  omega

/-- **The braid index is attained.** -/
theorem exists_isClosure_braidIndex (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ) :
    ∃ β : Braid.BraidGroup (Knot.braidIndex L₀), Braid.IsClosure β L₀ := by
  obtain ⟨L₁, h01, hbr⟩ := L₀.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  exact Nat.sInf_mem (s := {n : ℕ | ∃ β : Braid.BraidGroup n, Braid.IsClosure β L₀})
    ⟨n, β, hβ.of_isotopic h01.symm⟩

/-- **The span of `Δ² γ`.**  For a positive braid `γ` the closure of the full twist times `γ` has
the full window as its powers of `v`. -/
theorem lowest_and_highest_of_fullTwist {γ : Braid.BraidGroup n}
    (hγ : γ ∈ Braid.positiveSubmonoid n)
    (h : Braid.IsClosure (Braid.torusBraid n (n : ℤ) * γ) L₀) (hL : L₀.toSphere.Equivalent L) :
    lowestVDegree (polynomial L) =
        ((Multiplicative.toAdd
            (Braid.BraidGroup.exponentSum n (Braid.torusBraid n (n : ℤ) * γ)) - n + 1 : ℤ) :
          WithTop ℤ) ∧
      highestVDegree (polynomial L) =
        ((Multiplicative.toAdd
            (Braid.BraidGroup.exponentSum n (Braid.torusBraid n (n : ℤ) * γ)) + n - 1 : ℤ) :
          WithBot ℤ) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (pos_of_isClosure h)
  refine ⟨le_antisymm ?_ (le_lowestVDegree h hL), le_antisymm (highestVDegree_le h hL) ?_⟩
  · obtain ⟨j, hj⟩ := exists_coeff_ne_zero_sub_of_positive h
      (mul_mem (torusBraid_succ_self_mem N) hγ)
    rw [polynomial_eq_of_equivalent hL] at hj
    refine (Finset.min_le (mem_vExponents.2 ⟨j, hj⟩)).trans (le_of_eq ?_)
    exact congrArg _ (by push_cast; ring)
  · obtain ⟨j, hj⟩ := exists_coeff_ne_zero_add_of_fullTwist h hγ rfl
    rw [polynomial_eq_of_equivalent hL] at hj
    refine (le_of_eq ?_).trans (Finset.le_max (mem_vExponents.2 ⟨j, hj⟩))
    exact congrArg _ (by push_cast; ring)

end Homfly
