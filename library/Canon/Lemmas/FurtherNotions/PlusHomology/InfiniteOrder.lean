/-
Elements of infinite order in the plus homology.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

/-!
# Elements of infinite order in the plus homology

Let a complex with levels have a class in `HF^∞` over the integers that no non-zero polynomial in
`U` kills.  Then `HF⁺` has an element of infinite order: else a multiple of each of the classes
`U⁻ᵏ a` would come from `HF⁻`, which is finitely generated over the polynomials.

## Main results

* `FurtherNotions.PlusHomology.exists_infinite_order_plus`: the element.
-/

open HeegaardFloer FloerAnalysis.FlavourLevels Polynomial

namespace FurtherNotions.PlusHomology

/-- A submodule that contains multiples of all quotients `U⁻ᵏ a` of an element `a` without
annihilator is not finitely generated. -/
theorem exists_forall_smul_notMem {H : Type*} [AddCommGroup H] [Module ℤ[X] H]
    (hX : Function.Bijective fun v : H => (X : ℤ[X]) • v) (N : Submodule ℤ[X] H)
    [Module.Finite ℤ[X] N]
    {a : H} (ha : ∀ f : ℤ[X], f ≠ 0 → f • a ≠ 0) :
    ∃ m : H, ∀ n : ℤ, n ≠ 0 → n • m ∉ N := by
  by_contra! h
  have hpow : ∀ k : ℕ, ∃ m : H, (X : ℤ[X]) ^ k • m = a := fun k => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm'⟩ := hX.2 m
      exact ⟨m', by rw [pow_succ, mul_smul, show (X : ℤ[X]) • m' = m from hm', hm]⟩
  choose m hm using hpow
  choose n hn hmem using fun k => h (m k)
  let F : ℕ →o Submodule ℤ[X] N :=
    { toFun := fun k => Submodule.span ℤ[X] {x | ∃ j ≤ k, (x : H) = n j • m j}
      monotone' := fun k k' hk => Submodule.span_mono fun x ⟨j, hj, hx⟩ => ⟨j, hj.trans hk, hx⟩ }
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.2
    (isNoetherian_of_isNoetherianRing_of_finite ℤ[X] N) F
  have hlast : (⟨n (K + 1) • m (K + 1), hmem _⟩ : N) ∈ F K := by
    rw [hK (K + 1) (Nat.le_succ K)]
    exact Submodule.subset_span ⟨K + 1, le_rfl, rfl⟩
  have key : ∀ x ∈ F K, ∃ g : ℤ[X], (X : ℤ[X]) ^ (K + 1) • (x : H) = (X * g) • a := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, hx⟩ := hx
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
      refine ⟨(n j : ℤ[X]) * X ^ e, ?_⟩
      rw [hx, ← Int.cast_smul_eq_zsmul ℤ[X], smul_comm, show j + e + 1 = (e + 1) + j by ring,
        pow_add, mul_smul, hm, ← mul_smul]
      congr 1
      ring
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, hg⟩ := hx
      obtain ⟨g', hg'⟩ := hy
      exact ⟨g + g', by rw [Submodule.coe_add, smul_add, hg, hg', mul_add, add_smul]⟩
    | smul r x _ hx =>
      obtain ⟨g, hg⟩ := hx
      exact ⟨r * g, by rw [Submodule.coe_smul, smul_comm, hg, ← mul_smul, mul_left_comm]⟩
  obtain ⟨g, hg⟩ := key _ hlast
  refine ha ((n (K + 1) : ℤ[X]) - X * g) (fun h0 => hn (K + 1) ?_) ?_
  · simpa using congrArg (eval 0) h0
  · rw [sub_smul, ← hg, sub_eq_zero, ← hm (K + 1), Int.cast_smul_eq_zsmul]
    exact smul_comm _ _ _

/-- **An element of infinite order** in `HF⁺`. -/
theorem exists_infinite_order_plus {G : Type*} [Finite G] {c : G → G → ℤ → ℤ}
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.infinity.levels ∘ₗ
      levelDifferential c Flavour.infinity.levels = 0)
    {a : levelHomology c Flavour.infinity.levels} (ha : ∀ f : ℤ[X], f ≠ 0 → f • a ≠ 0) :
    ∃ b : levelHomology c Flavour.plus.levels, ∀ n : ℤ, n ≠ 0 → n • b ≠ 0 := by
  obtain ⟨i, p, -, hip, -⟩ := exists_exact_infinity hf hneg hsq
  have := finite_levelHomology_minus (c := c)
  obtain ⟨m, hm⟩ := exists_forall_smul_notMem (X_smul_bijective_infinity hf hneg)
    (LinearMap.range i) ha
  exact ⟨p m, fun n hn h => hm n hn ((hip _).1 (by rw [map_zsmul, h]))⟩

end FurtherNotions.PlusHomology
