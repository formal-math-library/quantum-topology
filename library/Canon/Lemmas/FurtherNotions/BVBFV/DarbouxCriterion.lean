/-
A form on a graded space is odd symplectic exactly when it has a Darboux basis.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.DarbouxBasis

/-!
# Odd symplectic forms and Darboux coordinates

A symmetric form on a graded vector space is odd symplectic of degree `-1` exactly when there are
finitely many linear coordinates `xᵢ`, `ξᵢ`, of degrees with sum `-1`, in which it is `∑ δξᵢ δxᵢ`.

## Main results

* `FurtherNotions.OddSymplectic.isOddSymplectic_iff_exists_isDarbouxBasis`
-/

open Module BVBFV

universe u

namespace FurtherNotions.OddSymplectic

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

/-- **Odd symplectic forms are those with Darboux coordinates**: a symmetric form on a graded
vector space is odd symplectic exactly when the space has a finite Darboux basis with all signs
one. -/
theorem isOddSymplectic_iff_exists_isDarbouxBasis :
    IsOddSymplectic b ↔ (∀ g h v w, b g h v w = b h g w v) ∧
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (deg deg' : ι → ℤ) (x : ∀ i, V (deg i))
        (ξ : ∀ i, V (deg' i)), IsDarbouxBasis b x ξ fun _ => 1 := by
  refine ⟨fun hb => ⟨hb.2.2.2.1, exists_isDarbouxBasis hb⟩, ?_⟩
  rintro ⟨hs, ι, _, _, deg, deg', x, ξ, hd⟩
  let B (p q : Σ g, V g) : ℝ := b p.1 q.1 p.2 q.2
  let X (i : ι) : Σ g, V g := ⟨deg i, x i⟩
  let Y (i : ι) : Σ g, V g := ⟨deg' i, ξ i⟩
  have hB (p q) : B p q = B q p := hs _ _ _ _
  have hXY (i j) : B (X i) (Y j) = if i = j then 1 else 0 := hd.pairing i j
  have hXX (i j) : B (X i) (X j) = 0 := hd.pairing_left i j
  have hYY (i j) : B (Y i) (Y j) = 0 := hd.pairing_right i j
  have hYX (i j) : B (Y i) (X j) = if i = j then 1 else 0 := by
    rw [hB, hXY]
    exact if_congr eq_comm rfl rfl
  let S (g : ℤ) : Set (V g) := {v | ∃ i, (⟨g, v⟩ : Σ g, V g) = X i ∨ (⟨g, v⟩ : Σ g, V g) = Y i}
  have hS (g) : Submodule.span ℝ (S g) = ⊤ := hd.span g
  have hfin (g) : (S g).Finite := by
    refine ((Set.finite_range X).union (Set.finite_range Y)).preimage
      (f := fun v : V g => (⟨g, v⟩ : Σ g, V g)) sigma_mk_injective.injOn |>.subset ?_
    rintro v ⟨i, hi | hi⟩
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, hi.symm⟩
  have hdeg (p q : Σ g, V g) (hp : p.2 ∈ S p.1) (hq : q.2 ∈ S q.1) (h : p.1 + q.1 ≠ -1) :
      B p q = 0 := by
    obtain ⟨i, hi | hi⟩ := hp <;> obtain ⟨j, hj | hj⟩ := hq <;>
      obtain rfl : p = _ := hi <;> obtain rfl : q = _ := hj
    · exact hXX i j
    · rw [hXY, if_neg]
      rintro rfl
      exact h (hd.degree i)
    · rw [hYX, if_neg]
      rintro rfl
      exact h ((add_comm _ _).trans (hd.degree i))
    · exact hYY i j
  have hdual (g) (s : V g) (hs : s ∈ S g) : ∃ q : Σ g, V g, B ⟨g, s⟩ q = 1 ∧
      ∀ t ∈ S g, t ≠ s → B ⟨g, t⟩ q = 0 := by
    obtain ⟨i, hi | hi⟩ := hs
    · refine ⟨Y i, by rw [hi, hXY, if_pos rfl], fun t ⟨j, hj⟩ hne => ?_⟩
      obtain hj | hj := hj
      · rw [hj, hXY, if_neg]
        rintro rfl
        exact hne (sigma_mk_injective (hj.trans hi.symm))
      · rw [hj, hYY]
    · refine ⟨X i, by rw [hi, hYX, if_pos rfl], fun t ⟨j, hj⟩ hne => ?_⟩
      obtain hj | hj := hj
      · rw [hj, hXX]
      · rw [hj, hYX, if_neg]
        rintro rfl
        exact hne (sigma_mk_injective (hj.trans hi.symm))
  refine ⟨fun g => ⟨(hfin g).toFinset, by rw [Set.Finite.coe_toFinset, hS]⟩,
    ((Set.finite_range deg).union (Set.finite_range deg')).subset fun g hg => ?_,
    fun g h hgh => ?_, hs, fun g v hv => ?_⟩
  · have hg : Nontrivial (V g) := hg
    obtain ⟨s, i, hi | hi⟩ : (S g).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      have := hS g
      rw [h, Submodule.span_empty] at this
      exact bot_ne_top this
    · exact Or.inl ⟨i, (congrArg Sigma.fst hi).symm⟩
    · exact Or.inr ⟨i, (congrArg Sigma.fst hi).symm⟩
  · refine LinearMap.ext_on (hS g) fun v hv => LinearMap.ext_on (hS h) fun w hw => ?_
    exact hdeg ⟨g, v⟩ ⟨h, w⟩ hv hw hgh
  · obtain ⟨l, rfl⟩ := (Finsupp.mem_span_iff_linearCombination ℝ (S g) v).1 (hS g ▸ trivial)
    suffices l = 0 by rw [this, map_zero]
    refine Finsupp.ext fun s => ?_
    obtain ⟨q, h1, h0⟩ := hdual g s s.2
    have h := hv q.1 q.2
    rw [Finsupp.linearCombination_apply, map_finsuppSum, LinearMap.finsupp_sum_apply,
      Finsupp.sum_eq_single s] at h
    · rw [map_smul, LinearMap.smul_apply] at h
      exact (mul_one _).symm.trans ((congrArg _ h1.symm).trans h)
    · intro t _ ht
      rw [map_smul, LinearMap.smul_apply]
      exact (congrArg _ (h0 t t.2 fun H => ht (Subtype.ext H))).trans (mul_zero _)
    · intro _
      rw [zero_smul, map_zero, LinearMap.zero_apply]

end FurtherNotions.OddSymplectic
