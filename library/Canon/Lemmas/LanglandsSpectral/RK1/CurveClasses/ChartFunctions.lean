import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.AffineSet
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical

/-!
# Functions for two charts around a place of a curve field

Weak approximation gives elements of a curve field with prescribed orders at finitely many places.
Around a place they give a function of order one there, two coordinates, and a function `τ` whose
poles contain the zeros and poles of the differential of the first coordinate and whose zeros
contain those of the second.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Sharifi, Algebraic Number Theory, Theorem 5.2.36.

## Main results

* `LanglandsSpectral.CurveClasses.exists_ord_eq`: prescribed orders.
* `LanglandsSpectral.CurveClasses.exists_chartFunctions`: the four functions.
-/

noncomputable section

open AlgebraicSet KaehlerDifferential CurveField

namespace LanglandsSpectral.CurveClasses

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Adding an element of the ring to one with a pole keeps the order. -/
theorem ord_eq_of_sub_mem (x : Place k K) {f a : K} (ha : ord x a < 0) (h : f - a ∈ x.ring) :
    ord x f = ord x a := by
  rcases eq_or_ne (f - a) 0 with h0 | h0
  · rw [sub_eq_zero.1 h0]
  · have ha0 : a ≠ 0 := fun e => by simp [e] at ha
    have := (ord_add_eq_of_lt x ha0 h0 (lt_of_lt_of_le ha ((mem_ring_iff x h0).1 h))).2
    rwa [add_sub_cancel] at this

/-- **Elements with prescribed orders** at finitely many places. -/
theorem exists_ord_eq (s : Finset (Place k K)) (n : Place k K → ℤ) :
    ∃ f : K, f ≠ 0 ∧ ∀ x ∈ s, ord x f = n x := by
  choose π hπ0 hπ using fun x : Place k K => exists_ord_eq_one x
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, one_ne_zero, by simp⟩
  let N : ℕ := (∑ x ∈ s, (n x).natAbs) + 1
  have hN : ∀ x ∈ s, n x - N < 0 := fun x hx => by
    have := Finset.single_le_sum (f := fun x => (n x).natAbs) (fun _ _ => Nat.zero_le _) hx
    simp only [N, Nat.cast_add, Nat.cast_one]
    omega
  obtain ⟨f₀, hf₀⟩ := exists_forall_sub_mem s fun x => (π x)⁻¹
  obtain ⟨g, hg⟩ := exists_forall_sub_mem s fun x => π x ^ (n x - N)
  have h₀ : ∀ x ∈ s, ord x f₀ = -1 := fun x hx => by
    have e : ord x (π x)⁻¹ = -1 := by rw [ord_inv, hπ]
    rw [ord_eq_of_sub_mem x (by omega) (hf₀ x hx), e]
  have h₁ : ∀ x ∈ s, ord x g = n x - N := fun x hx => by
    have e : ord x (π x ^ (n x - N)) = n x - N := by rw [ord_zpow, hπ, mul_one]
    rw [ord_eq_of_sub_mem x (by have := hN x hx; omega) (hg x hx), e]
  have hf₀0 : f₀ ≠ 0 := fun h => by have := h₀ x₀ hx₀; rw [h, ord_zero] at this; omega
  have hg0 : g ≠ 0 := fun h => by
    have := h₁ x₀ hx₀
    have := hN x₀ hx₀
    rw [h, ord_zero] at *
    omega
  refine ⟨g * f₀ ^ (-(N : ℤ)), mul_ne_zero hg0 (zpow_ne_zero _ hf₀0), fun x hx => ?_⟩
  rw [ord_mul x hg0 (zpow_ne_zero _ hf₀0), ord_zpow, h₀ x hx, h₁ x hx]
  ring

/-- Some power of `τ` clears the poles of a function at finitely many zeros of `τ`. -/
theorem exists_pow_mul_mem (s : Finset (Place k K)) (τ x : K) (good : Place k K → Prop)
    (h : ∀ P, good P → τ ∈ P.ring ∧ (x ∈ P.ring ∨ P ∈ s ∧ 0 < ord P τ)) :
    ∃ n : ℕ, ∀ P, good P → x * τ ^ n ∈ P.ring := by
  refine ⟨∑ P ∈ s, (ord P x).natAbs, fun P hP => ?_⟩
  obtain ⟨hτ, hx | ⟨hPs, hpos⟩⟩ := h P hP
  · exact mul_mem hx (pow_mem hτ _)
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_mul]
    exact zero_mem _
  have hτ0 : τ ≠ 0 := fun e => by simp [e] at hpos
  refine mem_ring_of_ord_nonneg _ ?_
  rw [ord_mul P hx0 (pow_ne_zero _ hτ0), ord_pow]
  have hle : (ord P x).natAbs ≤ ∑ Q ∈ s, (ord Q x).natAbs :=
    Finset.single_le_sum (f := fun Q => (ord Q x).natAbs) (fun _ _ => Nat.zero_le _) hPs
  have : ((∑ Q ∈ s, (ord Q x).natAbs : ℕ) : ℤ) ≤
      ((∑ Q ∈ s, (ord Q x).natAbs : ℕ) : ℤ) * ord P τ :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  omega

variable [IsAlgClosed k] [IsCurveField k K] [CharZero k]

/-- The places where a function is no coordinate. -/
theorem finite_setOf_notCoordinate (z : K) :
    {P : Place k K | z ∉ P.ring ∨ formOrder P (D k K z) ≠ 0}.Finite :=
  ((finite_setOf_notMem z).union (finite_setOf_formOrder_ne_zero (D k K z))).subset fun _ h => h

/-- A uniformiser is a coordinate at its place. -/
theorem formOrder_D_of_ord_eq_one (P : Place k K) {z : K} (hz : ord P z = 1) :
    formOrder P (D k K z) = 0 := by
  have hη := D_ne_zero_of_ord_eq_one P hz
  have hiff : ∀ f : K, f ∈ ordGE P (-formOrder P (D k K z)) ↔ f ∈ P.ring := fun f => by
    rw [← smul_mem_regularForms_iff P hη, smul_D_mem_regularForms_iff P hz]
  have h₁ : 0 ≤ formOrder P (D k K z) := by
    have h := (hiff 1).2 (one_mem _)
    rcases h with h | h
    · exact absurd h one_ne_zero
    · rw [ord_one] at h
      omega
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  by_contra hne
  have h2 : z ^ (-formOrder P (D k K z)) ∈ P.ring := (hiff _).1 (Or.inr (by
    rw [ord_zpow, hz, mul_one]))
  rw [mem_ring_iff P (zpow_ne_zero _ hz0), ord_zpow, hz, mul_one] at h2
  omega

/-- **The functions of two charts around a place**: `π` of order one there, two coordinates, and
`τ` with a pole where the first coordinate fails and at the place, a zero where the second fails
and at the other zeros and poles of `π`. -/
theorem exists_chartFunctions (P₀ : Place k K) :
    ∃ π z₁ z₂ τ : K, π ≠ 0 ∧ τ ≠ 0 ∧ ord P₀ π = 1 ∧ ord P₀ τ < 0 ∧ Transcendental k τ ∧
      Transcendental k τ⁻¹ ∧ D k K z₁ ≠ 0 ∧ D k K z₂ ≠ 0 ∧
      (∀ P, τ ∈ P.ring → z₁ ∈ P.ring ∧ formOrder P (D k K z₁) = 0) ∧
      (∀ P, τ⁻¹ ∈ P.ring → z₂ ∈ P.ring ∧ formOrder P (D k K z₂) = 0) ∧
      ∀ P, τ⁻¹ ∈ P.ring → P ≠ P₀ → ord P π = 0 := by
  classical
  obtain ⟨z₁, -, hz₁⟩ := exists_ord_eq_one P₀
  set B₁ := insert P₀ (finite_setOf_notCoordinate (k := k) z₁).toFinset with hB₁
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq B₁ fun P => if P = P₀ then 1 else 0
  have hπ₀ : ord P₀ π = 1 := (hπ P₀ (Finset.mem_insert_self _ _)).trans (if_pos rfl)
  obtain ⟨z₂, -, hz₂⟩ := exists_ord_eq B₁ fun _ => 1
  set B₂ := ((finite_setOf_notCoordinate (k := k) z₂).toFinset ∪
    (finite_setOf_ord_ne_zero (k := k) π).toFinset) \ B₁ with hB₂
  obtain ⟨τ, hτ0, hτ⟩ := exists_ord_eq (B₁ ∪ B₂) fun P => if P ∈ B₁ then -1 else 1
  have hτ₁ : ∀ P ∈ B₁, ord P τ < 0 := fun P hP => by
    rw [hτ P (Finset.mem_union_left _ hP), if_pos hP]
    omega
  have hτ₂ : ∀ P ∈ B₂, 0 < ord P τ := fun P hP => by
    rw [hτ P (Finset.mem_union_right _ hP), if_neg (Finset.mem_sdiff.1 hP).2]
    omega
  have hP₀ : ord P₀ τ < 0 := hτ₁ P₀ (Finset.mem_insert_self _ _)
  refine ⟨π, z₁, z₂, τ, hπ0, hτ0, hπ₀, hP₀,
    IsAffineSet.transcendental_of_notMem (notMem_ring_of_ord_neg P₀ hP₀), fun h => ?_,
    D_ne_zero_of_ord_eq_one P₀ hz₁, D_ne_zero_of_ord_eq_one P₀
      (hz₂ P₀ (Finset.mem_insert_self _ _)), fun P hP => ?_, fun P hP => ?_,
    fun P hP hne => ?_⟩
  · exact IsAffineSet.transcendental_of_notMem (notMem_ring_of_ord_neg P₀ hP₀)
        (by simpa using h.inv)
  · have hnot : P ∉ B₁ := fun h => notMem_ring_of_ord_neg P (hτ₁ P h) hP
    rw [hB₁, Finset.mem_insert, Set.Finite.mem_toFinset] at hnot
    simpa [not_or] using (not_or.1 hnot).2
  · have hnot : P ∉ B₂ := fun h =>
      notMem_ring_of_ord_neg P (by rw [ord_inv]; have := hτ₂ P h; omega) hP
    by_cases h₁ : P ∈ B₁
    · exact ⟨mem_ring_of_ord_nonneg _ (by rw [hz₂ P h₁]; omega),
        formOrder_D_of_ord_eq_one P (hz₂ P h₁)⟩
    · simp only [hB₂, Finset.mem_sdiff, Finset.mem_union, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, h₁, not_false_iff, and_true, not_or, not_not] at hnot
      exact hnot.1
  · by_cases h₁ : P ∈ B₁
    · rw [hπ P h₁, if_neg hne]
    · by_contra h
      have hB : P ∈ B₂ := Finset.mem_sdiff.2 ⟨Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).2 h), h₁⟩
      exact notMem_ring_of_ord_neg P (by rw [ord_inv]; have := hτ₂ P hB; omega) hP

end LanglandsSpectral.CurveClasses
