import Canon.Lemmas.GukovManolescu.AttachChain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Positivity

/-!
# The legs of the plumbing graph of a torus knot

* `Plumbing.exists_leg_numerators`: the numbers `α`, `β` with `α b + β a + 1 = a b`.
* `Plumbing.adj_twoLegStar`: the edges of the star with two legs.
* `Plumbing.isNegativeDefinite_twoLegStar`: it is negative definite.

Lemma-level file: no notion of the library is defined here.
-/

open Matrix

namespace Plumbing

open Graph

/-- The numerators of the two legs. -/
theorem exists_leg_numerators {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b) :
    ∃ α β : ℕ, 0 < α ∧ α < a ∧ Nat.Coprime α a ∧ 0 < β ∧ β < b ∧ Nat.Coprime β b ∧
      α * b + β * a + 1 = a * b := by
  have : NeZero a := ⟨by omega⟩
  set α := (-((b : ZMod a))⁻¹).val
  have hα : ((α * b + 1 : ℕ) : ZMod a) = 0 := by
    have h1 : (b : ZMod a) * (b : ZMod a)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one b hab.symm
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id, neg_mul, mul_comm, h1, neg_add_cancel]
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ a).1 hα
  have hlt : α < a := ZMod.val_lt _
  have h1 : α * b + b ≤ a * b := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right b hlt
  have hα0 : 0 < α := by
    by_contra h
    have h2 : α = 0 := by omega
    rw [h2, zero_mul, zero_add] at hm
    have := Nat.eq_one_of_mul_eq_one_right hm.symm
    omega
  have hm0 : 0 < m := by
    by_contra h
    simp [show m = 0 by omega] at hm
  have hmb : m < b := by
    by_contra h
    have := Nat.mul_le_mul_left a (not_lt.1 h)
    omega
  obtain ⟨β, hβ⟩ := Nat.exists_eq_add_of_lt hmb
  have he : α * b + (β + 1) * a + 1 = a * b := by
    rw [hβ]
    rw [hβ] at hm
    linear_combination hm
  have hcop : ∀ x y : ℕ, ∀ u v : ℕ, u * y + v * x + 1 = x * y → Nat.Coprime u x := by
    intro x y u v h
    refine Nat.eq_one_of_dvd_one ?_
    have h1 : Nat.gcd u x ∣ u * y + v * x :=
      dvd_add ((Nat.gcd_dvd_left _ _).mul_right y) ((Nat.gcd_dvd_right _ _).mul_left v)
    have h2 : Nat.gcd u x ∣ x * y := (Nat.gcd_dvd_right _ _).mul_right y
    rw [← h] at h2
    exact (Nat.dvd_add_right h1).1 h2
  exact ⟨α, β + 1, hα0, hlt, hcop a b α (β + 1) he, by omega, by omega,
    hcop b a (β + 1) α (by linarith), he⟩

/-- A continued fraction with entries at most `-2` is below `-1`. -/
theorem chainFraction_lt_neg_one : ∀ {n : ℕ} (k : Fin (n + 1) → ℤ), (∀ i, k i ≤ -2) →
    chainFraction (List.ofFn k) < -1 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h : (k 0 : ℚ) ≤ -2 := by exact_mod_cast hk 0
    simp only [List.ofFn_succ, List.ofFn_zero, chainFraction, chainPair, mul_one, sub_zero,
      Int.cast_one, div_one]
    linarith
  | succ n ih =>
    intro k hk
    have h : (k 0 : ℚ) ≤ -2 := by exact_mod_cast hk 0
    have h1 := ih (fun i => k i.succ) fun i => hk _
    rw [List.ofFn_succ, chainFraction_cons _ (by linarith)]
    set c := chainFraction (List.ofFn fun i => k i.succ)
    have h2 : -1 < c⁻¹ := by
      have h3 : c * c⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      nlinarith
    linarith

/-- A positive vector that the chain kills, with a given value before the first vertex. -/
theorem exists_chainRow_eq_zero : ∀ {n : ℕ} (k : Fin (n + 1) → ℤ), (∀ i, k i ≤ -2) →
    ∀ x : ℚ, 0 < x → ∃ y : Fin (n + 1) → ℚ, (∀ i, 0 < y i) ∧ (∀ i, chainRow k x y i = 0) ∧
      y 0 = -x / chainFraction (List.ofFn k) := by
  intro n
  induction n with
  | zero =>
    intro k hk x hx
    have hc := chainFraction_lt_neg_one k hk
    refine ⟨fun _ => -x / chainFraction (List.ofFn k),
      fun _ => div_pos_of_neg_of_neg (by linarith) (by linarith), fun i => ?_, rfl⟩
    have h : (k 0 : ℚ) ≠ 0 := by
      have : (k 0 : ℚ) ≤ -2 := by exact_mod_cast hk 0
      linarith
    rw [Fin.fin_one_eq_zero i, chainRow, show (0 : Fin (0 + 1)).succ = Fin.last (0 + 1) from rfl,
      Fin.snoc_last, Fin.castSucc_zero, Fin.cons_zero]
    simp only [List.ofFn_succ, List.ofFn_zero, chainFraction, chainPair, mul_one, sub_zero,
      Int.cast_one, div_one]
    field_simp
    ring
  | succ n ih =>
    intro k hk x hx
    have hc := chainFraction_lt_neg_one k hk
    have hc' := chainFraction_lt_neg_one (fun i => k i.succ) fun i => hk _
    set c := chainFraction (List.ofFn k) with hcdef
    have hy0 : 0 < -x / c := div_pos_of_neg_of_neg (by linarith) (by linarith)
    obtain ⟨y, hy, hrow, hfirst⟩ := ih (fun i => k i.succ) (fun i => hk _) _ hy0
    refine ⟨Fin.cons (-x / c) y, Fin.cases (by simpa using hy0) (by simpa using hy),
      Fin.cases ?_ (fun i => ?_), rfl⟩
    · rw [chainRow_zero_succ, Fin.cons_zero,
        show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl, Fin.cons_succ, hfirst]
      have he : c = k 0 - (chainFraction (List.ofFn fun i => k i.succ))⁻¹ := by
        rw [hcdef, List.ofFn_succ, chainFraction_cons _ (by linarith)]
      generalize chainFraction (List.ofFn fun i => k i.succ) = d at *
      have : c ≠ 0 := by linarith
      have : d ≠ 0 := by linarith
      have he' : c * d = k 0 * d - 1 := by rw [he]; field_simp
      field_simp
      linear_combination x * he'
    · rw [chainRow_succ]
      simpa [Fin.tail_def] using hrow i

variable {l₁ l₂ : ℕ} (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ)

/-- The centre of the star. -/
abbrev starCentre (l₁ l₂ : ℕ) : Fin (1 + (l₁ + 1) + (l₂ + 1)) :=
  Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))

/-- The neighbour nearer to the centre. -/
def starParent (l₁ i : ℕ) : ℕ :=
  if i = l₁ + 2 then 0 else i - 1

/-- The parent of a vertex other than the root has a smaller number. -/
theorem starParent_lt {l₁ i : ℕ} (h : i ≠ 0) : starParent l₁ i < i := by
  unfold starParent
  split_ifs <;> omega

/-- The edges join each vertex to the one before it on its leg. -/
theorem adj_twoLegStar (x y : Fin (1 + (l₁ + 1) + (l₂ + 1))) :
    (twoLegStar k₁ k₂).graph.Adj x y ↔
      (y.val ≠ 0 ∧ starParent l₁ y = x.val) ∨ (x.val ≠ 0 ∧ starParent l₁ x = y.val) := by
  unfold twoLegStar starParent
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      rw [adj_attachChain_castAdd_castAdd]
      induction x using Fin.addCases with
      | left x =>
        induction y using Fin.addCases with
        | left y =>
          rw [adj_attachChain_castAdd_castAdd, SimpleGraph.bot_adj]
          have := x.isLt; have := y.isLt
          simp only [Fin.val_castAdd, false_iff, not_or]
          omega
        | right y =>
          rw [adj_attachChain_castAdd_natAdd]
          simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.ext_iff, Fin.val_zero]
          split_ifs <;> omega
      | right x =>
        induction y using Fin.addCases with
        | left y =>
          rw [SimpleGraph.adj_comm, adj_attachChain_castAdd_natAdd]
          simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.ext_iff, Fin.val_zero]
          split_ifs <;> omega
        | right y =>
          rw [adj_attachChain_natAdd_natAdd]
          simp only [Fin.val_castAdd, Fin.val_natAdd]
          split_ifs <;> omega
    | right y =>
      rw [adj_attachChain_castAdd_natAdd]
      have := x.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> omega
  | right x =>
    induction y using Fin.addCases with
    | left y =>
      rw [SimpleGraph.adj_comm, adj_attachChain_castAdd_natAdd]
      have := y.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> omega
    | right y =>
      rw [adj_attachChain_natAdd_natAdd]
      simp only [Fin.val_natAdd]
      split_ifs <;> omega

/-- For a symmetric matrix the quadratic form at `v u` splits into the row sums at `v` and the
squares of the differences of `u`. -/
theorem two_mul_dotProduct_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℚ) (hA : A.IsSymm)
    (v u : ι → ℚ) :
    2 * dotProduct (fun i => v i * u i) (A.mulVec fun i => v i * u i) =
      2 * ∑ i, u i ^ 2 * v i * A.mulVec v i -
        ∑ i, ∑ j, A i j * v i * v j * (u i - u j) ^ 2 := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  have hswap : ∑ i, ∑ j, A i j * v i * v j * u j ^ 2 =
      ∑ i, ∑ j, A i j * v i * v j * u i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.apply]
    ring
  have e : ∀ i j, A i j * v i * v j * (u i - u j) ^ 2 =
      A i j * v i * v j * u i ^ 2 - 2 * (v i * u i * (A i j * (v j * u j))) +
        A i j * v i * v j * u j ^ 2 := fun i j => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, hswap]
  have e2 : ∀ i j, 2 * (u i ^ 2 * v i * (A i j * v j)) =
      2 * (A i j * v i * v j * u i ^ 2) := fun i j => by ring
  simp only [e2, ← Finset.mul_sum]
  ring

/-- The star of the two legs of a torus knot is negative definite. -/
theorem isNegativeDefinite_twoLegStar {a b α β : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : α * b + β * a + 1 = a * b) (hk₁ : ∀ i, k₁ i ≤ -2) (hk₂ : ∀ i, k₂ i ≤ -2)
    (hc₁ : chainFraction (List.ofFn k₁) = -((a : ℚ) / α))
    (hc₂ : chainFraction (List.ofFn k₂) = -((b : ℚ) / β)) :
    (twoLegStar k₁ k₂).IsNegativeDefinite := by
  set x : ℚ := (a : ℚ) * b with hxdef
  have hx : 0 < x := by positivity
  obtain ⟨y₁, hy₁, hr₁, hf₁⟩ := exists_chainRow_eq_zero k₁ hk₁ x hx
  obtain ⟨y₂, hy₂, hr₂, hf₂⟩ := exists_chainRow_eq_zero k₂ hk₂ x hx
  set v : Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℚ := Fin.append (Fin.append (fun _ => x) y₁) y₂
  set M : Matrix (Fin (1 + (l₁ + 1) + (l₂ + 1))) (Fin (1 + (l₁ + 1) + (l₂ + 1))) ℚ :=
    (twoLegStar k₁ k₂).linkingMatrix.map (Int.cast : ℤ → ℚ)
  have hv : ∀ i, 0 < v i := Fin.addCases (Fin.addCases (fun _ => by simpa [v] using hx)
    fun i => by simpa [v] using hy₁ i) fun i => by simpa [v] using hy₂ i
  have hne : ∀ (m : ℕ) (i : Fin (m + 1)), Fin.natAdd 1 i ≠ Fin.castAdd (m + 1) (0 : Fin 1) :=
    fun m i => (castAdd_ne_natAdd (0 : Fin 1) i).symm
  have hM : ∀ i, M.mulVec v i = if i = starCentre l₁ l₂ then -1 else 0 := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [M, v, twoLegStar, linkingMatrix_attachChain_mulVec_castAdd, starCentre,
        Fin.castAdd_inj]
      induction i using Fin.addCases with
      | left i =>
        obtain rfl := Fin.fin_one_eq_zero i
        have h1 : ((((⟨⊥, fun _ => -1⟩ : Graph 1).linkingMatrix.map
            (Int.cast : ℤ → ℚ))).mulVec fun _ => x) 0 = -x := by
          simp [Graph.linkingMatrix, mulVec, dotProduct]
        rw [linkingMatrix_attachChain_mulVec_castAdd, h1, hf₁, hf₂, hc₁, hc₂, if_pos rfl,
          if_pos rfl, if_pos rfl, neg_div_neg_eq, neg_div_neg_eq, div_div_eq_mul_div,
          div_div_eq_mul_div, hxdef]
        have he' : (α : ℚ) * b + β * a + 1 = a * b := by exact_mod_cast he
        field_simp
        linarith
      | right i =>
        rw [linkingMatrix_attachChain_mulVec_natAdd, hr₁, if_neg (hne _ _), if_neg (hne _ _),
          add_zero]
    | right i =>
      simp only [M, v, twoLegStar, linkingMatrix_attachChain_mulVec_natAdd, Fin.append_left,
        starCentre]
      rw [hr₂, if_neg (castAdd_ne_natAdd _ _).symm]
  have hsymm : M.IsSymm := ((twoLegStar k₁ k₂).linkingMatrix_isSymm).map _
  have hoff : ∀ i j, i ≠ j →
      (0 ≤ M i j) ∧ ((twoLegStar k₁ k₂).graph.Adj i j → M i j = 1) := by
    classical
    intro i j hij
    simp only [M, Matrix.map_apply, Graph.linkingMatrix, Matrix.of_apply, if_neg hij]
    refine ⟨?_, fun h => by simp [h]⟩
    split_ifs <;> simp
  rw [Graph.IsNegativeDefinite]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · ext i j
    simpa [M] using congrArg Neg.neg (hsymm.apply i j)
  set u : Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℚ := fun i => z i / v i
  have hzu : z = fun i => v i * u i :=
    funext fun i => by simp only [u]; rw [mul_div_cancel₀ _ (hv i).ne']
  have hkey := two_mul_dotProduct_mulVec M hsymm v u
  rw [← hzu] at hkey
  simp only [hM, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hkey
  have hterm : ∀ i j, 0 ≤ M i j * v i * v j * (u i - u j) ^ 2 := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have := hv i; have := hv j; have := (hoff i j hij).1
      positivity
  have hS := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm i j
  have hc := mul_nonneg (sq_nonneg (u (starCentre l₁ l₂))) (hv (starCentre l₁ l₂)).le
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_pos]
  change z ⬝ᵥ M.mulVec z < 0
  by_contra hcon
  rw [not_lt] at hcon
  have h0 : u (starCentre l₁ l₂) = 0 := by
    have h : u (starCentre l₁ l₂) ^ 2 * v (starCentre l₁ l₂) = 0 := by linarith
    simpa [(hv _).ne'] using h
  have hS0 : ∑ i, ∑ j, M i j * v i * v j * (u i - u j) ^ 2 = 0 := by linarith
  have hu : ∀ (m : ℕ) (i : Fin (1 + (l₁ + 1) + (l₂ + 1))), i.val = m → u i = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rwa [show i = starCentre l₁ l₂ from Fin.ext (by simpa using hi)]
      · have hlt := starParent_lt (l₁ := l₁) (show i.val ≠ 0 by omega)
        set j : Fin (1 + (l₁ + 1) + (l₂ + 1)) := ⟨starParent l₁ i, by omega⟩
        have hadj : (twoLegStar k₁ k₂).graph.Adj i j :=
          (adj_twoLegStar k₁ k₂ i j).2 (Or.inr ⟨by omega, rfl⟩)
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm i j).1
          ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
            Finset.sum_nonneg fun j _ => hterm i j).1 hS0 i (Finset.mem_univ _)) j
          (Finset.mem_univ _)
        rw [(hoff i j hadj.ne).2 hadj, one_mul] at h1
        have h2 : u i - u j = 0 := by
          simpa [(hv i).ne', (hv j).ne'] using h1
        rw [sub_eq_zero.1 h2]
        exact ih _ (by simp only [j]; omega) j rfl
  exact hz (funext fun i => by rw [hzu]; simp [hu _ i rfl])

end Plumbing
