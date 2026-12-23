/-
Every diagram of crossed red strands begins with any of its first crossings.
-/
import Canon.Lemmas.FloerLinks.Webster.BraidingSplit
import Canon.Lemmas.FoamCategories.Webster.BraidingOne
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossingBraid

/-!
# Products of diagrams below any first crossing

A permutation `π` of the red strands with `π (m + 1) < π m` has reduced words that begin with the
crossing of `m` and `m + 1`. Two such first crossings begin a square or a triangle of crossings.
So if the products span for the triangles, they span for all permutations.

## Main results

* `FurtherTheory.Webster.ProductsSpan.succ`: the products span if they do for the triangles.
-/

universe u v

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram FloerLinks.Webster FoamCat.Webster
open KLRAlgebra (lo hi)

section Descents

variable {l : ℕ} {π : Equiv.Perm (Fin l)}

/-- The two counts of inversions agree. -/
theorem inversions_eq_invCount (π : Equiv.Perm (Fin l)) :
    inversions π = Garside.Perm.invCount π :=
  congrArg Finset.card (Finset.ext fun q => by simp [Garside.Perm.mem_inversions])

/-- Crossing a descent first twice changes nothing. -/
theorem mul_redSwap_mul_redSwap (π : Equiv.Perm (Fin l)) (m : Fin (l - 1)) :
    π * redSwap m * redSwap m = π := by
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Undoing a descent removes one inversion. -/
theorem inversions_of_descent {m : Fin (l - 1)} (h : π (hi m) < π (lo m)) :
    inversions π = inversions (redSwap m) + inversions (π * redSwap m) := by
  cases l with
  | zero => exact m.elim0
  | succ n =>
    have h' : Garside.Perm.invCount (π * redSwap m) + 1 = Garside.Perm.invCount π :=
      Garside.Perm.invCount_mul_adjSwap_of_gt (v := π) (i := m) h
    rw [← inversions_eq_invCount, ← inversions_eq_invCount] at h'
    rw [inversions_redSwap]
    omega

/-- A crossing that removes an inversion is at a descent. -/
theorem descent_of_inversions {m : Fin (l - 1)}
    (h : inversions π = inversions (redSwap m) + inversions (π * redSwap m)) :
    π (hi m) < π (lo m) := by
  refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_)
    (π.injective.ne fun e => by simpa using congrArg Fin.val e)
  have h' := inversions_of_descent (π := π * redSwap m) (m := m) (by simpa using hlt)
  rw [mul_redSwap_mul_redSwap] at h'
  rw [inversions_redSwap] at h h'
  omega

/-- A permutation with inversions has a descent. -/
theorem exists_descent_of_inversions (h : inversions π ≠ 0) :
    ∃ m : Fin (l - 1), π (hi m) < π (lo m) := by
  cases l with
  | zero => exact absurd (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)) h
  | succ n =>
    obtain ⟨m, hm⟩ := Garside.Perm.exists_descent_of_ne_one (v := π) fun e => h (by
      rw [e, inversions_eq_invCount, Garside.Perm.invCount_one])
    exact ⟨m, hm⟩

/-- Without inversions there is only the identity. -/
theorem eq_one_of_inversions (h : inversions π = 0) : π = 1 := by
  cases l with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    by_contra hne
    obtain ⟨m, hm⟩ := Garside.Perm.exists_descent_of_ne_one hne
    have h' := Garside.Perm.invCount_mul_adjSwap_of_gt hm
    rw [inversions_eq_invCount] at h
    omega

/-- Far transpositions of neighbours commute. -/
theorem redSwap_mul_comm {a b : Fin (l - 1)} (hfar : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a) :
    redSwap a * redSwap b = redSwap b * redSwap a := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, KLRAlgebra.lo_val,
    KLRAlgebra.hi_val]
  split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega

end Descents

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {ν : Multiset I} {lam : Fin l → I → ℕ} {σ τ π : Equiv.Perm (Fin l)}

/-- The span of the products only depends on the permutations. -/
theorem mulRange_congr {τ' : Equiv.Perm (Fin l)} (hτ : τ = τ') (e : τ * σ = π)
    (e' : τ' * σ = π) (lam : Fin l → I → ℕ) (hlen : inversions π = inversions σ + inversions τ)
    (hlen' : inversions π = inversions σ + inversions τ') :
    mulRange Q ν e lam hlen = mulRange Q ν e' lam hlen' := by
  subst hτ; rfl

variable (Q ν l) in
/-- Below `N` inversions all products of diagrams span. -/
def ProductsSpan (N : ℕ) : Prop :=
  ∀ (lam : Fin l → I → ℕ) {σ τ π : Equiv.Perm (Fin l)} (e : τ * σ = π)
    (hlen : inversions π = inversions σ + inversions τ), inversions π < N →
      mulRange Q ν e lam hlen = ⊤

section Step

variable {N : ℕ} (hs : ProductsSpan Q l ν N) {π₀ : Equiv.Perm (Fin l)} (hN : inversions π₀ = N)
  {m m' : Fin (l - 1)}
  (hlm : inversions π₀ = inversions (redSwap m) + inversions (π₀ * redSwap m))
  (hlm' : inversions π₀ = inversions (redSwap m') + inversions (π₀ * redSwap m'))

include hs hN

/-- Two far first crossings: they begin a square. -/
theorem mulRange_le_of_far (hfar : (m : ℕ) + 2 ≤ m' ∨ (m' : ℕ) + 2 ≤ m) :
    mulRange Q ν (mul_redSwap_mul_redSwap π₀ m') lam hlm' ≤
      mulRange Q ν (mul_redSwap_mul_redSwap π₀ m) lam hlm := by
  have hcomm := redSwap_mul_comm hfar
  have hd : (π₀ * redSwap m') (hi m) < (π₀ * redSwap m') (lo m) := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
      Equiv.swap_apply_of_ne_of_ne]
    · exact descent_of_inversions hlm
    all_goals
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
  have h2 := inversions_of_descent hd
  have e1 := inversions_redSwap m
  have e2 := inversions_redSwap m'
  have hp : inversions (redSwap m * redSwap m') =
      inversions (redSwap m') + inversions (redSwap m) := inversions_redSwap_mul hfar.symm
  have e₃ : π₀ * redSwap m' * redSwap m * (redSwap m * redSwap m') = π₀ := by
    rw [← mul_assoc, mul_redSwap_mul_redSwap, mul_redSwap_mul_redSwap]
  have h₃ : inversions π₀ =
      inversions (redSwap m * redSwap m') + inversions (π₀ * redSwap m' * redSwap m) := by omega
  refine (mulRange_le_of_second Q rfl (mul_redSwap_mul_redSwap (π₀ * redSwap m') m) e₃
    (mul_redSwap_mul_redSwap π₀ m') hp h2 h₃ hlm' (hs _ _ h2 (by omega))).trans ?_
  refine mulRange_le_of_first Q hcomm.symm ?_ e₃ (mul_redSwap_mul_redSwap π₀ m) (by omega)
    (by omega) h₃ hlm (mulRange_eq_top_of_braidingProduct Q hcomm.symm (by omega)
      (braidingProduct_eq_top lam ν Q _ hfar))
  rw [mul_assoc (π₀ * redSwap m'), hcomm, ← mul_assoc, mul_redSwap_mul_redSwap]

/-- Two neighbouring first crossings: they begin a triangle. -/
theorem mulRange_le_of_adjacent (hadj : (m' : ℕ) = m + 1 ∨ (m : ℕ) = m' + 1)
    (ht : 3 ≤ N → ∀ h : inversions (redSwap m * redSwap m' * redSwap m) =
      inversions (redSwap m) + inversions (redSwap m * redSwap m'),
        mulRange Q ν (rfl : redSwap m * redSwap m' * redSwap m = _) lam h = ⊤) :
    mulRange Q ν (mul_redSwap_mul_redSwap π₀ m') lam hlm' ≤
      mulRange Q ν (mul_redSwap_mul_redSwap π₀ m) lam hlm := by
  have hd := descent_of_inversions hlm
  have hd' := descent_of_inversions hlm'
  -- the three values exchanged by the triangle
  obtain ⟨hd₁, hd₂⟩ : (π₀ * redSwap m) (hi m') < (π₀ * redSwap m) (lo m') ∧
      (π₀ * redSwap m * redSwap m') (hi m) < (π₀ * redSwap m * redSwap m') (lo m) := by
    simp only [Equiv.Perm.mul_apply]
    rcases hadj with hm | hm
    · have e : lo m' = hi m := Fin.ext hm
      have n1 : hi m' ≠ lo m ∧ hi m' ≠ hi m ∧ lo m ≠ lo m' ∧ lo m ≠ hi m' := by
        simp [Fin.ext_iff]; omega
      rw [Equiv.swap_apply_of_ne_of_ne n1.1 n1.2.1, ← e, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne n1.2.2.1 n1.2.2.2, e, Equiv.swap_apply_right,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n1.1 n1.2.1]
      rw [e] at hd'
      exact ⟨hd'.trans hd, hd'⟩
    · have e : lo m = hi m' := Fin.ext hm
      have n1 : lo m' ≠ lo m ∧ lo m' ≠ hi m ∧ hi m ≠ lo m' ∧ hi m ≠ hi m' := by
        simp [Fin.ext_iff]; omega
      rw [Equiv.swap_apply_of_ne_of_ne n1.1 n1.2.1, ← e, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne n1.2.2.1 n1.2.2.2, Equiv.swap_apply_right, e,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne n1.1 n1.2.1]
      rw [e] at hd
      exact ⟨hd.trans hd', hd'⟩
  have h2 := inversions_of_descent hd₁
  have h3 := inversions_of_descent hd₂
  have e1 := inversions_redSwap m
  have e2 := inversions_redSwap m'
  have hbr : redSwap m' * redSwap m * redSwap m' = redSwap m * redSwap m' * redSwap m := by
    rw [mul_assoc, mul_assoc]
    rcases hadj with hm | hm
    · exact (crossingPerm_braid hm).symm
    · exact crossingPerm_braid hm
  set ρ := redSwap m * redSwap m' * redSwap m with hρ
  have p1 : inversions (redSwap m * redSwap m') =
      inversions (redSwap m') + inversions (redSwap m) :=
    inversions_crossingPerm_mul_adjacent hadj.symm
  have p2 : inversions (redSwap m' * redSwap m) =
      inversions (redSwap m) + inversions (redSwap m') :=
    inversions_crossingPerm_mul_adjacent hadj
  have hρ3 : inversions ρ = 3 := by
    have : inversions ρ = inversions (redSwap m' * redSwap m) + inversions (redSwap m) := by
      rw [hρ, mul_assoc]
      exact inversions_crossingPerm_mul_mul hadj
    omega
  have hπρ : π₀ * ρ = π₀ * redSwap m * redSwap m' * redSwap m := by simp only [hρ, mul_assoc]
  rw [← hπρ] at h3
  have e₃ : π₀ * ρ * ρ = π₀ := by
    rw [hπρ, hρ]
    simp only [← mul_assoc, mul_redSwap_mul_redSwap]
  have h₃ : inversions π₀ = inversions ρ + inversions (π₀ * ρ) := by omega
  refine (mulRange_le_of_second Q (τ := redSwap m' * redSwap m) (π₁ := ρ) hbr
    (ρ := π₀ * ρ) (π₂ := π₀ * redSwap m') ?_ e₃ (mul_redSwap_mul_redSwap π₀ m') (by omega)
    (by omega) h₃ hlm' (hs _ _ _ (by omega))).trans ?_
  · rw [← hbr]
    simp only [← mul_assoc, mul_redSwap_mul_redSwap]
  refine mulRange_le_of_first Q (τ := redSwap m * redSwap m') hρ.symm (π₂ := π₀ * redSwap m) ?_ e₃
    (mul_redSwap_mul_redSwap π₀ m) (by omega) (by omega) h₃ hlm
    (ht (by omega) _)
  rw [hρ]
  simp only [← mul_assoc, mul_redSwap_mul_redSwap]

end Step

section Range

variable (e : τ * σ = π) (hlen : inversions π = inversions σ + inversions τ)

/-- The algebra at the top keeps the span of the products. -/
theorem smul_mem_mulRange (a : TensorProductAlgebra Q lam ν) {x : BraidingBimodule Q lam π ν}
    (hx : x ∈ mulRange Q ν e lam hlen) : a • x ∈ mulRange Q ν e lam hlen := by
  subst e
  rw [mulRange_rfl] at hx ⊢
  exact smul_mem_braidingProduct hlen a hx

/-- The algebra at the bottom keeps the span of the products. -/
theorem op_smul_mem_mulRange (a : TensorProductAlgebra Q (lam ∘ ⇑π⁻¹) ν)
    {x : BraidingBimodule Q lam π ν} (hx : x ∈ mulRange Q ν e lam hlen) :
    MulOpposite.op a • x ∈ mulRange Q ν e lam hlen := by
  subst e
  rw [mulRange_rfl] at hx ⊢
  exact op_smul_mem_braidingProduct hlen a hx

/-- A stack with the first factor at the top has its class in the span of the products. -/
theorem braidingClass_append_mem_mulRange {D D' : List (WStendhalDiagram.Piece lam ν)}
    {s c t : StendhalTriple lam ν} (hD : IsStack D c t) (hr : IsReducedFor σ D) :
    braidingClass Q lam π ν (toSpan π (Finsupp.single (s, D ++ D', t) 1)) ∈
      mulRange Q ν e lam hlen := by
  subst e
  rw [mulRange_rfl]
  exact braidingClass_append_mem hlen hD hr

end Range

/-- Products without crossings in the first factor span. -/
theorem mulRange_one_eq_top (e : τ * 1 = π)
    (hlen : inversions π = inversions (1 : Equiv.Perm (Fin l)) + inversions τ) :
    mulRange Q ν e lam hlen = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := braidingClass_surjective Q x
  induction y using WStendhalModule.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
  | smul i c =>
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    obtain ⟨L, hL, hr, hi⟩ := exists_of_eq_toSpan (k := k) i
    rw [hi]
    have key := braidingMul_toSpan_single Q (lam₁ := lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) (τ := τ)
      e rfl hlen (D := []) (c := i.2.1) (t := i.2.1) rfl (isReducedFor_one fun _ h => by simp at h)
      (L.map (relabelPiece _)) ((i.1.relabel lam).relabel _) (i.2.1.relabel _) rfl
    have hmap : (L.map (relabelPiece (lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹))).map
        (relabelPiece lam) = L := by
      simp [List.map_map, Function.comp_def, relabelPiece_relabelPiece]
    rw [hmap] at key
    exact key ▸ braidingMul_mem_mulRange Q e rfl hlen _ _

/-- The inversions of a product are at most those of the factors together. -/
theorem inversions_mul_le (τ σ : Equiv.Perm (Fin l)) :
    inversions (τ * σ) ≤ inversions τ + inversions σ := by
  cases l with
  | zero => exact (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)).le.trans (Nat.zero_le _)
  | succ n =>
    simp only [inversions_eq_invCount]
    exact Garside.Perm.invCount_mul_le τ σ

/-- **The products span for one inversion more**, if they do for the triangles of crossings. -/
theorem ProductsSpan.succ {N : ℕ} (hs : ProductsSpan Q l ν N)
    (ht : 3 ≤ N → ∀ (lam : Fin l → I → ℕ) {m m' : Fin (l - 1)},
      (m' : ℕ) = m + 1 ∨ (m : ℕ) = m' + 1 →
        ∀ h : inversions (redSwap m * redSwap m' * redSwap m) =
          inversions (redSwap m) + inversions (redSwap m * redSwap m'),
            mulRange Q ν (rfl : redSwap m * redSwap m' * redSwap m = _) lam h = ⊤) :
    ProductsSpan Q l ν (N + 1) := by
  intro lam σ τ π e hlen hπ
  rcases Nat.lt_succ_iff_lt_or_eq.1 hπ with hlt | hN
  · exact hs lam e hlen hlt
  by_cases hσ : inversions σ = 0
  · obtain rfl := eq_one_of_inversions hσ
    exact mulRange_one_eq_top e hlen
  obtain ⟨m, hm⟩ := exists_descent_of_inversions hσ
  have h1 := inversions_of_descent hm
  have h2 := inversions_redSwap m
  have e₂ : τ * (σ * redSwap m) = π * redSwap m := by rw [← e, mul_assoc]
  have h3 := inversions_mul_le τ (σ * redSwap m)
  have h4 := inversions_mul_redSwap_le (π * redSwap m) m
  rw [mul_redSwap_mul_redSwap] at h4
  rw [e₂] at h3
  have hl : inversions π = inversions (redSwap m) + inversions (π * redSwap m) := by omega
  have htop : mulRange Q ν (mul_redSwap_mul_redSwap π m) lam hl = ⊤ := by
    refine eq_top_of_forall_descent Q (by omega) fun m' e' hl' => ?_
    rcases (by omega : m' = m ∨ ((m : ℕ) + 2 ≤ m' ∨ (m' : ℕ) + 2 ≤ m) ∨
      ((m' : ℕ) = m + 1 ∨ (m : ℕ) = m' + 1)) with rfl | hfar | hadj
    · exact le_rfl
    · exact mulRange_le_of_far hs hN hl hl' hfar
    · exact mulRange_le_of_adjacent hs hN hl hl' hadj fun h => ht h lam hadj
  exact top_unique (htop.ge.trans (mulRange_le_of_second Q (mul_redSwap_mul_redSwap σ m) e₂ e
    (mul_redSwap_mul_redSwap π m) h1 (by omega) hlen hl (hs _ _ _ (by omega))))

variable (Q l ν) in
/-- The products span below three inversions. -/
theorem productsSpan_three : ProductsSpan Q l ν 3 :=
  (((show ProductsSpan Q l ν 0 from fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)).succ
    (by omega)).succ (by omega)).succ (by omega)

end FurtherTheory.Webster
