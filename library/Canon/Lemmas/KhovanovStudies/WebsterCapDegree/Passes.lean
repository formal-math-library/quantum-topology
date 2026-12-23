import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.KhovanovStudies.Webster.InsertDescent
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Degrees of the strands that pass below a cap

A black strand of label `i` that is pulled from one side of the maximum of a cap to the other
crosses the two red ends and the black strands of the cap. For a reduced word of the longest
element and dual labels on the ends the degrees of these crossings add up to `0`, as the weights
of the ends and of the strands of the cap cancel.

## Main statements

* `KhovanovStudies.WebsterCapDegree.degree_pass_eq_zero`: the degrees add up to `0`.
* `KhovanovStudies.WebsterCapDegree.idem_mul_chainLeft_mem_grading`,
  `KhovanovStudies.WebsterCapDegree.idem_mul_chainRight_mem_grading`: the pulled strand has degree
  `0` below the maximum, in both directions.
-/

universe u v

namespace KhovanovStudies.WebsterCapDegree

open FoamCat.Webster KLR KLR.CupCap QuantumGroup FloerLinks.Webster.InsertDescent
open KLRAlgebra (Seq lo hi)

section Strands

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}
  {lam : Fin n → I → ℕ} {μ : Multiset I} (c : I → I → ℤ) (d : I → ℤ)

/-- A product of three factors is the sum of its parts at idempotents that add up to `1`. -/
theorem mul_mul_eq_sum_sum {R ι : Type*} [Semiring R] [Fintype ι] (e : ι → R)
    (h1 : ∑ i, e i = 1) (h2 : ∀ i, e i * e i = e i) (a A P B b : R) :
    a * (A * P * B) * b = ∑ u, ∑ v, a * A * e u * (e u * (P * e v)) * (e v * B * b) := by
  calc _ = a * A * (∑ u, e u) * P * (∑ v, e v) * (B * b) := by
        simp only [h1, mul_one, mul_assoc]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        conv_lhs => rw [← h2 u, ← h2 v]
        simp only [mul_assoc]

/-- A red strand and a black strand that do not cross between two arrangements leave nothing
between their idempotents. -/
theorem idem_redAt_idem_eq_zero {u v : StendhalTriple lam μ} {m : Fin n} (h₁ : ¬ v.Step m u)
    (h₂ : ¬ u.Step m v) :
    TensorProductAlgebra.idem Q lam u * redAt Q lam m * TensorProductAlgebra.idem Q lam v = 0 := by
  classical
  rw [redAt, finsum_eq_sum_of_fintype]
  refine ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans (Finset.sum_mul _ _ _)).trans
    (Finset.sum_eq_zero fun y _ => ?_)
  obtain ⟨⟨a, b⟩, hab⟩ := y
  have hz : ∀ {a' b' : StendhalTriple lam μ} (X : StendhalAlgebra Q lam μ), u ≠ a' ∨ b' ≠ v →
      StendhalAlgebra.idem Q lam u * (StendhalAlgebra.idem Q lam a' * X *
        StendhalAlgebra.idem Q lam b') * StendhalAlgebra.idem Q lam v = 0 := by
    rintro a' b' X (z | z)
    · simp only [← mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ z, zero_mul]
    · simp only [mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ z, mul_zero]
  simp only [TensorProductAlgebra.idem, mul_add, add_mul, ← map_mul]
  rw [← StendhalAlgebra.idem_mul_up_mul_idem Q _ hab,
    ← StendhalAlgebra.idem_mul_down_mul_idem Q _ hab, hz _ ?_, hz _ ?_, map_zero, add_zero]
  all_goals
    by_contra hc
    push Not at hc
    obtain ⟨rfl, rfl⟩ := hc
    first
      | exact h₁ hab
      | exact h₂ hab

/-- Between two arrangements a red crossing has the degree of the strand that crosses. -/
theorem idem_redAt_idem_mem_grading {u v : StendhalTriple lam μ} {m : Fin n} {e : ℤ}
    (h₁ : ∀ h : v.Step m u, d (v.seq h.strand) * lam m (v.seq h.strand) = e)
    (h₂ : ∀ h : u.Step m v, d (u.seq h.strand) * lam m (u.seq h.strand) = e) :
    TensorProductAlgebra.idem Q lam u * redAt Q lam m * TensorProductAlgebra.idem Q lam v ∈
      TensorProductAlgebra.grading c d Q lam μ e := by
  by_cases hv : v.Step m u
  · rw [(idem_redAt_idem Q hv).1, ← h₁ hv]
    exact TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.up_mem_grading Q _ _ _ hv)
  · by_cases hu : u.Step m v
    · rw [(idem_redAt_idem Q hu).2, ← h₂ hu]
      exact TensorProductAlgebra.mk_mem_grading Q _ _ _
        (StendhalAlgebra.down_mem_grading Q _ _ _ hu)
    · rw [idem_redAt_idem_eq_zero hv hu]
      exact zero_mem _

/-- Two black strands with a red strand between them are not crossed. -/
theorem crossAt_idem_eq_zero {b : Fin (Multiset.card μ - 1)} {v : StendhalTriple lam μ}
    (h : ¬ v.Adjacent b) :
    crossAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam v = 0 := by
  classical
  rw [crossAt, dif_pos b.isLt, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun u _ => ?_)
  rw [← StendhalAlgebra.cross_mul_idem Q lam _ u.1 u.2, TensorProductAlgebra.idem, ← map_mul,
    mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ (fun e : u.1 = v => h (e ▸ u.2)), mul_zero,
    map_zero]

/-- A crossing leads to the exchanged arrangement. -/
theorem idem_swap_crossAt (b : Fin (Multiset.card μ - 1)) (v : StendhalTriple lam μ) :
    TensorProductAlgebra.idem Q lam (v.swap b) *
        (crossAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam v) =
      crossAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam v := by
  by_cases h : v.Adjacent b
  · rw [crossAt_mul Q h, TensorProductAlgebra.idem, ← map_mul]
    exact congrArg _ (StendhalAlgebra.idem_mul_cross Q _ _ _ h)
  · rw [crossAt_idem_eq_zero h, mul_zero]

/-- A crossing at one arrangement has the degree of its two strands. -/
theorem crossAt_idem_mem_grading (b : Fin (Multiset.card μ - 1)) (v : StendhalTriple lam μ) :
    crossAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam v ∈
      TensorProductAlgebra.grading c d Q lam μ (-c (v.seq (lo b)) (v.seq (hi b))) := by
  by_cases h : v.Adjacent b
  · rw [crossAt_mul Q h]
    exact TensorProductAlgebra.mk_mem_grading Q _ _ _
      (StendhalAlgebra.cross_mem_grading Q _ _ _ b v h)
  · rw [crossAt_idem_eq_zero h]
    exact zero_mem _

/-- An idempotent has degree `0`. -/
theorem idem_mem (s : StendhalTriple lam μ) :
    TensorProductAlgebra.idem Q lam s ∈ TensorProductAlgebra.grading c d Q lam μ 0 :=
  TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.idem_mem_grading Q _ _ _ s)

/-- The strand in the place `p + m` that crosses the `m` strands on its left: it goes to the place
`p`, its crossings add up, and red strands in its way make it zero. -/
theorem exists_chain_left (p : ℕ) : ∀ (m : ℕ) (v : StendhalTriple lam μ)
    (hp : p + m < Multiset.card μ),
    ∃ v' : StendhalTriple lam μ, v'.kappa = v.kappa ∧
      v'.seq ⟨p, by omega⟩ = v.seq ⟨p + m, hp⟩ ∧
      TensorProductAlgebra.idem Q lam v' *
          (((List.range m).map fun r => crossAt Q lam (p + r)).prod *
            TensorProductAlgebra.idem Q lam v) =
        ((List.range m).map fun r => crossAt Q lam (p + r)).prod *
          TensorProductAlgebra.idem Q lam v ∧
      ((List.range m).map fun r => crossAt Q lam (p + r)).prod *
          TensorProductAlgebra.idem Q lam v ∈
        TensorProductAlgebra.grading c d Q lam μ
          (∑ r : Fin m, -c (v.seq ⟨p + r, by omega⟩) (v.seq ⟨p + m, hp⟩)) ∧
      ((∃ r, p < (v.kappa r : ℕ) ∧ (v.kappa r : ℕ) ≤ p + m) →
        ((List.range m).map fun r => crossAt Q lam (p + r)).prod *
          TensorProductAlgebra.idem Q lam v = 0) := by
  intro m
  induction m with
  | zero =>
    intro v hp
    refine ⟨v, rfl, rfl, ?_, ?_, fun ⟨r, h1, h2⟩ => by omega⟩
    · simp only [List.range_zero, List.map_nil, List.prod_nil, one_mul]
      exact TensorProductAlgebra.idem_mul_idem Q lam v
    · simp only [List.range_zero, List.map_nil, List.prod_nil, one_mul, Finset.univ_eq_empty,
        Finset.sum_empty]
      exact idem_mem c d v
  | succ m ih =>
    intro v hp
    let b : Fin (Multiset.card μ - 1) := ⟨p + m, by omega⟩
    have hlast : (v.swap b).seq ⟨p + m, by omega⟩ = v.seq ⟨p + (m + 1), hp⟩ := by
      show v.seq (Equiv.swap (lo b) (hi b) (lo b)) = _
      rw [Equiv.swap_apply_left]
      exact congrArg v.seq (Fin.ext (KLRAlgebra.hi_val b))
    have hkeep : ∀ r : Fin m, (v.swap b).seq ⟨p + r, by omega⟩ = v.seq ⟨p + r, by omega⟩ := by
      intro r
      show v.seq (Equiv.swap (lo b) (hi b) _) = _
      rw [Equiv.swap_apply_of_ne_of_ne] <;>
      · intro e
        have := congrArg Fin.val e
        simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val, b] at this
        omega
    obtain ⟨v', hk, hi', hfix, hdeg, hzero⟩ := ih (v.swap b) (by omega)
    have e : ((List.range (m + 1)).map fun r => crossAt Q lam (p + r)).prod *
          TensorProductAlgebra.idem Q lam v =
        ((List.range m).map fun r => crossAt Q lam (p + r)).prod *
          TensorProductAlgebra.idem Q lam (v.swap b) *
          (crossAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam v) := by
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_assoc, mul_assoc, idem_swap_crossAt]
    refine ⟨v', hk, hi'.trans hlast, ?_, ?_, fun ⟨r, h1, h2⟩ => ?_⟩
    · rw [e, ← mul_assoc, hfix]
    · rw [e, Fin.sum_univ_castSucc]
      have h := TensorProductAlgebra.mul_mem_grading Q lam c d hdeg
        (crossAt_idem_mem_grading c d b v)
      have hlo : v.seq (lo b) = v.seq ⟨p + m, by omega⟩ :=
        congrArg v.seq (Fin.ext (KLRAlgebra.lo_val b))
      have hhi : v.seq (hi b) = v.seq ⟨p + (m + 1), hp⟩ :=
        congrArg v.seq (Fin.ext (KLRAlgebra.hi_val b))
      rw [hlo, hhi] at h
      refine (congrArg (fun a : ℤ => _ ∈ TensorProductAlgebra.grading c d Q lam μ a) ?_).mp h
      congr 1
      exact Finset.sum_congr rfl fun r _ => congrArg Neg.neg (congrArg₂ c (hkeep r) hlast)
    · rw [e]
      by_cases h : (v.kappa r : ℕ) ≤ p + m
      · rw [hzero ⟨r, h1, h⟩, zero_mul]
      · rw [crossAt_idem_eq_zero (v := v) (b := b) fun ha => ha r
          (show (v.kappa r : ℕ) = (b : ℕ) + 1 by simp only [b]; omega), mul_zero]

/-- The strand in the place `p` that crosses the `m` strands on its right: it goes to the place
`p + m`, its crossings add up, and red strands in its way make it zero. -/
theorem exists_chain_right (p : ℕ) : ∀ (m : ℕ) (v : StendhalTriple lam μ)
    (hp : p + m < Multiset.card μ),
    ∃ v' : StendhalTriple lam μ, v'.kappa = v.kappa ∧
      v'.seq ⟨p + m, hp⟩ = v.seq ⟨p, by omega⟩ ∧
      (∀ q, p + m < (q : Fin (Multiset.card μ)).val → v'.seq q = v.seq q) ∧
      TensorProductAlgebra.idem Q lam v' *
          (((List.range m).reverse.map fun r => crossAt Q lam (p + r)).prod *
            TensorProductAlgebra.idem Q lam v) =
        ((List.range m).reverse.map fun r => crossAt Q lam (p + r)).prod *
          TensorProductAlgebra.idem Q lam v ∧
      ((List.range m).reverse.map fun r => crossAt Q lam (p + r)).prod *
          TensorProductAlgebra.idem Q lam v ∈
        TensorProductAlgebra.grading c d Q lam μ
          (∑ r : Fin m, -c (v.seq ⟨p, by omega⟩) (v.seq ⟨p + (r + 1), by omega⟩)) ∧
      ((∃ r, p < (v.kappa r : ℕ) ∧ (v.kappa r : ℕ) ≤ p + m) →
        ((List.range m).reverse.map fun r => crossAt Q lam (p + r)).prod *
          TensorProductAlgebra.idem Q lam v = 0) := by
  intro m
  induction m with
  | zero =>
    intro v hp
    refine ⟨v, rfl, rfl, fun _ _ => rfl, ?_, ?_, fun ⟨r, h1, h2⟩ => by omega⟩
    · simp only [List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil, one_mul]
      exact TensorProductAlgebra.idem_mul_idem Q lam v
    · simp only [List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil, one_mul,
        Finset.univ_eq_empty, Finset.sum_empty]
      exact idem_mem c d v
  | succ m ih =>
    intro v hp
    let b : Fin (Multiset.card μ - 1) := ⟨p + m, by omega⟩
    obtain ⟨v', hk, hi', hkeep, hfix, hdeg, hzero⟩ := ih v (by omega)
    have hlo : v'.seq (lo b) = v.seq ⟨p, by omega⟩ :=
      (congrArg v'.seq (Fin.ext (KLRAlgebra.lo_val b))).trans hi'
    have hhi : v'.seq (hi b) = v.seq ⟨p + (m + 1), hp⟩ :=
      (congrArg v'.seq (Fin.ext (KLRAlgebra.hi_val b))).trans
        (hkeep ⟨p + (m + 1), hp⟩ (show p + m < p + (m + 1) by omega))
    have e : ((List.range (m + 1)).reverse.map fun r => crossAt Q lam (p + r)).prod *
          TensorProductAlgebra.idem Q lam v =
        crossAt Q lam (b : ℕ) * TensorProductAlgebra.idem Q lam v' *
          (((List.range m).reverse.map fun r => crossAt Q lam (p + r)).prod *
            TensorProductAlgebra.idem Q lam v) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons, mul_assoc, mul_assoc, hfix]
    refine ⟨v'.swap b, hk, ?_, fun q hq => ?_, ?_, ?_, fun ⟨r, h1, h2⟩ => ?_⟩
    · show v'.seq (Equiv.swap (lo b) (hi b) ⟨p + (m + 1), hp⟩) = _
      rw [show (⟨p + (m + 1), hp⟩ : Fin (Multiset.card μ)) = hi b from
        Fin.ext (KLRAlgebra.hi_val b).symm, Equiv.swap_apply_right]
      exact hlo
    · show v'.seq (Equiv.swap (lo b) (hi b) q) = _
      rw [Equiv.swap_apply_of_ne_of_ne ?_ ?_]
      · exact hkeep q (by omega)
      all_goals
        intro e
        have := congrArg Fin.val e
        simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val, b] at this
        omega
    · rw [e, ← mul_assoc, idem_swap_crossAt]
    · rw [e, Fin.sum_univ_castSucc, add_comm]
      have h := TensorProductAlgebra.mul_mem_grading Q lam c d
        (crossAt_idem_mem_grading c d b v') hdeg
      rw [hlo, hhi] at h
      exact h
    · rw [e]
      by_cases h : (v.kappa r : ℕ) ≤ p + m
      · rw [hzero ⟨r, h1, h⟩, mul_zero]
      · rw [crossAt_idem_eq_zero (v := v') (b := b) fun ha => ha r
          (show (v'.kappa r : ℕ) = (b : ℕ) + 1 by rw [hk]; simp only [b]; omega), zero_mul]

end Strands

section Weight

variable {I : Type u} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- The pairings with a divided sequence add up to those with its simple roots. -/
theorem sum_map_cartan_divContent (C : CartanDatum I) (i : I) : ∀ L : List (I × ℕ),
    ((KLRAlgebra.divContent L).map (C.cartan i)).sum =
      (L.map fun p => (p.2 : ℤ) • C.simpleRoot p.1).sum i
  | [] => by simp [KLRAlgebra.divContent]
  | p :: L => by
    simp [KLRAlgebra.divContent, sum_map_cartan_divContent C i L, Multiset.map_nsmul,
      Multiset.sum_nsmul, CartanDatum.simpleRoot]

variable {C : CartanDatum I} {w : List I}

/-- The degrees of the crossings of a strand with the ends of a cap and with its strands add up
to `0`, when the word is a reduced word of the longest element. -/
theorem degree_pass_eq_zero (D : ℕ) (hw : C.IsLongestWord w) (lam : I → ℕ) (i : I) :
    symmetrizer C D i * lam i + symmetrizer C D i * dualWeight C w lam i -
      ((content C w lam).map (form C D i)).sum = 0 := by
  have h := congrFun (sum_extremalSequence C (CartanDatum.IsLongestWord.isFiniteType C hw) lam
    [] w hw.1) i
  simp only [List.reverse_nil, List.nil_append, CartanDatum.weightWord, List.foldr_nil] at h
  have hroot : (lam i : ℤ) + dualWeight C w lam i -
      ((content C w lam).map (C.cartan i)).sum = 0 := by
    rw [content_eq_divContent, sum_map_cartan_divContent, natCast_dualWeight C hw, h,
      Pi.sub_apply]
    simp only [CartanDatum.weightWord]
    ring
  have hform : ((content C w lam).map (form C D i)).sum =
      symmetrizer C D i * ((content C w lam).map (C.cartan i)).sum := by
    rw [← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun m _ => ?_)
    simp only [form, symmetrizer, CartanDatum.pairing]
    ring
  rw [hform]
  linear_combination (symmetrizer C D i) * hroot

end Weight

section Places

variable {I : Type u} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
  {ν g : Multiset I} (x : CapPlace lamPlus j ν)

/-- The left end of a cap. -/
theorem redEnd_zero : redEnd j 0 = j.castSucc :=
  Fin.ext (by simp [redEnd])

/-- The right end of a cap. -/
theorem redEnd_one : redEnd j 1 = j.succ :=
  Fin.ext (by simp [redEnd])

/-- The place below a cap of a strand above it is in range. -/
theorem outerPlace_lt (b : Fin (Multiset.card ν)) :
    outerPlace x g b < Multiset.card (ν + g) := by
  rw [Multiset.card_add, outerPlace]
  split_ifs <;> omega

/-- A strand from above the cap keeps its label below it. -/
theorem seq_outerPlace (s : StendhalTriple (capPair lamPlus j) g) {b : Fin (Multiset.card ν)}
    {B : Fin (Multiset.card (ν + g))} (hB : (B : ℕ) = outerPlace x g b) :
    (insertTriple x s).seq B = x.triple.seq b := by
  have h := getElem?_seq x s B
  have hp := pos_le x
  have hb := b.isLt
  rw [getElem?_insertList, hB, outerPlace] at h
  have hv : (List.ofFn x.triple.seq.1)[(b : ℕ)]? = some (x.triple.seq b) := by simp [hb]
  refine Option.some_injective _ (h.trans ?_)
  by_cases hlt : (b : ℕ) < x.pos
  · simp only [if_pos hlt, hv]
  · simp only [if_neg hlt]
    rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, hv]

end Places

section Passes

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}
  {x y : CapPlace lamPlus j ν}

omit [Fintype I] [DecidableEq I] in
/-- An element right of which stands the idempotent between the red ends is homogeneous if its
parts at the arrangements are. -/
theorem mul_capIdem_mem {e : ℤ} {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (h : ∀ s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j),
      (s.kappa 0 : ℕ) = 0 → (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j) →
      z * TensorProductAlgebra.idem Q lamPlus (insertTriple y s) ∈
        grading C Q D lamPlus (ν + capContent C w lamPlus j) e) :
    z * capIdem C Q w y ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) e := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  exact (congrArg (· ∈ _) (Finset.mul_sum _ _ _)).mpr (sum_mem fun s _ => h s.1 s.2.1 s.2.2)

omit [Fintype I] [DecidableEq I] in
/-- A product of three factors is homogeneous if all its parts between arrangements are. -/
theorem between_mem {n : ℕ} {lam : Fin n → I → ℕ} {μ : Multiset I} {e : ℤ}
    {A P B : TensorProductAlgebra Q lam μ} {T S : StendhalTriple lam μ}
    (h : ∀ u v : StendhalTriple lam μ,
      TensorProductAlgebra.idem Q lam T * A * TensorProductAlgebra.idem Q lam u *
          (TensorProductAlgebra.idem Q lam u * (P * TensorProductAlgebra.idem Q lam v)) *
          (TensorProductAlgebra.idem Q lam v * B * TensorProductAlgebra.idem Q lam S) ∈
        grading C Q D lam μ e) :
    TensorProductAlgebra.idem Q lam T * (A * P * B) * TensorProductAlgebra.idem Q lam S ∈
      grading C Q D lam μ e := by
  rw [mul_mul_eq_sum_sum (TensorProductAlgebra.idem Q lam) (TensorProductAlgebra.sum_idem Q lam)
    (TensorProductAlgebra.idem_mul_idem Q lam)]
  exact sum_mem fun u _ => sum_mem fun v _ => h u v

variable (hw : C.IsLongestWord w) (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc))

include hw hdual in
/-- The degrees met by a strand that passes below the cap add up to `0`. -/
theorem degree_arrangement_eq_zero (i : I)
    (s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :
    symmetrizer C D i * lamPlus j.castSucc i + symmetrizer C D i * lamPlus j.succ i +
      ∑ r, -form C D i (s.seq r) = 0 := by
  rw [Finset.sum_neg_distrib, hdual, ← sub_eq_add_neg]
  have hs : ∑ r, form C D i (s.seq r) = ((capContent C w lamPlus j).map (form C D i)).sum := by
    conv_rhs => rw [← s.seq.2, Multiset.map_map]
    rfl
  rw [hs]
  exact degree_pass_eq_zero D hw (lamPlus j.castSucc) i

include hw hdual in
/-- A strand pulled from the right of the maximum at `y` to the left of the maximum at `x` has
degree `0` below the maximum. -/
theorem idem_mul_chainLeft_mem_grading {b : Fin (Multiset.card ν)} (hp : y.Passes x b)
    (t : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :
    TensorProductAlgebra.idem Q lamPlus (insertTriple x t) *
        (redAt Q lamPlus j.castSucc *
            ((List.range (Multiset.card (capContent C w lamPlus j))).map
              fun i => crossAt Q lamPlus (y.pos + i)).prod *
            redAt Q lamPlus j.succ * capIdem C Q w y) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := by
  rw [← mul_assoc]
  refine mul_capIdem_mem fun s hs0 hs1 => between_mem fun u v => ?_
  obtain ⟨hy, hx⟩ : y.pos = b ∧ x.pos = b + 1 := hp
  have hb := b.isLt
  have hcard : (b : ℕ) + Multiset.card (capContent C w lamPlus j) <
      Multiset.card (ν + capContent C w lamPlus j) := by
    rw [Multiset.card_add]; omega
  obtain ⟨v', hk, hi', hfix, hdeg, hzero⟩ :=
    exists_chain_left (Q := Q) (form C D) (symmetrizer C D) b
      (Multiset.card (capContent C w lamPlus j)) v hcard
  have hv0 : v'.kappa = v.kappa := hk
  rw [hy]
  by_cases hu : u = v'
  swap
  · rw [← hfix, ← mul_assoc (TensorProductAlgebra.idem Q lamPlus u),
      TensorProductAlgebra.idem_mul_idem_of_ne Q lamPlus hu, zero_mul, mul_zero, zero_mul]
    exact zero_mem _
  subst hu
  by_cases hB : (insertTriple y s).Step j.succ v ∨ v.Step j.succ (insertTriple y s)
  swap
  · push Not at hB
    rw [idem_redAt_idem_eq_zero hB.1 hB.2, mul_zero]
    exact zero_mem _
  by_cases hA : u.Step j.castSucc (insertTriple x t) ∨ (insertTriple x t).Step j.castSucc u
  swap
  · push Not at hA
    rw [idem_redAt_idem_eq_zero hA.1 hA.2, zero_mul, zero_mul]
    exact zero_mem _
  have hne : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  have hT0 := kappa_redEnd x t 0
  have hT1 := kappa_redEnd x t 1
  have hS0 := kappa_redEnd y s 0
  have hS1 := kappa_redEnd y s 1
  simp only [redEnd_zero, redEnd_one, hs0, hs1, hx, hy] at hT0 hT1 hS0 hS1
  have hv1 : (v.kappa j.castSucc : ℕ) = b := by
    rcases hB with h | h <;> have := congrArg Fin.val (h.2.2 j.castSucc hne) <;> omega
  have hu2 : ((insertTriple x t).kappa j.succ : ℕ) = v.kappa j.succ := by
    rcases hA with h | h <;> have := congrArg Fin.val (h.2.2 j.succ hne.symm) <;>
      rw [hv0] at * <;> omega
  rcases hB with hB | hB
  swap
  · have h : (insertTriple y s).kappa j.succ = (v.kappa j.succ : ℕ) + 1 := hB.2.1
    have hle := (t.kappa 1).isLt
    rw [hzero ⟨j.succ, by omega, by omega⟩, mul_zero, mul_zero, zero_mul]
    exact zero_mem _
  rcases hA with hA | hA
  swap
  · have h : (u.kappa j.castSucc : ℕ) = (insertTriple x t).kappa j.castSucc + 1 := hA.2.1
    rw [hv0] at h
    omega
  set i := v.seq ⟨b + Multiset.card (capContent C w lamPlus j), hcard⟩ with hidef
  have hvseq : v.seq = (insertTriple y s).seq := hB.1
  have hBlab : (insertTriple y s).seq hB.strand = i := by
    rw [hidef, hvseq]
    refine congrArg _ (Fin.ext ?_)
    show ((insertTriple y s).kappa j.succ : ℕ) = _
    omega
  have hAlab : u.seq hA.strand = i := by
    refine Eq.trans (congrArg u.seq (Fin.ext ?_)) hi'
    show (u.kappa j.castSucc : ℕ) = b
    rw [hv0, hv1]
  have hcrossed : ∀ r : Fin (Multiset.card (capContent C w lamPlus j)),
      v.seq ⟨b + r, by omega⟩ = s.seq r := by
    intro r
    rw [hvseq, ← seq_place y s r]
    exact congrArg _ (Fin.ext (show (b : ℕ) + r = y.pos + r by omega))
  have hdeg' : ((List.range (Multiset.card (capContent C w lamPlus j))).map
        fun r => crossAt Q lamPlus ((b : ℕ) + r)).prod * TensorProductAlgebra.idem Q lamPlus v ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) (∑ r, -form C D i (s.seq r)) := by
    refine Eq.mp (congrArg (fun e => _ ∈ grading C Q D lamPlus _ e) ?_) hdeg
    exact Finset.sum_congr rfl fun r _ => by rw [hcrossed, form_comm]
  rw [hfix]
  refine (congrArg (fun e => _ ∈ grading C Q D lamPlus _ e)
    ((add_right_comm _ _ _).trans (degree_arrangement_eq_zero hw hdual (D := D) i s))).mp
      (TensorProductAlgebra.mul_mem_grading Q lamPlus _ _
        (TensorProductAlgebra.mul_mem_grading Q lamPlus _ _
          (idem_redAt_idem_mem_grading _ _ (fun _ => by rw [hAlab])
            fun h => absurd h (not_step_back hA)) hdeg')
        (idem_redAt_idem_mem_grading _ _ (fun _ => by rw [hBlab])
            fun h => absurd h (not_step_back hB)))

include hw hdual in
/-- A strand pulled from the left of the maximum at `y` to the right of the maximum at `x` has
degree `0` below the maximum. -/
theorem idem_mul_chainRight_mem_grading {b : Fin (Multiset.card ν)} (hp : x.Passes y b)
    (t : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :
    TensorProductAlgebra.idem Q lamPlus (insertTriple x t) *
        (redAt Q lamPlus j.succ *
            ((List.range (Multiset.card (capContent C w lamPlus j))).reverse.map
              fun i => crossAt Q lamPlus (x.pos + i)).prod *
            redAt Q lamPlus j.castSucc * capIdem C Q w y) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := by
  rw [← mul_assoc]
  refine mul_capIdem_mem fun s hs0 hs1 => between_mem fun u v => ?_
  obtain ⟨hx, hy⟩ : x.pos = b ∧ y.pos = b + 1 := hp
  have hb := b.isLt
  have hcard : (b : ℕ) + Multiset.card (capContent C w lamPlus j) <
      Multiset.card (ν + capContent C w lamPlus j) := by
    rw [Multiset.card_add]; omega
  obtain ⟨v', hk, hi', -, hfix, hdeg, hzero⟩ :=
    exists_chain_right (Q := Q) (form C D) (symmetrizer C D) b
      (Multiset.card (capContent C w lamPlus j)) v hcard
  have hv0 : v'.kappa = v.kappa := hk
  rw [hx]
  by_cases hu : u = v'
  swap
  · rw [← hfix, ← mul_assoc (TensorProductAlgebra.idem Q lamPlus u),
      TensorProductAlgebra.idem_mul_idem_of_ne Q lamPlus hu, zero_mul, mul_zero, zero_mul]
    exact zero_mem _
  subst hu
  by_cases hB : v.Step j.castSucc (insertTriple y s) ∨ (insertTriple y s).Step j.castSucc v
  swap
  · push Not at hB
    rw [idem_redAt_idem_eq_zero hB.2 hB.1, mul_zero]
    exact zero_mem _
  by_cases hA : (insertTriple x t).Step j.succ u ∨ u.Step j.succ (insertTriple x t)
  swap
  · push Not at hA
    rw [idem_redAt_idem_eq_zero hA.2 hA.1, zero_mul, zero_mul]
    exact zero_mem _
  have hne : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  have hT0 := kappa_redEnd x t 0
  have hT1 := kappa_redEnd x t 1
  have hS0 := kappa_redEnd y s 0
  have hS1 := kappa_redEnd y s 1
  simp only [redEnd_zero, redEnd_one, hs0, hs1, hx, hy] at hT0 hT1 hS0 hS1
  have hv1 : (v.kappa j.succ : ℕ) = b + 1 + Multiset.card (capContent C w lamPlus j) := by
    rcases hB with h | h <;> have := congrArg Fin.val (h.2.2 j.succ hne.symm) <;> omega
  have hu2 : ((insertTriple x t).kappa j.castSucc : ℕ) = v.kappa j.castSucc := by
    rcases hA with h | h <;> have := congrArg Fin.val (h.2.2 j.castSucc hne) <;>
      rw [hv0] at * <;> omega
  rcases hB with hB | hB
  swap
  · have h : (v.kappa j.castSucc : ℕ) = (insertTriple y s).kappa j.castSucc + 1 := hB.2.1
    have hle := (t.kappa 0).isLt
    rw [hzero ⟨j.castSucc, by omega, by omega⟩, mul_zero, mul_zero, zero_mul]
    exact zero_mem _
  rcases hA with hA | hA
  swap
  · have h : ((insertTriple x t).kappa j.succ : ℕ) = u.kappa j.succ + 1 := hA.2.1
    have hle := (t.kappa 1).isLt
    rw [hv0] at h
    omega
  set i := v.seq ⟨b, by omega⟩ with hidef
  have hvseq : v.seq = (insertTriple y s).seq := hB.1.symm
  have hBlab : v.seq hB.strand = i := by
    rw [hidef]
    refine congrArg _ (Fin.ext ?_)
    show (v.kappa j.castSucc : ℕ) = (b : ℕ)
    have h : ((insertTriple y s).kappa j.castSucc : ℕ) = v.kappa j.castSucc + 1 := hB.2.1
    omega
  have hAlab : (insertTriple x t).seq hA.strand = i := by
    refine Eq.trans ?_ hi'
    rw [hA.1]
    refine congrArg _ (Fin.ext ?_)
    show ((insertTriple x t).kappa j.succ : ℕ) = b + Multiset.card (capContent C w lamPlus j)
    have h : (u.kappa j.succ : ℕ) = (insertTriple x t).kappa j.succ + 1 := hA.2.1
    rw [hv0] at h
    omega
  have hcrossed : ∀ r : Fin (Multiset.card (capContent C w lamPlus j)),
      v.seq ⟨b + (r + 1), by omega⟩ = s.seq r := by
    intro r
    rw [hvseq, ← seq_place y s r]
    exact congrArg _ (Fin.ext (show (b : ℕ) + (r + 1) = y.pos + r by omega))
  have hdeg' : ((List.range (Multiset.card (capContent C w lamPlus j))).reverse.map
        fun r => crossAt Q lamPlus ((b : ℕ) + r)).prod * TensorProductAlgebra.idem Q lamPlus v ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) (∑ r, -form C D i (s.seq r)) := by
    refine Eq.mp (congrArg (fun e => _ ∈ grading C Q D lamPlus _ e) ?_) hdeg
    exact Finset.sum_congr rfl fun r _ => by rw [hcrossed]
  rw [hfix]
  refine (congrArg (fun e => _ ∈ grading C Q D lamPlus _ e) ?_).mp
      (TensorProductAlgebra.mul_mem_grading Q lamPlus _ _
        (TensorProductAlgebra.mul_mem_grading Q lamPlus _ _
          (idem_redAt_idem_mem_grading _ _ (fun h => absurd h (not_step_back hA))
            fun _ => by rw [hAlab]) hdeg')
        (idem_redAt_idem_mem_grading _ _ (fun h => absurd h (not_step_back hB))
            fun _ => by rw [hBlab]))
  linear_combination degree_arrangement_eq_zero hw hdual (D := D) i s

end Passes

end KhovanovStudies.WebsterCapDegree
