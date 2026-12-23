import Canon.Lemmas.Garside.Inversion
import Canon.Lemmas.KLR.Spanning
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Linear independence of the products `τ_w x^e 1_i` in `R(ν)`

Let `ρ` be a representation of `R(ν)` on `⨁_i k[x_0, …, x_{m-1}]`, the sum over the sequences
`i` of `ν`, in which `1_i` is the projection to the summand `i`, `x_b` is the multiplication by
`x_b`, and `τ_{a,i}` takes `f` in the summand `i` to `(α s_a(f) + β f) / (x_a - x_{a+1})` in the
summand `s_a i`, with `α ≠ 0` and with `β = 0` unless `s_a i = i` (the polynomial representation
of Khovanov and Lauda has this form). Then for every family of reduced words with distinct
permutations the products `τ_w x^e 1_i` are linearly independent
(`KLRAlgebra.linearIndependent_tauWord_mul_dotMonomial_mul_idem`), and so are their operators
(`KLRAlgebra.linearIndependent_map_tauWord_mul_dotMonomial_mul_idem`).

The proof writes the operator of a word as `∑_v c_v v`, a combination of the permutations of the
variables with coefficients that are polynomials divided by a power of the symmetric polynomial
`∏_{a ≠ b} (x_a - x_b)` (`KLRAlgebra.IsTwisted`). Such an expression is unique, by Dedekind's
independence of characters (`KLRAlgebra.IsTwisted.eq_zero`), and the operator of a reduced word
has a nonzero coefficient at the permutation of the word, the only one in its support with as
many inversions as the word has letters (`KLRAlgebra.exists_isTwisted_tauWord`).
-/

universe u v

open MvPolynomial

open Garside.Perm (invCount inversions mem_inversions invCount_one)

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

section Rename

variable {n : ℕ}

/-- Dedekind's independence of characters for the permutations of the variables: if
`∑_v c_v v(f) = 0` for every polynomial `f`, then every `c_v` is zero. -/
theorem eq_zero_of_sum_mul_rename_eq_zero [IsDomain k]
    (c : Equiv.Perm (Fin n) → MvPolynomial (Fin n) k)
    (h : ∀ f : MvPolynomial (Fin n) k, ∑ v, c v * rename v f = 0) : c = 0 := by
  have hinj : Function.Injective
      (fun v : Equiv.Perm (Fin n) => ((rename (R := k) v : MvPolynomial (Fin n) k →ₐ[k] _) :
        MvPolynomial (Fin n) k →* MvPolynomial (Fin n) k)) := by
    intro v w hvw
    ext i
    have h1 := DFunLike.congr_fun hvw (X i)
    simp only [MonoidHom.coe_coe, rename_X] at h1
    exact congrArg Fin.val (X_injective h1)
  have hli := (linearIndependent_monoidHom (MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k)).comp _ hinj
  rw [Fintype.linearIndependent_iff] at hli
  funext v
  refine hli c ?_ v
  funext f
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h f

variable (n k) in
/-- The product of the differences `x_a - x_b` over the ordered pairs `a ≠ b`: a symmetric
polynomial that every `x_a - x_b` divides. -/
noncomputable def pairDisc : MvPolynomial (Fin n) k :=
  ∏ a : Fin n, ∏ b : Fin n, if a = b then 1 else X a - X b

/-- The product of the differences `x_a - x_b`, `a ≠ b`, is invariant under every permutation of the
variables. -/
theorem rename_pairDisc (v : Equiv.Perm (Fin n)) : rename v (pairDisc k n) = pairDisc k n := by
  unfold pairDisc
  rw [map_prod, ← Equiv.prod_comp v fun a => ∏ b : Fin n, if a = b then 1 else X a - X b]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_prod, ← Equiv.prod_comp v fun b => if v a = b then 1 else X (v a) - X b]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · rw [if_pos hab, if_pos (congrArg v hab), map_one]
  · rw [if_neg hab, if_neg fun h => hab (v.injective h), map_sub, rename_X, rename_X]

/-- Over a domain the product of the differences `x_a - x_b`, `a ≠ b`, is not zero. -/
theorem pairDisc_ne_zero [IsDomain k] : pairDisc k n ≠ 0 := by
  unfold pairDisc
  refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b _ => ?_
  by_cases hab : a = b
  · rw [if_pos hab]
    exact one_ne_zero
  · rw [if_neg hab]
    exact fun h => hab (X_injective (sub_eq_zero.1 h))

/-- Every difference `x_a - x_b` with `a ≠ b` divides the product of all these differences. -/
theorem X_sub_X_dvd_pairDisc {a b : Fin n} (hab : a ≠ b) :
    (X a - X b : MvPolynomial (Fin n) k) ∣ pairDisc k n := by
  unfold pairDisc
  refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
  refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
  rw [if_neg hab]

/-- Exchanging two neighbouring values `a`, `a + 1` of a permutation creates no inversion other
than the pair of their positions. -/
theorem inversions_swap_mul_subset {a b : Fin n} (hab : b.1 = a.1 + 1)
    (v : Equiv.Perm (Fin n)) :
    inversions (Equiv.swap a b * v) ⊆ insert (v.symm a, v.symm b) (inversions v) := by
  rintro ⟨p, q⟩ hp
  rw [mem_inversions] at hp
  obtain ⟨hpq, hlt⟩ := hp
  rw [Finset.mem_insert, mem_inversions]
  by_cases hv : v q < v p
  · exact Or.inr ⟨hpq, hv⟩
  · refine Or.inl ?_
    have hne : v p ≠ v q := fun h => (ne_of_lt hpq) (v.injective h)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def] at hlt
    have hp' : v p = a ∧ v q = b := by
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;>
      · have h1 : (v p).1 ≠ (v q).1 := fun h => hne (Fin.ext h)
        have h2 : ¬ (v q).1 < (v p).1 := hv
        split_ifs at hlt with h3 h4 h5 h6 h7 h8 <;>
          simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
    rw [Prod.mk.injEq, Equiv.eq_symm_apply, Equiv.eq_symm_apply]
    exact hp'

/-- Multiplying by the transposition of two neighbouring values creates at most one inversion. -/
theorem invCount_swap_mul_le {a b : Fin n} (hab : b.1 = a.1 + 1) (v : Equiv.Perm (Fin n)) :
    invCount (Equiv.swap a b * v) ≤ invCount v + 1 :=
  (Finset.card_le_card (inversions_swap_mul_subset hab v)).trans (Finset.card_insert_le _ _)

end Rename

section Twisted

variable {ν : Multiset I}

/-- The sequence `i ∘ v`, for a permutation `v` of the positions. -/
def Seq.comp (i : Seq ν) (v : Equiv.Perm (Fin (Multiset.card ν))) : Seq ν :=
  ⟨i.1 ∘ v, by rw [← Multiset.map_map, Multiset.map_univ_val_equiv]; exact i.2⟩

/-- Composing a sequence with the identity permutation gives the sequence. -/
theorem Seq.comp_one (i : Seq ν) : i.comp 1 = i := rfl

/-- Composing a sequence with `v` and then with `w` is composing it with `v * w`. -/
theorem Seq.comp_comp (i : Seq ν) (v w : Equiv.Perm (Fin (Multiset.card ν))) :
    (i.comp v).comp w = i.comp (v * w) := rfl

/-- Exchanging two neighbouring entries of a sequence is composing it with the transposition of
their positions. -/
theorem Seq.swap_eq_comp (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    i.swap a = i.comp (Equiv.swap (lo a) (hi a)) := rfl

/-- The operator `T` on `⨁_i k[x_0, …, x_{m-1}]` is the combination `D⁻ᴺ ∑_v c_v v` of the
permutations `v` of the variables (which take the summand `j ∘ v` to the summand `j`), where `D`
is the product of the differences `x_a - x_b`, `a ≠ b`. -/
def IsTwisted (N : ℕ)
    (c : Equiv.Perm (Fin (Multiset.card ν)) → Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)
    (T : Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)) : Prop :=
  ∀ F j, pairDisc k (Multiset.card ν) ^ N * T F j = ∑ v, c v j * rename v (F (j.comp v))

namespace IsTwisted

variable {N N' : ℕ}
  {c c' : Equiv.Perm (Fin (Multiset.card ν)) → Seq ν → MvPolynomial (Fin (Multiset.card ν)) k}
  {T T' : Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)}

/-- The identity operator is the combination with exponent `0` whose only non-zero coefficient is
`1`, at the identity permutation. -/
theorem one : IsTwisted (ν := ν) (k := k) 0 (fun v _ => if v = 1 then 1 else 0) 1 := by
  intro F j
  rw [pow_zero, one_mul, Finset.sum_eq_single 1]
  · change F j = (if (1 : Equiv.Perm (Fin (Multiset.card ν))) = 1 then 1 else 0) *
      rename (⇑(1 : Equiv.Perm (Fin (Multiset.card ν)))) (F (j.comp 1))
    rw [if_pos rfl, one_mul, Equiv.Perm.coe_one, rename_id, AlgHom.id_apply, Seq.comp_one]
  · intro v _ hv
    simp only [if_neg hv, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The composite of two combinations of permutations is one, with the convolution of the
coefficients. -/
theorem mul (h : IsTwisted N c T) (h' : IsTwisted N' c' T') :
    IsTwisted (N + N') (fun u j => ∑ v, c v j * rename v (c' (v⁻¹ * u) (j.comp v))) (T * T') := by
  intro F j
  have h1 : ∀ v : Equiv.Perm (Fin (Multiset.card ν)),
      pairDisc k (Multiset.card ν) ^ N' * rename v (T' F (j.comp v)) =
        ∑ w, rename v (c' w (j.comp v)) * rename (v * w) (F (j.comp (v * w))) := by
    intro v
    have h2 := congrArg (rename v) (h' F (j.comp v))
    rw [map_mul, map_pow, rename_pairDisc, map_sum] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, rename_rename, Seq.comp_comp]
    rfl
  calc pairDisc k (Multiset.card ν) ^ (N + N') * (T * T') F j
      = pairDisc k (Multiset.card ν) ^ N' * (pairDisc k (Multiset.card ν) ^ N * T (T' F) j) := by
        rw [pow_add, Module.End.mul_apply]
        ring
    _ = ∑ v, c v j * (pairDisc k (Multiset.card ν) ^ N' * rename v (T' F (j.comp v))) := by
        rw [h (T' F) j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
    _ = ∑ v, ∑ w, c v j * rename v (c' w (j.comp v)) * rename (v * w) (F (j.comp (v * w))) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [h1 v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
    _ = ∑ v, ∑ u, c v j * rename v (c' (v⁻¹ * u) (j.comp v)) * rename u (F (j.comp u)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        refine (Finset.sum_congr rfl fun w _ => ?_).trans (Equiv.sum_comp (Equiv.mulLeft v)
          fun u => c v j * rename v (c' (v⁻¹ * u) (j.comp v)) * rename u (F (j.comp u)))
        simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
    _ = ∑ u, (∑ v, c v j * rename v (c' (v⁻¹ * u) (j.comp v))) * rename u (F (j.comp u)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]

/-- A combination of permutations composed with a multiplication operator. -/
theorem mul_left (h : IsTwisted N c T) (P : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    IsTwisted N (fun v j => c v j * rename v (P (j.comp v)))
      (T ∘ₗ LinearMap.mulLeft k P) := by
  intro F j
  rw [LinearMap.comp_apply, h _ j]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [LinearMap.mulLeft_apply, Pi.mul_apply, map_mul, mul_assoc]

/-- A combination with exponent `N` is also one with exponent `N + M`, the coefficients being
multiplied by the `M`-th power of the product of the differences. -/
theorem pow_mul (h : IsTwisted N c T) (M : ℕ) :
    IsTwisted (N + M) (fun v j => pairDisc k (Multiset.card ν) ^ M * c v j) T := by
  intro F j
  rw [pow_add, mul_comm (_ ^ N), mul_assoc, h F j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_assoc]

/-- A finite sum of operators that are combinations with the same exponent is the combination with
the sums of the coefficients. -/
theorem sum {ι : Type*} (S : Finset ι)
    {c : ι → Equiv.Perm (Fin (Multiset.card ν)) → Seq ν → MvPolynomial (Fin (Multiset.card ν)) k}
    {T : ι → Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)}
    (h : ∀ s ∈ S, IsTwisted N (c s) (T s)) :
    IsTwisted N (fun v j => ∑ s ∈ S, c s v j) (∑ s ∈ S, T s) := by
  intro F j
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum,
    Finset.sum_congr rfl fun s hs => h s hs F j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]

/-- The coefficients of a combination of permutations are determined by the operator: if the
operator vanishes, so do they. -/
theorem eq_zero [IsDomain k] (h : IsTwisted N c 0) : c = 0 := by
  classical
  funext v j
  have h1 := eq_zero_of_sum_mul_rename_eq_zero
    (fun w => if j.comp w = j.comp v then c w j else 0) (fun f => by
      have h2 := h (Pi.single (j.comp v) f) j
      rw [LinearMap.zero_apply, Pi.zero_apply, mul_zero] at h2
      refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h2.symm
      by_cases hw : j.comp w = j.comp v
      · rw [if_pos hw, hw, Pi.single_eq_same]
      · rw [if_neg hw, Pi.single_eq_of_ne hw, map_zero, mul_zero, zero_mul])
  have h3 := congrFun h1 v
  rwa [if_pos rfl] at h3

end IsTwisted

end Twisted

section Word

variable (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- The transposition `s_a` of the positions `a`, `a + 1` among `m` positions; the identity when
there is no position `a + 1`. -/
def adjSwap (m a : ℕ) : Equiv.Perm (Fin m) :=
  if h : a + 1 < m then Equiv.swap ⟨a, by omega⟩ ⟨a + 1, h⟩ else 1

/-- When `a + 1 < m`, the permutation `adjSwap m a` is the transposition of `a` and `a + 1`. -/
theorem adjSwap_of_lt {m a : ℕ} (h : a + 1 < m) :
    adjSwap m a = Equiv.swap ⟨a, by omega⟩ ⟨a + 1, h⟩ :=
  dif_pos h

/-- Multiplying a permutation by `adjSwap m a` on the left creates at most one inversion. -/
theorem invCount_adjSwap_mul_le (m a : ℕ) (v : Equiv.Perm (Fin m)) :
    invCount (adjSwap m a * v) ≤ invCount v + 1 := by
  unfold adjSwap
  split_ifs with h
  · exact invCount_swap_mul_le rfl v
  · rw [one_mul]
    exact Nat.le_succ _

/-- The permutation `s_{a₁} ⋯ s_{a_r}` of a word `a₁ … a_r`. -/
def wordPerm (m : ℕ) (l : List ℕ) : Equiv.Perm (Fin m) := (l.map (adjSwap m)).prod

/-- The permutation of the empty word is the identity. -/
theorem wordPerm_nil (m : ℕ) : wordPerm m [] = 1 := rfl

/-- The permutation of the word `a :: l` is `s_a` times the permutation of `l`. -/
theorem wordPerm_cons (m a : ℕ) (l : List ℕ) :
    wordPerm m (a :: l) = adjSwap m a * wordPerm m l := by
  rw [wordPerm, List.map_cons, List.prod_cons, wordPerm]

/-- The transposition `s_a` is the adjacent transposition `Garside.Perm.adjSwap`. -/
theorem adjSwap_val {m : ℕ} (a : Fin m) : adjSwap (m + 1) a = Garside.Perm.adjSwap a := by
  rw [adjSwap_of_lt (Nat.succ_lt_succ a.2)]
  rfl

/-- The permutation of a word, with its letters read as natural numbers, is the permutation
`Garside.Perm.wordPerm` of the word. -/
theorem wordPerm_map_val {m : ℕ} (w : List (Fin m)) :
    wordPerm (m + 1) (w.map Fin.val) = Garside.Perm.wordPerm w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, wordPerm_cons, ih, adjSwap_val, Garside.Perm.wordPerm_cons]

/-- The permutation of a word has at most as many inversions as the word has letters. -/
theorem invCount_wordPerm_le (m : ℕ) (l : List ℕ) : invCount (wordPerm m l) ≤ l.length := by
  induction l with
  | nil => rw [wordPerm_nil, invCount_one]; exact le_rfl
  | cons a l ih =>
    rw [wordPerm_cons, List.length_cons]
    exact (invCount_adjSwap_mul_le m a _).trans (Nat.succ_le_succ ih)

/-- The product `τ_{a₁} ⋯ τ_{a_r}` of crossings along a word `a₁ … a_r`. -/
noncomputable def tauWord (l : List ℕ) : KLRAlgebra Q ν := (l.map (tau Q ν)).prod

/-- The product of crossings along the empty word is `1`. -/
theorem tauWord_nil : tauWord Q ([] : List ℕ) = (1 : KLRAlgebra Q ν) := rfl

/-- The product of crossings along the word `a :: l` is `τ_a` times the product along `l`. -/
theorem tauWord_cons (a : ℕ) (l : List ℕ) :
    tauWord Q (a :: l) = tau Q ν a * tauWord Q l := by
  rw [tauWord, List.map_cons, List.prod_cons, tauWord]

/-- The monomial `x^e = x_0^{e_0} ⋯ x_{m-1}^{e_{m-1}}` in the dots. -/
noncomputable def dotMonomial (e : Fin (Multiset.card ν) →₀ ℕ) : KLRAlgebra Q ν :=
  ((List.finRange (Multiset.card ν)).map fun b => dotSum Q b ^ e b).prod

variable (ρ : KLRAlgebra Q ν →ₐ[k]
  Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k))

include ρ in
/-- If every idempotent `1_i` acts by zero outside the summand of `i`, the crossing `τ_{a,i}` has
zero component in every summand other than that of `s_a i`. -/
theorem map_cross_apply_of_ne (hidem' : ∀ (i : Seq ν) F j, j ≠ i → ρ (idem Q i) F j = 0)
    (a : Fin (Multiset.card ν - 1)) (i : Seq ν)
    (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) {j : Seq ν} (hj : j ≠ i.swap a) :
    ρ (cross Q a i) F j = 0 := by
  rw [← idem_mul_cross Q a i, map_mul, Module.End.mul_apply]
  exact hidem' _ _ _ hj

/-- The operator of a crossing `τ_a` is a combination of the identity and the transposition
`s_a`, with a coefficient at `s_a` that vanishes in no summand. -/
theorem exists_isTwisted_tau [IsDomain k]
    (hidem' : ∀ (i : Seq ν) F j, j ≠ i → ρ (idem Q i) F j = 0)
    (hcross : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν),
      ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
        (X (lo a) - X (hi a)) * ρ (cross Q a i) F (i.swap a) =
          α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i)
    {a : ℕ} (ha : a + 1 < Multiset.card ν) :
    ∃ c, IsTwisted 1 c (ρ (tau Q ν a)) ∧
      (∀ v, v ≠ 1 → v ≠ adjSwap (Multiset.card ν) a → c v = 0) ∧
      ∀ j, c (adjSwap (Multiset.card ν) a) j ≠ 0 := by
  classical
  have ha' : a < Multiset.card ν - 1 := by omega
  choose α β hα hβ hF using hcross ⟨a, ha'⟩
  have hne : lo (⟨a, ha'⟩ : Fin (Multiset.card ν - 1)) ≠ hi ⟨a, ha'⟩ := by
    simp [lo, hi, Fin.ext_iff]
  obtain ⟨E, hE⟩ := X_sub_X_dvd_pairDisc (k := k) hne
  have hE0 : E ≠ 0 := by
    rintro rfl
    exact pairDisc_ne_zero (by rw [hE, mul_zero])
  have hs : adjSwap (Multiset.card ν) a = Equiv.swap (lo ⟨a, ha'⟩) (hi ⟨a, ha'⟩) :=
    adjSwap_of_lt ha
  have hs1 : Equiv.swap (lo (⟨a, ha'⟩ : Fin (Multiset.card ν - 1))) (hi ⟨a, ha'⟩) ≠ 1 := by
    intro h
    have h1 := congrArg (fun e : Equiv.Perm (Fin (Multiset.card ν)) => e (lo ⟨a, ha'⟩)) h
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h1
    exact hne h1.symm
  refine ⟨fun v j => if v = Equiv.swap (lo ⟨a, ha'⟩) (hi ⟨a, ha'⟩) then
    E * α (j.swap ⟨a, ha'⟩) else if v = 1 then E * β (j.swap ⟨a, ha'⟩) else 0, ?_, ?_, ?_⟩
  · intro F j
    rw [pow_one, tau_of_lt Q ha', crossSum, map_sum, LinearMap.sum_apply, Finset.sum_apply,
      Finset.sum_eq_single (j.swap ⟨a, ha'⟩)]
    rotate_left
    · intro i _ hi
      refine map_cross_apply_of_ne Q ρ hidem' _ i F fun h => hi ?_
      rw [h, Seq.swap_swap]
    · intro h
      exact absurd (Finset.mem_univ _) h
    have h1 := hF (j.swap ⟨a, ha'⟩) F
    rw [Seq.swap_swap] at h1
    rw [hE, mul_right_comm, h1, Finset.sum_eq_add _ _ hs1]
    rotate_left
    · rintro v - ⟨hv1, hv2⟩
      simp only [if_neg hv1, if_neg hv2, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro h
      exact absurd (Finset.mem_univ _) h
    simp only [if_pos, if_neg hs1.symm, Equiv.Perm.coe_one, rename_id, AlgHom.id_apply,
      Seq.comp_one, ← Seq.swap_eq_comp]
    have h2 : β (j.swap ⟨a, ha'⟩) * F (j.swap ⟨a, ha'⟩) = β (j.swap ⟨a, ha'⟩) * F j := by
      by_cases hj : j.swap ⟨a, ha'⟩ = j
      · rw [hj]
      · rw [hβ (j.swap ⟨a, ha'⟩) (by rw [Seq.swap_swap]; exact fun h => hj h.symm), zero_mul,
          zero_mul]
    rw [h2]
    ring
  · intro v hv1 hvs
    rw [hs] at hvs
    funext j
    simp only [if_neg hvs, if_neg hv1, Pi.zero_apply]
  · intro j
    rw [hs]
    simp only [if_pos]
    exact mul_ne_zero hE0 (hα _)

/-- The operator of a word in the crossings is a combination of permutations with at most as
many inversions as the word has letters; the permutation of the word is the only one that can
have as many, and when it has (the word is reduced) its coefficient vanishes in no summand. -/
theorem exists_isTwisted_tauWord [IsDomain k]
    (hidem' : ∀ (i : Seq ν) F j, j ≠ i → ρ (idem Q i) F j = 0)
    (hcross : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν),
      ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
        (X (lo a) - X (hi a)) * ρ (cross Q a i) F (i.swap a) =
          α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i)
    (l : List ℕ) (hl : ∀ a ∈ l, a + 1 < Multiset.card ν) :
    ∃ N c, IsTwisted N c (ρ (tauWord Q l)) ∧
      (∀ v, c v ≠ 0 → invCount v ≤ l.length ∧
        (invCount v = l.length → v = wordPerm (Multiset.card ν) l)) ∧
      (invCount (wordPerm (Multiset.card ν) l) = l.length →
        ∀ j, c (wordPerm (Multiset.card ν) l) j ≠ 0) := by
  induction l with
  | nil =>
    refine ⟨0, _, by rw [tauWord_nil, map_one]; exact IsTwisted.one, fun v hv => ?_, fun _ j => ?_⟩
    · have hv1 : v = 1 := by
        by_contra h
        exact hv (funext fun j => if_neg h)
      subst hv1
      exact ⟨by rw [invCount_one]; exact le_rfl, fun _ => rfl⟩
    · rw [wordPerm_nil]
      simp only [if_pos]
      exact one_ne_zero
  | cons a l ih =>
    obtain ⟨N, c, hc, hsupp, hlead⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    obtain ⟨ca, hca, hca_supp, hca_lead⟩ :=
      exists_isTwisted_tau Q ρ hidem' hcross (hl a List.mem_cons_self)
    refine ⟨1 + N, _, by rw [tauWord_cons, map_mul]; exact hca.mul hc, fun u hu => ?_,
      fun hred j => ?_⟩
    · have h1 : ∃ v, ca v ≠ 0 ∧ c (v⁻¹ * u) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        refine hu (funext fun j => Finset.sum_eq_zero fun v _ => ?_)
        by_cases hv : ca v = 0
        · rw [hv, Pi.zero_apply, zero_mul]
        · rw [hcon v hv, Pi.zero_apply, map_zero, mul_zero]
      obtain ⟨v, hv, hw⟩ := h1
      obtain ⟨hw1, hw2⟩ := hsupp _ hw
      have hv' : v = 1 ∨ v = adjSwap (Multiset.card ν) a := by
        by_contra h
        push Not at h
        exact hv (hca_supp v h.1 h.2)
      rw [List.length_cons]
      rcases hv' with rfl | rfl
      · rw [inv_one, one_mul] at hw1
        exact ⟨by omega, fun h => by omega⟩
      · have h3 := invCount_adjSwap_mul_le (Multiset.card ν) a
          ((adjSwap (Multiset.card ν) a)⁻¹ * u)
        rw [mul_inv_cancel_left] at h3
        refine ⟨by omega, fun h => ?_⟩
        rw [wordPerm_cons, ← hw2 (by omega), mul_inv_cancel_left]
    · rw [List.length_cons] at hred
      have h1 : invCount (wordPerm (Multiset.card ν) l) = l.length := by
        have h2 := invCount_adjSwap_mul_le (Multiset.card ν) a (wordPerm (Multiset.card ν) l)
        rw [← wordPerm_cons] at h2
        have h3 := invCount_wordPerm_le (Multiset.card ν) l
        omega
      change ∑ v, ca v j * rename v (c (v⁻¹ * wordPerm (Multiset.card ν) (a :: l)) (j.comp v)) ≠ 0
      rw [Finset.sum_eq_single (adjSwap (Multiset.card ν) a)]
      · rw [wordPerm_cons, inv_mul_cancel_left]
        exact mul_ne_zero (hca_lead j) ((map_ne_zero_iff _
          (rename_injective _ (Equiv.injective _))).2 (hlead h1 _))
      · intro v _ hv
        by_cases hv1 : v = 1
        · subst hv1
          have h4 : c (wordPerm (Multiset.card ν) (a :: l)) = 0 := by
            by_contra h
            have h5 := (hsupp _ h).1
            omega
          rw [inv_one, one_mul, h4, Pi.zero_apply, map_zero, mul_zero]
        · rw [hca_supp v hv1 hv, Pi.zero_apply, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h

include ρ in
/-- If every dot `x_b` acts as the multiplication by `X b`, the monomial `x^e` in the dots acts as
the multiplication by the monomial `X^e`. -/
theorem map_dotMonomial_apply
    (hdot : ∀ (b : Fin (Multiset.card ν)) F j, ρ (dotSum Q b) F j = X b * F j)
    (e : Fin (Multiset.card ν) →₀ ℕ) (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)
    (j : Seq ν) : ρ (dotMonomial Q e) F j = monomial e 1 * F j := by
  have h1 : ∀ (b : Fin (Multiset.card ν)) (n : ℕ)
      (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν),
      ρ (dotSum Q b ^ n) F j = X b ^ n * F j := by
    intro b n
    induction n with
    | zero =>
      intro F j
      rw [pow_zero, map_one, pow_zero, one_mul]
      rfl
    | succ n ih =>
      intro F j
      rw [pow_succ, map_mul, Module.End.mul_apply, ih, hdot, pow_succ, mul_assoc]
  have h2 : ∀ (L : List (Fin (Multiset.card ν)))
      (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν),
      ρ ((L.map fun b => dotSum Q b ^ e b).prod) F j =
        (L.map fun b => (X b : MvPolynomial (Fin (Multiset.card ν)) k) ^ e b).prod * F j := by
    intro L
    induction L with
    | nil =>
      intro F j
      rw [List.map_nil, List.prod_nil, map_one, List.map_nil, List.prod_nil, one_mul]
      rfl
    | cons b L ih =>
      intro F j
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, h1, ih, List.map_cons,
        List.prod_cons, mul_assoc]
  rw [dotMonomial, h2, ← Fin.prod_univ_def, monomial_eq, C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]

/-- **Independence.** Let `ρ` be a representation of `R(ν)` on `⨁_i k[x_0, …, x_{m-1}]` in which
`1_i` is the projection to the summand `i`, `x_b` is the multiplication by `x_b`, and `τ_{a,i}`
takes `f` in the summand `i` to `(α s_a(f) + β f) / (x_a - x_{a+1})` in the summand `s_a i`, with
`α ≠ 0` and with `β = 0` unless `s_a i = i`. Then for every family of reduced words (as many
letters as their permutation has inversions) with distinct permutations, the operators of the
products `τ_w x^e 1_i` are linearly independent. -/
theorem linearIndependent_map_tauWord_mul_dotMonomial_mul_idem [IsDomain k]
    (hidem : ∀ (i : Seq ν) F, ρ (idem Q i) F i = F i)
    (hidem' : ∀ (i : Seq ν) F j, j ≠ i → ρ (idem Q i) F j = 0)
    (hdot : ∀ (b : Fin (Multiset.card ν)) F j, ρ (dotSum Q b) F j = X b * F j)
    (hcross : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν),
      ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
        (X (lo a) - X (hi a)) * ρ (cross Q a i) F (i.swap a) =
          α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i)
    {ι : Type*} (l : ι → List ℕ) (hl : ∀ s, ∀ a ∈ l s, a + 1 < Multiset.card ν)
    (hred : ∀ s, invCount (wordPerm (Multiset.card ν) (l s)) = (l s).length)
    (hinj : Function.Injective fun s => wordPerm (Multiset.card ν) (l s)) :
    LinearIndependent k fun p : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      ρ (tauWord Q (l p.1) * dotMonomial Q p.2.1 * idem Q p.2.2) := by
  classical
  -- the operators of the words are independent over the multiplication operators
  have core : ∀ (S : Finset ι) (P : ι → Seq ν → MvPolynomial (Fin (Multiset.card ν)) k),
      ∑ s ∈ S, ρ (tauWord Q (l s)) ∘ₗ LinearMap.mulLeft k (P s) = 0 → ∀ s ∈ S, P s = 0 := by
    intro S P hP
    by_contra hcon
    push Not at hcon
    obtain ⟨s₁, hs₁, hPs₁⟩ := hcon
    obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_max_image (S.filter fun s => P s ≠ 0)
      (fun s => (l s).length) ⟨s₁, Finset.mem_filter.2 ⟨hs₁, hPs₁⟩⟩
    rw [Finset.mem_filter] at hs₀
    choose N c hc hsupp hlead using
      fun s => exists_isTwisted_tauWord Q ρ hidem' hcross (l s) (hl s)
    have hNM : ∀ s ∈ S, N s + (∑ t ∈ S, N t - N s) = ∑ t ∈ S, N t := fun s hs => by
      have h := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hs
      omega
    have h1 : IsTwisted (∑ t ∈ S, N t) (fun v j => ∑ s ∈ S,
        pairDisc k (Multiset.card ν) ^ (∑ t ∈ S, N t - N s) *
          (c s v j * rename v (P s (j.comp v))))
        (∑ s ∈ S, ρ (tauWord Q (l s)) ∘ₗ LinearMap.mulLeft k (P s)) :=
      IsTwisted.sum S fun s hs => by
        have h := ((hc s).mul_left (P s)).pow_mul (∑ t ∈ S, N t - N s)
        rwa [hNM s hs] at h
    rw [hP] at h1
    have h3 : ∀ j : Seq ν, P s₀ (j.comp (wordPerm (Multiset.card ν) (l s₀))) = 0 := by
      intro j
      have h4 := congrFun (congrFun h1.eq_zero (wordPerm (Multiset.card ν) (l s₀))) j
      simp only [Pi.zero_apply] at h4
      rw [Finset.sum_eq_single s₀] at h4
      · have h5 := (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ pairDisc_ne_zero)
        have h6 := (mul_eq_zero.1 h5).resolve_left (hlead s₀ (hred s₀) j)
        exact (map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))).1 h6
      · intro s hs hne
        by_cases hPs : P s = 0
        · rw [hPs, Pi.zero_apply, map_zero, mul_zero, mul_zero]
        · have hlen := hmax s (Finset.mem_filter.2 ⟨hs, hPs⟩)
          have hcs : c s (wordPerm (Multiset.card ν) (l s₀)) = 0 := by
            by_contra h
            obtain ⟨h5, h6⟩ := hsupp s _ h
            rw [hred s₀] at h5 h6
            exact hne (hinj (h6 (by omega))).symm
          rw [hcs, Pi.zero_apply, zero_mul, mul_zero]
      · intro h
        exact absurd hs₀.1 h
    refine hs₀.2 (funext fun i => ?_)
    have h7 := h3 (i.comp (wordPerm (Multiset.card ν) (l s₀))⁻¹)
    rwa [Seq.comp_comp, inv_mul_cancel, Seq.comp_one] at h7
  -- a product of dots and an idempotent acts as a multiplication operator
  have hB : ∀ (e : Fin (Multiset.card ν) →₀ ℕ) (i : Seq ν)
      (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k),
      Pi.single i (monomial e (1 : k)) * F = ρ (dotMonomial Q e) (ρ (idem Q i) F) := by
    intro e i F
    funext j
    rw [map_dotMonomial_apply Q ρ hdot, Pi.mul_apply]
    by_cases hj : j = i
    · subst hj
      rw [hidem, Pi.single_eq_same]
    · rw [hidem' _ _ _ hj, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
  rw [linearIndependent_iff']
  intro S g hg p hp
  obtain ⟨g', hg'S, hg'nS⟩ : ∃ g' : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν → k,
      (∀ q ∈ S, g' q = g q) ∧ ∀ q ∉ S, g' q = 0 :=
    ⟨fun q => if q ∈ S then g q else 0, fun q hq => if_pos hq, fun q hq => if_neg hq⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ι → Seq ν → MvPolynomial (Fin (Multiset.card ν)) k, ∀ s, P s =
      ∑ q ∈ S.image Prod.snd, g' (s, q) • Pi.single q.2 (monomial q.1 (1 : k)) :=
    ⟨_, fun s => rfl⟩
  have hop : ∑ s ∈ S.image Prod.fst, ρ (tauWord Q (l s)) ∘ₗ LinearMap.mulLeft k (P s) = 0 := by
    refine LinearMap.ext fun F => ?_
    have h1 : ∀ s, ρ (tauWord Q (l s)) (P s * F) = ∑ q ∈ S.image Prod.snd,
        g' (s, q) • ρ (tauWord Q (l s) * dotMonomial Q q.1 * idem Q q.2) F := by
      intro s
      rw [hPdef s, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_mul_assoc, map_smul, hB, mul_assoc, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply]
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, h1]
    rw [← Finset.sum_product' (S.image Prod.fst) (S.image Prod.snd)
      fun s q => g' (s, q) • ρ (tauWord Q (l s) * dotMonomial Q q.1 * idem Q q.2) F]
    have h2 : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun q hq =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
    rw [← Finset.sum_subset h2 fun q _ hq => by rw [hg'nS q hq, zero_smul]]
    have h3 := congrArg (fun T => T F) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun q hq => by rw [hg'S q hq]
  have hP0 := core _ P hop p.1 (Finset.mem_image_of_mem _ hp)
  have h4 := congrArg (coeff p.2.1) (congrFun hP0 p.2.2)
  rw [hPdef p.1, Finset.sum_apply, coeff_sum, Finset.sum_eq_single p.2] at h4
  · rw [Pi.smul_apply, Pi.single_eq_same, coeff_smul, coeff_monomial, if_pos rfl, smul_eq_mul,
      mul_one, Pi.zero_apply, coeff_zero, hg'S p hp] at h4
    exact h4
  · intro q _ hq
    rw [Pi.smul_apply, coeff_smul]
    by_cases h5 : p.2.2 = q.2
    · rw [h5, Pi.single_eq_same, coeff_monomial,
        if_neg fun h6 => hq (Prod.ext h6 h5.symm), smul_zero]
    · rw [Pi.single_eq_of_ne h5, coeff_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_image_of_mem _ hp) h

/-- The products `τ_w x^e 1_i` are linearly independent, as their operators are. -/
theorem linearIndependent_tauWord_mul_dotMonomial_mul_idem [IsDomain k]
    (hidem : ∀ (i : Seq ν) F, ρ (idem Q i) F i = F i)
    (hidem' : ∀ (i : Seq ν) F j, j ≠ i → ρ (idem Q i) F j = 0)
    (hdot : ∀ (b : Fin (Multiset.card ν)) F j, ρ (dotSum Q b) F j = X b * F j)
    (hcross : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν),
      ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
        (X (lo a) - X (hi a)) * ρ (cross Q a i) F (i.swap a) =
          α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i)
    {ι : Type*} (l : ι → List ℕ) (hl : ∀ s, ∀ a ∈ l s, a + 1 < Multiset.card ν)
    (hred : ∀ s, invCount (wordPerm (Multiset.card ν) (l s)) = (l s).length)
    (hinj : Function.Injective fun s => wordPerm (Multiset.card ν) (l s)) :
    LinearIndependent k fun p : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      tauWord Q (l p.1) * dotMonomial Q p.2.1 * idem Q p.2.2 :=
  (linearIndependent_map_tauWord_mul_dotMonomial_mul_idem Q ρ hidem hidem' hdot hcross l hl hred
    hinj).of_comp ρ.toLinearMap

end Word

end KLRAlgebra
