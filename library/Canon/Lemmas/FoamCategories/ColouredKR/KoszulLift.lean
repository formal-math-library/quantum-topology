import Canon.Lemmas.FoamCategories.ColouredKR.KoszulExact
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Lifting maps to Koszul factorizations

Let `P` and `P'` be algebras over a ring `R`, the first a free module, and take Koszul
factorizations over them of the same element of `R`, the lowering part of the second exact away
from the empty set.  A map `P → P'` over `R` that takes the ideal of the lowering entries into
that of the target is the value at the empty sets of a morphism of factorizations, and a morphism
whose value there lies in the ideal is null-homotopic.  Both are obtained by correcting the part
of lowest size of the defect, one size after the other.

## Main results

* `FoamCat.Koszul.exists_morphism`: the lifting.
* `FoamCat.Koszul.exists_nullHomotopy`: the null-homotopy.
-/

namespace FoamCat

namespace Koszul

section Parts

variable {P : Type*} [CommRing P] {m : ℕ}

/-- The part of an element at the sets of size `i`. -/
noncomputable def cardPart (i : ℕ) :
    (Finset (Fin m) →₀ P) →ₗ[P] (Finset (Fin m) →₀ P) :=
  Finsupp.linearCombination P fun S => if S.card = i then Finsupp.single S 1 else 0

/-- The coefficients of the part of size `i`. -/
theorem cardPart_apply (i : ℕ) (x : Finset (Fin m) →₀ P) (S : Finset (Fin m)) :
    cardPart i x S = if S.card = i then x S else 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
    split_ifs <;> simp
  | single T c =>
    rw [cardPart, Finsupp.linearCombination_single]
    by_cases h : T = S
    · subst h
      by_cases hc : T.card = i <;> simp [hc]
    · by_cases hc : T.card = i <;> simp [hc, h]

/-- An element whose sets all have the size `i`. -/
def InCard (i : ℕ) (x : Finset (Fin m) →₀ P) : Prop :=
  ∀ S, S.card ≠ i → x S = 0

/-- An element whose sets all have at least the size `i`. -/
def AtLeast (i : ℕ) (x : Finset (Fin m) →₀ P) : Prop :=
  ∀ S, S.card < i → x S = 0

/-- The part of size `i` has sets of size `i`. -/
theorem inCard_cardPart (i : ℕ) (x : Finset (Fin m) →₀ P) : InCard i (cardPart i x) :=
  fun S hS => by rw [cardPart_apply, if_neg hS]

/-- An element is the sum of its parts. -/
theorem sum_cardPart (x : Finset (Fin m) →₀ P) :
    ∑ i ∈ Finset.range (m + 1), cardPart i x = x := by
  ext S
  rw [Finsupp.finsetSum_apply]
  simp only [cardPart_apply, Finset.sum_ite_eq, Finset.mem_range]
  rw [if_pos]
  have := S.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

/-- An element of one size is its part of that size. -/
theorem InCard.cardPart_eq {i : ℕ} {x : Finset (Fin m) →₀ P} (hx : InCard i x) :
    cardPart i x = x := by
  ext S
  rw [cardPart_apply]
  split_ifs with h
  · rfl
  · exact (hx S h).symm

/-- An element of one size has no part of another size. -/
theorem InCard.cardPart_eq_zero {i j : ℕ} {x : Finset (Fin m) →₀ P} (hx : InCard i x)
    (h : j ≠ i) : cardPart j x = 0 := by
  ext S
  rw [cardPart_apply]
  split_ifs with hS
  · exact hx S (by omega)
  · rfl

/-- Parts below the least size vanish. -/
theorem AtLeast.cardPart_eq_zero {i j : ℕ} {x : Finset (Fin m) →₀ P} (hx : AtLeast i x)
    (h : j < i) : cardPart j x = 0 := by
  ext S
  rw [cardPart_apply]
  split_ifs with hS
  · exact hx S (by omega)
  · rfl

/-- An element of one size has at least that size. -/
theorem InCard.atLeast {i j : ℕ} {x : Finset (Fin m) →₀ P} (hx : InCard i x) (h : j ≤ i) :
    AtLeast j x := fun S hS => hx S (by omega)

/-- Elements of size above the number of indices vanish. -/
theorem AtLeast.eq_zero {i : ℕ} {x : Finset (Fin m) →₀ P} (hx : AtLeast i x) (h : m < i) :
    x = 0 := by
  ext S
  refine hx S ?_
  have := S.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

/-- An element of size zero is supported at the empty set. -/
theorem InCard.eq_single {x : Finset (Fin m) →₀ P} (hx : InCard 0 x) :
    x = Finsupp.single ∅ (x ∅) := by
  ext S
  by_cases hS : S = ∅
  · simp [hS]
  · rw [Finsupp.single_eq_of_ne hS]
    exact hx S (by simpa using hS)

/-- Contraction lowers the size by one. -/
theorem cardPart_contract (r : Fin m) (i : ℕ) (x : Finset (Fin m) →₀ P) :
    cardPart i (contract r x) = contract r (cardPart (i + 1) x) := by
  ext S
  rw [cardPart_apply, contract_apply, contract_apply, cardPart_apply]
  by_cases h : r ∈ S
  · simp [h]
  · rw [if_neg h, if_neg h, Finset.card_insert_of_notMem h]
    by_cases hc : S.card = i <;> simp [hc]

/-- Exterior multiplication raises the size by one. -/
theorem cardPart_wedge (r : Fin m) (i : ℕ) (x : Finset (Fin m) →₀ P) :
    cardPart (i + 1) (wedge r x) = wedge r (cardPart i x) ∧ cardPart 0 (wedge r x) = 0 := by
  constructor
  · ext S
    rw [cardPart_apply, wedge_apply, wedge_apply, cardPart_apply]
    by_cases h : r ∈ S
    · have := Finset.card_erase_add_one h
      rw [if_pos h, if_pos h]
      by_cases hc : S.card = i + 1
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega), mul_zero]
    · simp [h]
  · ext S
    rw [cardPart_apply, wedge_apply]
    by_cases h : r ∈ S
    · rw [if_neg fun hc => by simp [Finset.card_eq_zero.1 hc] at h]
      rfl
    · simp [h]

/-- The lowering part lowers the size by one. -/
theorem cardPart_lowering (b : Fin m → P) (i : ℕ) (x : Finset (Fin m) →₀ P) :
    cardPart i (lowering b x) = lowering b (cardPart (i + 1) x) := by
  simp only [lowering, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    cardPart_contract]

/-- The raising part raises the size by one. -/
theorem cardPart_raising (a : Fin m → P) (i : ℕ) (x : Finset (Fin m) →₀ P) :
    cardPart (i + 1) (raising a x) = raising a (cardPart i x) := by
  simp only [raising, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    (cardPart_wedge _ i x).1]

/-- The lowering part of an element of one size. -/
theorem InCard.lowering {i : ℕ} {x : Finset (Fin m) →₀ P} (hx : InCard (i + 1) x)
    (b : Fin m → P) : InCard i (Koszul.lowering b x) := by
  rw [← hx.cardPart_eq, ← cardPart_lowering]
  exact inCard_cardPart _ _

/-- The lowering part vanishes at size zero. -/
theorem InCard.lowering_eq_zero {x : Finset (Fin m) →₀ P} (hx : InCard 0 x) (b : Fin m → P) :
    Koszul.lowering b x = 0 := by
  rw [hx.eq_single]
  simp [Koszul.lowering, contract]

/-- The raising part of an element of one size. -/
theorem InCard.raising {i : ℕ} {x : Finset (Fin m) →₀ P} (hx : InCard i x)
    (a : Fin m → P) : InCard (i + 1) (Koszul.raising a x) := by
  rw [← hx.cardPart_eq, ← cardPart_raising]
  exact inCard_cardPart _ _

/-- The raising part of an element of at least some size. -/
theorem AtLeast.raising {i : ℕ} {x : Finset (Fin m) →₀ P} (hx : AtLeast i x)
    (a : Fin m → P) : AtLeast (i + 1) (Koszul.raising a x) := fun S hS => by
  have h := congrArg (fun y => y S)
    (show cardPart S.card (Koszul.raising a x) = 0 from ?_)
  · simpa [cardPart_apply] using h
  · rcases hc : S.card with _ | j
    · simp [Koszul.raising, (cardPart_wedge _ 0 x).2]
    · rw [cardPart_raising, hx.cardPart_eq_zero (by omega), map_zero]

end Parts

variable {R P P' : Type*} [CommRing R] [CommRing P] [CommRing P'] [Algebra R P] [Algebra R P']
  {m m' : ℕ}

/-- The part of an element at sizes shifted by `k` from the source, of a map between Koszul
factorizations. -/
noncomputable def shiftPart (k : ℕ)
    (E : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P')) :
    (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P') :=
  ∑ i ∈ Finset.range (m + 1),
    (cardPart (i + k)).restrictScalars R ∘ₗ E ∘ₗ (cardPart i).restrictScalars R

/-- The value of a shifted part on an element of one size. -/
theorem shiftPart_apply (k : ℕ) (E : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'))
    {i : ℕ} {x : Finset (Fin m) →₀ P} (hx : InCard i x) :
    shiftPart k E x = cardPart (i + k) (E x) := by
  rw [shiftPart, LinearMap.sum_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hx.cardPart_eq_zero hj]) fun hi => ?_]
  · simp [hx.cardPart_eq]
  · have h0 : x = 0 :=
      (hx.atLeast le_rfl).eq_zero (by simp only [Finset.mem_range, not_lt] at hi; omega)
    simp [h0]

variable [Module.Free R P] {b : Fin m → P} {b' : Fin m' → P'}

/-- A map over `R` into the range of the lowering part factors through it. -/
theorem exists_comp_lowering {L : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P')}
    (h : ∀ x, ∃ y, lowering b' y = L x) :
    ∃ N : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      ∀ x, lowering b' (N x) = L x := by
  have hL : ∀ x, L x ∈ LinearMap.range ((lowering b').restrictScalars R) := fun x => by
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, hy⟩
  obtain ⟨N, hN⟩ := Module.projective_lifting_property
    ((lowering b').restrictScalars R).rangeRestrict (L.codRestrict _ hL)
    (LinearMap.surjective_rangeRestrict _)
  exact ⟨N, fun x => congrArg Subtype.val (LinearMap.congr_fun hN x)⟩

/-- Exactness of the lowering part away from the empty set. -/
def IsExact (b : Fin m → P) : Prop :=
  ∀ x, x ∅ = 0 → lowering b x = 0 → ∃ y, lowering b y = x

/-- Solving `ι Φ + ε Φ ι = G` one size after the other. -/
theorem exists_shifted (hb' : IsExact b') (d : ℕ) (ε : R)
    (G Φ₀ : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'))
    (hG : ∀ i x, InCard (i + 1) x → InCard (i + d) (G x))
    (hGι : ∀ i x, InCard (i + 1) x → lowering b' (G x) = ε • G (lowering b x))
    (hΦ₀ : ∀ x, InCard 0 x → InCard d (Φ₀ x))
    (hbase : ∀ x, InCard 0 x → lowering b' (Φ₀ x) = G x)
    (hzero : d = 0 → ∀ x, InCard 1 x →
      (G x - ε • Φ₀ (lowering b x)) ∅ ∈ Ideal.span (Set.range b')) :
    ∃ Φ : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      (∀ i x, InCard i x → InCard (i + d) (Φ x)) ∧ (∀ x, InCard 0 x → Φ x = Φ₀ x) ∧
        ∀ x, lowering b' (Φ x) + ε • Φ (lowering b x) = G x := by
  have key : ∀ n, ∃ Φ : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      (∀ i x, InCard i x → InCard (i + d) (Φ x)) ∧ (∀ x, InCard 0 x → Φ x = Φ₀ x) ∧
        ∀ i ≤ n, ∀ x, InCard i x → lowering b' (Φ x) + ε • Φ (lowering b x) = G x := by
    intro n
    induction n with
    | zero =>
      refine ⟨Φ₀ ∘ₗ (cardPart 0).restrictScalars R, fun i x hx => ?_,
        fun x hx => by simp [hx.cardPart_eq], fun i hi x hx => ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | hi
        · simpa [hx.cardPart_eq] using hΦ₀ x hx
        · simp [hx.cardPart_eq_zero hi.ne, InCard]
      · obtain rfl : i = 0 := Nat.le_zero.1 hi
        simp [hx.cardPart_eq, hx.lowering_eq_zero, hbase x hx]
    | succ n ih =>
      obtain ⟨Φ, hΦ, hΦ0, heq⟩ := ih
      let L : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P') :=
        (G - ε • (Φ ∘ₗ (lowering b).restrictScalars R)) ∘ₗ
          (cardPart (n + 1)).restrictScalars R
      have hL : ∀ x, ∃ y, lowering b' y = L x := by
        intro x
        set y := cardPart (n + 1) x with hy
        have hy₁ : InCard (n + 1) y := inCard_cardPart _ _
        have hιy : InCard n (lowering b y) := hy₁.lowering b
        have hLx : L x = G y - ε • Φ (lowering b y) := by simp [L, hy]
        have hc : InCard (n + d) (L x) := fun S hS => by
          simp [hLx, hG n y hy₁ S hS, hΦ n _ hιy S hS]
        rcases Nat.eq_zero_or_pos (n + d) with hnd | hnd
        · obtain ⟨hn, hd⟩ := Nat.add_eq_zero_iff.1 hnd
          subst hn hd
          have hmem : L x ∅ ∈ Ideal.span (b' '' (Finset.univ : Finset (Fin m'))) := by
            rw [hLx, hΦ0 _ hιy, Finset.coe_univ, Set.image_univ]
            exact hzero rfl y hy₁
          obtain ⟨z, -, hz⟩ := exists_lowering_eq_single b' hmem
          exact ⟨z, hz.trans (InCard.eq_single hc).symm⟩
        · refine hb' (L x) (hc ∅ (by simpa using hnd.ne)) ?_
          rw [hLx, map_sub, LinearMap.map_smul_of_tower, hGι n y hy₁,
            show lowering b' (Φ (lowering b y)) = G (lowering b y) from ?_, sub_self]
          simpa [lowering_lowering] using heq n le_rfl _ hιy
      obtain ⟨N, hN⟩ := exists_comp_lowering hL
      let top : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m) →₀ P) :=
        (cardPart (n + 1)).restrictScalars R
      let Φ' : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P') :=
        Φ ∘ₗ (LinearMap.id - top) +
          (cardPart (n + 1 + d)).restrictScalars R ∘ₗ N ∘ₗ top
      have hold : ∀ i x, InCard i x → i ≠ n + 1 → Φ' x = Φ x := fun i x hx hi => by
        simp [Φ', top, hx.cardPart_eq_zero (Ne.symm hi)]
      have hnew : ∀ x, InCard (n + 1) x → Φ' x = cardPart (n + 1 + d) (N x) := fun x hx => by
        simp [Φ', top, hx.cardPart_eq]
      refine ⟨Φ', fun i x hx => ?_, fun x hx => ?_, fun i hi x hx => ?_⟩
      · by_cases h : i = n + 1
        · subst h
          rw [hnew x hx]
          exact inCard_cardPart _ _
        · rw [hold i x hx h]
          exact hΦ i x hx
      · rw [hold 0 x hx (by omega)]
        exact hΦ0 x hx
      · by_cases h : i = n + 1
        · subst h
          have hιx : InCard n (lowering b x) := hx.lowering b
          rw [hnew x hx, hold n _ hιx (by omega), Nat.add_right_comm n 1 d, ← cardPart_lowering,
            hN x]
          have hLx : L x = G x - ε • Φ (lowering b x) := by simp [L, hx.cardPart_eq]
          have hc : InCard (n + d) (L x) := fun S hS => by
            simp [hLx, hG n x hx S hS, hΦ n _ hιx S hS]
          rw [hc.cardPart_eq, hLx, sub_add_cancel]
        · have hx' : ∀ j, i = j + 1 → InCard j (lowering b x) := fun j hj => (hj ▸ hx).lowering b
          rw [hold i x hx h]
          rcases i with _ | j
          · rw [hx.lowering_eq_zero b, map_zero]
            simpa [hx.lowering_eq_zero b] using heq 0 (Nat.zero_le n) x hx
          · rw [hold j _ (hx' j rfl) (by omega)]
            exact heq (j + 1) (by omega) x hx
  obtain ⟨Φ, hΦ, hΦ0, heq⟩ := key m
  refine ⟨Φ, hΦ, hΦ0, fun x => ?_⟩
  have e := (sum_cardPart x).symm
  rw [e]
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    heq i (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) _ (inCard_cardPart _ _)

variable {a : Fin m → P} {a' : Fin m' → P'} {w : R}

omit [Module.Free R P] in
/-- The square of the differential of a factorization of an element of `R`. -/
theorem differential_differential_eq_smul (hw : ∑ r, a r * b r = algebraMap R P w)
    (x : Finset (Fin m) →₀ P) : differential a b (differential a b x) = w • x := by
  rw [← algebraMap_smul P w x, ← hw]
  exact linearCombination_linearCombination a b x

omit [Module.Free R P] in
/-- The size of the images of a map that does not lower sizes by more than `k`. -/
theorem atLeast_map_differential {E : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P')}
    {k i : ℕ} (hE : ∀ j x, InCard j x → AtLeast (j + k) (E x)) {x : Finset (Fin m) →₀ P}
    (hx : InCard i x) : AtLeast (i + 1 + k) (E (raising a x)) :=
  hE (i + 1) _ (hx.raising a)

omit [Module.Free R P] in
/-- The lowest part of a map that commutes with the differentials up to a sign does so with their
lowering parts. -/
theorem lowering_shiftPart {E : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P')} {ε : R}
    {k : ℕ} (hE : ∀ j x, InCard j x → AtLeast (j + k) (E x))
    (hcomm : ∀ x, differential a' b' (E x) = ε • E (differential a b x)) {i : ℕ}
    {x : Finset (Fin m) →₀ P} (hx : InCard i x) :
    lowering b' (shiftPart k E x) = ε • shiftPart k E (lowering b x) := by
  rcases Nat.eq_zero_or_pos (i + k) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h0
    rw [hx.lowering_eq_zero, map_zero, smul_zero, shiftPart_apply _ _ hx]
    exact (inCard_cardPart _ _).lowering_eq_zero b'
  obtain ⟨q, hq⟩ : ∃ q, i + k = q + 1 := ⟨i + k - 1, by omega⟩
  have h := congrArg (cardPart q) (hcomm x)
  have hr : cardPart q (raising a' (E x)) = 0 :=
    ((hE i x hx).raising a').cardPart_eq_zero (by omega)
  have hr' : cardPart q (E (raising a x)) = 0 :=
    (atLeast_map_differential hE hx).cardPart_eq_zero (by omega)
  rw [differential_eq, differential_eq, LinearMap.add_apply, LinearMap.add_apply, map_add,
    map_add, hr, zero_add, LinearMap.map_smul_of_tower, map_add, hr', zero_add,
    cardPart_lowering, ← hq, ← shiftPart_apply k E hx] at h
  rw [h]
  congr 1
  rcases i with _ | j
  · simp [hx.lowering_eq_zero]
  · rw [shiftPart_apply k E (hx.lowering b)]
    congr 2
    omega

/-- **Lifting.** A map over `R` between the rings that takes the ideal of the lowering entries
into that of the target is the value at the empty sets of a morphism of the factorizations that
does not lower sizes. -/
theorem exists_morphism (hb' : IsExact b') (hw : ∑ r, a r * b r = algebraMap R P w)
    (hw' : ∑ r, a' r * b' r = algebraMap R P' w) (f₀ : P →ₗ[R] P')
    (hf₀ : ∀ p ∈ Ideal.span (Set.range b), f₀ p ∈ Ideal.span (Set.range b')) :
    ∃ f : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      (∀ i x, InCard i x → AtLeast i (f x)) ∧ (∀ x, f x ∅ = f₀ (x ∅)) ∧
        ∀ x, f (differential a b x) = differential a' b' (f x) := by
  let Φ₀ : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P') :=
    Finsupp.lsingle ∅ ∘ₗ f₀ ∘ₗ Finsupp.lapply ∅
  have hΦ₀_apply : ∀ x, Φ₀ x = Finsupp.single ∅ (f₀ (x ∅)) := fun x => rfl
  obtain ⟨F, hF, hF0, hFι⟩ := exists_shifted (b := b) hb' 0 (-1) 0 Φ₀
    (fun i x _ S _ => by simp) (fun i x _ => by simp)
    (fun x _ S hS => by
      rw [hΦ₀_apply, Finsupp.single_eq_of_ne]
      exact fun h => hS (h ▸ Finset.card_empty))
    (fun x _ => by
      rw [hΦ₀_apply]
      exact InCard.lowering_eq_zero (fun S hS => by
        rw [Finsupp.single_eq_of_ne]; exact fun h => hS (h ▸ Finset.card_empty)) b')
    (fun _ x _ => by
      simpa [hΦ₀_apply] using hf₀ _ (lowering_apply_empty_mem b x))
  have hFι' : ∀ x, lowering b' (F x) = F (lowering b x) := fun x => by
    simpa [← sub_eq_add_neg, sub_eq_zero] using hFι x
  have key : ∀ k, ∃ f : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      (∀ i x, InCard i x → AtLeast i (f x)) ∧ (∀ x, InCard 0 x → f x ∅ = f₀ (x ∅)) ∧
        ∀ i x, InCard i x →
          AtLeast (i + (k + 1)) (differential a' b' (f x) - f (differential a b x)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨F, fun i x hx => (hF i x hx).atLeast le_rfl, fun x hx => by
        simp [hF0 x hx, hΦ₀_apply], fun i x hx => ?_⟩
      rw [differential_eq, differential_eq, LinearMap.add_apply, LinearMap.add_apply, map_add,
        hFι', add_sub_add_right_eq_sub]
      intro S hS
      rw [Finsupp.sub_apply, ((hF i x hx).atLeast le_rfl).raising a' S hS,
        ((hF (i + 1) _ (hx.raising a)).atLeast le_rfl) S hS, sub_zero]
    | succ k ih =>
      obtain ⟨f, hf, hf0, hE⟩ := ih
      set E : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P') :=
        (differential a' b').restrictScalars R ∘ₗ f - f ∘ₗ (differential a b).restrictScalars R
        with hEdef
      have hEapply : ∀ x, E x = differential a' b' (f x) - f (differential a b x) := fun x => rfl
      have hcomm : ∀ x, differential a' b' (E x) = (-1 : R) • E (differential a b x) := fun x => by
        simp [hEapply, differential_differential_eq_smul hw,
          differential_differential_eq_smul hw']
      set g := shiftPart (k + 1) E with hg
      have hgc : ∀ i x, InCard i x → InCard (i + (k + 1)) (g x) := fun i x hx => by
        rw [hg, shiftPart_apply _ _ hx]
        exact inCard_cardPart _ _
      have hgι : ∀ i x, InCard i x → lowering b' (g x) = -g (lowering b x) := fun i x hx => by
        simpa using lowering_shiftPart (fun j y hy => by simpa [hEapply] using hE j y hy) hcomm hx
      obtain ⟨Φ₁, hΦ₁⟩ := exists_comp_lowering (b' := b')
        (L := -g ∘ₗ (cardPart 0).restrictScalars R) fun x => by
        refine hb' _ ?_ ?_
        · simpa using hgc 0 _ (inCard_cardPart 0 x) ∅ (by simp)
        · simp [hgι 0 _ (inCard_cardPart 0 x), (inCard_cardPart 0 x).lowering_eq_zero]
      obtain ⟨Φ, hΦ, -, hΦι⟩ := exists_shifted (b := b) hb' (k + 2) (-1) (-g)
        ((cardPart (k + 2)).restrictScalars R ∘ₗ Φ₁)
        (fun i x hx S hS => by simp [hgc (i + 1) x hx S (by omega)])
        (fun i x hx => by simp [hgι (i + 1) x hx])
        (fun x _ => inCard_cardPart _ _)
        (fun x hx => by
          rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← cardPart_lowering, hΦ₁]
          have h := hgc 0 x hx
          rw [Nat.zero_add] at h
          simp [hx.cardPart_eq, h.cardPart_eq])
        (fun h => absurd h (by omega))
      refine ⟨f + Φ, fun i x hx S hS => by
          simp [hf i x hx S hS, hΦ i x hx S (by omega)],
        fun x hx => by simp [hf0 x hx, hΦ 0 x hx ∅ (by simp)], fun i x hx => ?_⟩
      have hsplit : differential a' b' ((f + Φ) x) - (f + Φ) (differential a b x) =
          (E x - g x) + (raising a' (Φ x) - Φ (raising a x)) := by
        have h := hΦι x
        simp only [LinearMap.neg_apply, neg_smul, one_smul] at h
        simp only [LinearMap.add_apply, map_add, hEapply, differential_eq] at h ⊢
        linear_combination (norm := abel) h
      rw [hsplit]
      intro S hS
      rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.sub_apply,
        ((hΦ i x hx).atLeast le_rfl).raising a' S (by omega),
        hΦ (i + 1) _ (hx.raising a) S (by omega), sub_zero, add_zero, hg,
        shiftPart_apply _ _ hx, cardPart_apply]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        exact hE i x hx S (by omega)
  obtain ⟨f, hf, hf0, hE⟩ := key (m' + 1)
  refine ⟨f, hf, fun x => ?_, fun x => ?_⟩
  · conv_lhs => rw [← sum_cardPart x, map_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single 0 (fun i _ hi => hf i _ (inCard_cardPart i x) ∅
      (by simpa [Nat.pos_iff_ne_zero] using hi)) (fun h => absurd (by simp) h),
      hf0 _ (inCard_cardPart 0 x), cardPart_apply, if_pos Finset.card_empty]
  · rw [← sum_cardPart x]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (sub_eq_zero.1 ((hE i _ (inCard_cardPart i x)).eq_zero (by omega))).symm

/-- **Null-homotopy.** A morphism of the factorizations that does not lower sizes and whose
values at the empty sets lie in the ideal of the lowering entries is null-homotopic. -/
theorem exists_nullHomotopy (hb' : IsExact b') (hw : ∑ r, a r * b r = algebraMap R P w)
    (hw' : ∑ r, a' r * b' r = algebraMap R P' w)
    (f : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'))
    (hf : ∀ i x, InCard i x → AtLeast i (f x))
    (hf0 : ∀ x, InCard 0 x → f x ∅ ∈ Ideal.span (Set.range b'))
    (hcomm : ∀ x, f (differential a b x) = differential a' b' (f x)) :
    ∃ h : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      ∀ x, f x = h (differential a b x) + differential a' b' (h x) := by
  have key : ∀ k, ∃ h : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P'),
      (k = 0 → h = 0) ∧ ∀ i x, InCard i x →
        AtLeast (i + k) (f x - (h (differential a b x) + differential a' b' (h x))) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun _ => rfl, fun i x hx => by simpa using hf i x hx⟩
    | succ k ih =>
      obtain ⟨h, hk, hE⟩ := ih
      set E : (Finset (Fin m) →₀ P) →ₗ[R] (Finset (Fin m') →₀ P') :=
        f - (h ∘ₗ (differential a b).restrictScalars R +
          (differential a' b').restrictScalars R ∘ₗ h) with hEdef
      have hEapply : ∀ x, E x = f x - (h (differential a b x) + differential a' b' (h x)) :=
        fun x => rfl
      have hEcomm : ∀ x, differential a' b' (E x) = (1 : R) • E (differential a b x) := fun x => by
        simp [hEapply, hcomm, differential_differential_eq_smul hw,
          differential_differential_eq_smul hw']
        abel
      set g := shiftPart k E with hg
      have hgc : ∀ i x, InCard i x → InCard (i + k) (g x) := fun i x hx => by
        rw [hg, shiftPart_apply _ _ hx]
        exact inCard_cardPart _ _
      have hgι : ∀ i x, InCard i x → lowering b' (g x) = g (lowering b x) := fun i x hx => by
        simpa using lowering_shiftPart (fun j y hy => by simpa [hEapply] using hE j y hy) hEcomm hx
      obtain ⟨Φ₁, hΦ₁⟩ := exists_comp_lowering (b' := b')
        (L := g ∘ₗ (cardPart 0).restrictScalars R) fun x => by
        have hy := inCard_cardPart 0 x
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · have hy' := hgc 0 _ hy
          obtain ⟨z, -, hz⟩ := exists_lowering_eq_single (T := Finset.univ) b'
            (p := g (cardPart 0 x) ∅) (by
              rw [Finset.coe_univ, Set.image_univ, hg, shiftPart_apply _ _ hy, cardPart_apply,
                if_pos Finset.card_empty, hEapply, hk rfl]
              simpa using hf0 _ hy)
          exact ⟨z, hz.trans (InCard.eq_single hy').symm⟩
        · refine hb' _ ?_ ?_
          · simpa using hgc 0 _ hy ∅ (by simpa using hpos.ne)
          · simp [hgι 0 _ hy, hy.lowering_eq_zero]
      obtain ⟨Φ, hΦ, -, hΦι⟩ := exists_shifted (b := b) hb' (k + 1) 1 g
        ((cardPart (k + 1)).restrictScalars R ∘ₗ Φ₁)
        (fun i x hx S hS => hgc (i + 1) x hx S (by omega))
        (fun i x hx => by simp [hgι (i + 1) x hx])
        (fun x _ => inCard_cardPart _ _)
        (fun x hx => by
          rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← cardPart_lowering, hΦ₁]
          have h := hgc 0 x hx
          rw [Nat.zero_add] at h
          simp [hx.cardPart_eq, h.cardPart_eq])
        (fun h => absurd h (by omega))
      refine ⟨h + Φ, fun hc => absurd hc (by omega), fun i x hx => ?_⟩
      have hsplit : f x - ((h + Φ) (differential a b x) + differential a' b' ((h + Φ) x)) =
          (E x - g x) - (Φ (raising a x) + raising a' (Φ x)) := by
        have h' := hΦι x
        simp only [one_smul] at h'
        simp only [LinearMap.add_apply, map_add, hEapply, differential_eq] at h' ⊢
        linear_combination (norm := abel) (-1 : ℤ) • h'
      rw [hsplit]
      intro S hS
      rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.add_apply,
        ((hΦ i x hx).atLeast le_rfl).raising a' S (by omega),
        hΦ (i + 1) _ (hx.raising a) S (by omega), add_zero, sub_zero, hg,
        shiftPart_apply _ _ hx, cardPart_apply]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        exact hE i x hx S (by omega)
  obtain ⟨h, -, hh⟩ := key (m' + 1)
  refine ⟨h, fun x => ?_⟩
  rw [← sum_cardPart x]
  simp only [map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    sub_eq_zero.1 ((hh i _ (inCard_cardPart i x)).eq_zero (by omega))

end Koszul

end FoamCat
