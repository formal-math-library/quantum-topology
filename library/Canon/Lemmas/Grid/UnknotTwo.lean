/-
The grid diagram of the unknot of grid number two: its states, gradings and rectangles.
-/
import Canon.Grid.Grading
import Canon.Lemmas.Grid.RectSum
import Canon.Lemmas.Homology.Subquotient
import Mathlib.Algebra.BigOperators.Fin

/-!
# The `2 × 2` grid diagram of the unknot

The smallest grid diagram, `Grid.Diagram.unknotTwo`, has its two `O`s on the diagonal and its two
`X`s on the antidiagonal.  It has two grid states, the identity and the transposition; each of
its four cells is a rectangle, the two cells with an `O` leave the identity and the two cells
with an `X` leave the transposition.

This file records the values of the Maslov and Alexander functions on the two states and the
value, on each generator, of the endomorphism that counts the empty rectangles without an `X` and
without an `O` in a given set of columns (`Grid.linearCombination_sum_emptyRect_single`).  When
the variable of column `0` is set to zero, this endomorphism matches the generators at the
identity state with generators at the transposition, and its homology between two sets of
generators is computed by `Grid.Diagram.nonempty_linearEquiv_of_unknotTwo_hat`.  When no variable
is set to zero, its homology is computed by `Grid.Diagram.nonempty_linearEquiv_of_unknotTwo_minus`
and `Grid.Diagram.subsingleton_of_unknotTwo_minus`.
-/

namespace Grid

/-- The two grid states of a grid of size two. -/
theorem perm_fin_two (x : Equiv.Perm (Fin 2)) : x = 1 ∨ x = Equiv.swap 0 1 := by
  revert x
  decide

namespace Diagram

/-- The grid diagram of grid number two: the `O`s are in the cells `(0, 0)` and `(1, 1)`, the
`X`s in the cells `(0, 1)` and `(1, 0)`.  It is a diagram of the unknot. -/
def unknotTwo : Diagram 2 := ⟨1, Equiv.swap 0 1, by decide⟩

set_option maxRecDepth 100000 in
/-- The link of `Grid.Diagram.unknotTwo` has one component. -/
theorem unknotTwo_card_component : Fintype.card unknotTwo.Component = 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Both columns of `Grid.Diagram.unknotTwo` lie on its component. -/
theorem unknotTwo_columns (c : unknotTwo.Component) : unknotTwo.columns c = Finset.univ := by
  revert c
  decide +kernel

set_option maxRecDepth 100000 in
/-- The Maslov function of `Grid.Diagram.unknotTwo` on the identity state. -/
theorem unknotTwo_maslov_one : unknotTwo.maslov 1 = -1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Maslov function of `Grid.Diagram.unknotTwo` on the transposition. -/
theorem unknotTwo_maslov_swap : unknotTwo.maslov (Equiv.swap 0 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Alexander function of `Grid.Diagram.unknotTwo` on the identity state. -/
theorem unknotTwo_alexander_one (c : unknotTwo.Component) : unknotTwo.alexander 1 c = -1 := by
  revert c
  decide +kernel

set_option maxRecDepth 100000 in
/-- The Alexander function of `Grid.Diagram.unknotTwo` on the transposition. -/
theorem unknotTwo_alexander_swap (c : unknotTwo.Component) :
    unknotTwo.alexander (Equiv.swap 0 1) c = 0 := by
  revert c
  decide +kernel

/-- The rectangle-counting endomorphism of `Grid.Diagram.unknotTwo` on a generator at the
identity state: the two rectangles leaving that state are the cells of the two `O`s, each
allowed when its column is not in `Z`; both lead to the transposition. -/
theorem unknotTwo_linearCombination_one (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ)
    (Z : Finset (Fin 2)) (m : Fin 2 → ℕ) :
    Finsupp.linearCombination k (fun g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) =>
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB 2 =>
          r.src = g.1 ∧ (∀ i, r.rect.chain (i, unknotTwo.X i) = 0) ∧
            ∀ i ∈ Z, r.rect.chain (i, unknotTwo.O i) = 0),
          Finsupp.single (r.tgt, g.2 + fun i => (r.rect.chain (i, unknotTwo.O i)).toNat)
            (((S r : ℤ) : k))) (Finsupp.single (1, m) 1) =
      (if 0 ∉ Z then Finsupp.single (Equiv.swap 0 1, m + Pi.single 0 1) (colSign k S 1 0 1)
        else 0) +
      (if 1 ∉ Z then Finsupp.single (Equiv.swap 0 1, m + Pi.single 1 1) (colSign k S 1 1 0)
        else 0) := by
  have e : ∀ a b i : Fin 2, (InArc a b i ∧
      InArc ((1 : Equiv.Perm (Fin 2)) a) ((1 : Equiv.Perm (Fin 2)) b) (unknotTwo.O i)) ↔
      (a ≠ b ∧ i = a) := by decide
  have hx : ∀ a b i : Fin 2, ¬ (InArc a b i ∧
      InArc ((1 : Equiv.Perm (Fin 2)) a) ((1 : Equiv.Perm (Fin 2)) b) (unknotTwo.X i)) := by
    decide
  have he : ∀ a b : Fin 2, (a ≠ b ∧ ∀ i, InOpenArc a b i →
      ¬ InOpenArc ((1 : Equiv.Perm (Fin 2)) a) ((1 : Equiv.Perm (Fin 2)) b)
        ((1 : Equiv.Perm (Fin 2)) i)) ↔ a ≠ b := by decide
  have hs : ∀ a b : Fin 2, a ≠ b →
      (1 : Equiv.Perm (Fin 2)) * Equiv.swap a b = Equiv.swap 0 1 := by decide
  have hm : ∀ a b : Fin 2, a ≠ b →
      (fun i : Fin 2 => if a ≠ b ∧ i = a then 1 else 0) = (Pi.single a 1 : Fin 2 → ℕ) := by
    decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have c00 : ∀ a : Fin 2, ¬ ((a ≠ a ∧ ∀ i : Fin 2, ¬ False) ∧ ∀ i ∈ Z, ¬ (a ≠ a ∧ i = a)) :=
    fun a h => h.1.1 rfl
  have c01 : ∀ a b : Fin 2, a ≠ b →
      (((a ≠ b ∧ ∀ i : Fin 2, ¬ False) ∧ ∀ i ∈ Z, ¬ (a ≠ b ∧ i = a)) ↔ a ∉ Z) := by
    intro a b hab
    constructor
    · intro h ha
      exact h.2 a ha ⟨hab, rfl⟩
    · intro h
      exact ⟨⟨hab, fun _ hf => hf⟩, fun i hi hia => h (hia.2 ▸ hi)⟩
  rw [linearCombination_sum_emptyRect_single]
  simp only [e, hx, ← and_assoc, he]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, if_neg (c00 0), if_neg (c00 1),
    zero_add, add_zero, if_congr (c01 0 1 h01) rfl rfl, if_congr (c01 1 0 h10) rfl rfl,
    hs 0 1 h01, hs 1 0 h10, hm 0 1 h01, hm 1 0 h10]

/-- The rectangle-counting endomorphism of `Grid.Diagram.unknotTwo` vanishes on the generators at
the transposition: the two rectangles leaving that state are the cells of the two `X`s. -/
theorem unknotTwo_linearCombination_swap (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ)
    (Z : Finset (Fin 2)) (m : Fin 2 → ℕ) :
    Finsupp.linearCombination k (fun g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) =>
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB 2 =>
          r.src = g.1 ∧ (∀ i, r.rect.chain (i, unknotTwo.X i) = 0) ∧
            ∀ i ∈ Z, r.rect.chain (i, unknotTwo.O i) = 0),
          Finsupp.single (r.tgt, g.2 + fun i => (r.rect.chain (i, unknotTwo.O i)).toNat)
            (((S r : ℤ) : k))) (Finsupp.single (Equiv.swap 0 1, m) 1) = 0 := by
  have hx : ∀ a b : Fin 2, a ≠ b → ¬ ∀ i : Fin 2, ¬ (InArc a b i ∧
      InArc ((Equiv.swap (0 : Fin 2) 1) a) ((Equiv.swap (0 : Fin 2) 1) b) (unknotTwo.X i)) := by
    decide
  rw [linearCombination_sum_emptyRect_single]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg ?_
  rintro ⟨hab, -, h, -⟩
  exact hx a b hab h

/-- With the variable of column `0` set to zero, the rectangle-counting endomorphism of
`Grid.Diagram.unknotTwo` sends the generator `U^m x` at the identity state to a unit multiple of
the generator `U_1 U^m y` at the transposition. -/
theorem unknotTwo_linearCombination_hat_one (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ) :
    ∃ u : kˣ, ∀ m : Fin 2 → ℕ,
      Finsupp.linearCombination k (fun g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) =>
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB 2 =>
          r.src = g.1 ∧ (∀ i, r.rect.chain (i, unknotTwo.X i) = 0) ∧
            ∀ i ∈ ({0} : Finset (Fin 2)), r.rect.chain (i, unknotTwo.O i) = 0),
          Finsupp.single (r.tgt, g.2 + fun i => (r.rect.chain (i, unknotTwo.O i)).toNat)
            (((S r : ℤ) : k))) (Finsupp.single (1, m) 1) =
      Finsupp.single (Equiv.swap 0 1, m + Pi.single 1 1) (u : k) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have he : EmptyAt (1 : Equiv.Perm (Fin 2)) 1 0 := by
    unfold EmptyAt
    decide
  refine ⟨Units.mkOfMulEqOne _ _ (colSign_mul_self k S 1 1 0 h10 he), fun m => ?_⟩
  rw [unknotTwo_linearCombination_one, if_neg (by simp), if_pos (by simp), zero_add]
  rfl

/-- **The hat complex of the `2 × 2` unknot is a matching.**  Let `d` be an endomorphism of the
free module on the pairs `(x, m)` that sends each generator `U^m x` at the identity state to a
unit multiple of the generator `U_1 U^m y` at the transposition and kills the generators at the
transposition.  Then, for sets `SA`, `SB` of generators, the elements supported in `SA` that `d`
kills, modulo the images of the elements supported in `SB`, form a free module on the generators
of `SA` at the transposition that are not `U_1` times a generator of `SB` at the identity. -/
theorem nonempty_linearEquiv_of_unknotTwo_hat {k : Type*} [CommRing k]
    (d : ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k))
    (u : kˣ)
    (h1 : ∀ m : Fin 2 → ℕ, d (Finsupp.single (1, m) 1) =
      Finsupp.single (Equiv.swap 0 1, m + Pi.single 1 1) (u : k))
    (h2 : ∀ m : Fin 2 → ℕ, d (Finsupp.single (Equiv.swap 0 1, m) 1) = 0)
    (SA SB : Set (Equiv.Perm (Fin 2) × (Fin 2 → ℕ))) :
    Nonempty (Submodule.subquotient (LinearMap.ker d ⊓ Finsupp.supported k k SA)
        ((Finsupp.supported k k SB).map d) ≃ₗ[k]
      ({g | g ∈ SA ∧ g ∉ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) | g.1 = 1} ∧
        ∀ g' ∈ SB, g' ∈ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) | g.1 = 1} →
          (Equiv.swap (0 : Fin 2) 1, g'.2 + Pi.single 1 1) ≠ g} →₀ k)) := by
  refine Finsupp.nonempty_subquotient_linearEquiv_of_matching d {g | g.1 = 1}
    (fun g => (Equiv.swap 0 1, g.2 + Pi.single 1 1)) (fun _ => u) ?_ ?_ ?_ SA SB ?_ ?_
  · rintro ⟨x, m⟩ hx ⟨x', m'⟩ hx' h
    simp only [Set.mem_ofPred_eq] at hx hx'
    simp only [Prod.mk.injEq, add_left_inj, true_and] at h
    rw [hx, hx', h]
  · rintro ⟨x, m⟩ hx
    simp only [Set.mem_ofPred_eq] at hx
    subst hx
    exact h1 m
  · rintro ⟨x, m⟩ hx
    have hx' : x = Equiv.swap 0 1 := (perm_fin_two x).resolve_left hx
    subst hx'
    exact h2 m
  · intro w
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    exact and_comm
  · intro w
    exact Submodule.mem_map

section Minus

variable {k : Type*} [CommRing k]

/-- Chains of the minus complex of the `2 × 2` unknot used to compute its homology.  For a
differential `d` with `d (U^m x) = c₀ U_0 U^m y + c₁ U_1 U^m y` at the identity state `x`, where
`c₀ ^ 2 = 1`, the chain `unknotTwoMinusChain c₀ c₁ a b` is a combination of generators at the
identity state whose image under `d` is `U_0^a U_1^b y - (-(c₀ c₁))^a U_1^(a + b) y`. -/
noncomputable def unknotTwoMinusChain (c₀ c₁ : k) :
    ℕ → ℕ → ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k)
  | 0, _ => 0
  | a + 1, b => c₀ • Finsupp.single (1, ![a, b]) 1 +
      (-(c₀ * c₁)) • unknotTwoMinusChain c₀ c₁ a (b + 1)

/-- The chain `unknotTwoMinusChain c₀ c₁ a b` is supported in the generators `U^m x` at the
identity state with `m 0 + m 1 + 1 = a + b`. -/
theorem unknotTwoMinusChain_mem (c₀ c₁ : k) (SB : Set (Equiv.Perm (Fin 2) × (Fin 2 → ℕ)))
    (a b : ℕ)
    (hB : ∀ m : Fin 2 → ℕ, m 0 + m 1 + 1 = a + b → ((1 : Equiv.Perm (Fin 2)), m) ∈ SB) :
    unknotTwoMinusChain c₀ c₁ a b ∈ Finsupp.supported k k SB := by
  induction a generalizing b with
  | zero =>
    rw [unknotTwoMinusChain]
    exact Submodule.zero_mem _
  | succ a ih =>
    rw [unknotTwoMinusChain]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Finsupp.single_mem_supported k _
      (hB _ ?_))) (Submodule.smul_mem _ _ (ih (b + 1) fun m hm => hB m (by omega)))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- The image of the chain `unknotTwoMinusChain c₀ c₁ a b` under a differential `d` with
`d (U^m x) = c₀ U_0 U^m y + c₁ U_1 U^m y`, where `c₀ ^ 2 = 1`. -/
theorem map_unknotTwoMinusChain
    (d : ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k))
    (c₀ c₁ : k) (h₀ : c₀ * c₀ = 1)
    (hd1 : ∀ m : Fin 2 → ℕ, d (Finsupp.single (1, m) 1) =
      Finsupp.single (Equiv.swap 0 1, m + Pi.single 0 1) c₀ +
        Finsupp.single (Equiv.swap 0 1, m + Pi.single 1 1) c₁)
    (a b : ℕ) :
    d (unknotTwoMinusChain c₀ c₁ a b) =
      Finsupp.single (Equiv.swap 0 1, ![a, b]) 1 -
        (-(c₀ * c₁)) ^ a • Finsupp.single (Equiv.swap 0 1, ![0, a + b]) 1 := by
  induction a generalizing b with
  | zero => rw [unknotTwoMinusChain, map_zero, pow_zero, one_smul, zero_add, sub_self]
  | succ a ih =>
    have e0 : (![a, b] : Fin 2 → ℕ) + Pi.single 0 1 = ![a + 1, b] := by
      funext i
      fin_cases i <;> simp
    have e1 : (![a, b] : Fin 2 → ℕ) + Pi.single 1 1 = ![a, b + 1] := by
      funext i
      fin_cases i <;> simp
    have e2 : a + (b + 1) = a + 1 + b := by omega
    rw [unknotTwoMinusChain, map_add, map_smul, map_smul, hd1, ih, e0, e1, e2, smul_add, smul_sub,
      Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, h₀, mul_one, smul_smul, ← pow_succ', add_assoc, ← add_sub_assoc,
      ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, zero_sub, ← sub_eq_add_neg]

/-- **The minus complex of the `2 × 2` unknot, in even Maslov gradings.**  Let `d` be an
endomorphism of the free module on the pairs `(x, m)` that sends each generator `U^m x` at the
identity state to `c₀ U_0 U^m y + c₁ U_1 U^m y`, with `c₀ ^ 2 = 1`, and kills the generators at
the transposition `y`.  Then the elements killed by `d` among the combinations of the generators
`U^m y` with `m 0 + m 1 = j`, modulo the images of the combinations of the generators `U^m x`
with `m 0 + m 1 + 1 = j`, form a free module of rank one, on the class of `U_1^j y`. -/
theorem nonempty_linearEquiv_of_unknotTwo_minus
    (d : ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k))
    (c₀ c₁ : k) (h₀ : c₀ * c₀ = 1)
    (hd1 : ∀ m : Fin 2 → ℕ, d (Finsupp.single (1, m) 1) =
      Finsupp.single (Equiv.swap 0 1, m + Pi.single 0 1) c₀ +
        Finsupp.single (Equiv.swap 0 1, m + Pi.single 1 1) c₁)
    (hd2 : ∀ m : Fin 2 → ℕ, d (Finsupp.single (Equiv.swap 0 1, m) 1) = 0)
    (j : ℕ) (SA SB : Set (Equiv.Perm (Fin 2) × (Fin 2 → ℕ)))
    (hA : ∀ g, g ∈ SA ↔ g.1 = Equiv.swap 0 1 ∧ g.2 0 + g.2 1 = j)
    (hB : ∀ m : Fin 2 → ℕ, m 0 + m 1 + 1 = j → ((1 : Equiv.Perm (Fin 2)), m) ∈ SB) :
    Nonempty (Submodule.subquotient (LinearMap.ker d ⊓ Finsupp.supported k k SA)
        ((Finsupp.supported k k SB).map d) ≃ₗ[k] k) := by
  classical
  have hρ : c₀ * -(c₀ * c₁) + c₁ = 0 := by
    rw [mul_neg, ← mul_assoc, h₀, one_mul, neg_add_cancel]
  let φ : ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k) →ₗ[k] k :=
    Finsupp.linearCombination k fun g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) =>
      if g.1 = Equiv.swap 0 1 then (-(c₀ * c₁)) ^ g.2 0 else 0
  have hφ1 : ∀ (m : Fin 2 → ℕ) (c : k),
      φ (Finsupp.single (Equiv.swap 0 1, m) c) = c * (-(c₀ * c₁)) ^ m 0 := by
    intro m c
    simp only [φ, Finsupp.linearCombination_single, if_true, smul_eq_mul]
  let z : k →ₗ[k] ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k) :=
    LinearMap.toSpanSingleton k _ (Finsupp.single (Equiv.swap 0 1, ![0, j]) 1)
  have hz1 : ∀ a : k, z a = a • Finsupp.single (Equiv.swap 0 1, ![0, j]) 1 := fun a => rfl
  refine Submodule.nonempty_subquotient_linearEquiv φ z ?_ ?_ ?_ ?_
  · intro a
    refine ⟨?_, ?_⟩
    · change d (z a) = 0
      rw [hz1, map_smul, hd2, smul_zero]
    · rw [hz1]
      exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported k _ ((hA _).2 ⟨rfl, by simp⟩))
  · intro a
    rw [hz1, map_smul, hφ1]
    simp
  · rintro w ⟨v, -, rfl⟩
    have h0 : φ ∘ₗ d = 0 := by
      apply Finsupp.lhom_ext'
      rintro ⟨x, m⟩
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
      rcases perm_fin_two x with rfl | rfl
      · rw [hd1, map_add, hφ1, hφ1]
        simp only [Pi.add_apply, Pi.single_eq_same]
        have h10 : (Pi.single (1 : Fin 2) 1 : Fin 2 → ℕ) 0 = 0 := rfl
        rw [h10, add_zero, pow_succ, mul_left_comm, mul_comm c₁, ← mul_add, hρ, mul_zero]
      · rw [hd2, map_zero]
    exact LinearMap.congr_fun h0 v
  · rintro w ⟨-, hwA⟩
    have key : ∀ g ∈ SA, Finsupp.single g (1 : k) - z (φ (Finsupp.single g 1)) ∈
        (Finsupp.supported k k SB).map d := by
      rintro ⟨x, m⟩ hg
      obtain ⟨hx, hm⟩ := (hA _).1 hg
      simp only at hx hm
      subst hx
      have hm' : m = ![m 0, m 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hφ1, one_mul, hz1]
      refine ⟨unknotTwoMinusChain c₀ c₁ (m 0) (m 1),
        unknotTwoMinusChain_mem c₀ c₁ SB _ _ fun m' h => hB m' (by omega), ?_⟩
      rw [map_unknotTwoMinusChain d c₀ c₁ h₀ hd1, hm, ← hm']
    have hsum : w - z (φ w) = ∑ g ∈ w.support,
        w g • (Finsupp.single g (1 : k) - z (φ (Finsupp.single g 1))) := by
      have := Finsupp.map_eq_sum_support (LinearMap.id - z ∘ₗ φ) w
      simpa using this
    rw [hsum]
    exact Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (key g (hwA hg))

/-- **The minus complex of the `2 × 2` unknot, in odd Maslov gradings.**  Let `d` be an
endomorphism of the free module on the pairs `(x, m)` that sends each generator `U^m x` at the
identity state to `c₀ U_0 U^m y + c₁ U_1 U^m y`, with `c₀ ^ 2 = 1`.  Then `d` kills no nonzero
combination of generators at the identity state: a subquotient whose cycles are such combinations
is trivial. -/
theorem subsingleton_of_unknotTwo_minus
    (d : ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k))
    (c₀ c₁ : k) (h₀ : c₀ * c₀ = 1)
    (hd1 : ∀ m : Fin 2 → ℕ, d (Finsupp.single (1, m) 1) =
      Finsupp.single (Equiv.swap 0 1, m + Pi.single 0 1) c₀ +
        Finsupp.single (Equiv.swap 0 1, m + Pi.single 1 1) c₁)
    (SA : Set (Equiv.Perm (Fin 2) × (Fin 2 → ℕ))) (hA : ∀ g ∈ SA, g.1 = 1)
    (Bd : Submodule k ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k)) :
    Subsingleton (Submodule.subquotient (LinearMap.ker d ⊓ Finsupp.supported k k SA) Bd) := by
  classical
  have hρ : c₀ * -(c₀ * c₁) + c₁ = 0 := by
    rw [mul_neg, ← mul_assoc, h₀, one_mul, neg_add_cancel]
  let h : ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin 2) × (Fin 2 → ℕ)) →₀ k) :=
    Finsupp.linearCombination k fun g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) =>
      if g.1 = Equiv.swap 0 1 then unknotTwoMinusChain c₀ c₁ (g.2 0) (g.2 1) else 0
  have hh : ∀ (m : Fin 2 → ℕ) (c : k), h (Finsupp.single (Equiv.swap 0 1, m) c) =
      c • unknotTwoMinusChain c₀ c₁ (m 0) (m 1) := by
    intro m c
    simp only [h, Finsupp.linearCombination_single, if_true]
  have hhd : ∀ m : Fin 2 → ℕ, h (d (Finsupp.single (1, m) 1)) = Finsupp.single (1, m) 1 := by
    intro m
    have hm' : ![m 0, m 1] = m := by
      funext i
      fin_cases i <;> rfl
    have h10 : (Pi.single (1 : Fin 2) 1 : Fin 2 → ℕ) 0 = 0 := rfl
    have h01 : (Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ) 1 = 0 := rfl
    rw [hd1, map_add, hh, hh]
    simp only [Pi.add_apply, Pi.single_eq_same]
    rw [h10, h01, add_zero, add_zero, unknotTwoMinusChain, hm', smul_add, smul_smul, smul_smul, h₀,
      one_smul, add_assoc, ← add_smul, hρ, zero_smul, add_zero]
  refine Submodule.subsingleton_subquotient fun w hw => ?_
  have hw0 : w = 0 := by
    have hker : d w = 0 := hw.1
    have hsupp : ∀ g ∈ w.support, g.1 = 1 := fun g hg => hA g (hw.2 hg)
    have h1 : h (d w) = w := by
      have := Finsupp.map_eq_sum_support (h ∘ₗ d) w
      rw [LinearMap.comp_apply] at this
      rw [this]
      conv_rhs => rw [← Finsupp.sum_single w]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      obtain ⟨x, m⟩ := g
      have hx : x = 1 := hsupp _ hg
      subst hx
      rw [LinearMap.comp_apply, hhd, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [← h1, hker, map_zero]
  rw [hw0]
  exact Submodule.zero_mem _

end Minus

end Diagram

end Grid
