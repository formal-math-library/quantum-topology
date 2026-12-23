/-
Commuting elements of the free product of the plane lattice and the integers.
-/
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Commuting elements of `ℤ² ∗ ℤ`

The fundamental group of a torus times an interval with a one-handle is `ℤ² ∗ ℤ`. Its maps
`ψₙ` to `ℤ ∗ ℤ`, given on the lattice by `(i, j) ↦ i + n j`, are faithful on each element for
large `n`, and two commuting elements have commuting images, which are powers of one element.
So an abelian subgroup that maps onto the lattice lies in a conjugate of it, and of two abelian
subgroups that generate, one maps onto the lattice.

## Main results

* `IsFreeGroup.exists_mem_zpowers_of_commute`: two commuting elements of a free group.
* `Monoid.CoprodI.mem_range_of_of_commute`: centralisers of letters.
* `Monoid.CoprodI.exists_conj_le_range_lattice`: of two generating abelian subgroups of
  `ℤ² ∗ ℤ` one is conjugate into the lattice and is not cyclic.
-/

open Function Multiplicative

namespace IsFreeGroup

variable {G : Type*} [Group G] [IsFreeGroup G]

/-- A commutative free group is cyclic. -/
theorem isCyclic_of_comm (hcomm : ∀ a b : G, a * b = b * a) : IsCyclic G := by
  classical
  let e : FreeGroup (Generators G) ≃* G := toFreeGroup G |>.symm
  have hone : ∀ a b : Generators G, a = b := by
    intro a b
    by_contra hab
    have h : FreeGroup.of a * FreeGroup.of b = FreeGroup.of b * FreeGroup.of a :=
      e.injective (by simpa using hcomm (e (FreeGroup.of a)) (e (FreeGroup.of b)))
    have := congrArg (FreeGroup.lift fun c =>
      if c = a then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2) h
    simp only [map_mul, FreeGroup.lift_apply_of, if_pos, if_neg (Ne.symm hab)] at this
    exact absurd this (by decide)
  rcases isEmpty_or_nonempty (Generators G) with hE | ⟨⟨a⟩⟩
  · exact ⟨⟨1, fun x => ⟨0, by
      simpa using (congrArg e (Subsingleton.elim (1 : FreeGroup (Generators G)) (e.symm x)))⟩⟩⟩
  · refine ⟨⟨e (FreeGroup.of a), fun x => ?_⟩⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    show ∃ m : ℤ, e (FreeGroup.of a) ^ m = e y
    induction y using FreeGroup.induction_on with
    | C1 => exact ⟨0, by simp⟩
    | of c => exact ⟨1, by rw [hone c a, zpow_one]⟩
    | inv_of c h => obtain ⟨m, hm⟩ := h; exact ⟨-m, by rw [zpow_neg, hm, map_inv]⟩
    | mul c d hc hd =>
      obtain ⟨m, hm⟩ := hc
      obtain ⟨m', hm'⟩ := hd
      exact ⟨m + m', by rw [zpow_add, hm, hm', map_mul]⟩

/-- An abelian subgroup of a free group consists of the powers of one of its elements. -/
theorem exists_le_zpowers_of_isMulCommutative (H : Subgroup G)
    (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) : ∃ z ∈ H, H ≤ Subgroup.zpowers z := by
  obtain ⟨⟨z, hz⟩⟩ := isCyclic_of_comm (G := H) fun a b => Subtype.ext (hH a a.2 b b.2)
  refine ⟨z, z.2, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hz ⟨x, hx⟩)
  exact Subgroup.mem_zpowers_iff.2 ⟨m, congrArg Subtype.val hm⟩

/-- Two commuting elements of a free group are powers of one element. -/
theorem exists_mem_zpowers_of_commute {a b : G} (h : Commute a b) :
    ∃ z, a ∈ Subgroup.zpowers z ∧ b ∈ Subgroup.zpowers z := by
  obtain ⟨z, -, hz⟩ := exists_le_zpowers_of_isMulCommutative (Subgroup.closure {a, b})
    (fun x hx y hy => by
      have : IsMulCommutative (Subgroup.closure ({a, b} : Set G)) :=
        Subgroup.isMulCommutative_closure (by
          rintro x (rfl | rfl) y (rfl | rfl) <;>
            first | rfl | exact h.eq | exact h.eq.symm)
      exact congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : Subgroup.closure ({a, b} : Set G)) ⟨y, hy⟩))
  exact ⟨z, hz (Subgroup.subset_closure (by simp)), hz (Subgroup.subset_closure (by simp))⟩

end IsFreeGroup

namespace Monoid.CoprodI

variable {ι : Type*} {G H : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (H i)]
  [DecidableEq ι] [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (H i)]

omit [DecidableEq ι] [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (H i)] in
/-- A reduced word is carried to a reduced word by maps of the factors that kill none of its
letters. -/
theorem NeWord.exists_map (f : ∀ i, G i →* H i) {i j : ι} (w : NeWord G i j)
    (hf : ∀ l ∈ w.toList, f l.1 l.2 ≠ 1) :
    ∃ v : NeWord H i j, v.prod = lift (fun i => of.comp (f i)) w.prod ∧
      v.toList.length = w.toList.length := by
  induction w with
  | singleton x hx =>
    refine ⟨.singleton (f _ x) (hf ⟨_, x⟩ (by simp [NeWord.toList])), ?_, rfl⟩
    simp [NeWord.prod, NeWord.toWord, Word.prod, NeWord.toList]
  | append w₁ hne w₂ ih₁ ih₂ =>
    obtain ⟨v₁, h₁, l₁⟩ := ih₁ fun l hl => hf l (by simp [NeWord.toList, hl])
    obtain ⟨v₂, h₂, l₂⟩ := ih₂ fun l hl => hf l (by simp [NeWord.toList, hl])
    exact ⟨v₁.append hne v₂, by rw [NeWord.append_prod, NeWord.append_prod, map_mul, h₁, h₂],
      by simp [NeWord.toList, l₁, l₂]⟩

/-- Maps of the factors do not lengthen. -/
theorem syllableLength_map_le (f : ∀ i, G i →* H i) (g : CoprodI G) :
    syllableLength (lift (fun i => of.comp (f i)) g) ≤ syllableLength g := by
  obtain ⟨v, rfl⟩ : ∃ v : Word G, v.prod = g := ⟨_, Word.equiv.symm_apply_apply g⟩
  conv_rhs => rw [syllableLength, Word.prod_smul_empty]
  rw [Word.prod, map_list_prod, List.map_map]
  generalize v.toList = L
  induction L with
  | nil => simp [syllableLength_one]
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    refine (syllableLength_mul_le _ _).trans (Nat.add_le_add ?_ ih)
    simpa using syllableLength_of_le (f l.1 l.2)

/-- A factor is malnormal: only its elements conjugate a non-trivial letter into it. -/
theorem mem_range_of_of_conj_mem {i : ι} {a : G i} (ha : a ≠ 1) {z : CoprodI G}
    (hz : z * of a * z⁻¹ ∈ (of : G i →* CoprodI G).range) :
    z ∈ (of : G i →* CoprodI G).range := by
  obtain ⟨v, hv⟩ : ∃ v : Word G, v.prod = z⁻¹ := ⟨_, Word.equiv.symm_apply_apply z⁻¹⟩
  have hp : v = Word.rcons (Word.equivPair i v) := ((Word.equivPair i).symm_apply_apply v).symm
  rw [hp, Word.prod_rcons] at hv
  set h := (Word.equivPair i v).head
  set y := (Word.equivPair i v).tail
  by_cases hy : y = Word.empty
  · exact ⟨h⁻¹, by rw [map_inv, inv_eq_iff_eq_inv, ← hv, hy, Word.prod_empty, mul_one]⟩
  obtain ⟨j, k, w, hw⟩ := NeWord.of_word y hy
  have hj : j ≠ i := by
    intro e
    refine (Word.equivPair i v).fstIdx_ne ?_
    rw [show (Word.equivPair i v).tail = w.toWord from hw.symm, Word.fstIdx]
    simp [NeWord.toWord, e]
  have ha' : h⁻¹ * a * h ≠ 1 := by simpa [mul_assoc, mul_eq_one_iff_eq_inv] using ha
  obtain ⟨b, hb⟩ := hz
  have e : ((w.inv.append hj (NeWord.singleton _ ha')).append (Ne.symm hj) w).prod = of b := by
    have hy' : w.prod = y.prod := congrArg Word.prod hw
    have hz' : z = y.prod⁻¹ * (of h)⁻¹ := by rw [← mul_inv_rev, hv, inv_inv]
    rw [NeWord.append_prod, NeWord.append_prod, NeWord.inv_prod, NeWord.prod_singleton, hy',
      map_mul, map_mul, map_inv]
    rw [hb, hz']
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  have hl := NeWord.syllableLength_prod
    ((w.inv.append hj (NeWord.singleton _ ha')).append (Ne.symm hj) w)
  rw [e] at hl
  have := syllableLength_of_le b
  have := w.length_pos
  have := w.inv.length_pos
  simp only [NeWord.toList, List.length_append, List.length_singleton] at hl
  omega

/-- The centraliser of a non-trivial letter is its factor. -/
theorem mem_range_of_of_commute {i : ι} {a : G i} (ha : a ≠ 1) {z : CoprodI G}
    (hz : Commute z (of a)) : z ∈ (of : G i →* CoprodI G).range :=
  mem_range_of_of_conj_mem ha ⟨a, by rw [hz.eq, mul_inv_cancel_right]⟩

open Subgroup

/-- The factors of `ℤ² ∗ ℤ`: the lattice for `true`, the integers for `false`. -/
abbrev LatticeFactor (b : Bool) : Type := Multiplicative (Fin (b.toNat + 1) → ℤ)

/-- The image of an element in `ℤ³`. -/
private def latticeAb : CoprodI LatticeFactor →* Multiplicative (ℤ × ℤ × ℤ) :=
  lift fun b => match b with
    | true => AddMonoidHom.toMultiplicative
        { toFun := fun v => (v 0, v 1, 0), map_zero' := rfl
          map_add' := fun v w => by simp }
    | false => AddMonoidHom.toMultiplicative
        { toFun := fun v => (0, 0, v 0), map_zero' := rfl
          map_add' := fun v w => by simp }

/-- The maps `ψₙ` of the factors: `(i, j) ↦ i + n j` on the lattice. -/
private def latticeSpec (n : ℤ) : ∀ b, LatticeFactor b →* Multiplicative ℤ
  | true => AddMonoidHom.toMultiplicative
      { toFun := fun v => v 0 + n * v 1, map_zero' := by simp
        map_add' := fun v w => by simp; ring }
  | false => AddMonoidHom.toMultiplicative
      { toFun := fun v => v 0, map_zero' := rfl, map_add' := fun v w => rfl }

/-- The image of an element of `ℤ ∗ ℤ` in `ℤ²`. -/
private def planeAb : CoprodI (fun _ : Bool => Multiplicative ℤ) →* Multiplicative (ℤ × ℤ) :=
  lift fun b => match b with
    | true => AddMonoidHom.toMultiplicative (AddMonoidHom.inl ℤ ℤ)
    | false => AddMonoidHom.toMultiplicative (AddMonoidHom.inr ℤ ℤ)

/-- The map `ψₙ`. -/
private def specialise (n : ℤ) : CoprodI LatticeFactor →* CoprodI (fun _ : Bool => Multiplicative ℤ) :=
  lift fun b => (of (M := fun _ : Bool => Multiplicative ℤ) (i := b)).comp (latticeSpec n b)

private theorem planeAb_specialise (n : ℤ) (x : CoprodI LatticeFactor) :
    toAdd (planeAb (specialise n x)) =
      ((toAdd (latticeAb x)).1 + n * (toAdd (latticeAb x)).2.1, (toAdd (latticeAb x)).2.2) := by
  induction x using CoprodI.induction_on with
  | one => simp [Prod.ext_iff]
  | of b v => cases b <;> simp [planeAb, specialise, latticeAb, latticeSpec]
  | mul x y hx hy => simp [hx, hy, mul_add, add_add_add_comm]

private theorem isFreeGroup_coprod_int : IsFreeGroup (CoprodI fun _ : Bool => Multiplicative ℤ) :=
  haveI : IsFreeGroup (Multiplicative ℤ) :=
    IsFreeGroup.ofMulEquiv (FreeGroup.mulEquivIntOfUnique (α := Unit))
  inferInstance

/-- Two commuting elements specialise to powers of one element. -/
private theorem exists_specialise_eq_zpow (n : ℤ) {x y : CoprodI LatticeFactor} (h : Commute x y) :
    ∃ (z : CoprodI (fun _ : Bool => Multiplicative ℤ)) (a b : ℤ),
      specialise n x = z ^ a ∧ specialise n y = z ^ b ∧
      toAdd (planeAb (specialise n x)) = a • toAdd (planeAb z) ∧
      toAdd (planeAb (specialise n y)) = b • toAdd (planeAb z) := by
  have := isFreeGroup_coprod_int
  obtain ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩ := IsFreeGroup.exists_mem_zpowers_of_commute (h.map (specialise n))
  refine ⟨z, a, b, ha.symm, hb.symm, ?_, ?_⟩
  · rw [← ha]; simp
  · rw [← hb]; simp

/-- Commuting elements one of which leaves the lattice of `ℤ³` have parallel images. -/
private theorem parallel_of_commute {x y : CoprodI LatticeFactor} (h : Commute x y) :
    (toAdd (latticeAb y)).1 * (toAdd (latticeAb x)).2.2 =
        (toAdd (latticeAb x)).1 * (toAdd (latticeAb y)).2.2 ∧
      (toAdd (latticeAb y)).2.1 * (toAdd (latticeAb x)).2.2 =
        (toAdd (latticeAb x)).2.1 * (toAdd (latticeAb y)).2.2 := by
  have key : ∀ n : ℤ, ((toAdd (latticeAb y)).1 + n * (toAdd (latticeAb y)).2.1) *
      (toAdd (latticeAb x)).2.2 =
        ((toAdd (latticeAb x)).1 + n * (toAdd (latticeAb x)).2.1) *
      (toAdd (latticeAb y)).2.2 := by
    intro n
    obtain ⟨z, a, b, -, -, hx, hy⟩ := exists_specialise_eq_zpow n h
    rw [planeAb_specialise] at hx hy
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy
    rw [hx.1, hx.2, hy.1, hy.2]
    ring
  have h0 := key 0
  have h1 := key 1
  exact ⟨by linear_combination h0, by linear_combination h1 - h0⟩

/-- An element over the first basis vector that commutes with one over the second lies in a
conjugate of the lattice. -/
private theorem exists_conj_of_commute {x y : CoprodI LatticeFactor} (h : Commute x y)
    (hx : toAdd (latticeAb x) = (1, 0, 0)) (hy : toAdd (latticeAb y) = (0, 1, 0)) :
    ∃ (a : LatticeFactor true) (u : CoprodI LatticeFactor), a ≠ 1 ∧ x = u * of a * u⁻¹ := by
  rcases exists_conj_of_or_neWord x with rfl | ⟨b, a, u, rfl⟩ | ⟨i, j, w, u, hij, hu⟩
  · simp [Prod.ext_iff] at hx
  · cases b with
    | false => simp [latticeAb, Prod.ext_iff] at hx
    | true =>
      refine ⟨a, u, ?_, rfl⟩
      rintro rfl
      simp [Prod.ext_iff] at hx
  exfalso
  -- a parameter faithful on the letters and larger than the length of `y`
  let size : (Σ b, LatticeFactor b) → ℕ := fun l => ((toAdd l.2) 0).natAbs
  set N := (w.toList.map size).sum + syllableLength y
  have hf : ∀ l ∈ w.toList, latticeSpec ((N + 1 : ℕ) : ℤ) l.1 l.2 ≠ 1 := by
    rintro ⟨b, v⟩ hl hv
    have hne : v ≠ 1 := w.toWord.ne_one ⟨b, v⟩ hl
    have hle : size ⟨b, v⟩ ≤ (w.toList.map size).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hl)
    cases b with
    | false =>
      refine hne (toAdd.injective (funext fun i => ?_))
      fin_cases i
      simpa [latticeSpec] using hv
    | true =>
      have hv' : toAdd v 0 + ((N + 1 : ℕ) : ℤ) * toAdd v 1 = 0 := congrArg toAdd hv
      have hsmall : (toAdd v 0).natAbs < N + 1 := by
        have e : size ⟨true, v⟩ = (toAdd v 0).natAbs := rfl
        omega
      have h1 : toAdd v 1 = 0 := by
        by_contra h1
        have : (toAdd v 0).natAbs = (N + 1) * (toAdd v 1).natAbs := by
          rw [show toAdd v 0 = -(((N + 1 : ℕ) : ℤ) * toAdd v 1) by linear_combination hv',
            Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
        have := Nat.le_mul_of_pos_right (N + 1) (Int.natAbs_pos.2 h1)
        omega
      have h0 : toAdd v 0 = 0 := by simpa [h1] using hv'
      refine hne (toAdd.injective (funext fun i => ?_))
      fin_cases i
      · exact h0
      · exact h1
  obtain ⟨v, hv, hvl⟩ := w.exists_map (latticeSpec ((N + 1 : ℕ) : ℤ)) hf
  obtain ⟨z, a, b, hxz, hyz, hax, hby⟩ := exists_specialise_eq_zpow ((N + 1 : ℕ) : ℤ) h
  rw [planeAb_specialise, hx] at hax
  rw [planeAb_specialise, hy] at hby
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero,
    zero_add, mul_one] at hax hby
  obtain ⟨v', hv', hvl'⟩ := v.exists_pow hij N
  have hb : b = a * ((N + 1 : ℕ) : ℤ) := by
    linear_combination (-a) * hby.1 + b * hax.1
  have hyx : specialise ((N + 1 : ℕ) : ℤ) y = specialise ((N + 1 : ℕ) : ℤ) x ^ (N + 1) := by
    rw [hxz, hyz, hb, zpow_mul, zpow_natCast]
  have hconj : (specialise ((N + 1 : ℕ) : ℤ) u)⁻¹ * specialise ((N + 1 : ℕ) : ℤ) y *
      ((specialise ((N + 1 : ℕ) : ℤ) u)⁻¹)⁻¹ = v'.prod := by
    rw [hyx, hu, map_mul, map_mul, map_inv, conj_pow, hv', hv]
    simp [specialise, mul_assoc]
  have h1 := v'.length_le_of_conj hij hconj
  have h2 : syllableLength (specialise ((N + 1 : ℕ) : ℤ) y) ≤ syllableLength y :=
    syllableLength_map_le _ y
  have h3 : N + 1 ≤ (N + 1) * v.toList.length := Nat.le_mul_of_pos_right _ v.length_pos
  rw [hvl'] at h1
  omega

/-- **Of two abelian subgroups that generate `ℤ² ∗ ℤ` one is conjugate into the lattice and is
not cyclic.** -/
theorem exists_conj_le_range_lattice (A B : Subgroup (CoprodI LatticeFactor))
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (hB : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x)
    (htop : A ⊔ B = ⊤) :
    ∃ K : Subgroup (CoprodI LatticeFactor), (K = A ∨ K = B) ∧ (∀ z, ¬ K ≤ zpowers z) ∧
      ∃ u, ∀ x ∈ K, u⁻¹ * x * u ∈ (of : LatticeFactor true →* CoprodI LatticeFactor).range := by
  let q : Subgroup (CoprodI LatticeFactor) → Set (ℤ × ℤ × ℤ) := fun K => (fun x => toAdd (latticeAb x)) '' K
  have hspan : ∀ c, ∃ a ∈ q A, ∃ b ∈ q B, a + b = c := by
    intro c
    obtain ⟨x, hx⟩ : ∃ x, toAdd (latticeAb x) = c := by
      refine ⟨of (i := true) (ofAdd ![c.1, c.2.1]) * of (i := false) (ofAdd ![c.2.2]), ?_⟩
      simp [latticeAb]
    have hm : latticeAb x ∈ A.map latticeAb ⊔ B.map latticeAb := by
      rw [← Subgroup.map_sup, htop]; exact ⟨x, trivial, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := Subgroup.mem_sup.1 hm
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by rw [← hx, ← hab, toAdd_mul]⟩
  have hpar : ∀ K : Subgroup (CoprodI LatticeFactor), (∀ x ∈ K, ∀ y ∈ K, x * y = y * x) → ∀ a ∈ q K,
      ∀ b ∈ q K, b.1 * a.2.2 = a.1 * b.2.2 ∧ b.2.1 * a.2.2 = a.2.1 * b.2.2 := by
    rintro K hK _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact parallel_of_commute (hK x hx y hy)
  -- it suffices to treat the case that all of `A` lies over the lattice
  suffices main : ∀ A B : Subgroup (CoprodI LatticeFactor), (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
      (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) → (∀ c, ∃ a ∈ q A, ∃ b ∈ q B, a + b = c) →
      (∀ a ∈ q A, a.2.2 = 0) →
      (∀ z, ¬ A ≤ zpowers z) ∧
        ∃ u, ∀ x ∈ A, u⁻¹ * x * u ∈ (of : LatticeFactor true →* CoprodI LatticeFactor).range by
    by_cases h₁ : ∀ a ∈ q A, a.2.2 = 0
    · exact ⟨A, .inl rfl, main A B hA hB hspan h₁⟩
    by_cases h₂ : ∀ b ∈ q B, b.2.2 = 0
    · refine ⟨B, .inr rfl, main B A hB hA (fun c => ?_) h₂⟩
      obtain ⟨a, ha, b, hb, e⟩ := hspan c
      exact ⟨b, hb, a, ha, by rw [add_comm, e]⟩
    exfalso
    simp only [not_forall] at h₁ h₂
    obtain ⟨a₁, ha₁, hk₁⟩ := h₁
    obtain ⟨b₁, hb₁, hk₂⟩ := h₂
    -- both images are lines, and the first coordinate tells them apart
    obtain ⟨a, ha, b, hb, e⟩ := hspan (1, 0, 0)
    obtain ⟨a', ha', b', hb', e'⟩ := hspan (0, 1, 0)
    obtain ⟨p₁, p₂⟩ := hpar A hA a₁ ha₁ a ha
    obtain ⟨p₁', p₂'⟩ := hpar A hA a₁ ha₁ a' ha'
    obtain ⟨r₁, r₂⟩ := hpar B hB b₁ hb₁ b hb
    obtain ⟨r₁', r₂'⟩ := hpar B hB b₁ hb₁ b' hb'
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e e'
    -- the two equations in the third coordinates of the two lines
    have u₁ : a.2.2 * (a₁.1 * b₁.2.2 - b₁.1 * a₁.2.2) = a₁.2.2 * b₁.2.2 := by
      linear_combination (a₁.2.2 * b₁.2.2) * e.1 - b₁.2.2 * p₁ - a₁.2.2 * r₁ -
        (b₁.1 * a₁.2.2) * e.2.2
    have u₂ : a'.2.2 * (a₁.1 * b₁.2.2 - b₁.1 * a₁.2.2) = 0 := by
      linear_combination (a₁.2.2 * b₁.2.2) * e'.1 - b₁.2.2 * p₁' - a₁.2.2 * r₁' -
        (b₁.1 * a₁.2.2) * e'.2.2
    have v₂ : a'.2.2 * (a₁.2.1 * b₁.2.2 - b₁.2.1 * a₁.2.2) = a₁.2.2 * b₁.2.2 := by
      linear_combination (a₁.2.2 * b₁.2.2) * e'.2.1 - b₁.2.2 * p₂' - a₁.2.2 * r₂' -
        (b₁.2.1 * a₁.2.2) * e'.2.2
    have h0 : a₁.2.2 * b₁.2.2 ≠ 0 := mul_ne_zero hk₁ hk₂
    rcases mul_eq_zero.1 u₂ with h | h
    · rw [h, zero_mul] at v₂; exact h0 v₂.symm
    · rw [h, mul_zero] at u₁; exact h0 u₁.symm
  clear hA hB htop hspan A B
  intro A B hA hB hspan hlat
  obtain ⟨b₁, hb₁, hk⟩ : ∃ b ∈ q B, b.2.2 ≠ 0 := by
    by_contra! h
    obtain ⟨a, ha, b, hb, e⟩ := hspan (0, 0, 1)
    simp [Prod.ext_iff, hlat a ha, h b hb] at e
  have hsurj : ∀ i j : ℤ, (i, j, (0 : ℤ)) ∈ q A := by
    intro i j
    obtain ⟨a, ha, b, hb, e⟩ := hspan (i, j, 0)
    have hb0 : b.2.2 = 0 := by simpa [Prod.ext_iff, hlat a ha] using congrArg (·.2.2) e
    obtain ⟨h₁, h₂⟩ := hpar B hB b₁ hb₁ b hb
    rw [hb0, mul_zero] at h₁ h₂
    have : b = 0 := Prod.ext ((mul_eq_zero.1 h₁).resolve_right hk)
      (Prod.ext ((mul_eq_zero.1 h₂).resolve_right hk) hb0)
    rw [← e, this, add_zero]
    exact ha
  obtain ⟨x, hx, hx'⟩ := hsurj 1 0
  obtain ⟨y, hy, hy'⟩ := hsurj 0 1
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := hz hx
    obtain ⟨m', rfl⟩ := hz hy
    simp only [map_zpow, toAdd_zpow, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at hx' hy'
    have := congrArg (m * ·) hy'.2.1
    simp only [mul_one, ← mul_assoc, mul_comm m m'] at this
    rw [mul_assoc, hx'.2.1, mul_zero] at this
    rw [← this, zero_mul] at hx'
    exact absurd hx'.1 zero_ne_one
  obtain ⟨a, u, ha, rfl⟩ := exists_conj_of_commute (hA x hx y hy) hx' hy'
  refine ⟨u, fun z hz => mem_range_of_of_commute ha ?_⟩
  have h : (u⁻¹ * z * u) * (u⁻¹ * (u * of a * u⁻¹) * u) =
      (u⁻¹ * (u * of a * u⁻¹) * u) * (u⁻¹ * z * u) := by
    have := hA z hz _ hx
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at this ⊢
    simpa [mul_assoc] using congrArg (fun w => u⁻¹ * w * u) this
  simpa [Commute, SemiconjBy, mul_assoc] using h

end Monoid.CoprodI
