/-
Crowell's reduction of the colouring matrix of an alternating diagram to the Laplacian of a
digraph on its crossings.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.State
import Canon.Lemmas.Combinatorics.CircleOutTree
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# Crowell's reduction

In an alternating state the edges pair up into arcs, one over every crossing, and eliminating one
edge of each pair turns the cut colouring matrix into the Laplacian, without one row and column,
of the digraph in which every crossing points along its two Seifert circles
(`Knot.CrowellMurasugi.nextAlong`).  The Seifert circles of a flat alternating connected state
form a system of circles in the sense of `OutTree.IsCircleSystem`
(`Knot.CrowellMurasugi.isCircleSystem`): flatness gives a value to every circle which jumps at one
given circle only, so that this circle separates its two sides.  Hence the determinant of the cut
matrix has alternating coefficients on an interval of length the number of crossings minus the
number of Seifert circles plus one (`Knot.CrowellMurasugi.exists_coeff_det_cutMatrix`).
-/

noncomputable section

namespace Knot.CrowellMurasugi

open LaurentPolynomial

/-- Upper and lower visits alternate along every strand. -/
def IsAlternatingState {X : Type*} (σ : Equiv.Perm (X × Bool)) (o : X → Bool) : Prop :=
  ∀ v, (σ v).2 = o (σ v).1 ↔ v.2 ≠ o v.1

/-- The neighbour of a crossing along one of its Seifert circles: backwards along the circle of
the lower visit, forwards along that of the upper visit. -/
def nextAlong {X : Type*} (σ : Equiv.Perm (X × Bool)) (o : X → Bool) (c : Bool) (y : X) : X :=
  if c = o y then (σ (y, !o y)).1 else (σ.symm (y, !o y)).1

variable {X : Type*} [DecidableEq X] [Fintype X] {σ : Equiv.Perm (X × Bool)} {o : X → Bool}

/-- A Seifert circle: a cycle of the visits of the state with every crossing smoothed. -/
abbrev SeifertCycle (σ : Equiv.Perm (X × Bool)) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid (succ σ Finset.univ))

/-- The Seifert circle of a visit. -/
def cycleEnd (σ : Equiv.Perm (X × Bool)) (y : X) (c : Bool) : SeifertCycle σ :=
  Quotient.mk _ (y, c)

/-- A visit and the next one along its Seifert circle lie on one circle. -/
theorem cycleEnd_succ (v : X × Bool) :
    cycleEnd σ (succ σ Finset.univ v).1 (succ σ Finset.univ v).2 = cycleEnd σ v.1 v.2 :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

/-- The next visit along a Seifert circle. -/
theorem succ_univ_apply (v : X × Bool) : succ σ Finset.univ v = σ (v.1, !v.2) :=
  succ_of_mem (Finset.mem_univ _)

/-- In an alternating state a Seifert circle runs through upper visits only or through lower ones
only. -/
theorem upper_succ_univ_iff (halt : IsAlternatingState σ o) (v : X × Bool) :
    (succ σ Finset.univ v).2 = o (succ σ Finset.univ v).1 ↔ v.2 = o v.1 := by
  rw [succ_univ_apply, halt]
  cases v.2 <;> cases o v.1 <;> simp

/-- The two visits of a crossing lie on different Seifert circles. -/
theorem cycleEnd_ne (halt : IsAlternatingState σ o) (y : X) :
    cycleEnd σ y false ≠ cycleEnd σ y true := by
  intro he
  obtain ⟨n, hn⟩ := (Quotient.exact he : (succ σ Finset.univ).SameCycle _ _).exists_nat_pow_eq
  have hinv : ∀ m : ℕ, (((succ σ Finset.univ) ^ m) (y, false)).2 =
      o (((succ σ Finset.univ) ^ m) (y, false)).1 ↔ false = o y := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, upper_succ_univ_iff halt, ih]
  have := hinv n
  rw [hn] at this
  revert this
  cases o y <;> simp

omit [Fintype X] [DecidableEq X] in
/-- An upper visit is followed by a lower one. -/
theorem snd_apply_upper (halt : IsAlternatingState σ o) (x : X) :
    σ (x, o x) = ((σ (x, o x)).1, !o (σ (x, o x)).1) := by
  refine Prod.ext rfl (Bool.eq_not_iff.2 ?_)
  exact fun h => (halt (x, o x)).1 h rfl

omit [Fintype X] [DecidableEq X] in
/-- A lower visit is preceded by an upper one. -/
theorem symm_apply_lower (halt : IsAlternatingState σ o) (y : X) :
    σ.symm (y, !o y) = ((σ.symm (y, !o y)).1, o (σ.symm (y, !o y)).1) := by
  refine Prod.ext rfl ?_
  by_contra h
  have := (halt (σ.symm (y, !o y))).2 h
  rw [Equiv.apply_symm_apply] at this
  simp at this

/-- **The Seifert circles of a flat, connected, alternating state form a system of circles.** -/
theorem isCircleSystem (halt : IsAlternatingState σ o) (hflat : IsFlat σ)
    (hconn : ∀ v w, Relation.EqvGen (fun a b => b = σ a ∨ b.1 = a.1) v w) :
    OutTree.IsCircleSystem (cycleEnd σ) (nextAlong σ o) := by
  classical
  have hsymm : ∀ a b, OutTree.CircleAdj (cycleEnd σ) a b → OutTree.CircleAdj (cycleEnd σ) b a :=
    fun a b ⟨x, c, h1, h2⟩ => ⟨x, !c, h2, by rw [Bool.not_not]; exact h1⟩
  refine ⟨cycleEnd_ne halt, fun K => ?_, ?_, fun y c => ?_, ?_, ?_⟩
  · induction K using Quotient.inductionOn with
    | h v => exact ⟨v.1, v.2, rfl⟩
  · -- connectedness
    intro a b
    induction a using Quotient.inductionOn with
    | h v => ?_
    induction b using Quotient.inductionOn with
    | h w => ?_
    have key : ∀ v w, Relation.EqvGen (fun a b => b = σ a ∨ b.1 = a.1) v w →
        Relation.ReflTransGen (OutTree.CircleAdj (cycleEnd σ)) (cycleEnd σ v.1 v.2)
            (cycleEnd σ w.1 w.2) ∧
          Relation.ReflTransGen (OutTree.CircleAdj (cycleEnd σ)) (cycleEnd σ w.1 w.2)
            (cycleEnd σ v.1 v.2) := by
      intro v w h
      induction h with
      | rel v w hvw =>
        have hadj : Relation.ReflTransGen (OutTree.CircleAdj (cycleEnd σ)) (cycleEnd σ v.1 v.2)
            (cycleEnd σ w.1 w.2) := by
          rcases hvw with rfl | h1
          · refine .single ⟨v.1, v.2, rfl, ?_⟩
            have := cycleEnd_succ (σ := σ) (v.1, !v.2)
            rw [succ_univ_apply] at this
            simpa using this.symm
          · obtain ⟨x, c⟩ := w
            obtain ⟨x', c'⟩ := v
            simp only at h1
            subst h1
            by_cases hc : c = c'
            · rw [hc]
            · exact .single ⟨x, c', rfl, by rw [Bool.eq_not_iff.2 hc]⟩
        exact ⟨hadj, Relation.ReflTransGen.mono (fun a b h => hsymm b a h) _ _
          (Relation.reflTransGen_swap.1 hadj)⟩
      | refl v => exact ⟨.refl, .refl⟩
      | symm v w _ ih => exact ih.symm
      | trans u v w _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
    exact (key v w (hconn v w)).1
  · -- the neighbour along a circle lies on the circle
    by_cases hc : c = o y
    · refine ⟨(succ σ Finset.univ (y, c)).2, ?_⟩
      rw [nextAlong, if_pos hc]
      have h := cycleEnd_succ (σ := σ) (y, c)
      have e : succ σ Finset.univ (y, c) = σ (y, !o y) := by rw [succ_univ_apply, ← hc]
      rw [e] at h ⊢
      exact h
    · refine ⟨!(σ.symm (y, !o y)).2, ?_⟩
      rw [nextAlong, if_neg hc]
      have h := cycleEnd_succ (σ := σ) ((σ.symm (y, !o y)).1, !(σ.symm (y, !o y)).2)
      rw [succ_univ_apply, Bool.not_not, Equiv.apply_symm_apply] at h
      rw [Bool.eq_not_iff.2 hc] at *
      exact h.symm
  · -- all crossings of a circle lie on one cycle
    intro K x y b c hx hy
    have hsame : (succ σ Finset.univ).SameCycle (x, b) (y, c) :=
      (Quotient.exact (hx.trans hy.symm) : _)
    have hcyc : ∀ (z : X × Bool) (n : ℕ),
        cycleEnd σ ((succ σ Finset.univ)^[n] z).1 ((succ σ Finset.univ)^[n] z).2 =
            cycleEnd σ z.1 z.2 ∧
          (((succ σ Finset.univ)^[n] z).2 = o ((succ σ Finset.univ)^[n] z).1 ↔ z.2 = o z.1) := by
      intro z n
      induction n with
      | zero => exact ⟨rfl, Iff.rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨(cycleEnd_succ _).trans ih.1, (upper_succ_univ_iff halt _).trans ih.2⟩
    by_cases hb : b = o x
    · obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
      rw [show y = ((succ σ Finset.univ)^[n] (x, b)).1 by rw [hn]]
      clear hn
      induction n with
      | zero => exact .refl
      | succ n ih =>
        obtain ⟨h1, h2⟩ := hcyc (x, b) n
        refine ih.tail ⟨_, h1.trans hx, ?_⟩
        rw [Function.iterate_succ_apply', succ_univ_apply, nextAlong, if_pos (h2.2 hb),
          h2.2 hb]
    · obtain ⟨n, hn⟩ := hsame.symm.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
      have hlow : ¬ (y, c).2 = o (y, c).1 := fun hh => hb (by
        have := ((hcyc (y, c) n).2).2 hh
        rwa [hn] at this)
      rw [show x = ((succ σ Finset.univ)^[n] (y, c)).1 by rw [hn]]
      clear hn
      induction n with
      | zero => exact .refl
      | succ n ih =>
        obtain ⟨h1, h2⟩ := hcyc (y, c) (n + 1)
        refine Relation.ReflTransGen.head ⟨_, h1.trans hy, ?_⟩ ih
        have hlow' := mt h2.1 hlow
        rw [nextAlong, if_neg hlow', ← Bool.eq_not_iff.2 hlow', Prod.mk.eta]
        rw [Function.iterate_succ_apply', succ_univ_apply, Equiv.symm_apply_apply]
  · -- a circle separates its sides
    intro K x y hx hy hxy
    let Z : X × Bool → ℚ := fun v => if cycleEnd σ v.1 v.2 = K then 1 else 0
    have hZ : ∀ z b, Z (σ (z, b)) = Z (z, !b) := by
      intro z b
      have h := cycleEnd_succ (σ := σ) (z, !b)
      rw [succ_univ_apply, Bool.not_not] at h
      simp only [Z, h]
    obtain ⟨L, hL⟩ := hflat Z fun z => by rw [hZ, hZ, Bool.not_false, Bool.not_true, add_comm]
    have hLinv : ∀ v, L (succ σ Finset.univ v) = L v := by
      rintro ⟨z, b⟩
      obtain ⟨h1, h2, h3⟩ := hL z
      rw [succ_univ_apply]
      cases b
      · simpa using h1
      · simp only [Bool.not_true]
        rw [h3, hZ, Bool.not_true, h2]
    have hLcyc : ∀ v w : X × Bool, cycleEnd σ v.1 v.2 = cycleEnd σ w.1 w.2 → L v = L w := by
      intro v w h
      obtain ⟨n, hn⟩ := (Quotient.exact h : (succ σ Finset.univ).SameCycle v w).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
      rw [show w = (succ σ Finset.univ)^[n] v from hn.symm]
      clear hn h
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hLinv, ← ih]
    let ℓ : SeifertCycle σ → ℚ := Quotient.lift L fun v w h => hLcyc v w (Quotient.sound h)
    have hjump : ∀ z, ℓ (cycleEnd σ z true) =
        ℓ (cycleEnd σ z false) + if cycleEnd σ z false = K then 1 else 0 := fun z => (hL z).2.1
    have havoid : ∀ a b, OutTree.AdjAvoiding (cycleEnd σ) K a b → ℓ a = ℓ b := by
      rintro a b ⟨ha, hb, z, c, h1, h2⟩
      have h := hjump z
      cases c
      · rw [Bool.not_false] at h2
        rw [h1, h2, if_neg ha, add_zero] at h
        exact h.symm
      · rw [Bool.not_true] at h2
        rw [h1, h2, if_neg hb, add_zero] at h
        exact h
    have hpath : ∀ p q, Relation.ReflTransGen (OutTree.AdjAvoiding (cycleEnd σ) K) p q →
        ℓ p = ℓ q := by
      intro p q h
      induction h with
      | refl => rfl
      | tail _ h ih => exact ih.trans (havoid _ _ h)
    have hℓ := hpath _ _ hxy
    have h1 := hjump x
    rw [hx, if_neg (hx ▸ cycleEnd_ne halt x), add_zero] at h1
    have h2 := hjump y
    rw [hy, if_pos rfl] at h2
    linarith

/-- In a Laurent polynomial ring, the coefficients of a monomial times a polynomial. -/
theorem coeff_C_mul_T_mul (s : ℤ) (k : ℤ) (P : LaurentPolynomial ℤ) (n : ℤ) :
    (C s * T k * P).coeff n = s * P.coeff (n - k) := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]

variable {y₀ : X} {t : (LaurentPolynomial ℤ)ˣ}

/-- **Crowell's reduction.**  With the edge into a lower visit cut, the determinant of the
colouring matrix is a sign and a power of `t` times the Laplacian minor. -/
theorem exists_det_cutMatrix (halt : IsAlternatingState σ o)
    (ht : (t : LaurentPolynomial ℤ) = T 1) (y₀ : X) :
    ∃ (s k : ℤ), (s = 1 ∨ s = -1) ∧ (cutMatrix t (y₀, !o y₀) σ ∅ o).det =
      C s * T k * ((OutTree.laplacian (nextAlong σ o) fun c => if c then -T 1 else 1).submatrix
        (Subtype.val : {v // v ≠ y₀} → X) Subtype.val).det := by
  classical
  let a : X → LaurentPolynomial ℤ := fun y =>
    ((t ^ (-crossingSign o y) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)
  let L : Matrix X X (LaurentPolynomial ℤ) :=
    OutTree.laplacian (nextAlong σ o) fun c => if c then -T 1 else 1
  let w : X → LaurentPolynomial ℤ := fun y => if o y then -1 else T (-1)
  -- the arc over a crossing ends below another one
  let π : Equiv.Perm X :=
    { toFun := fun x => (σ (x, o x)).1
      invFun := fun y => (σ.symm (y, !o y)).1
      left_inv := fun x => by simp [← snd_apply_upper halt x]
      right_inv := fun y => by simp [← symm_apply_lower halt y] }
  have hπ : ∀ x, σ (x, o x) = (π x, !o (π x)) := snd_apply_upper halt
  have hprev : ∀ y, π.symm y = (σ.symm (y, !o y)).1 := fun _ => rfl
  let e : X ⊕ X ≃ X × Bool :=
    { toFun := Sum.elim (fun y => (y, !o y)) fun x => (x, o x)
      invFun := fun v => if v.2 = o v.1 then Sum.inr v.1 else Sum.inl v.1
      left_inv := by rintro (y | x) <;> simp
      right_inv := by
        rintro ⟨y, b⟩
        by_cases h : b = o y
        · simp [h]
        · simp [Bool.eq_not_iff.2 h] }
  obtain ⟨nx, hnx⟩ : ∃ nx : X → X, ∀ y, σ (y, !o y) = (nx y, o (nx y)) :=
    ⟨fun y => (σ (y, !o y)).1, fun y => Prod.ext rfl ((halt (y, !o y)).2 (by simp))⟩
  let A : Matrix X X (LaurentPolynomial ℤ) := Matrix.of fun y j =>
    (if y = j then 1 else 0) - if j = y₀ then 0 else (1 - a y) * if π y = j then 1 else 0
  let B : Matrix X X (LaurentPolynomial ℤ) :=
    Matrix.of fun y x => -(a y * if nx y = x then 1 else 0)
  let Cc : Matrix X X (LaurentPolynomial ℤ) := Matrix.of fun x j =>
    -(if j = y₀ then 0 else if π x = j then 1 else 0)
  have hblocks : (cutMatrix t (y₀, !o y₀) σ ∅ o).submatrix e e = Matrix.fromBlocks A B Cc 1 := by
    ext i j : 1
    have hcut : ((y₀, !o y₀) : X × Bool) = e (Sum.inl y₀) := rfl
    rw [Matrix.submatrix_apply, cutMatrix_row]
    rcases i with y | x
    · have hmix : colourMix t σ ∅ o (e (Sum.inl y)) = a y • Pi.single (e (Sum.inr (nx y))) 1 +
          (1 - a y) • Pi.single (e (Sum.inl (π y))) 1 := by
        rw [show e (Sum.inl y) = (y, !o y) from rfl, colourMix, if_pos (by simp)]
        simp only [Bool.not_not, hnx, hπ]
        rfl
      rw [hmix, hcut, Pi.sub_apply, Function.update_apply]
      rcases j with j | z <;>
        simp [A, B, Pi.single_apply, e.injective.eq_iff, Pi.add_apply, Pi.smul_apply, eq_comm]
    · have hmix : colourMix t σ ∅ o (e (Sum.inr x)) =
          Pi.single (e (Sum.inl (π x))) (1 : LaurentPolynomial ℤ) := by
        rw [show e (Sum.inr x) = (x, o x) from rfl, colourMix, if_neg (by simp), succ_empty, hπ]
        rfl
      rw [hmix, hcut, Pi.sub_apply, Function.update_apply]
      rcases j with j | z <;>
        simp [Cc, Pi.single_apply, e.injective.eq_iff, Matrix.one_apply, eq_comm]
  -- the weights `a` in the two cases
  have hap : ∀ y, o y = false → a y = T (-1) := by
    intro y hy
    simp only [a, crossingSign, hy, Bool.false_eq_true, if_false, zpow_neg, zpow_one]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [ht, ← T_add]
    simp
  have han : ∀ y, o y = true → a y = T 1 := by
    intro y hy
    simp [a, crossingSign, hy, ht]
  have hN : (A - B * Cc).submatrix id π =
      (Matrix.diagonal w * L).updateCol (π.symm y₀) (Pi.single y₀ 1) := by
    ext y z : 1
    have hBC : (B * Cc) y (π z) =
        if π z = y₀ then 0 else a y * if nx y = z then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (nx y)
        (fun x _ hx => by simp [B, Ne.symm hx]) (by simp)]
      by_cases h : π z = y₀
      · simp [B, Cc, h]
      · by_cases h1 : nx y = z
        · simp [B, Cc, h, h1]
        · simp [B, Cc, h, h1, π.injective.ne h1]
    rw [Matrix.submatrix_apply, id_eq, Matrix.sub_apply, hBC, Matrix.updateCol_apply]
    have hz' : z = π.symm y₀ ↔ π z = y₀ := (Equiv.eq_symm_apply _)
    simp only [hz']
    by_cases hz : π z = y₀
    · simp only [if_pos hz]
      by_cases hy : y = y₀
      · simp [A, hz, hy]
      · simp [A, hz, hy]
    · simp only [if_neg hz]
      rw [Matrix.diagonal_mul]
      have hyz : (if y = π z then (1 : LaurentPolynomial ℤ) else 0) =
          if π.symm y = z then 1 else 0 := by
        simp only [Equiv.symm_apply_eq]
      have hyy : (if π y = π z then (1 : LaurentPolynomial ℤ) else 0) = if y = z then 1 else 0 := by
        simp only [π.injective.eq_iff]
      have hnext : ∀ c, nextAlong σ o c y = if c = o y then nx y else π.symm y := fun c => by
        rw [nextAlong, hnx]
        rfl
      simp only [A, Matrix.of_apply, if_neg hz, hyz, hyy, L, OutTree.laplacian, Fintype.sum_bool,
        hnext]
      rcases Bool.eq_false_or_eq_true (o y) with hy | hy
      · simp only [w, hy, han y hy, if_true, if_false, Bool.false_eq_true]
        ring
      · have hT : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by rw [← T_add]; simp
        simp only [w, hy, hap y hy, if_true, if_false, Bool.true_eq_false, Bool.false_eq_true]
        linear_combination ((if y = z then (1 : LaurentPolynomial ℤ) else 0) -
          (if π.symm y = z then (1 : LaurentPolynomial ℤ) else 0)) * hT
  -- the determinant with one column replaced is a cofactor
  have hcof : ((Matrix.diagonal w * L).updateCol (π.symm y₀) (Pi.single y₀ 1)).det =
      ((Matrix.diagonal w * L).updateRow y₀ (Pi.single (π.symm y₀) 1)).det := by
    rw [← Matrix.adjugate_apply, ← Matrix.det_transpose, ← Matrix.updateRow_transpose,
      ← Matrix.adjugate_apply, ← Matrix.adjugate_transpose, Matrix.transpose_apply]
  have hdiag : (Matrix.diagonal w * L).updateRow y₀ (Pi.single (π.symm y₀) 1) =
      Matrix.diagonal (Function.update w y₀ 1) * L.updateRow y₀ (Pi.single (π.symm y₀) 1) := by
    ext y z : 1
    rw [Matrix.diagonal_mul, Matrix.updateRow_apply, Matrix.updateRow_apply]
    by_cases hy : y = y₀
    · simp [hy]
    · simp [hy]
  -- all rows of the Laplacian sum to zero
  have hsum : ∀ y, ∑ z, L y z = 0 := by
    intro y
    simp only [L, OutTree.laplacian, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  have hrow : (L.updateRow y₀ (Pi.single (π.symm y₀) 1)).det =
      (L.submatrix (Subtype.val : {v // v ≠ y₀} → X) Subtype.val).det := by
    have h0 : (L.updateRow y₀ (Pi.single (π.symm y₀) 1 - Pi.single y₀ 1)).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun _ => 1, fun h => one_ne_zero
        (congrFun h y₀ : (1 : LaurentPolynomial ℤ) = 0), ?_⟩
      funext y
      by_cases hy : y = y₀
      · subst hy
        simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
      · simp [Matrix.mulVec, dotProduct, hy, hsum]
    have h1 := Matrix.det_updateRow_add L y₀
      (Pi.single (π.symm y₀) 1 - Pi.single y₀ 1) (Pi.single y₀ 1)
    rw [sub_add_cancel, h0, zero_add] at h1
    rw [h1, Matrix.twoBlockTriangular_det _ (fun i => i ≠ y₀) fun i hi j hj => ?_]
    · have : Unique {i : X // ¬ i ≠ y₀} :=
        ⟨⟨⟨y₀, by simp⟩⟩, fun i => Subtype.ext (not_not.1 i.2)⟩
      have hblock : Matrix.toSquareBlockProp (L.updateRow y₀ (Pi.single y₀ 1)) (fun i => i ≠ y₀) =
          L.submatrix (Subtype.val : {v // v ≠ y₀} → X) Subtype.val := by
        ext i j : 1
        exact congrFun (Matrix.updateRow_ne i.2) j.1
      have hone : (Matrix.toSquareBlockProp (L.updateRow y₀ (Pi.single y₀ 1))
          fun i => ¬ i ≠ y₀).det = 1 := by
        rw [Matrix.det_unique]
        simp [Matrix.toSquareBlockProp, not_not.1 (default : {i : X // ¬ i ≠ y₀}).2]
      rw [hblock, hone, mul_one]
    · rw [not_not.1 hi, Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  -- the product of the weights is a monomial
  have hprod : ∀ s : Finset X, ∃ (u k : ℤ), (u = 1 ∨ u = -1) ∧
      ∏ y ∈ s, Function.update w y₀ 1 y = C u * T k := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, Or.inl rfl, by simp⟩
    | @insert y s hy ih =>
      obtain ⟨u, k, hu, hs⟩ := ih
      rw [Finset.prod_insert hy, hs]
      by_cases hy0 : y = y₀
      · exact ⟨u, k, hu, by simp [hy0]⟩
      · rw [Function.update_of_ne hy0]
        cases hoy : o y
        · exact ⟨u, -1 + k, hu, by
            rw [T_add, show w y = T (-1) by simp only [w, hoy, Bool.false_eq_true, if_false]]; ring⟩
        · exact ⟨-u, k, by omega, by simp [w, hoy]⟩
  obtain ⟨u, k, hu, hk⟩ := hprod Finset.univ
  have hdet : (A - B * Cc).det =
      ((Equiv.Perm.sign π : ℤ) : LaurentPolynomial ℤ) *
        (C u * T k * (L.submatrix (Subtype.val : {v // v ≠ y₀} → X) Subtype.val).det) := by
    have h1 := Matrix.det_permute' π (A - B * Cc)
    rw [hN, hcof, hdiag, Matrix.det_mul, Matrix.det_diagonal, hk, hrow] at h1
    rw [h1, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  refine ⟨(Equiv.Perm.sign π : ℤ) * u, k, ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rcases hu with h' | h' <;>
      simp [h, h']
  · rw [← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks_one₂₂, hdet,
      map_mul, show C (((Equiv.Perm.sign π : ℤˣ) : ℤ)) =
        (((Equiv.Perm.sign π : ℤ)) : LaurentPolynomial ℤ) from
        eq_intCast C _]
    ring

/-- **The cut determinant of an alternating state.**  For a flat, connected, alternating state
with the edge into a lower visit cut it has alternating coefficients on an interval of length the
number of crossings minus the number of Seifert circles plus one, and vanishes outside it. -/
theorem exists_coeff_det_cutMatrix (halt : IsAlternatingState σ o) (hflat : IsFlat σ)
    (hconn : ∀ v w, Relation.EqvGen (fun a b => b = σ a ∨ b.1 = a.1) v w)
    (ht : (t : LaurentPolynomial ℤ) = T 1) (y₀ : X) :
    let P : LaurentPolynomial ℤ := (cutMatrix t (y₀, !o y₀) σ ∅ o).det
    ∃ (a : ℤ) (d : ℕ), d + Nat.card (SeifertCycle σ) = Fintype.card X + 1 ∧
      P.coeff a ≠ 0 ∧ P.coeff (a + d) ≠ 0 ∧
      (∀ k : ℤ, k < a ∨ a + d < k → P.coeff k = 0) ∧
      ∀ i : ℕ, i < d → P.coeff (a + i) * P.coeff (a + i + 1) < 0 := by
  intro P
  obtain ⟨s, k, hs, hdet⟩ := exists_det_cutMatrix halt ht y₀
  have := Fintype.ofFinite (SeifertCycle σ)
  obtain ⟨a, d, hcard, h1, h2, h3, h4⟩ :=
    OutTree.exists_coeff_det_of_isCircleSystem (isCircleSystem halt hflat hconn) y₀
  have hs0 : s ≠ 0 := by omega
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨a + k, d, by rw [Nat.card_eq_fintype_card]; exact hcard, ?_, ?_, fun n hn => ?_,
    fun i hi => ?_⟩
  · simp only [P, hdet, coeff_C_mul_T_mul, show (a : ℤ) + k - k = a by ring]
    exact mul_ne_zero hs0 h1
  · simp only [P, hdet, coeff_C_mul_T_mul, show (a : ℤ) + k + d - k = a + d by ring]
    exact mul_ne_zero hs0 h2
  · simp only [P, hdet, coeff_C_mul_T_mul, h3 (n - k) (by omega), mul_zero]
  · simp only [P, hdet, coeff_C_mul_T_mul, show (a : ℤ) + k + i - k = a + i by ring,
      show (a : ℤ) + k + i + 1 - k = a + i + 1 by ring]
    rw [mul_mul_mul_comm, hss, one_mul]
    exact h4 i hi

end Knot.CrowellMurasugi
