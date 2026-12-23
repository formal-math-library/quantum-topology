/-
Uniqueness of sign assignments on a toroidal grid, up to gauge.
-/
import Canon.Grid.SignAssignment
import Canon.Lemmas.Coxeter.Cocycle
import Canon.Lemmas.Grid.EmptyRect
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Sign assignments agree up to gauge

Two sign assignments `S₁`, `S₂` on the empty rectangles of the `n × n` toroidal grid differ by a
gauge transformation: there is a function `f` on grid states with
`S₁ r = f (r.src) * f (r.tgt) * S₂ r` for every empty rectangle `r`
(`Grid.SignAssignment.exists_gauge`). This is the uniqueness half of Theorem 4.2 of Manolescu,
Ozsváth, Szabó and Thurston.

The product `T = S₁ * S₂` is *flat* (`Grid.IsFlat`): its products along the two decompositions
of a domain agree and its products around annuli are `1`. The proof that a flat function is a
coboundary has two parts.

* On the rectangles of width one, whose columns are `i` and `i + 1`, `T` is a `1`-cochain on the
  Cayley graph of the symmetric group for the adjacent transpositions. Flatness gives the
  relations of the Coxeter presentation (squares from vertical annuli, commuting squares from
  disjoint rectangles, hexagons from the two L-shaped decompositions of a rectangle of width two),
  so `Equiv.Perm.exists_sign_gauge_of_flat` provides `f`.
* Every other empty rectangle is reached from those of width one by decomposing L-shaped
  domains: first the rectangles that do not cross the vertical circle `0` (induction on the
  width), then the rectangles of height one (horizontal annuli), then all rectangles (induction
  on the height).
-/

namespace Grid

open Equiv

variable {n : ℕ}

/-- A function on empty rectangles with values `±1` is *flat* when its products along the two
decompositions of a domain into two empty rectangles agree, and its product along a
decomposition of a vertical or horizontal annulus is `1`. The quotient of two sign assignments
is flat. -/
structure IsFlat (T : EmptyRectB n → ℤˣ) : Prop where
  /-- The two decompositions of a domain give the same product. -/
  sq : ∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
    r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
    juxt r₁ r₂ = juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup → T r₁ * T r₂ = T r₁' * T r₂'
  /-- The product around a vertical annulus is `1`. -/
  vert : ∀ r₁ r₂ : EmptyRectB n, r₁.tgt = r₂.src →
    (∃ a b : Fin n, a ≠ b ∧ juxt r₁ r₂ = vAnnulus a b) → T r₁ * T r₂ = 1
  /-- The product around a horizontal annulus is `1`. -/
  horiz : ∀ r₁ r₂ : EmptyRectB n, r₁.tgt = r₂.src →
    (∃ c d : Fin n, c ≠ d ∧ juxt r₁ r₂ = hAnnulus c d) → T r₁ * T r₂ = 1

/-- The product of two sign assignments is flat. -/
theorem SignAssignment.isFlat_mul (S₁ S₂ : SignAssignment n) :
    IsFlat fun r => S₁.sign r * S₂.sign r where
  sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 := by
    have e1 := S₁.sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6
    have e2 := S₂.sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6
    calc S₁.sign r₁ * S₂.sign r₁ * (S₁.sign r₂ * S₂.sign r₂)
        = (S₁.sign r₁ * S₁.sign r₂) * (S₂.sign r₁ * S₂.sign r₂) := by
          simp only [mul_assoc, mul_left_comm]
      _ = (S₁.sign r₁' * S₁.sign r₂') * (S₂.sign r₁' * S₂.sign r₂') := by
          rw [e1, e2, neg_mul_neg]
      _ = S₁.sign r₁' * S₂.sign r₁' * (S₁.sign r₂' * S₂.sign r₂') := by
          simp only [mul_assoc, mul_left_comm]
  vert r₁ r₂ h1 h2 := by
    have e1 := S₁.vert r₁ r₂ h1 h2
    have e2 := S₂.vert r₁ r₂ h1 h2
    calc S₁.sign r₁ * S₂.sign r₁ * (S₁.sign r₂ * S₂.sign r₂)
        = (S₁.sign r₁ * S₁.sign r₂) * (S₂.sign r₁ * S₂.sign r₂) := by
          simp only [mul_assoc, mul_left_comm]
      _ = 1 := by rw [e1, e2]; simp
  horiz r₁ r₂ h1 h2 := by
    have e1 := S₁.horiz r₁ r₂ h1 h2
    have e2 := S₂.horiz r₁ r₂ h1 h2
    calc S₁.sign r₁ * S₂.sign r₁ * (S₁.sign r₂ * S₂.sign r₂)
        = (S₁.sign r₁ * S₁.sign r₂) * (S₂.sign r₁ * S₂.sign r₂) := by
          simp only [mul_assoc, mul_left_comm]
      _ = 1 := by rw [e1, e2]; simp

/-! ### Auxiliary facts -/

/-- The final state of `ofCols x a b` is `x * Equiv.swap a b`. -/
theorem EmptyRectB.ofCols_tgt (x : Perm (Fin n)) (a b : Fin n) (hab : a ≠ b)
    (h : EmptyAt x a b) : (EmptyRectB.ofCols x a b hab h).tgt = x * swap a b := rfl

/-- Rectangles `ofCols` with different initial states are different. -/
theorem EmptyRectB.ofCols_ne_of_src {x x' : Perm (Fin n)} {a b a' b' : Fin n} {hab : a ≠ b}
    {h : EmptyAt x a b} {hab' : a' ≠ b'} {h' : EmptyAt x' a' b'} (hne : x ≠ x') :
    EmptyRectB.ofCols x a b hab h ≠ EmptyRectB.ofCols x' a' b' hab' h' :=
  fun e => hne (congrArg EmptyRectB.src e)

/-- Rectangles `ofCols` with different left columns are different. -/
theorem EmptyRectB.ofCols_ne_of_left {x x' : Perm (Fin n)} {a b a' b' : Fin n} {hab : a ≠ b}
    {h : EmptyAt x a b} {hab' : a' ≠ b'} {h' : EmptyAt x' a' b'} (hne : a ≠ a') :
    EmptyRectB.ofCols x a b hab h ≠ EmptyRectB.ofCols x' a' b' hab' h' :=
  fun e => hne (congrArg (fun r => r.rect.left) e)

/-- Rectangles `ofCols` with different right columns are different. -/
theorem EmptyRectB.ofCols_ne_of_right {x x' : Perm (Fin n)} {a b a' b' : Fin n} {hab : a ≠ b}
    {h : EmptyAt x a b} {hab' : a' ≠ b'} {h' : EmptyAt x' a' b'} (hne : b ≠ b') :
    EmptyRectB.ofCols x a b hab h ≠ EmptyRectB.ofCols x' a' b' hab' h' :=
  fun e => hne (congrArg (fun r => r.rect.right) e)

/-- A state differs from its product with a transposition. -/
theorem ne_mul_swap (x : Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) : x ≠ x * swap a b := by
  intro e
  have : swap a b = 1 := by
    have := congrArg (fun y => x⁻¹ * y) e
    simpa using this.symm
  exact hab (swap_eq_one_iff.mp this)

/-- Moving a transposition across a permutation: `f * swap r s = swap (f r) (f s) * f`. -/
theorem mul_swap_eq_swap_mul (f : Perm (Fin n)) (r s : Fin n) :
    f * swap r s = swap (f r) (f s) * f := by
  rw [swap_apply_apply]; group

/-- Four elements, any two of them different, form a list without repetition. -/
theorem nodup_of_ne {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

/-- Additivity of indicators of products for an L-shaped region cut in two ways. -/
theorem ite_and_add_ite_and {A A₁ A₂ P₁ P₂ P₃ : Prop} [Decidable A] [Decidable A₁]
    [Decidable A₂] [Decidable P₁] [Decidable P₂] [Decidable P₃] (hA : A ↔ A₁ ∨ A₂)
    (hA' : ¬ (A₁ ∧ A₂)) (hP : P₁ ↔ P₂ ∨ P₃) (hP' : ¬ (P₂ ∧ P₃)) :
    (if A₁ ∧ P₁ then (1 : ℤ) else 0) + (if A₂ ∧ P₂ then 1 else 0) =
      (if A ∧ P₂ then 1 else 0) + (if A₁ ∧ P₃ then 1 else 0) := by
  by_cases h1 : A₁ <;> by_cases h2 : A₂ <;> by_cases h3 : P₂ <;> by_cases h4 : P₃ <;> simp_all

/-- The same as `ite_and_add_ite_and` with the two factors exchanged. -/
theorem ite_and_add_ite_and' {A A₁ A₂ P₁ P₂ P₃ : Prop} [Decidable A] [Decidable A₁]
    [Decidable A₂] [Decidable P₁] [Decidable P₂] [Decidable P₃] (hA : A ↔ A₁ ∨ A₂)
    (hA' : ¬ (A₁ ∧ A₂)) (hP : P₁ ↔ P₂ ∨ P₃) (hP' : ¬ (P₂ ∧ P₃)) :
    (if P₁ ∧ A₁ then (1 : ℤ) else 0) + (if P₂ ∧ A₂ then 1 else 0) =
      (if P₂ ∧ A then 1 else 0) + (if P₃ ∧ A₁ then 1 else 0) := by
  by_cases h1 : A₁ <;> by_cases h2 : A₂ <;> by_cases h3 : P₂ <;> by_cases h4 : P₃ <;> simp_all

/-- Two units of `ℤ` with product `1` are equal. -/
theorem units_eq_of_mul_eq_one {u v : ℤˣ} (h : u * v = 1) : u = v := by
  revert u v; decide

/-- Solving a relation between four values of a coboundary for the fourth one. -/
theorem units_eq_mul_of_mul_eq {p q r s c : ℤˣ} (h : (p * q) * (q * r) = c * (s * r)) :
    c = p * s := by
  revert p q r s c; decide

/-- A rectangle of width one is empty. -/
theorem emptyAt_of_val_eq_succ (x : Perm (Fin n)) {a b : Fin n} (h : (b : ℕ) = a + 1) :
    EmptyAt x a b := by
  intro i hi
  simp only [InOpenArc] at hi
  omega

/-! ### Values by columns -/

section Raw

/-- The value of `T` on the empty rectangle that starts at `x` and has the columns `a` and `b`;
the value is `1` when there is no such empty rectangle. -/
noncomputable def raw (T : EmptyRectB n → ℤˣ) (x : Perm (Fin n)) (a b : Fin n) : ℤˣ :=
  haveI := Classical.dec (a ≠ b ∧ EmptyAt x a b)
  if h : a ≠ b ∧ EmptyAt x a b then T (EmptyRectB.ofCols x a b h.1 h.2) else 1

variable {T : EmptyRectB n → ℤˣ}

/-- `raw` on an empty rectangle is the value of `T` on it. -/
theorem raw_eq (T : EmptyRectB n → ℤˣ) {x : Perm (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (he : EmptyAt x a b) : raw T x a b = T (EmptyRectB.ofCols x a b hab he) := by
  unfold raw
  rw [dif_pos ⟨hab, he⟩]

/-- Every value of `T` is a value of `raw`. -/
theorem apply_eq_raw (T : EmptyRectB n → ℤˣ) (r : EmptyRectB n) :
    T r = raw T r.src r.rect.left r.rect.right := by
  rw [raw_eq T r.rect.left_ne_right r.emptyAt, r.ofCols_eq]

/-- Vertical annulus: the rectangle with columns `(a, b)` followed by the rectangle with the
same columns. -/
theorem IsFlat.raw_vert (hT : IsFlat T) {x : Perm (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * swap a b) a b) :
    raw T x a b * raw T (x * swap a b) a b = 1 := by
  rw [raw_eq T hab h1, raw_eq T hab h2]
  refine hT.vert _ _ rfl ⟨a, b, hab, ?_⟩
  funext p
  simp only [juxt, Pi.add_apply, EmptyRectB.chain_ofCols, vAnnulus, Perm.mul_apply,
    swap_apply_left, swap_apply_right]
  have hx := Fin.val_ne_of_ne (x.injective.ne hab)
  simp only [InArc]
  split_ifs <;> omega

/-- Horizontal annulus: the rectangle with columns `(a, b)` followed by the rectangle with
columns `(b, a)`. -/
theorem IsFlat.raw_horiz (hT : IsFlat T) {x : Perm (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * swap a b) b a) :
    raw T x a b * raw T (x * swap a b) b a = 1 := by
  rw [raw_eq T hab h1, raw_eq T hab.symm h2]
  refine hT.horiz _ _ rfl ⟨x a, x b, x.injective.ne hab, ?_⟩
  funext p
  simp only [juxt, Pi.add_apply, EmptyRectB.chain_ofCols, hAnnulus, Perm.mul_apply,
    swap_apply_left, swap_apply_right]
  have hx := Fin.val_ne_of_ne hab
  simp only [InArc]
  split_ifs <;> omega

/-- Commuting square: two rectangles with disjoint pairs of columns, in the two orders. -/
theorem IsFlat.raw_comm (hT : IsFlat T) {x : Perm (Fin n)} {a b c d : Fin n} (hab : a ≠ b)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h1 : EmptyAt x a b) (h2 : EmptyAt (x * swap a b) c d)
    (h3 : EmptyAt x c d) (h4 : EmptyAt (x * swap c d) a b) :
    raw T x a b * raw T (x * swap a b) c d = raw T x c d * raw T (x * swap c d) a b := by
  rw [raw_eq T hab h1, raw_eq T hcd h2, raw_eq T hcd h3, raw_eq T hab h4]
  refine hT.sq _ _ _ _ rfl rfl rfl ?_ ?_ ?_
  · simp only [EmptyRectB.ofCols_tgt, mul_assoc]
    congr 1
    refine (Perm.disjoint_swap_swap ?_).commute
    simp [hab, hcd, hac, had, hbc, hbd]
  · funext p
    simp only [juxt, Pi.add_apply, EmptyRectB.chain_ofCols, Perm.mul_apply,
      swap_apply_of_ne_of_ne hac had, swap_apply_of_ne_of_ne hbc hbd,
      swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_of_ne_of_ne had.symm hbd.symm]
    ring
  · exact nodup_of_ne (EmptyRectB.ofCols_ne_of_left hac) (EmptyRectB.ofCols_ne_of_left hac)
      (EmptyRectB.ofCols_ne_of_src (ne_mul_swap x hcd))
      (EmptyRectB.ofCols_ne_of_src (ne_mul_swap x hab).symm)
      (EmptyRectB.ofCols_ne_of_left hac.symm) (EmptyRectB.ofCols_ne_of_left hac.symm)

/-- First L-shape: a rectangle with columns `(a, b)` and the thinner rectangle on `(a, m)`
above it, cut along the vertical circle `m`. -/
theorem IsFlat.raw_peel_left (hT : IsFlat T) {x : Perm (Fin n)} {a m b : Fin n}
    (hm : InOpenArc a b m) (hxm : InOpenArc (x b) (x a) (x m))
    (h1 : EmptyAt x a m) (h2 : EmptyAt (x * swap a m) m b)
    (h3 : EmptyAt x a b) (h4 : EmptyAt (x * swap a b) a m) :
    raw T x a m * raw T (x * swap a m) m b = raw T x a b * raw T (x * swap a b) a m := by
  have ham : a ≠ m := hm.ne_left.symm
  have hmb : m ≠ b := hm.ne_right
  have hab : a ≠ b := hm.ne
  rw [raw_eq T ham h1, raw_eq T hmb h2, raw_eq T hab h3, raw_eq T ham h4]
  refine hT.sq _ _ _ _ rfl rfl rfl ?_ ?_ ?_
  · simp only [EmptyRectB.ofCols_tgt, mul_assoc]
    congr 1
    rw [mul_swap_eq_swap_mul (swap a m) m b, swap_apply_right,
      swap_apply_of_ne_of_ne hab.symm hmb.symm]
  · funext p
    simp only [juxt, Pi.add_apply, EmptyRectB.chain_ofCols, Perm.mul_apply, swap_apply_left,
      swap_apply_right, swap_apply_of_ne_of_ne hab.symm hmb.symm,
      swap_apply_of_ne_of_ne ham.symm hmb]
    have hx := inOpenArc_rotate.1 hxm
    exact ite_and_add_ite_and (hm.inArc_split _) (hm.inArc_disjoint _) (hx.inArc_split _)
      (hx.inArc_disjoint _)
  · exact nodup_of_ne (EmptyRectB.ofCols_ne_of_left ham) (EmptyRectB.ofCols_ne_of_right hmb)
      (EmptyRectB.ofCols_ne_of_src (ne_mul_swap x hab))
      (EmptyRectB.ofCols_ne_of_left ham.symm) (EmptyRectB.ofCols_ne_of_left ham.symm)
      (EmptyRectB.ofCols_ne_of_right hmb.symm)

/-- Second L-shape: a rectangle with columns `(a, b)` and the thinner rectangle on `(m, b)`
below it, cut along the vertical circle `m`. -/
theorem IsFlat.raw_peel_right (hT : IsFlat T) {x : Perm (Fin n)} {a m b : Fin n}
    (hm : InOpenArc a b m) (hxm : InOpenArc (x b) (x a) (x m))
    (h1 : EmptyAt x m b) (h2 : EmptyAt (x * swap m b) a m)
    (h3 : EmptyAt x a b) (h4 : EmptyAt (x * swap a b) m b) :
    raw T x m b * raw T (x * swap m b) a m = raw T x a b * raw T (x * swap a b) m b := by
  have ham : a ≠ m := hm.ne_left.symm
  have hmb : m ≠ b := hm.ne_right
  have hab : a ≠ b := hm.ne
  rw [raw_eq T hmb h1, raw_eq T ham h2, raw_eq T hab h3, raw_eq T hmb h4]
  refine hT.sq _ _ _ _ rfl rfl rfl ?_ ?_ ?_
  · simp only [EmptyRectB.ofCols_tgt, mul_assoc]
    congr 1
    rw [mul_swap_eq_swap_mul (swap m b) a m, swap_apply_left,
      swap_apply_of_ne_of_ne ham hab]
  · funext p
    simp only [juxt, Pi.add_apply, EmptyRectB.chain_ofCols, Perm.mul_apply, swap_apply_left,
      swap_apply_right, swap_apply_of_ne_of_ne ham hab,
      swap_apply_of_ne_of_ne ham.symm hmb]
    have hx := inOpenArc_rotate.1 (inOpenArc_rotate.1 hxm)
    refine ite_and_add_ite_and ((hm.inArc_split _).trans or_comm)
      (fun h => hm.inArc_disjoint _ h.symm) ((hx.inArc_split _).trans or_comm)
      (fun h => hx.inArc_disjoint _ h.symm)
  · exact nodup_of_ne (EmptyRectB.ofCols_ne_of_left ham.symm)
      (EmptyRectB.ofCols_ne_of_left ham.symm)
      (EmptyRectB.ofCols_ne_of_src (ne_mul_swap x hab))
      (EmptyRectB.ofCols_ne_of_right hmb) (EmptyRectB.ofCols_ne_of_left ham)
      (EmptyRectB.ofCols_ne_of_left ham)

/-- Third L-shape: a rectangle with columns `(a, b)` and a lower rectangle of the same bottom
row that ends at a column `c` outside, cut along the horizontal circle `x c`. -/
theorem IsFlat.raw_peel_bottom (hT : IsFlat T) {x : Perm (Fin n)} {a b c : Fin n}
    (hc : InOpenArc b a c) (hxc : InOpenArc (x a) (x b) (x c))
    (h1 : EmptyAt x a c) (h2 : EmptyAt (x * swap a c) a b)
    (h3 : EmptyAt x a b) (h4 : EmptyAt (x * swap a b) b c) :
    raw T x a c * raw T (x * swap a c) a b = raw T x a b * raw T (x * swap a b) b c := by
  have hbc : b ≠ c := hc.ne_left.symm
  have hca : c ≠ a := hc.ne_right
  have hab : a ≠ b := hc.ne.symm
  rw [raw_eq T hca.symm h1, raw_eq T hab h2, raw_eq T hab h3, raw_eq T hbc h4]
  refine hT.sq _ _ _ _ rfl rfl rfl ?_ ?_ ?_
  · simp only [EmptyRectB.ofCols_tgt, mul_assoc]
    congr 1
    rw [mul_swap_eq_swap_mul (swap a b) b c, swap_apply_right,
      swap_apply_of_ne_of_ne hca hbc.symm]
  · funext p
    simp only [juxt, Pi.add_apply, EmptyRectB.chain_ofCols, Perm.mul_apply, swap_apply_left,
      swap_apply_right, swap_apply_of_ne_of_ne hab.symm hbc,
      swap_apply_of_ne_of_ne hca hbc.symm]
    have hb := inOpenArc_rotate.1 hc
    exact ite_and_add_ite_and' (hxc.inArc_split _) (hxc.inArc_disjoint _) (hb.inArc_split _)
      (hb.inArc_disjoint _)
  · exact nodup_of_ne (EmptyRectB.ofCols_ne_of_right hbc.symm)
      (EmptyRectB.ofCols_ne_of_right hbc.symm)
      (EmptyRectB.ofCols_ne_of_left hab)
      (EmptyRectB.ofCols_ne_of_src (ne_mul_swap x hca.symm).symm)
      (EmptyRectB.ofCols_ne_of_left hab) (EmptyRectB.ofCols_ne_of_left hab)

end Raw

/-! ### Rectangles of width one -/

section Thin

variable {m : ℕ} {T : EmptyRectB (m + 1) → ℤˣ}

/-- The value of `T` on the rectangle of width one from `x` with columns `i` and `i + 1`. -/
noncomputable def thin (T : EmptyRectB (m + 1) → ℤˣ) (x : Perm (Fin (m + 1))) (i : Fin m) : ℤˣ :=
  raw T x i.castSucc i.succ

/-- The two rectangles of width one on the columns `i`, `i + 1` from `x` and from
`x * adjSwap i` have the same value. -/
theorem IsFlat.thin_mul_adjSwap (hT : IsFlat T) (x : Perm (Fin (m + 1))) (i : Fin m) :
    thin T (x * Perm.adjSwap i) i = thin T x i := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  exact (units_eq_of_mul_eq_one (hT.raw_vert hne (emptyAt_of_val_eq_succ x (by simp))
    (emptyAt_of_val_eq_succ _ (by simp)))).symm

/-- The hexagon relation at `x` when the rectangle of width two from `x` is empty. -/
theorem IsFlat.thin_braid_of_emptyAt (hT : IsFlat T) (x : Perm (Fin (m + 1))) {i j : Fin m}
    (hij : (i : ℕ) + 1 = j) (he : EmptyAt x i.castSucc j.succ) :
    thin T x i * thin T (x * Perm.adjSwap i) j * thin T (x * Perm.adjSwap i * Perm.adjSwap j) i =
      thin T x j * thin T (x * Perm.adjSwap j) i *
        thin T (x * Perm.adjSwap j * Perm.adjSwap i) j := by
  have hmid : i.succ = j.castSucc := Fin.ext (by simp [hij])
  have hm : InOpenArc i.castSucc j.succ i.succ := by
    simp only [InOpenArc, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    omega
  have ham : i.castSucc ≠ i.succ := hm.ne_left.symm
  have hmb : i.succ ≠ j.succ := hm.ne_right
  have hab : i.castSucc ≠ j.succ := hm.ne
  have hxm : InOpenArc (x j.succ) (x i.castSucc) (x i.succ) :=
    (inOpenArc_compl (x.injective.ne hab) (x.injective.ne ham.symm) (x.injective.ne hmb)).2
      (he _ hm)
  have hl := hT.raw_peel_left hm hxm (emptyAt_of_val_eq_succ x (by simp))
    (emptyAt_of_val_eq_succ _ (by simp [hij])) he (emptyAt_of_val_eq_succ _ (by simp))
  have hr := hT.raw_peel_right hm hxm (emptyAt_of_val_eq_succ x (by simp [hij]))
    (emptyAt_of_val_eq_succ _ (by simp)) he (emptyAt_of_val_eq_succ _ (by simp [hij]))
  have e1 : x * Perm.adjSwap i * Perm.adjSwap j * Perm.adjSwap i =
      x * swap i.castSucc j.succ := by
    simp only [Perm.adjSwap, mul_assoc, ← hmid]
    congr 1
    rw [← mul_assoc, mul_swap_eq_swap_mul (swap i.castSucc i.succ) i.succ j.succ,
      swap_apply_right, swap_apply_of_ne_of_ne hab.symm hmb.symm, mul_assoc, swap_mul_self,
      mul_one]
  have e2 : x * Perm.adjSwap j * Perm.adjSwap i * Perm.adjSwap j =
      x * swap i.castSucc j.succ := by
    simp only [Perm.adjSwap, mul_assoc, ← hmid]
    congr 1
    rw [← mul_assoc, mul_swap_eq_swap_mul (swap i.succ j.succ) i.castSucc i.succ,
      swap_apply_left, swap_apply_of_ne_of_ne ham hab, mul_assoc, swap_mul_self, mul_one]
  have h1 : thin T (x * Perm.adjSwap i * Perm.adjSwap j) i =
      raw T (x * swap i.castSucc j.succ) i.castSucc i.succ := by
    rw [← hT.thin_mul_adjSwap, e1]
    rfl
  have h2 : thin T (x * Perm.adjSwap j * Perm.adjSwap i) j =
      raw T (x * swap i.castSucc j.succ) i.succ j.succ := by
    rw [← hT.thin_mul_adjSwap, e2]
    simp only [thin, hmid]
  have h3 : thin T x i * thin T (x * Perm.adjSwap i) j =
      raw T x i.castSucc j.succ * raw T (x * swap i.castSucc j.succ) i.castSucc i.succ := by
    rw [← hl]
    simp only [thin, hmid, Perm.adjSwap]
  have h4 : thin T x j * thin T (x * Perm.adjSwap j) i =
      raw T x i.castSucc j.succ * raw T (x * swap i.castSucc j.succ) i.succ j.succ := by
    rw [← hr]
    simp only [thin, hmid, Perm.adjSwap]
  rw [h1, h2, h3, h4, mul_assoc, mul_assoc, Int.units_mul_self, Int.units_mul_self]

/-- A rearrangement of a relation between six units of `ℤ`. -/
theorem units_hexagon {a b c d e f : ℤˣ} (h : a * d * e = b * c * f) : a * b * c = d * e * f := by
  revert a b c d e f; decide

/-- The hexagon relation for the rectangles of width one. -/
theorem IsFlat.thin_braid (hT : IsFlat T) (x : Perm (Fin (m + 1))) {i j : Fin m}
    (hij : (i : ℕ) + 1 = j) :
    thin T x i * thin T (x * Perm.adjSwap i) j * thin T (x * Perm.adjSwap i * Perm.adjSwap j) i =
      thin T x j * thin T (x * Perm.adjSwap j) i *
        thin T (x * Perm.adjSwap j * Perm.adjSwap i) j := by
  have hmid : ∀ k : Fin (m + 1), InOpenArc i.castSucc j.succ k → k = i.succ := by
    intro k hk
    simp only [InOpenArc, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hk
    exact Fin.ext (by simp only [Fin.val_succ]; omega)
  by_cases h : InOpenArc (x i.castSucc) (x j.succ) (x i.succ)
  · have he : EmptyAt (x * Perm.adjSwap i) i.castSucc j.succ := by
      intro k hk
      have hk' := hmid k hk
      subst hk'
      have hne1 : j.succ ≠ i.castSucc := fun e => by
        have := congrArg Fin.val e
        simp only [Fin.val_castSucc, Fin.val_succ] at this
        omega
      have hne2 : j.succ ≠ i.succ := fun e => by
        have := congrArg Fin.val e
        simp only [Fin.val_succ] at this
        omega
      rw [Perm.adjSwap, mul_swap_apply_left, mul_swap_apply_right,
        mul_swap_apply_of_ne x hne1 hne2]
      exact h.not_swap'
    have hA := hT.thin_braid_of_emptyAt (x * Perm.adjSwap i) hij he
    have e1 : x * Perm.adjSwap i * Perm.adjSwap i = x := by
      rw [mul_assoc, Perm.adjSwap_mul_self, mul_one]
    have e2 : x * Perm.adjSwap i * Perm.adjSwap j * Perm.adjSwap i =
        x * Perm.adjSwap j * Perm.adjSwap i * Perm.adjSwap j := by
      simp only [mul_assoc]
      rw [← mul_assoc (Perm.adjSwap i), Perm.adjSwap_braid hij, mul_assoc]
    rw [e1, hT.thin_mul_adjSwap, e2, hT.thin_mul_adjSwap] at hA
    exact units_hexagon hA
  · exact hT.thin_braid_of_emptyAt x hij fun k hk => by
      have hk' := hmid k hk
      subst hk'
      exact h

/-- On the rectangles of width one a flat function is a coboundary. -/
theorem IsFlat.exists_thin_gauge (hT : IsFlat T) :
    ∃ f : Perm (Fin (m + 1)) → ℤˣ, ∀ x i, thin T x i = f x * f (x * Perm.adjSwap i) := by
  refine Perm.exists_sign_gauge_of_flat (thin T) (fun x i => ?_) (fun x i j hij => ?_)
    (fun x i j hij => hT.thin_braid x hij)
  · have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    exact hT.raw_vert hne (emptyAt_of_val_eq_succ x (by simp))
      (emptyAt_of_val_eq_succ _ (by simp))
  · have hv : ∀ {a b : Fin (m + 1)}, (a : ℕ) ≠ b → a ≠ b := fun h e => h (congrArg Fin.val e)
    exact hT.raw_comm (hv (by simp)) (hv (by simp))
      (hv (by simp only [Fin.val_castSucc]; omega))
      (hv (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      (hv (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      (hv (by simp only [Fin.val_succ]; omega))
      (emptyAt_of_val_eq_succ x (by simp)) (emptyAt_of_val_eq_succ _ (by simp))
      (emptyAt_of_val_eq_succ x (by simp)) (emptyAt_of_val_eq_succ _ (by simp))

end Thin

/-! ### From width one to all empty rectangles -/

section Extend

variable {T : EmptyRectB n → ℤˣ} {f : Perm (Fin n) → ℤˣ}

/-- If `T` is the coboundary of `f` on the rectangles of width one, then also on every empty
rectangle whose left column is smaller than its right column. -/
theorem IsFlat.raw_eq_of_lt (hT : IsFlat T)
    (hf : ∀ x (a b : Fin n), (b : ℕ) = a + 1 → raw T x a b = f x * f (x * swap a b)) :
    ∀ (d : ℕ) (x : Perm (Fin n)) (a b : Fin n), (b : ℕ) = a + d + 1 → EmptyAt x a b →
      raw T x a b = f x * f (x * swap a b) := by
  intro d
  induction d with
  | zero =>
    intro x a b h _
    exact hf x a b (by omega)
  | succ d ih =>
    intro x a b h he
    have hlt : (a : ℕ) + 1 < n := by have := b.isLt; omega
    have hc : InOpenArc a b ⟨a + 1, hlt⟩ := by
      simp only [InOpenArc, Fin.lt_def]
      omega
    have hca : (⟨a + 1, hlt⟩ : Fin n) ≠ a := hc.ne_left
    have hcb : (⟨a + 1, hlt⟩ : Fin n) ≠ b := hc.ne_right
    have hab : a ≠ b := hc.ne
    have hxc : InOpenArc (x b) (x a) (x ⟨a + 1, hlt⟩) :=
      (inOpenArc_compl (x.injective.ne hab) (x.injective.ne hca) (x.injective.ne hcb)).2
        (he _ hc)
    have e1 : EmptyAt x a ⟨a + 1, hlt⟩ := emptyAt_of_val_eq_succ x rfl
    have e2 : EmptyAt (x * swap a ⟨a + 1, hlt⟩) ⟨a + 1, hlt⟩ b := by
      intro i hi
      have hia : i ≠ a := by
        rintro rfl
        simp only [InOpenArc, Fin.lt_def] at hi
        omega
      rw [mul_swap_apply_right, mul_swap_apply_of_ne x hab.symm hcb.symm,
        mul_swap_apply_of_ne x hia hi.ne_left]
      exact he i (hc.mono_right hi)
    have e4 : EmptyAt (x * swap a b) a ⟨a + 1, hlt⟩ := emptyAt_of_val_eq_succ _ rfl
    have hp := hT.raw_peel_left hc hxc e1 e2 he e4
    have hperm : x * swap a ⟨a + 1, hlt⟩ * swap ⟨a + 1, hlt⟩ b =
        x * swap a b * swap a ⟨a + 1, hlt⟩ := by
      simp only [mul_assoc]
      congr 1
      rw [mul_swap_eq_swap_mul (swap a ⟨a + 1, hlt⟩) ⟨a + 1, hlt⟩ b, swap_apply_right,
        swap_apply_of_ne_of_ne hab.symm hcb.symm]
    rw [hf x a ⟨a + 1, hlt⟩ rfl,
      ih (x * swap a ⟨a + 1, hlt⟩) ⟨a + 1, hlt⟩ b (by simp only; omega) e2,
      hf (x * swap a b) a ⟨a + 1, hlt⟩ rfl, hperm] at hp
    exact units_eq_mul_of_mul_eq hp

/-- If `T` is the coboundary of `f` on the rectangles of width one, then also on every
rectangle of height one. -/
theorem IsFlat.raw_eq_of_height_one (hT : IsFlat T)
    (hf : ∀ x (a b : Fin n), (b : ℕ) = a + 1 → raw T x a b = f x * f (x * swap a b))
    {x : Perm (Fin n)} {a b : Fin n} (hab : a ≠ b) (h : ∀ j, ¬ InOpenArc (x a) (x b) j) :
    raw T x a b = f x * f (x * swap a b) := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hT.raw_eq_of_lt hf (b - a - 1) x a b (by have := Fin.lt_def.1 hlt; omega)
      (emptyAt_of_forall_not_row h)
  · have e2 : EmptyAt (x * swap a b) b a := by
      intro i _
      rw [mul_swap_apply_right, mul_swap_apply_left]
      exact h _
    have hh := units_eq_of_mul_eq_one (hT.raw_horiz hab (emptyAt_of_forall_not_row h) e2)
    have h2 := hT.raw_eq_of_lt hf (a - b - 1) (x * swap a b) b a
      (by have := Fin.lt_def.1 hlt; omega) e2
    rw [hh, h2, swap_comm b a, mul_assoc, swap_mul_self, mul_one, mul_comm]

/-- The number of steps from `c` up to `d` on the cyclically ordered `Fin n`. -/
def arcLen (c d : Fin n) : ℕ := if (c : ℕ) ≤ d then (d : ℕ) - c else d + n - c

/-- If `T` is the coboundary of `f` on the rectangles of width one, then on every empty
rectangle; induction on the height of the rectangle. -/
theorem IsFlat.raw_eq_of_arcLen (hT : IsFlat T)
    (hf : ∀ x (a b : Fin n), (b : ℕ) = a + 1 → raw T x a b = f x * f (x * swap a b)) :
    ∀ (k : ℕ) (x : Perm (Fin n)) (a b : Fin n), a ≠ b → EmptyAt x a b →
      arcLen (x a) (x b) = k + 1 → raw T x a b = f x * f (x * swap a b) := by
  intro k
  induction k with
  | zero =>
    intro x a b hab _ hl
    refine hT.raw_eq_of_height_one hf hab fun j hj => ?_
    have := j.isLt
    simp only [InOpenArc, Fin.lt_def] at hj
    unfold arcLen at hl
    split_ifs at hl <;> omega
  | succ k ih =>
    intro x a b hab he hl
    have hv := coe_finRotate_eq (x a)
    have hxab : (x a : ℕ) ≠ x b := fun e => hab (x.injective (Fin.ext e))
    have hb := (x b).isLt
    have ha := (x a).isLt
    obtain ⟨c, hc⟩ : ∃ c, x c = finRotate n (x a) := ⟨x.symm _, x.apply_symm_apply _⟩
    rw [← hc] at hv
    have hs1 : InOpenArc (x a) (x b) (x c) := by
      simp only [InOpenArc, Fin.lt_def]
      unfold arcLen at hl
      split_ifs at hl hv <;> omega
    have hs2 : ∀ j, ¬ InOpenArc (x a) (x c) j := by
      intro j hj
      have := j.isLt
      simp only [InOpenArc, Fin.lt_def] at hj
      split_ifs at hv <;> omega
    have hs3 : arcLen (x c) (x b) = k + 1 := by
      unfold arcLen at hl ⊢
      split_ifs at hl hv ⊢ <;> omega
    have hca : c ≠ a := fun e => hs1.ne_left (congrArg x e)
    have hcb : c ≠ b := fun e => hs1.ne_right (congrArg x e)
    have hcab : InOpenArc b a c := (inOpenArc_compl hab hca hcb).2 fun hin => he c hin hs1
    have e1 : EmptyAt x a c := emptyAt_of_forall_not_row hs2
    have e2 : EmptyAt (x * swap a c) a b := by
      intro i hi
      have hic : i ≠ c := by
        rintro rfl
        exact hcab.asymm hi
      rw [mul_swap_apply_left, mul_swap_apply_of_ne x hab.symm hcb.symm,
        mul_swap_apply_of_ne x hi.ne_left hic]
      exact fun hh => he i hi (hs1.mono_right hh)
    have e4 : EmptyAt (x * swap a b) b c := by
      intro i _
      rw [mul_swap_apply_right, mul_swap_apply_of_ne x hca hcb]
      exact hs2 _
    have hp := hT.raw_peel_bottom hcab hs1 e1 e2 he e4
    have hperm : x * swap a c * swap a b = x * swap a b * swap b c := by
      simp only [mul_assoc]
      congr 1
      rw [mul_swap_eq_swap_mul (swap a b) b c, swap_apply_right,
        swap_apply_of_ne_of_ne hca hcb]
    have h1 := hT.raw_eq_of_height_one hf hca.symm hs2
    have h2 := ih (x * swap a c) a b hab e2 (by
      rw [mul_swap_apply_left, mul_swap_apply_of_ne x hab.symm hcb.symm]
      exact hs3)
    have h4 := hT.raw_eq_of_height_one (x := x * swap a b) hf hcb.symm (by
      rw [mul_swap_apply_right, mul_swap_apply_of_ne x hca hcb]
      exact hs2)
    rw [h1, h2, h4, hperm] at hp
    exact units_eq_mul_of_mul_eq hp

end Extend

/-- **A flat function is a coboundary.** If the products of `T` along the two decompositions of
every domain agree and its products around annuli are `1`, then `T r = f (r.src) * f (r.tgt)`
for a function `f` on grid states. -/
theorem IsFlat.exists_gauge {T : EmptyRectB n → ℤˣ} (hT : IsFlat T) :
    ∃ f : Perm (Fin n) → ℤˣ, ∀ r : EmptyRectB n, T r = f r.src * f r.tgt := by
  cases n with
  | zero => exact ⟨fun _ => 1, fun r => r.rect.left.elim0⟩
  | succ m =>
    obtain ⟨f, hf⟩ := hT.exists_thin_gauge
    refine ⟨f, fun r => ?_⟩
    have hf' : ∀ x (a b : Fin (m + 1)), (b : ℕ) = a + 1 →
        raw T x a b = f x * f (x * swap a b) := by
      intro x a b h
      have hlt : (a : ℕ) < m := by have := b.isLt; omega
      have ha : a = (⟨a, hlt⟩ : Fin m).castSucc := Fin.ext rfl
      have hb : b = (⟨a, hlt⟩ : Fin m).succ := Fin.ext (by simp [h])
      rw [ha, hb]
      exact hf x ⟨a, hlt⟩
    rw [apply_eq_raw T r, r.tgt_eq]
    have hne : (r.src r.rect.left : ℕ) ≠ r.src r.rect.right :=
      fun e => r.rect.left_ne_right (r.src.injective (Fin.ext e))
    have ha := (r.src r.rect.left).isLt
    have hb := (r.src r.rect.right).isLt
    exact hT.raw_eq_of_arcLen hf' (arcLen (r.src r.rect.left) (r.src r.rect.right) - 1) r.src _ _
      r.rect.left_ne_right r.emptyAt (by unfold arcLen; split_ifs <;> omega)

/-- **Uniqueness of sign assignments up to gauge** (second half of Theorem 4.2 of Manolescu,
Ozsváth, Szabó and Thurston). For two sign assignments `S₁`, `S₂` on the `n × n` toroidal grid
there is a function `f` from grid states to `{±1}` with `S₁ r = f (r.src) * f (r.tgt) * S₂ r`
for every empty rectangle `r`. -/
theorem SignAssignment.exists_gauge (S₁ S₂ : SignAssignment n) :
    ∃ f : Perm (Fin n) → ℤˣ, ∀ r : EmptyRectB n, S₁.sign r = f r.src * f r.tgt * S₂.sign r := by
  obtain ⟨f, hf⟩ := (S₁.isFlat_mul S₂).exists_gauge
  refine ⟨f, fun r => ?_⟩
  rw [← hf r, mul_assoc, Int.units_mul_self, mul_one]

end Grid
