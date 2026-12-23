import Canon.Lemmas.FoamCategories.Bending.NamedStrands
import Canon.Lemmas.FoamCategories.Bending.SymmetricValues

/-!
# The `sl₂` relations of bent squares in `R(ν)`

Let `c → d` be the only arrow between two colours of a quiver. The bent words `c d^b c^(a-1)`,
`d^(b-1) c^a d` and `d^b c^a` stand for `E F`, `F E` and `1` at the weight `(a, b)`. The sideways
crossing, the dotted caps and the dotted cups between them are elements of `R(ν)`; this file
shows that, cut by elements that symmetrise the thick blocks, they have the two-sided inverses
that Rouquier's presentation of a categorified quantum group asks for, and that the components of
the inverse which are left cups and caps without dots are products of crossings.

## Main results

* `FoamCat.Strands.exists_inverse_of_le`: the case `0 < b ≤ a`.
* `FoamCat.Strands.exists_inverse_of_ge`: the case `0 < a ≤ b`.

The inverses keep the cuts, so that they pass to the images of the thick blocks.
-/

universe u v w

open MvPolynomial KLRAlgebra

namespace FoamCat.Strands

variable {I : Type u} {k : Type v} [CommRing k] {Γ : Quiver.{w} I} {ν : Multiset I}
  {Λ : Type*} [DecidableEq Λ] {col : Λ → I}

/-- The crossing element of `E F → F E`. -/
noncomputable def crossElt (Γ : Quiver.{w} I) (ν : Multiset I) (a b : ℕ) :
    KLRAlgebra (orientedDatum (k := k) Γ) ν :=
  tauWord _ (rightWord (b - 1) (a - 1)) * tauWord _ (rightWord b (a - 1)) *
    tauWord _ (rightWord 0 (b - 1))

/-- The crossing element of `F E → E F`. -/
noncomputable def backElt (Γ : Quiver.{w} I) (ν : Multiset I) (a b : ℕ) :
    KLRAlgebra (orientedDatum (k := k) Γ) ν :=
  tauWord _ (leftWord 1 (b - 1)) * tauWord _ (leftWord 0 (b - 1)) *
    tauWord _ (leftWord b (a - 1))

/-- The cap of `E F` with `n` dots. -/
noncomputable def capElt (Γ : Quiver.{w} I) {ν : Multiset I} (s : Seq ν)
    (p : Fin (Multiset.card ν)) (a b n : ℕ) : KLRAlgebra (orientedDatum (k := k) Γ) ν :=
  tauWord _ (rightWord b (a - 1)) * tauWord _ (rightWord 0 b) *
    (dot _ p s ^ n * idem _ s)

/-- The cup of `F E` with `n` dots. -/
noncomputable def unitElt (Γ : Quiver.{w} I) {ν : Multiset I} (s : Seq ν)
    (p : Fin (Multiset.card ν)) (a b n : ℕ) : KLRAlgebra (orientedDatum (k := k) Γ) ν :=
  dot _ p s ^ n * idem _ s * tauWord _ (rightWord (b - 1) a)

/-- The names of the word `c d^b c^(a-1)`: `x 0`, the block `y` from its end, `x 1, …`. -/
structure IsSplitWord (e : Naming ν col) (x y : ℕ → Λ) (a b : ℕ) : Prop where
  first : ∀ p : Fin (Multiset.card ν), p.1 = 0 → e.name p = x 0
  block : ∀ p : Fin (Multiset.card ν), 1 ≤ p.1 → p.1 ≤ b → e.name p = y (b - p)
  rest : ∀ p : Fin (Multiset.card ν), b < p.1 → p.1 < a + b → e.name p = x (p - b)

/-- The names of the word `d^(b-1) c^a d`. -/
structure IsBackWord (e : Naming ν col) (x y : ℕ → Λ) (a b : ℕ) : Prop where
  block : ∀ p : Fin (Multiset.card ν), p.1 + 1 < b → e.name p = y (b - 1 - p)
  middle : ∀ p : Fin (Multiset.card ν), b ≤ p.1 + 1 → p.1 + 1 < a + b →
    e.name p = x (p + 1 - b)
  last : ∀ p : Fin (Multiset.card ν), p.1 + 1 = a + b → e.name p = y 0

/-- The names of the word `d^b c^a`. -/
structure IsWeightWord (e : Naming ν col) (x y : ℕ → Λ) (a b : ℕ) : Prop where
  block : ∀ p : Fin (Multiset.card ν), p.1 < b → e.name p = y (b - 1 - p)
  rest : ∀ p : Fin (Multiset.card ν), b ≤ p.1 → p.1 < a + b → e.name p = x (p - b)

/-- An element cut down to the sequence of `e` that is killed by the crossings at `S`. -/
structure IsCut (e : Naming ν col) (S : Set ℕ)
    (E : KLRAlgebra (orientedDatum (k := k) Γ) ν) : Prop where
  idem_mul : idem (orientedDatum Γ) e.seq * E = E
  kill : ∀ p ∈ S, tau (orientedDatum Γ) ν p * E = 0

/-- The crossings inside the thick blocks of `c d^b c^(a-1)`. -/
def splitBlocks (a b : ℕ) : Set ℕ :=
  {p | (1 ≤ p ∧ p < b) ∨ (b + 1 ≤ p ∧ p + 1 < a + b)}

/-- The crossings inside the thick blocks of `d^(b-1) c^a d`. -/
def backBlocks (a b : ℕ) : Set ℕ :=
  {p | p + 2 < b ∨ (b ≤ p + 1 ∧ p + 2 < a + b)}

/-- The crossings inside the thick blocks of `d^b c^a`. -/
def weightBlocks (a b : ℕ) : Set ℕ :=
  {p | p + 1 < b ∨ (b ≤ p ∧ p + 1 < a + b)}

omit [DecidableEq Λ] in
/-- Namings with the same names are equal. -/
theorem Naming.ext' {e e' : Naming ν col} (h : ∀ p, e.name p = e'.name p) : e = e' := by
  cases e
  cases e'
  congr
  exact Equiv.ext h

/-- Invariance from a vanishing divided difference. -/
theorem swapHom_eq_of_demazure_eq_zero {u v : Λ} {f : MvPolynomial Λ k}
    (h : Soergel.demazure u v f = 0) : swapHom u v f = f := by
  have h0 := Soergel.demazure_spec u v f
  rw [h, mul_zero] at h0
  exact (sub_eq_zero.1 h0.symm).symm

/-- A vanishing divided difference from invariance. -/
theorem demazure_eq_zero_of_swapHom_eq [IsDomain k] {u v : Λ} (huv : u ≠ v)
    {f : MvPolynomial Λ k} (h : swapHom u v f = f) : Soergel.demazure u v f = 0 := by
  have h0 := Soergel.demazure_spec u v f
  rw [show rename (Equiv.swap u v) f = f from h, sub_self] at h0
  exact (mul_eq_zero.1 h0).resolve_left
    (sub_ne_zero.2 fun e => huv (X_injective e))

omit [DecidableEq Λ] in
/-- The names of the two ends of a crossing differ. -/
theorem Naming.name_ne (e : Naming ν col) {p : ℕ} (hp : p + 1 < Multiset.card ν) :
    e.name ⟨p, by omega⟩ ≠ e.name ⟨p + 1, hp⟩ := fun h => by
  simpa using congrArg Fin.val (e.name_injective h)

/-- An element with symmetric values, cut on the right, is cut on the left. -/
theorem isCut_mul [IsDomain k] (S S' : Set ℕ) {e e' : Naming ν col}
    {r E : KLRAlgebra (orientedDatum (k := k) Γ) ν} {A : MvPolynomial Λ k → MvPolynomial Λ k}
    (hr : Acts Γ r e e' A) (hE : IsCut e S E)
    (hS : ∀ p ∈ S, ∀ hp : p + 1 < Multiset.card ν,
      col (e.name ⟨p, by omega⟩) = col (e.name ⟨p + 1, hp⟩))
    (hS' : ∀ p ∈ S', ∀ hp : p + 1 < Multiset.card ν,
      col (e'.name ⟨p, by omega⟩) = col (e'.name ⟨p + 1, hp⟩))
    (hA : ∀ f, (∀ p ∈ S, ∀ hp : p + 1 < Multiset.card ν,
        Soergel.demazure (e.name ⟨p, by omega⟩) (e.name ⟨p + 1, hp⟩) f = 0) →
      ∀ p ∈ S', ∀ hp : p + 1 < Multiset.card ν,
        Soergel.demazure (e'.name ⟨p, by omega⟩) (e'.name ⟨p + 1, hp⟩) (A f) = 0) :
    IsCut e' S' (r * E) := by
  have hS₁ := fun p (hp : p ∈ S) (hp' : p + 1 < Multiset.card ν) =>
    And.intro (hS p hp hp') (hE.kill p hp)
  refine ⟨?_, fun p hp => ?_⟩
  · rw [← mul_assoc]
    exact mul_eq_mul_of_acts S (hr.mul (acts_idem e')) hr hE.idem_mul hS₁ fun f _ => rfl
  · by_cases hp' : p + 1 < Multiset.card ν
    · rw [← mul_assoc, mul_eq_mul_of_acts S
        (hr.mul (acts_tau_of_eq e' hp' rfl rfl (hS' p hp hp'))) (acts_zero e e') hE.idem_mul hS₁
        fun f hf => hA f hf p hp hp', zero_mul]
    · rw [tau, dif_neg (by omega), zero_mul]

/-- The exchange of the other order. -/
theorem swapHom_comm (u v : Λ) : (swapHom u v : MvPolynomial Λ k →+* _) = swapHom v u := by
  rw [swapHom, swapHom, Equiv.swap_comm]

section Square

variable (c d : I) (x y : ℕ → Λ) (a b : ℕ) (hcd : c ≠ d) (hone : Nat.card (Γ.Hom c d) = 1)
  (hnone : Nat.card (Γ.Hom d c) = 0) (hN : Multiset.card ν = a + b)
  (hx : ∀ i < a, col (x i) = c) (hy : ∀ j < b, col (y j) = d)
  {eS eB eW : Naming ν col}

omit [DecidableEq Λ] in
include hone in
/-- The factor of a crossing with `c` on the left. -/
theorem crossFactor_forward (p q : MvPolynomial Λ k) :
    crossFactor (arrowFactor Γ) c d p q = p - q := by
  simp [crossFactor, arrowFactor, hone]

omit [DecidableEq Λ] in
include hnone in
/-- The factor of a crossing with `d` on the left. -/
theorem crossFactor_backward (p q : MvPolynomial Λ k) :
    crossFactor (arrowFactor Γ) d c p q = 1 := by
  simp [crossFactor, arrowFactor, hnone]

include hcd hone hnone hN hx hy

/-- The crossing element acts by the crossing of squares. -/
theorem acts_crossElt (hS : IsSplitWord eS x y a b) (hB : IsBackWord eB x y a b) (ha : 0 < a)
    (hb : 0 < b) :
    Acts Γ (crossElt (k := k) Γ ν a b) eS eB (squareCross x y a b) := by
  obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hcd (b - 1) 0 eS
    (by omega) (x 0) (fun j => y (b - (j + 1))) (hS.first _ rfl) (hx 0 ha)
    (fun j hj => by
      rw [hS.block _ (by simp) (by simp; omega)]
      exact congrArg y (by simp; omega))
    fun j _ => hy _ (by omega)
  obtain ⟨e₂, h2u, h2v, h2o, h2a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hcd.symm (a - 1) b
    e₁ (by omega) (y 0) (fun j => x (j + 1))
    (by rw [h1o _ (Or.inr (by simp; omega)), hS.block _ (by simp; omega) (by simp)]; simp)
    (hy 0 hb)
    (fun j hj => by
      rw [h1o _ (Or.inr (by simp; omega)), hS.rest _ (by simp; omega) (by simp; omega)]
      exact congrArg x (by simp; omega))
    fun j hj => hx _ (by omega)
  obtain rfl : eB = e₂ := Eq.symm <| Naming.ext' fun p => by
    have := p.2
    rcases lt_trichotomy (p.1 + 1) b with h | h | h
    · rw [h2o p (Or.inl (by omega)), hB.block p h,
        show p = ⟨0 + p.1, by omega⟩ from Fin.ext (by simp), h1v p.1 (by omega)]
      exact congrArg y (by simp; omega)
    · rw [h2o p (Or.inl (by omega)), hB.middle p (by omega) (by omega),
        show p = ⟨0 + (b - 1), by omega⟩ from Fin.ext (by simp; omega), h1u]
      exact congrArg x (by simp; omega)
    · rcases Nat.lt_or_ge (p.1 + 1) (a + b) with h' | h'
      · rw [hB.middle p (by omega) h',
          show p = ⟨b + (p.1 - b), by omega⟩ from Fin.ext (by simp; omega), h2v _ (by omega)]
        exact congrArg x (by simp; omega)
      · rw [hB.last p (by omega),
          show p = ⟨b + (a - 1), by omega⟩ from Fin.ext (by simp; omega), h2u]
  have h3 := acts_moveRight_of_eq (k := k) (Γ := Γ) (a - 1) (b - 1) eB (by omega) x
    (fun j hj => by
      rw [hB.middle _ (by simp; omega) (by simp; omega)]
      exact congrArg x (by simp; omega))
    fun j hj => (hx j (by omega)).trans (hx 0 ha).symm
  rw [crossElt, mul_assoc]
  refine ((h1a.mul h2a).mul h3).congr fun f => ?_
  simp only [crossFactor_forward c d hone, crossFactor_backward c d hnone, Finset.prod_const_one,
    one_mul, squareCross]
  congr 2
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [show b - (b - 1 - 1 - j + 1) = j + 1 by have := Finset.mem_range.1 hj; omega]

/-- The reverse crossing element acts by the reverse crossing of squares. -/
theorem acts_backElt (hS : IsSplitWord eS x y a b) (hB : IsBackWord eB x y a b) (ha : 0 < a)
    (hb : 0 < b) :
    Acts Γ (backElt (k := k) Γ ν a b) eB eS (squareBack x y a b) := by
  obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_moveLeft_of_ne (k := k) (Γ := Γ) hcd (a - 1) b eB
    (by omega) (y 0) (fun j => x (j + 1)) (hB.last _ (by simp; omega)) (hy 0 hb)
    (fun j hj => by
      rw [hB.middle _ (by simp; omega) (by simp; omega)]
      exact congrArg x (by simp; omega))
    fun j hj => hx _ (by omega)
  obtain ⟨e₂, h2u, h2v, h2o, h2a⟩ := acts_moveLeft_of_ne (k := k) (Γ := Γ) hcd.symm (b - 1) 0
    e₁ (by omega) (x 0) (fun j => y (b - 1 - j))
    (by rw [h1o _ (Or.inl (by simp; omega)), hB.middle _ (by simp; omega) (by simp; omega)]
        exact congrArg x (by simp; omega))
    (hx 0 ha)
    (fun j hj => by
      rw [h1o _ (Or.inl (by simp; omega)), hB.block _ (by simp; omega)]
      exact congrArg y (by simp))
    fun j hj => hy _ (by omega)
  obtain rfl : eS = e₂ := Eq.symm <| Naming.ext' fun p => by
    have := p.2
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [hS.first p h, show p = ⟨0, by omega⟩ from Fin.ext h, h2u]
    rcases Nat.lt_or_ge p.1 b with h' | h'
    · rw [hS.block p h h'.le, show p = ⟨0 + 1 + (p.1 - 1), by omega⟩ from Fin.ext (by simp; omega),
        h2v _ (by omega)]
      exact congrArg y (by simp; omega)
    rcases h'.eq_or_lt with h'' | h''
    · rw [h2o p (Or.inr (by omega)), hS.block p h (by omega),
        show p = ⟨b, by omega⟩ from Fin.ext h''.symm, h1u]
      simp
    · rw [h2o p (Or.inr (by omega)), hS.rest p h'' (by omega),
        show p = ⟨b + 1 + (p.1 - b - 1), by omega⟩ from Fin.ext (by simp; omega),
        h1v _ (by omega)]
      exact congrArg x (by simp; omega)
  have h3 := acts_moveLeft_of_eq (k := k) (Γ := Γ) (b - 1) 1 eS (by omega) y
    (fun j hj => by
      rw [hS.block _ (by simp) (by simp; omega)]
      exact congrArg y (by simp; omega))
    fun j hj => (hy j (by omega)).trans (hy 0 hb).symm
  rw [backElt, mul_assoc]
  refine ((h1a.mul h2a).mul h3).congr fun f => ?_
  simp only [crossFactor_forward c d hone, crossFactor_backward c d hnone, Finset.prod_const_one,
    one_mul, squareBack]

omit hcd hone hnone hN hx hy in
omit [DecidableEq Λ] in
/-- The powers of a dot multiply by the powers of the variable. -/
theorem acts_dot_pow (e : Naming ν col) (p : Fin (Multiset.card ν)) (u : Λ) (hu : e.name p = u) :
    ∀ n, Acts Γ (dot (orientedDatum (k := k) Γ) p e.seq ^ n * idem _ e.seq) e e
      fun f => X u ^ n * f
  | 0 => by
    rw [pow_zero, one_mul]
    exact (acts_idem e).congr fun f => by simp
  | n + 1 => by
    rw [pow_succ', mul_assoc]
    refine ((acts_dot_pow e p u hu n).mul (acts_dot e p)).congr fun f => ?_
    rw [hu, pow_succ', mul_assoc]

omit hnone in
/-- The cap element acts by the dotted cap of squares. -/
theorem acts_capElt (hS : IsSplitWord eS x y a b) (hW : IsWeightWord eW x y a b) (ha : 0 < a)
    (n : ℕ) :
    Acts Γ (capElt (k := k) Γ eS.seq ⟨0, by omega⟩ a b n) eS eW (squareCap x y a b n) := by
  obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hcd b 0 eS
    (by omega) (x 0) (fun j => y (b - (j + 1))) (hS.first _ rfl) (hx 0 ha)
    (fun j hj => by
      rw [hS.block _ (by simp) (by simp; omega)]
      exact congrArg y (by simp; omega))
    fun j hj => hy _ (by omega)
  obtain rfl : eW = e₁ := Eq.symm <| Naming.ext' fun p => by
    have := p.2
    rcases lt_trichotomy p.1 b with h | h | h
    · rw [hW.block p h, show p = ⟨0 + p.1, by omega⟩ from Fin.ext (by simp), h1v _ h]
      exact congrArg y (by simp; omega)
    · rw [hW.rest p h.ge (by omega), show p = ⟨0 + b, by omega⟩ from Fin.ext (by simp [h]), h1u]
      simp
    · rw [h1o p (Or.inr (by omega)), hW.rest p h.le (by omega), hS.rest p h (by omega)]
  have h2 := acts_moveRight_of_eq (k := k) (Γ := Γ) (a - 1) b eW (by omega) x
    (fun j hj => by
      rw [hW.rest _ (by simp) (by simp; omega)]
      exact congrArg x (by simp))
    fun j hj => (hx j (by omega)).trans (hx 0 ha).symm
  rw [capElt]
  refine ((acts_dot_pow eS _ (x 0) (hS.first _ rfl) n).mul (h1a.mul h2)).congr fun f => ?_
  simp only [crossFactor_forward c d hone, squareCap]
  congr 1
  rw [← Finset.prod_range_reflect (fun j => X (y j) - X (x 0) : ℕ → MvPolynomial Λ k),
    show ∀ p q r : MvPolynomial Λ k, p * q * r = q * (p * r) from fun p q r => by ring]
  refine congrArg₂ _ (Finset.prod_congr rfl fun j hj => ?_) rfl
  rw [show b - (j + 1) = b - 1 - j by omega]

omit [DecidableEq Λ] hone in
/-- The strand `x 0` leaves its block and passes the block of the second colour. -/
theorem acts_leftWord (hS : IsSplitWord eS x y a b) (hW : IsWeightWord eW x y a b) (ha : 0 < a) :
    Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) (leftWord 0 b)) eW eS id := by
  obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_moveLeft_of_ne (k := k) (Γ := Γ) hcd.symm b 0 eW
    (by omega) (x 0) (fun j => y (b - 1 - j))
    (by rw [hW.rest _ (by simp) (by simp; omega)]; simp) (hx 0 ha)
    (fun j hj => by
      rw [hW.block _ (by simp; omega)]
      exact congrArg y (by simp))
    fun j hj => hy _ (by omega)
  obtain rfl : eS = e₁ := Eq.symm <| Naming.ext' fun p => by
    have := p.2
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [hS.first p h, show p = ⟨0, by omega⟩ from Fin.ext h, h1u]
    rcases Nat.lt_or_ge b p.1 with h' | h'
    · rw [h1o p (Or.inr (by omega)), hW.rest p h'.le (by omega), hS.rest p h' (by omega)]
    · rw [hS.block p h h', show p = ⟨0 + 1 + (p.1 - 1), by omega⟩ from Fin.ext (by simp; omega),
        h1v _ (by omega)]
      exact congrArg y (by simp; omega)
  exact h1a.congr fun f => by simp [crossFactor_backward c d hnone]

omit [DecidableEq Λ] hone in
/-- The cup element of `F E` acts by the dotted cup of squares. -/
theorem acts_unitElt (hB : IsBackWord eB x y a b) (hW : IsWeightWord eW x y a b) (hb : 0 < b)
    (n : ℕ) :
    Acts Γ (unitElt (k := k) Γ eB.seq ⟨a + b - 1, by omega⟩ a b n) eW eB (squareUnit y n) := by
  obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hcd.symm a (b - 1)
    eW (by omega) (y 0) x
    (by rw [hW.block _ (by simp; omega)]; simp) (hy 0 hb)
    (fun j hj => by
      rw [hW.rest _ (by simp; omega) (by simp; omega)]
      exact congrArg x (by simp; omega))
    fun j hj => hx _ hj
  obtain rfl : eB = e₁ := Eq.symm <| Naming.ext' fun p => by
    have := p.2
    rcases Nat.lt_or_ge (p.1 + 1) b with h | h
    · rw [h1o p (Or.inl (by omega)), hW.block p (by omega), hB.block p h]
    rcases Nat.lt_or_ge (p.1 + 1) (a + b) with h' | h'
    · rw [hB.middle p h h',
        show p = ⟨b - 1 + (p.1 + 1 - b), by omega⟩ from Fin.ext (by simp; omega),
        h1v _ (by omega)]
      exact congrArg x (by simp; omega)
    · rw [hB.last p (by omega),
        show p = ⟨b - 1 + a, by omega⟩ from Fin.ext (by simp; omega), h1u]
  rw [unitElt]
  refine (h1a.mul (acts_dot_pow eB _ (y 0) (hB.last _ (by simp; omega)) n)).congr fun f => ?_
  simp [squareUnit, crossFactor_backward c d hnone]

omit hnone in
/-- The caps of `F E` without a polynomial: `y 0` passes the first block and joins its own. -/
theorem acts_counitWord (hB : IsBackWord eB x y a b) (hW : IsWeightWord eW x y a b) (hb : 0 < b) :
    Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) (leftWord 0 (b - 1)) *
        tauWord _ (leftWord (b - 1) a)) eB eW fun g =>
      (-1) ^ (b - 1) * chain y (b - 1) ((∏ i ∈ Finset.range a, (X (y 0) - X (x i))) * g) := by
  obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_moveLeft_of_ne (k := k) (Γ := Γ) hcd a (b - 1) eB
    (by omega) (y 0) x (hB.last _ (by simp; omega)) (hy 0 hb)
    (fun j hj => by
      rw [hB.middle _ (by simp; omega) (by simp; omega)]
      exact congrArg x (by simp; omega))
    fun j hj => hx _ hj
  obtain rfl : eW = e₁ := Eq.symm <| Naming.ext' fun p => by
    have := p.2
    rcases lt_trichotomy (p.1 + 1) b with h | h | h
    · rw [h1o p (Or.inl (by omega)), hB.block p h, hW.block p (by omega)]
    · rw [hW.block p (by omega), show p = ⟨b - 1, by omega⟩ from Fin.ext (by simp; omega), h1u]
      simp
    · rw [hW.rest p (by omega) (by omega),
        show p = ⟨b - 1 + 1 + (p.1 - b), by omega⟩ from Fin.ext (by simp; omega),
        h1v _ (by omega)]
      exact congrArg x (by simp; omega)
  have h2 := acts_moveLeft_of_eq (k := k) (Γ := Γ) (b - 1) 0 eW (by omega) y
    (fun j hj => by
      rw [hW.block _ (by simp; omega)]
      exact congrArg y (by simp; omega))
    fun j hj => (hy j (by omega)).trans (hy 0 hb).symm
  refine (h1a.mul h2).congr fun g => ?_
  simp only [crossFactor_forward c d hone]

end Square

section Kill

variable (x y : ℕ → Λ) (a b : ℕ) (hN : Multiset.card ν = a + b) {eS eB eW : Naming ν col}

include hN

/-- Polynomials killed in the blocks of `c d^b c^(a-1)` are split symmetric. -/
theorem isSplitSymmetric_of_kill (ha : 0 < a) (hS : IsSplitWord eS x y a b) {f : MvPolynomial Λ k}
    (h : ∀ p ∈ splitBlocks a b, ∀ hp : p + 1 < Multiset.card ν,
      Soergel.demazure (eS.name ⟨p, by omega⟩) (eS.name ⟨p + 1, hp⟩) f = 0) :
    IsSplitSymmetric x y a b f := by
  refine ⟨fun i h1 h2 => ?_, fun i hi => ?_⟩
  · have h0 := h (b + i) (Or.inr ⟨by omega, by omega⟩) (by omega)
    rw [hS.rest ⟨b + i, by omega⟩ (by simp; omega) (by simp; omega),
      hS.rest ⟨b + i + 1, by omega⟩ (by simp only []; omega) (by simp; omega)] at h0
    have := swapHom_eq_of_demazure_eq_zero h0
    simpa [show b + i + 1 - b = i + 1 by omega] using this
  · have h0 := h (b - (i + 1)) (Or.inl ⟨by omega, by omega⟩) (by omega)
    rw [hS.block ⟨b - (i + 1), by omega⟩ (by simp only []; omega) (by simp only []; omega),
      hS.block ⟨b - (i + 1) + 1, by omega⟩ (by simp only []; omega) (by simp only []; omega)] at h0
    have := swapHom_eq_of_demazure_eq_zero h0
    rw [swapHom_comm]
    simpa [show b - (b - (i + 1)) = i + 1 by omega, show b - (b - (i + 1) + 1) = i by omega]
      using this

/-- Polynomials killed in the blocks of `d^(b-1) c^a d` are split symmetric. -/
theorem isSplitSymmetric_of_kill_back (hb : 0 < b) (hB : IsBackWord eB x y a b)
    {f : MvPolynomial Λ k}
    (h : ∀ p ∈ backBlocks a b, ∀ hp : p + 1 < Multiset.card ν,
      Soergel.demazure (eB.name ⟨p, by omega⟩) (eB.name ⟨p + 1, hp⟩) f = 0) :
    IsSplitSymmetric y x b a f := by
  refine ⟨fun i h1 h2 => ?_, fun i hi => ?_⟩
  · have h0 := h (b - 1 - (i + 1)) (Or.inl (by omega)) (by omega)
    rw [hB.block ⟨b - 1 - (i + 1), by omega⟩ (by simp; omega),
      hB.block ⟨b - 1 - (i + 1) + 1, by omega⟩ (by simp; omega)] at h0
    have := swapHom_eq_of_demazure_eq_zero h0
    rw [swapHom_comm]
    simpa [show b - 1 - (b - 1 - (i + 1)) = i + 1 by omega,
      show b - 1 - (b - 1 - (i + 1) + 1) = i by omega] using this
  · have h0 := h (b - 1 + i) (Or.inr ⟨by omega, by omega⟩) (by omega)
    rw [hB.middle ⟨b - 1 + i, by omega⟩ (by simp; omega) (by simp; omega),
      hB.middle ⟨b - 1 + i + 1, by omega⟩ (by simp; omega) (by simp; omega)] at h0
    have := swapHom_eq_of_demazure_eq_zero h0
    simpa [show b - 1 + i + 1 - b = i by omega, show b - 1 + i + 1 + 1 - b = i + 1 by omega]
      using this

/-- Polynomials killed in the blocks of `d^b c^a` are symmetric. -/
theorem isBlockSymmetric_of_kill (hW : IsWeightWord eW x y a b) {f : MvPolynomial Λ k}
    (h : ∀ p ∈ weightBlocks a b, ∀ hp : p + 1 < Multiset.card ν,
      Soergel.demazure (eW.name ⟨p, by omega⟩) (eW.name ⟨p + 1, hp⟩) f = 0) :
    IsBlockSymmetric x y a b f := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h0 := h (b + i) (Or.inr ⟨by omega, by omega⟩) (by omega)
    rw [hW.rest ⟨b + i, by omega⟩ (by simp) (by simp; omega),
      hW.rest ⟨b + i + 1, by omega⟩ (by simp; omega) (by simp; omega)] at h0
    have := swapHom_eq_of_demazure_eq_zero h0
    simpa [show b + i + 1 - b = i + 1 by omega] using this
  · have h0 := h (b - 1 - (i + 1)) (Or.inl (by omega)) (by omega)
    rw [hW.block ⟨b - 1 - (i + 1), by omega⟩ (by simp; omega),
      hW.block ⟨b - 1 - (i + 1) + 1, by omega⟩ (by simp; omega)] at h0
    have := swapHom_eq_of_demazure_eq_zero h0
    rw [swapHom_comm]
    simpa [show b - 1 - (b - 1 - (i + 1)) = i + 1 by omega,
      show b - 1 - (b - 1 - (i + 1) + 1) = i by omega] using this

omit [DecidableEq Λ] in
/-- The blocks of `c d^b c^(a-1)` have one colour each. -/
theorem col_eq_of_split {c d : I} (hx : ∀ i < a, col (x i) = c) (hy : ∀ j < b, col (y j) = d)
    (hS : IsSplitWord eS x y a b) {p : ℕ} (hp : p ∈ splitBlocks a b)
    (hp' : p + 1 < Multiset.card ν) :
    col (eS.name ⟨p, by omega⟩) = col (eS.name ⟨p + 1, hp'⟩) := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hS.block _ h1 h2.le, hS.block _ (by simp) (by simp; omega), hy _ (by simp; omega),
      hy _ (by simp; omega)]
  · rw [hS.rest _ (by simp; omega) (by simp; omega), hS.rest _ (by simp; omega) (by simp; omega),
      hx _ (by simp; omega), hx _ (by simp; omega)]

omit [DecidableEq Λ] in
/-- The blocks of `d^(b-1) c^a d` have one colour each. -/
theorem col_eq_of_back {c d : I} (hx : ∀ i < a, col (x i) = c) (hy : ∀ j < b, col (y j) = d)
    (hB : IsBackWord eB x y a b) {p : ℕ} (hp : p ∈ backBlocks a b)
    (hp' : p + 1 < Multiset.card ν) :
    col (eB.name ⟨p, by omega⟩) = col (eB.name ⟨p + 1, hp'⟩) := by
  rcases hp with h1 | ⟨h1, h2⟩
  · rw [hB.block _ (by simp; omega), hB.block _ (by simp; omega), hy _ (by simp; omega),
      hy _ (by simp; omega)]
  · rw [hB.middle _ (by simp; omega) (by simp; omega),
      hB.middle _ (by simp; omega) (by simp; omega), hx _ (by simp; omega), hx _ (by simp; omega)]

omit [DecidableEq Λ] in
/-- The blocks of `d^b c^a` have one colour each. -/
theorem col_eq_of_weight {c d : I} (hx : ∀ i < a, col (x i) = c) (hy : ∀ j < b, col (y j) = d)
    (hW : IsWeightWord eW x y a b) {p : ℕ} (hp : p ∈ weightBlocks a b)
    (hp' : p + 1 < Multiset.card ν) :
    col (eW.name ⟨p, by omega⟩) = col (eW.name ⟨p + 1, hp'⟩) := by
  rcases hp with h1 | ⟨h1, h2⟩
  · rw [hW.block _ (by simp; omega), hW.block _ (by simp; omega), hy _ (by simp; omega),
      hy _ (by simp; omega)]
  · rw [hW.rest _ (by simp; omega) (by simp; omega),
      hW.rest _ (by simp; omega) (by simp; omega), hx _ (by simp; omega), hx _ (by simp; omega)]

/-- Split symmetric polynomials are killed in the blocks of `c d^b c^(a-1)`. -/
theorem kill_of_isSplitSymmetric [IsDomain k] (hS : IsSplitWord eS x y a b)
    {f : MvPolynomial Λ k} (hf : IsSplitSymmetric x y a b f) {p : ℕ} (hp : p ∈ splitBlocks a b)
    (hp' : p + 1 < Multiset.card ν) :
    Soergel.demazure (eS.name ⟨p, by omega⟩) (eS.name ⟨p + 1, hp'⟩) f = 0 := by
  refine demazure_eq_zero_of_swapHom_eq (eS.name_ne hp') ?_
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hS.block _ h1 h2.le, hS.block _ (by simp) (by simp; omega), swapHom_comm]
    simpa [show b - (p + 1) + 1 = b - p by omega] using hf.right (b - (p + 1)) (by omega)
  · rw [hS.rest _ (by simp; omega) (by simp; omega), hS.rest _ (by simp; omega) (by simp; omega)]
    simpa [show p - b + 1 = p + 1 - b by omega] using hf.left (p - b) (by omega) (by omega)

/-- Block symmetric polynomials are killed in the blocks of `d^b c^a`. -/
theorem kill_of_isBlockSymmetric [IsDomain k] (hW : IsWeightWord eW x y a b)
    {f : MvPolynomial Λ k} (hf : IsBlockSymmetric x y a b f) {p : ℕ}
    (hp : p ∈ weightBlocks a b) (hp' : p + 1 < Multiset.card ν) :
    Soergel.demazure (eW.name ⟨p, by omega⟩) (eW.name ⟨p + 1, hp'⟩) f = 0 := by
  refine demazure_eq_zero_of_swapHom_eq (eW.name_ne hp') ?_
  rcases hp with h1 | ⟨h1, h2⟩
  · rw [hW.block _ (by simp; omega), hW.block _ (by simp; omega), swapHom_comm]
    simpa [show b - 1 - (p + 1) + 1 = b - 1 - p by omega] using
      hf.right (b - 1 - (p + 1)) (by omega)
  · rw [hW.rest _ (by simp; omega) (by simp; omega), hW.rest _ (by simp; omega) (by simp; omega)]
    simpa [show p - b + 1 = p + 1 - b by omega] using hf.left (p - b) (by omega)

end Kill

section Cuts

variable (c d : I) (x y : ℕ → Λ) (a b : ℕ) (hcd : c ≠ d) (hone : Nat.card (Γ.Hom c d) = 1)
  (hnone : Nat.card (Γ.Hom d c) = 0) (hN : Multiset.card ν = a + b)
  (hx : ∀ i < a, col (x i) = c) (hy : ∀ j < b, col (y j) = d)
  {eS eB eW : Naming ν col}

variable [IsDomain k]

include hN hx hy

/-- Equal operators on split symmetric polynomials give equal elements after a cut. -/
theorem eq_of_split (ha : 0 < a) (hS : IsSplitWord eS x y a b) {e' : Naming ν col}
    {E : KLRAlgebra (orientedDatum (k := k) Γ) ν} (hE : IsCut eS (splitBlocks a b) E)
    {r r' : KLRAlgebra (orientedDatum (k := k) Γ) ν} {A B : MvPolynomial Λ k → MvPolynomial Λ k}
    (hr : Acts Γ r eS e' A) (hr' : Acts Γ r' eS e' B)
    (hAB : ∀ f, IsSplitSymmetric x y a b f → A f = B f) : r * E = r' * E := by
  refine mul_eq_mul_of_acts (splitBlocks a b) hr hr' hE.idem_mul
    (fun p hp hp' => ⟨col_eq_of_split x y a b hN hx hy hS hp hp', hE.kill p hp⟩)
    fun f hf => hAB f (isSplitSymmetric_of_kill x y a b hN ha hS hf)

/-- Equal operators on back split symmetric polynomials give equal elements after a cut. -/
theorem eq_of_back (hb : 0 < b) (hB : IsBackWord eB x y a b) {e' : Naming ν col}
    {E : KLRAlgebra (orientedDatum (k := k) Γ) ν} (hE : IsCut eB (backBlocks a b) E)
    {r r' : KLRAlgebra (orientedDatum (k := k) Γ) ν} {A B : MvPolynomial Λ k → MvPolynomial Λ k}
    (hr : Acts Γ r eB e' A) (hr' : Acts Γ r' eB e' B)
    (hAB : ∀ f, IsSplitSymmetric y x b a f → A f = B f) : r * E = r' * E := by
  refine mul_eq_mul_of_acts (backBlocks a b) hr hr' hE.idem_mul
    (fun p hp hp' => ⟨col_eq_of_back x y a b hN hx hy hB hp hp', hE.kill p hp⟩)
    fun f hf => hAB f (isSplitSymmetric_of_kill_back x y a b hN hb hB hf)

/-- Equal operators on block symmetric polynomials give equal elements after a cut. -/
theorem eq_of_weight (hW : IsWeightWord eW x y a b) {e' : Naming ν col}
    {E : KLRAlgebra (orientedDatum (k := k) Γ) ν} (hE : IsCut eW (weightBlocks a b) E)
    {r r' : KLRAlgebra (orientedDatum (k := k) Γ) ν} {A B : MvPolynomial Λ k → MvPolynomial Λ k}
    (hr : Acts Γ r eW e' A) (hr' : Acts Γ r' eW e' B)
    (hAB : ∀ f, IsBlockSymmetric x y a b f → A f = B f) : r * E = r' * E := by
  refine mul_eq_mul_of_acts (weightBlocks a b) hr hr' hE.idem_mul
    (fun p hp hp' => ⟨col_eq_of_weight x y a b hN hx hy hW hp hp', hE.kill p hp⟩)
    fun f hf => hAB f (isBlockSymmetric_of_kill x y a b hN hW hf)

omit hN hx hy [IsDomain k] in
/-- The leading kernel is one. -/
theorem kernel_eq_one {A : Type*} [CommRing A] {H : Polynomial A} (hH : H.Monic) {n : ℕ}
    (hn : H.natDegree = n + 1) : kernel H n = 1 := by
  ext j
  rw [coeff_kernel, Polynomial.coeff_one]
  split_ifs with hj
  · subst hj
    rw [show 0 + n + 1 = H.natDegree by omega]
    exact hH.coeff_natDegree
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

include hcd hone hnone

/-- **The `sl₂` relation for `0 < b ≤ a`.**  The column of the crossing and the dotted caps on
`E F` has a two-sided inverse, whose last component is the cup without dots. -/
theorem exists_inverse_of_le (hxy : IsBlockPair x y a b) (hS : IsSplitWord eS x y a b)
    (hB : IsBackWord eB x y a b) (hW : IsWeightWord eW x y a b) (hb : 0 < b) (hab : b ≤ a) :
    ∃ (ψ : KLRAlgebra (orientedDatum (k := k) Γ) ν)
      (φ : ℕ → KLRAlgebra (orientedDatum (k := k) Γ) ν),
      (∀ n, n + 1 = a - b → φ n = ((-1 : k) ^ b) • tauWord _ (leftWord 0 b)) ∧
      ∀ (E₁ E₂ E₀ : KLRAlgebra (orientedDatum (k := k) Γ) ν),
        IsCut eS (splitBlocks a b) E₁ → IsCut eB (backBlocks a b) E₂ →
        IsCut eW (weightBlocks a b) E₀ →
        IsCut eS (splitBlocks a b) (ψ * E₂) ∧
        (∀ n, IsCut eS (splitBlocks a b) (φ n * E₀)) ∧
        crossElt Γ ν a b * ψ * E₂ = E₂ ∧
        (∀ m < a - b, capElt Γ eS.seq ⟨0, by omega⟩ a b m * ψ * E₂ = 0) ∧
        (∀ n < a - b, crossElt Γ ν a b * φ n * E₀ = 0) ∧
        (∀ m < a - b, ∀ n < a - b, capElt Γ eS.seq ⟨0, by omega⟩ a b m * φ n * E₀ =
          if m = n then E₀ else 0) ∧
        (ψ * crossElt Γ ν a b +
          ∑ n ∈ Finset.range (a - b), φ n * capElt Γ eS.seq ⟨0, by omega⟩ a b n) * E₁ = E₁ := by
  classical
  have ha : 0 < a := by omega
  have hcup : ∀ n, ∃ r : KLRAlgebra (orientedDatum (k := k) Γ) ν,
      Acts Γ r eW eS (fun f => (-1) ^ b * squareCup x y a b n f) ∧
      (n + 1 = a - b → r = ((-1 : k) ^ b) • tauWord _ (leftWord 0 b)) := by
    intro n
    have h0 := acts_leftWord (k := k) c d x y a b hcd hnone hN hx hy hS hW ha
    by_cases hn : n + 1 = a - b
    · refine ⟨_, (h0.smul ((-1 : k) ^ b)).congr fun f => ?_, fun _ => rfl⟩
      have hF := monic_blockPoly (k := k) x a
      have hG := monic_blockPoly (k := k) y b
      have hdeg : (blockPoly (k := k) y b).degree ≤ (blockPoly (k := k) x a).degree := by
        rw [Polynomial.degree_eq_natDegree hF.ne_zero, Polynomial.degree_eq_natDegree hG.ne_zero,
          natDegree_blockPoly, natDegree_blockPoly]
        exact_mod_cast hab
      rw [squareCup, kernel_eq_one ?_ ?_, Polynomial.eval_one, one_mul, smul_eq_C_mul]
      · simp
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_divByMonic_of_monic hG hdeg]
        exact hF
      · rw [Polynomial.natDegree_divByMonic _ hG, natDegree_blockPoly, natDegree_blockPoly, hn]
    · obtain ⟨g, hg⟩ := exists_acts_mul (Γ := Γ) (k := k) eS
        ((-1) ^ b * (kernel (blockPoly x a /ₘ blockPoly y b) n).eval (X (x 0)))
      exact ⟨_, (h0.mul hg).congr fun f => by simp [squareCup, mul_assoc],
        fun h => absurd h hn⟩
  choose φ hφ hφtop using hcup
  refine ⟨backElt Γ ν a b, φ, hφtop, fun E₁ E₂ E₀ hE₁ hE₂ hE₀ => ?_⟩
  have hσ := acts_crossElt (k := k) c d x y a b hcd hone hnone hN hx hy hS hB ha hb
  have hψ := acts_backElt (k := k) c d x y a b hcd hone hnone hN hx hy hS hB ha hb
  have hπ := fun n => acts_capElt (k := k) c d x y a b hcd hone hN hx hy hS hW ha n
  refine ⟨isCut_mul _ _ hψ hE₂ (fun p => col_eq_of_back x y a b hN hx hy hB)
      (fun p => col_eq_of_split x y a b hN hx hy hS) fun f hf p hp hp' =>
        kill_of_isSplitSymmetric x y a b hN hS (isSplitSymmetric_squareBack hxy ha hb
          (isSplitSymmetric_of_kill_back x y a b hN hb hB hf)) hp hp',
    fun n => isCut_mul _ _ (hφ n) hE₀ (fun p => col_eq_of_weight x y a b hN hx hy hW)
      (fun p => col_eq_of_split x y a b hN hx hy hS) fun f hf p hp hp' =>
        kill_of_isSplitSymmetric x y a b hN hS ((isSplitSymmetric_squareCup hxy ha n
          (isBlockSymmetric_of_kill x y a b hN hW hf)).sign_mul b) hp hp',
    ?_, fun m hm => ?_, fun n hn => ?_, fun m hm n hn => ?_, ?_⟩
  · rw [eq_of_back c d x y a b hN hx hy hb hB hE₂ (hψ.mul hσ) (acts_idem eB)
      fun f hf => squareCross_squareBack hxy hb hab hf, hE₂.idem_mul]
  · rw [eq_of_back c d x y a b hN hx hy hb hB hE₂ (hψ.mul (hπ m)) (acts_zero eB eW)
      fun f hf => squareCap_squareBack hxy hb (by omega) hf, zero_mul]
  · rw [eq_of_weight c d x y a b hN hx hy hW hE₀ ((hφ n).mul hσ) (acts_zero eW eB)
      (fun f hf => by rw [squareCross_sign_mul, squareCross_squareCup hxy hb (by omega) hf,
        mul_zero]), zero_mul]
  · have hsign : ∀ f, squareCap x y a b m ((-1) ^ b * squareCup x y a b n f) =
        (-1) ^ b * squareCap x y a b m (squareCup x y a b n f) := fun f => by
      rw [show ((-1 : MvPolynomial Λ k) ^ b) = C ((-1) ^ b) by simp, ← smul_eq_C_mul,
        ← smul_eq_C_mul, squareCap, squareCap, mul_smul_comm, map_smul]
    split_ifs with hmn
    · rw [eq_of_weight c d x y a b hN hx hy hW hE₀ ((hφ n).mul (hπ m)) (acts_idem eW)
        (fun f hf => by rw [hsign, squareCap_squareCup hxy (by omega) (by omega) hf, if_pos hmn,
          ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]; rfl), hE₀.idem_mul]
    · rw [eq_of_weight c d x y a b hN hx hy hW hE₀ ((hφ n).mul (hπ m)) (acts_zero eW eW)
        (fun f hf => by rw [hsign, squareCap_squareCup hxy (by omega) (by omega) hf, if_neg hmn,
          mul_zero, mul_zero]), zero_mul]
  · rw [eq_of_split c d x y a b hN hx hy ha hS hE₁
      ((hσ.mul hψ).add (Acts.sum _ fun n _ => (hπ n).mul (hφ n))) (acts_idem eS)
      fun f hf => squareBack_squareCross_add_sum hxy hb hab hf, hE₁.idem_mul]

omit hnone in
/-- The components of the inverse into the weight: the dual caps, the last one a product of
crossings. -/
theorem exists_counit (hB : IsBackWord eB x y a b) (hW : IsWeightWord eW x y a b) (hb : 0 < b)
    (hab : a ≤ b) :
    ∃ χ : ℕ → KLRAlgebra (orientedDatum (k := k) Γ) ν,
      (∀ n, Acts Γ (χ n) eB eW fun f => (-1) ^ (b - 1) * squareCounit x y a b n f) ∧
      ∀ n, n + 1 = b - a → χ n = ((-1 : k) ^ (b - 1)) •
        (tauWord _ (leftWord 0 (b - 1)) * tauWord _ (leftWord (b - 1) a)) := by
  classical
  suffices hcap : ∀ n, ∃ r : KLRAlgebra (orientedDatum (k := k) Γ) ν,
      Acts Γ r eB eW (fun f => (-1) ^ (b - 1) * squareCounit x y a b n f) ∧
      (n + 1 = b - a → r = ((-1 : k) ^ (b - 1)) •
        (tauWord _ (leftWord 0 (b - 1)) * tauWord _ (leftWord (b - 1) a))) by
    choose χ hχ hχtop using hcap
    exact ⟨χ, hχ, hχtop⟩
  intro n
  have h0 := acts_counitWord (k := k) c d x y a b hcd hone hN hx hy hB hW hb
  by_cases hn : n + 1 = b - a
  · refine ⟨_, (h0.smul ((-1 : k) ^ (b - 1))).congr fun f => ?_, fun _ => rfl⟩
    have hF := monic_blockPoly (k := k) x a
    have hG := monic_blockPoly (k := k) y b
    have hdeg : (blockPoly (k := k) x a).degree ≤ (blockPoly (k := k) y b).degree := by
      rw [Polynomial.degree_eq_natDegree hF.ne_zero, Polynomial.degree_eq_natDegree hG.ne_zero,
        natDegree_blockPoly, natDegree_blockPoly]
      exact_mod_cast hab
    rw [squareCounit, kernel_eq_one ?_ ?_, Polynomial.eval_one, mul_one, smul_eq_C_mul]
    · simp
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_divByMonic_of_monic hF hdeg]
      exact hG
    · rw [Polynomial.natDegree_divByMonic _ hF, natDegree_blockPoly, natDegree_blockPoly, hn]
  · obtain ⟨g, hg⟩ := exists_acts_mul (Γ := Γ) (k := k) eB
      ((kernel (blockPoly y b /ₘ blockPoly x a) n).eval (X (y 0)))
    refine ⟨_, ((hg.mul h0).smul ((-1 : k) ^ (b - 1))).congr fun f => ?_,
      fun h => absurd h hn⟩
    rw [smul_eq_C_mul, squareCounit, mul_assoc (∏ i ∈ Finset.range a, _)]
    simp

/-- **The `sl₂` relation for `0 < a ≤ b`.**  The row of the crossing and the dotted cups into
`F E` has a two-sided inverse, whose last component is the cap without dots. -/
theorem exists_inverse_of_ge (hxy : IsBlockPair x y a b) (hS : IsSplitWord eS x y a b)
    (hB : IsBackWord eB x y a b) (hW : IsWeightWord eW x y a b) (ha : 0 < a) (hab : a ≤ b) :
    ∃ (ψ : KLRAlgebra (orientedDatum (k := k) Γ) ν)
      (χ : ℕ → KLRAlgebra (orientedDatum (k := k) Γ) ν),
      (∀ n, n + 1 = b - a → χ n = ((-1 : k) ^ (b - 1)) •
        (tauWord _ (leftWord 0 (b - 1)) * tauWord _ (leftWord (b - 1) a))) ∧
      ∀ (E₁ E₂ E₀ : KLRAlgebra (orientedDatum (k := k) Γ) ν),
        IsCut eS (splitBlocks a b) E₁ → IsCut eB (backBlocks a b) E₂ →
        IsCut eW (weightBlocks a b) E₀ →
        IsCut eS (splitBlocks a b) (ψ * E₂) ∧
        (∀ n, IsCut eW (weightBlocks a b) (χ n * E₂)) ∧
        ψ * crossElt Γ ν a b * E₁ = E₁ ∧
        (∀ n < b - a, χ n * crossElt Γ ν a b * E₁ = 0) ∧
        (∀ m < b - a, ψ * unitElt Γ eB.seq ⟨a + b - 1, by omega⟩ a b m * E₀ = 0) ∧
        (∀ m < b - a, ∀ n < b - a, χ n * unitElt Γ eB.seq ⟨a + b - 1, by omega⟩ a b m * E₀ =
          if m = n then E₀ else 0) ∧
        (crossElt Γ ν a b * ψ + ∑ n ∈ Finset.range (b - a),
          unitElt Γ eB.seq ⟨a + b - 1, by omega⟩ a b n * χ n) * E₂ = E₂ := by
  classical
  have hb : 0 < b := by omega
  obtain ⟨χ, hχ, hχtop⟩ := exists_counit (k := k) c d x y a b hcd hone hN hx hy hB hW hb hab
  refine ⟨backElt Γ ν a b, χ, hχtop, fun E₁ E₂ E₀ hE₁ hE₂ hE₀ => ?_⟩
  have hσ := acts_crossElt (k := k) c d x y a b hcd hone hnone hN hx hy hS hB ha hb
  have hψ := acts_backElt (k := k) c d x y a b hcd hone hnone hN hx hy hS hB ha hb
  have hη := fun n => acts_unitElt (k := k) c d x y a b hcd hnone hN hx hy hB hW hb n
  refine ⟨isCut_mul _ _ hψ hE₂ (fun p => col_eq_of_back x y a b hN hx hy hB)
      (fun p => col_eq_of_split x y a b hN hx hy hS) fun f hf p hp hp' =>
        kill_of_isSplitSymmetric x y a b hN hS (isSplitSymmetric_squareBack hxy ha hb
          (isSplitSymmetric_of_kill_back x y a b hN hb hB hf)) hp hp',
    fun n => isCut_mul _ _ (hχ n) hE₂ (fun p => col_eq_of_back x y a b hN hx hy hB)
      (fun p => col_eq_of_weight x y a b hN hx hy hW) fun f hf p hp hp' =>
        kill_of_isBlockSymmetric x y a b hN hW ((isBlockSymmetric_squareCounit hxy hb n
          (isSplitSymmetric_of_kill_back x y a b hN hb hB hf)).sign_mul (b - 1)) hp hp',
    ?_, fun n hn => ?_, fun m hm => ?_, fun m hm n hn => ?_, ?_⟩
  · rw [eq_of_split c d x y a b hN hx hy ha hS hE₁ (hσ.mul hψ) (acts_idem eS)
      fun f hf => squareBack_squareCross hxy ha hab hf, hE₁.idem_mul]
  · rw [eq_of_split c d x y a b hN hx hy ha hS hE₁ (hσ.mul (hχ n)) (acts_zero eS eW)
      (fun f hf => by rw [squareCounit_squareCross hxy ha (by omega) hf, mul_zero]), zero_mul]
  · rw [eq_of_weight c d x y a b hN hx hy hW hE₀ ((hη m).mul hψ) (acts_zero eW eS)
      fun f hf => squareBack_squareUnit hxy ha (by omega) hf, zero_mul]
  · split_ifs with hmn
    · rw [eq_of_weight c d x y a b hN hx hy hW hE₀ ((hη m).mul (hχ n)) (acts_idem eW)
        (fun f hf => by rw [squareCounit_squareUnit hxy (by omega) (by omega) hf, if_pos hmn,
          ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]; rfl), hE₀.idem_mul]
    · rw [eq_of_weight c d x y a b hN hx hy hW hE₀ ((hη m).mul (hχ n)) (acts_zero eW eW)
        (fun f hf => by rw [squareCounit_squareUnit hxy (by omega) (by omega) hf, if_neg hmn,
          mul_zero, mul_zero]), zero_mul]
  · rw [eq_of_back c d x y a b hN hx hy hb hB hE₂
      ((hψ.mul hσ).add (Acts.sum _ fun n _ => (hχ n).mul (hη n))) (acts_idem eB)
      (fun f hf => by
        refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun n _ => ?_))
          (squareCross_squareBack_add_sum hxy ha hab hf)
        show squareUnit y n ((-1) ^ (b - 1) * squareCounit x y a b n f) = _
        rw [squareUnit, squareUnit, mul_left_comm]), hE₂.idem_mul]

end Cuts

end FoamCat.Strands
