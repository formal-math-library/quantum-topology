import Canon.Lemmas.FusionTheory.WalkerWang.LoopExchange
import Canon.Lemmas.FusionTheory.WalkerWang.VisitLabels

/-!
# The local identities of the strings at one vertex

The plaquette operators are projections and commute as soon as the visits satisfy identities at
one vertex at a time: two strings on one visit fuse, the matrix of a visit is unitary and is the
identity for the vacuum string, and two strings of different loops may be exchanged.

## Main definitions

* `FusionTheory.IsBondGauge`: the change of a pair of junctions into a channel and one junction.
* `FusionTheory.FusesAtVisits`, `FusionTheory.IsUnitaryAtVisits`,
  `FusionTheory.IsTrivialForVacuum`.
* `FusionTheory.IsExchangeGauge`, `FusionTheory.ExchangesAtEqualDarts`,
  `FusionTheory.ExchangesAtOppositeDarts`.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {T : FusionTheory M} (B : T.Braiding) (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} (L : Γ.PlaquetteSystem P)

variable (T) in
/-- A pair of junctions against a channel and one junction, for the second and first string `s`,
`t`, the sense of the loop on the edge and its sheet. -/
abbrev BondGauge : Type u :=
  ∀ s t : M, Bool → Bool → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
    (Σ u, T.V t s u) × (Σ a b c, T.V a b c) → ℂ

/-- The vacuum component of a bond gauge: it bends a junction of the string `s` to one of the
dual string. -/
noncomputable def BondGauge.bend (A : T.BondGauge) (s : M) (o h : Bool) (j k : Σ a b c, T.V a b c) :
    ℂ :=
  A s (T.dual s) o h (j, k) (⟨T.one, T.cupRev s⟩, T.unitJunction (junctionNew o j))

/-- A bond gauge keeps the labels and is unitary on them; its vacuum component is unitary up to
the positive weights `w`. -/
structure IsBondGauge (A : T.BondGauge) (w : M → Bool → Bool → (Σ a b c, T.V a b c) → ℝ) :
    Prop where
  /-- The junctions of a non-zero entry have the string labels and share their labels. -/
  labels : ∀ {s t o h j k i l}, A s t o h (j, k) (i, l) ≠ 0 →
    j.1 = s ∧ k.1 = t ∧ l.1 = i.1 ∧ junctionOld o j = junctionNew o k ∧
      junctionNew o l = junctionNew o j ∧ junctionOld o l = junctionOld o k
  /-- The columns are orthonormal. -/
  orthonormal : ∀ s t o h (il il' : (Σ u, T.V t s u) × (Σ a b c, T.V a b c)),
    il.2.1 = il.1.1 → il'.2.1 = il'.1.1 →
      ∑ jk, A s t o h jk il * star (A s t o h jk il') = if il = il' then 1 else 0
  /-- The weights of the bending do not vanish. -/
  weight_pos : ∀ s o h (j : Σ a b c, T.V a b c), j.1 = s → 0 < w s o h j
  /-- The rows of the bending are orthogonal, of square norm `w`. -/
  bend_mul_star : ∀ s o h (j j' : Σ a b c, T.V a b c), j.1 = s → j'.1 = s →
    ∑ k, A.bend s o h j k * star (A.bend s o h j' k) = if j = j' then (w s o h j : ℂ) else 0
  /-- The columns of the bending are orthonormal for the inverse weights. -/
  star_bend_mul : ∀ s o h (l l' : Σ a b c, T.V a b c), l.1 = T.dual s → l'.1 = T.dual s →
    ∑ j, star (A.bend s o h j l) * A.bend s o h j l' / (w s o h j : ℂ) =
      if l = l' then 1 else 0

/-- Two strings on one visit, the second `s` and the first `t`, are a sum over their channels of
one string. -/
def FusesAtVisits (A : T.BondGauge) : Prop :=
  ∀ (p : P), ∀ x ∈ L.loop p, x.2.1 = false → ∀ s t, ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x (y', k') (y, k) =
      ∑ i : Σ u, T.V t s u, ∑ l', ∑ l,
        star (A s t (exitAlong Γ b L x) (L.exitPoint x).2.2.1 (j', k') (i, l')) *
          A s t (entryAlong Γ b L x) x.2.2.1 (j, k) (i, l) *
          T.visitMatrix B Γ b L i.1 x (y'', l') (y, l)

/-- The columns of the matrix of a visit at the pairs of a state and a junction that fit are
orthonormal. -/
def IsUnitaryAtVisits : Prop :=
  ∀ (p : P), ∀ x ∈ L.loop p, x.2.1 = false → ∀ s, ∀ y j y₀ j₀ : Σ a b c, T.V a b c,
    j.1 = s → stateLabel Γ b.1 y x.1 = junctionOld (entryAlong Γ b L x) j →
      ∑ Y, star (T.visitMatrix B Γ b L s x Y (y, j)) * T.visitMatrix B Γ b L s x Y (y₀, j₀) =
        if y = y₀ ∧ j = j₀ then 1 else 0

/-- The vacuum string changes nothing. -/
def IsTrivialForVacuum : Prop :=
  ∀ (p : P), ∀ x ∈ L.loop p, x.2.1 = false → ∀ y' y l' l : Σ a b c, T.V a b c,
    T.visitMatrix B Γ b L T.one x (y', l') (y, l) =
      if y' = y ∧ l = T.unitJunction (stateLabel Γ b.1 y x.1) ∧
          l' = T.unitJunction (stateLabel Γ b.1 y (L.exitPoint x).1) then 1 else 0

variable {Γ}

/-- An exchange of the junctions `y`, the one of the string `t` outside, on an edge with the sense
`o` of the loop of the string `s`, into a pair with the junction of `s` outside: it keeps the
labels and is unitary on them. -/
structure IsExchangeGauge (o : Bool) (s t : M)
    (Y : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) : Prop where
  /-- The junctions of a non-zero entry have the string labels and share their middle label. -/
  labels : ∀ {k j j' k'}, Y (k, j) (j', k') ≠ 0 →
    k.1 = t ∧ j.1 = s ∧ junctionOld o k = junctionNew o j ∧
      j'.1 = s ∧ k'.1 = t ∧ junctionOld o j' = junctionNew o k'
  /-- The rows at pairs with the labels are orthonormal. -/
  orthonormal : ∀ k j k₀ j₀, k.1 = t → j.1 = s → junctionOld o k = junctionNew o j →
    ∑ z, Y (k, j) z * star (Y (k₀, j₀) z) = if (k, j) = (k₀, j₀) then 1 else 0

variable (Γ) in
/-- A family of exchanges on edges at the slots of the darts: itself where the loop of `p` comes
in, conjugate where it goes out. -/
noncomputable def exchangeDart (p : P)
    (Y : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ) (d : D)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  open scoped Classical in
  if ∃ x ∈ L.loop p, x.2.1 = false ∧ x.1 = d then Y (Γ.edge d) y z else star (Y (Γ.edge d) y z)

/-- Strings `s` on `p` and `t` on `q` exchange at the common vertices where no dart is an entry of
one loop and an exit of the other. -/
def ExchangesAtEqualDarts (p q : P) (s t : M) : Prop :=
  ∃ Y : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ,
    (∀ x ∈ L.loop p, x.2.1 = false → ∀ x' ∈ L.loop q, x'.2.1 = false → x'.1 = x.1 →
      IsExchangeGauge (entryAlong Γ b L x) s t (Y (Γ.edge x.1))) ∧
    ∀ x ∈ L.loop p, x.2.1 = false → ∀ x' ∈ L.loop q, x'.2.1 = false →
      Γ.vert x'.1 = Γ.vert x.1 → (L.exitPoint x').1 ≠ x.1 → (L.exitPoint x).1 ≠ x'.1 →
      ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
        ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
            T.visitMatrix B Γ b L t x' (y', k') (y, k) =
          ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
            (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
              T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
            exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q) (exchangeDart Γ L p Y) x x'
              j₁' j₁ k₁' k₁ j' j k' k

/-- A string `s` on `p` and a string `u` on `q`, the latter read backwards, exchange at the common
vertices where a dart is an entry of one loop and an exit of the other. Read backwards a visit
runs from its exit to its entry, and its matrix is the adjoint. -/
def ExchangesAtOppositeDarts (p q : P) (s u : M) : Prop :=
  ∃ Y : E → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ,
    (∀ x ∈ L.loop p, x.2.1 = false → ∀ x' ∈ L.loop q, x'.2.1 = false → x'.1 = Γ.flip x.1 →
      IsExchangeGauge (entryAlong Γ b L x) s u (Y (Γ.edge x.1))) ∧
    ∀ x ∈ L.loop p, x.2.1 = false → ∀ x' ∈ L.loop q, x'.2.1 = false →
      Γ.vert x'.1 = Γ.vert x.1 → ((L.exitPoint x').1 = x.1 ∨ (L.exitPoint x).1 = x'.1) →
      ∀ y'' y j' j r' r : Σ a b c, T.V a b c,
        ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
            star (T.visitMatrix B Γ b L u x' (y, r') (y', r)) =
          ∑ r₁', ∑ r₁, ∑ j₁', ∑ j₁,
            (∑ y', star (T.visitMatrix B Γ b L u x' (y', r₁') (y'', r₁)) *
              T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
            exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q) (exchangeDart Γ L p Y) x x'
              j₁' j₁ r₁' r₁ j' j r' r

end FusionTheory
