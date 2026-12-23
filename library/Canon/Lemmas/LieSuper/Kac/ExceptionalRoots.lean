/-
The simple roots of the root sets of G(3) and F(4).
-/
import Canon.Lemmas.LieSuper.Kac.ChevalleyOfRoots

/-!
# The simple roots of the root sets of `G(3)` and `F(4)`

The root sets of the types `G(3)` and `F(4)` (`LieSuperalgebraB.SuperRootDatum.IsTypeG` and
`IsTypeF`, brought to the form used here in `Canon.Lemmas.LieSuper.Kac.ExceptionalBase`) consist
of integer combinations of three vectors `d`, `x`, `y`, respectively of four vectors `w`, `e₁`,
`e₂`, `e₃`.  This file lists these combinations in an arbitrary vector space with a symmetric
bilinear form, and gives simple roots with what
`LieSuperalgebraB.IsCartanSubspace.exists_cartanDatum_of_isReached_of_eq_smul` asks of them:
their parities, the matrix of their pairings, which is a multiple of the Gram matrix `gramG`,
respectively `gramF`, and the fact that every root or its opposite is reached from the simple
roots by adding simple roots.  No Lie superalgebra occurs.

For `G(3)` the even roots are `±2d` and the twelve roots `±x`, `±y`, `±(x - y)`, `±(x + y)`,
`±(2x - y)`, `±(2y - x)` of a root system `G₂` with short roots `x`, `y` at an angle of sixty
degrees; the odd roots are `±d` and `±d ± u` for the short roots `u`.  For `F(4)` the vector `w`
stands for `(d + e₁ + e₂ + e₃) / 2`: the even roots are `±d = ±(2w - e₁ - e₂ - e₃)`, `±e_i` and
`±e_i ± e_j`, and the odd roots are `±(w - s)` for the eight sums `s` of some of the `e_i`.

## Main definitions

* `LieSuperalgebraB.ExceptionalRoots.gThreeEven`, `LieSuperalgebraB.ExceptionalRoots.gThreeOdd`,
  `LieSuperalgebraB.ExceptionalRoots.fFourEven`, `LieSuperalgebraB.ExceptionalRoots.fFourOdd`:
  the lists of the integer coefficients of the even and the odd roots.

## Main results

* `LieSuperalgebraB.exists_isReached_gramG`, `LieSuperalgebraB.exists_isReached_gramF`: the
  simple roots of the root sets of `G(3)` and `F(4)`, with their parities, their Gram matrix and
  reachability.
-/

namespace LieSuperalgebraB

namespace ExceptionalRoots

variable {V : Type*} [AddCommGroup V]

/-! ### The root set of `G(3)` -/

section GThree

/-- The combination `c₁ d + c₂ x + c₃ y` of three vectors with integer coefficients, as an
additive map of the coefficients. -/
def triple (d x y : V) : ℤ × ℤ × ℤ →+ V :=
  AddMonoidHom.mk' (fun c => c.1 • d + c.2.1 • x + c.2.2 • y) fun c c' => by
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel

/-- The value of the combination. -/
theorem triple_apply (d x y : V) (c : ℤ × ℤ × ℤ) :
    triple d x y c = c.1 • d + c.2.1 • x + c.2.2 • y :=
  rfl

/-- The coefficients in `d`, `x`, `y` of the fourteen even roots of `G(3)`: `±2d` and the
twelve roots `±x`, `±y`, `±(x - y)`, `±(x + y)`, `±(2x - y)`, `±(2y - x)` of `G₂`. -/
def gThreeEven : List (ℤ × ℤ × ℤ) :=
  [(2, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, -1), (0, 1, 1), (0, 2, -1), (0, -1, 2), (-2, 0, 0),
    (0, -1, 0), (0, 0, -1), (0, -1, 1), (0, -1, -1), (0, -2, 1), (0, 1, -2)]

/-- The coefficients in `d`, `x`, `y` of the fourteen odd roots of `G(3)`: `±d`, `±d ± x`,
`±d ± y` and `±d ± (x - y)`. -/
def gThreeOdd : List (ℤ × ℤ × ℤ) :=
  [(1, 0, 0), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (1, 1, -1), (1, -1, 1), (-1, 0, 0),
    (-1, -1, 0), (-1, 1, 0), (-1, 0, -1), (-1, 0, 1), (-1, -1, 1), (-1, 1, -1)]

/-- The coefficients in `d`, `x`, `y` of the simple roots `d + x`, `-y`, `2y - x` of `G(3)`:
with `ε₁ = x`, `ε₂ = -y`, `ε₃ = y - x` and `δ = d` these are `δ + ε₁`, `ε₂`, `ε₃ - ε₂`. -/
def gThreeSimple : Fin 3 → ℤ × ℤ × ℤ :=
  ![(1, 1, 0), (0, 0, -1), (0, -1, 2)]

/-- The height `4c₁ - 3c₂ - c₃` of a triple of coefficients, which is `1` on the simple roots
of `G(3)`. -/
def gThreeHeight : ℤ × ℤ × ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun c => 4 * c.1 - 3 * c.2.1 - c.2.2) fun c c' => by
    simp only [Prod.fst_add, Prod.snd_add]
    ring

/-- Every root of `G(3)` or its opposite is reached from the simple roots, in coefficients. -/
theorem isReached_gThree (c : ℤ × ℤ × ℤ) (hc : c ∈ gThreeEven ++ gThreeOdd) :
    IsReached {c | c ∈ gThreeEven ++ gThreeOdd} gThreeSimple c ∨
      IsReached {c | c ∈ gThreeEven ++ gThreeOdd} gThreeSimple (-c) := by
  have hstep : ∀ c ∈ gThreeEven ++ gThreeOdd, 0 < gThreeHeight c → (∃ i, c = gThreeSimple i) ∨
      ∃ i, c - gThreeSimple i ∈ gThreeEven ++ gThreeOdd ∧
        0 < gThreeHeight (c - gThreeSimple i) := by
    decide
  have hne : ∀ c ∈ gThreeEven ++ gThreeOdd, gThreeHeight c ≠ 0 := by decide
  have hneg : ∀ c ∈ gThreeEven ++ gThreeOdd, -c ∈ gThreeEven ++ gThreeOdd := by decide
  exact IsReached.or_neg_of_height (List.finite_toSet _) gThreeHeight (by decide) hstep hne
    hneg hc

end GThree

/-! ### The root set of `F(4)` -/

section FFour

/-- The combination `c₀ w + c₁ e₁ + c₂ e₂ + c₃ e₃` of four vectors with integer coefficients,
as an additive map of the coefficients. -/
def quadruple (w e₁ e₂ e₃ : V) : ℤ × ℤ × ℤ × ℤ →+ V :=
  AddMonoidHom.mk' (fun c => c.1 • w + c.2.1 • e₁ + c.2.2.1 • e₂ + c.2.2.2 • e₃)
    fun c c' => by
      simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
      abel

/-- The value of the combination. -/
theorem quadruple_apply (w e₁ e₂ e₃ : V) (c : ℤ × ℤ × ℤ × ℤ) :
    quadruple w e₁ e₂ e₃ c = c.1 • w + c.2.1 • e₁ + c.2.2.1 • e₂ + c.2.2.2 • e₃ :=
  rfl

/-- The coefficients in `w`, `e₁`, `e₂`, `e₃` of the twenty even roots of `F(4)`:
`±(2w - e₁ - e₂ - e₃)`, `±e_i` and `±e_i ± e_j` for `i < j`. -/
def fFourEven : List (ℤ × ℤ × ℤ × ℤ) :=
  [(2, -1, -1, -1), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 1, 1, 0), (0, 1, -1, 0),
    (0, 1, 0, 1), (0, 1, 0, -1), (0, 0, 1, 1), (0, 0, 1, -1), (-2, 1, 1, 1), (0, -1, 0, 0),
    (0, 0, -1, 0), (0, 0, 0, -1), (0, -1, -1, 0), (0, -1, 1, 0), (0, -1, 0, -1), (0, -1, 0, 1),
    (0, 0, -1, -1), (0, 0, -1, 1)]

/-- The coefficients in `w`, `e₁`, `e₂`, `e₃` of the sixteen odd roots of `F(4)`: `±(w - s)`
for the eight sums `s` of some of `e₁`, `e₂`, `e₃`. -/
def fFourOdd : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 0, 0, 0), (1, -1, 0, 0), (1, 0, -1, 0), (1, 0, 0, -1), (1, -1, -1, 0), (1, -1, 0, -1),
    (1, 0, -1, -1), (1, -1, -1, -1), (-1, 0, 0, 0), (-1, 1, 0, 0), (-1, 0, 1, 0), (-1, 0, 0, 1),
    (-1, 1, 1, 0), (-1, 1, 0, 1), (-1, 0, 1, 1), (-1, 1, 1, 1)]

/-- The coefficients in `w`, `e₁`, `e₂`, `e₃` of the simple roots `w`, `-e₁`, `e₁ - e₂`,
`e₂ - e₃` of `F(4)`, where `w` stands for `(δ + e₁ + e₂ + e₃) / 2`. -/
def fFourSimple : Fin 4 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 0, 0, 0), (0, -1, 0, 0), (0, 1, -1, 0), (0, 0, 1, -1)]

/-- The height `c₀ - c₁ - 2c₂ - 3c₃` of a quadruple of coefficients, which is `1` on the simple
roots of `F(4)`. -/
def fFourHeight : ℤ × ℤ × ℤ × ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun c => c.1 - c.2.1 - 2 * c.2.2.1 - 3 * c.2.2.2) fun c c' => by
    simp only [Prod.fst_add, Prod.snd_add]
    ring

/-- Every root of `F(4)` or its opposite is reached from the simple roots, in coefficients. -/
theorem isReached_fFour (c : ℤ × ℤ × ℤ × ℤ) (hc : c ∈ fFourEven ++ fFourOdd) :
    IsReached {c | c ∈ fFourEven ++ fFourOdd} fFourSimple c ∨
      IsReached {c | c ∈ fFourEven ++ fFourOdd} fFourSimple (-c) := by
  have hstep : ∀ c ∈ fFourEven ++ fFourOdd, 0 < fFourHeight c → (∃ i, c = fFourSimple i) ∨
      ∃ i, c - fFourSimple i ∈ fFourEven ++ fFourOdd ∧
        0 < fFourHeight (c - fFourSimple i) := by
    decide
  have hne : ∀ c ∈ fFourEven ++ fFourOdd, fFourHeight c ≠ 0 := by decide
  have hneg : ∀ c ∈ fFourEven ++ fFourOdd, -c ∈ fFourEven ++ fFourOdd := by decide
  exact IsReached.or_neg_of_height (List.finite_toSet _) fFourHeight (by decide) hstep hne
    hneg hc

end FFour

end ExceptionalRoots

open ExceptionalRoots

variable {V : Type*} [AddCommGroup V] {K : Type*} [Field K] [Module K V]

/-- **The simple roots of the root set of `G(3)`.** Let `F` be a symmetric bilinear form and
`d`, `x`, `y` vectors with `(d, d) = 2s`, `(x, x) = (y, y) = -2s`, `(x, y) = -s` and `d`
orthogonal to `x` and `y`.  Let the even roots `D 0` be the combinations of `d`, `x`, `y` with
the coefficients `gThreeEven` and the odd roots `D 1` those with the coefficients `gThreeOdd`.
Then there are three roots (the proof takes `d + x`, `-y`, `2y - x`) that have the parities of
the simple roots of `G(3)`, whose matrix of pairings is `s` times the Gram matrix `gramG`, and
from which every root or its opposite is reached by adding them one after the other, all the
partial sums being roots. -/
theorem exists_isReached_gramG (F : LinearMap.BilinForm K V) (s : K) (d x y : V)
    (hF : ∀ u v, F u v = F v u) (hdd : F d d = 2 * s) (hdx : F d x = 0) (hdy : F d y = 0)
    (hxx : F x x = -2 * s) (hyy : F y y = -2 * s) (hxy : F x y = -s) (D : ZMod 2 → Set V)
    (h0 : ∀ v, v ∈ D 0 ↔ ∃ c ∈ gThreeEven, v = triple d x y c)
    (h1 : ∀ v, v ∈ D 1 ↔ ∃ c ∈ gThreeOdd, v = triple d x y c) :
    ∃ α : Fin 3 → V, (∀ i, α i ∈ D (parityAt 3 0 i)) ∧
      (∀ i j, F (α i) (α j) = s * gramG K i j) ∧
      ∀ β ∈ D 0 ∪ D 1, IsReached (D 0 ∪ D 1) α β ∨ IsReached (D 0 ∪ D 1) α (-β) := by
  have hform : ∀ c c' : ℤ × ℤ × ℤ, F (triple d x y c) (triple d x y c') =
      c.1 * c'.1 * F d d + (c.1 * c'.2.1 + c.2.1 * c'.1) * F d x +
      (c.1 * c'.2.2 + c.2.2 * c'.1) * F d y + c.2.1 * c'.2.1 * F x x +
      (c.2.1 * c'.2.2 + c.2.2 * c'.2.1) * F x y + c.2.2 * c'.2.2 * F y y := by
    intro c c'
    simp only [triple_apply, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      zsmul_eq_mul]
    rw [hF x d, hF y d, hF y x]
    ring
  have hmem : ∀ c ∈ {c | c ∈ gThreeEven ++ gThreeOdd}, triple d x y c ∈ D 0 ∪ D 1 := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact Or.inl ((h0 _).2 ⟨c, hc, rfl⟩)
    · exact Or.inr ((h1 _).2 ⟨c, hc, rfl⟩)
  refine ⟨fun i => triple d x y (gThreeSimple i), fun i => ?_, fun i j => ?_, fun β hβ => ?_⟩
  · fin_cases i
    · exact (h1 _).2 ⟨_, by decide, rfl⟩
    · exact (h0 _).2 ⟨_, by decide, rfl⟩
    · exact (h0 _).2 ⟨_, by decide, rfl⟩
  · rw [hform, hdd, hdx, hdy, hxx, hyy, hxy]
    fin_cases i <;> fin_cases j <;> simp [gThreeSimple, gramG] <;> ring
  · have hc : ∃ c ∈ gThreeEven ++ gThreeOdd, β = triple d x y c := by
      rcases hβ with hβ | hβ
      · obtain ⟨c, hc, rfl⟩ := (h0 β).1 hβ
        exact ⟨c, List.mem_append_left _ hc, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := (h1 β).1 hβ
        exact ⟨c, List.mem_append_right _ hc, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hc
    rcases isReached_gThree c hc with h | h
    · exact Or.inl (h.map (triple d x y) hmem)
    · refine Or.inr ?_
      rw [← map_neg]
      exact h.map (triple d x y) hmem

/-- **The simple roots of the root set of `F(4)`.** Let `F` be a symmetric bilinear form,
`e₁`, `e₂`, `e₃` orthogonal vectors of length `2s`, `d` a vector orthogonal to them of length
`-6s` and `w` a vector with `2w = d + e₁ + e₂ + e₃`.  Let the even roots `D 0` be the
combinations of `w`, `e₁`, `e₂`, `e₃` with the coefficients `fFourEven` and the odd roots `D 1`
those with the coefficients `fFourOdd`.  Then there are four roots (the proof takes `w`, `-e₁`,
`e₁ - e₂`, `e₂ - e₃`) that have the parities of the simple roots of `F(4)`, whose matrix of
pairings is `s` times the matrix `gramF`, and from which every root or its opposite is reached
by adding them one after the other, all the partial sums being roots. -/
theorem exists_isReached_gramF [CharZero K] (F : LinearMap.BilinForm K V) (s : K)
    (w d e₁ e₂ e₃ : V) (hF : ∀ u v, F u v = F v u) (hw : 2 • w = d + e₁ + e₂ + e₃)
    (hdd : F d d = -6 * s) (hd₁ : F d e₁ = 0) (hd₂ : F d e₂ = 0) (hd₃ : F d e₃ = 0)
    (h₁₁ : F e₁ e₁ = 2 * s) (h₂₂ : F e₂ e₂ = 2 * s) (h₃₃ : F e₃ e₃ = 2 * s) (h₁₂ : F e₁ e₂ = 0)
    (h₁₃ : F e₁ e₃ = 0) (h₂₃ : F e₂ e₃ = 0) (D : ZMod 2 → Set V)
    (h0 : ∀ v, v ∈ D 0 ↔ ∃ c ∈ fFourEven, v = quadruple w e₁ e₂ e₃ c)
    (h1 : ∀ v, v ∈ D 1 ↔ ∃ c ∈ fFourOdd, v = quadruple w e₁ e₂ e₃ c) :
    ∃ α : Fin 4 → V, (∀ i, α i ∈ D (parityAt 4 0 i)) ∧
      (∀ i j, F (α i) (α j) = s * gramF K i j) ∧
      ∀ β ∈ D 0 ∪ D 1, IsReached (D 0 ∪ D 1) α β ∨ IsReached (D 0 ∪ D 1) α (-β) := by
  have h2 : ∀ u, 2 * F w u = F d u + F e₁ u + F e₂ u + F e₃ u := fun u => by
    have h := congrArg (fun v => F v u) hw
    simp only [map_add, LinearMap.add_apply, two_nsmul] at h
    rw [← h]
    ring
  have k₁ := h2 e₁
  have k₂ := h2 e₂
  have k₃ := h2 e₃
  have kd := h2 d
  have kw := h2 w
  rw [hd₁, h₁₁, hF e₂ e₁, h₁₂, hF e₃ e₁, h₁₃] at k₁
  rw [hd₂, h₁₂, h₂₂, hF e₃ e₂, h₂₃] at k₂
  rw [hd₃, h₁₃, h₂₃, h₃₃] at k₃
  rw [hdd, hF e₁ d, hd₁, hF e₂ d, hd₂, hF e₃ d, hd₃] at kd
  rw [hF d w, hF e₁ w, hF e₂ w, hF e₃ w] at kw
  have hww : F w w = 0 := by
    linear_combination kw / 2 + kd / 4 + k₁ / 4 + k₂ / 4 + k₃ / 4
  have hw₁ : F w e₁ = s := by linear_combination k₁ / 2
  have hw₂ : F w e₂ = s := by linear_combination k₂ / 2
  have hw₃ : F w e₃ = s := by linear_combination k₃ / 2
  have hform : ∀ c c' : ℤ × ℤ × ℤ × ℤ,
      F (quadruple w e₁ e₂ e₃ c) (quadruple w e₁ e₂ e₃ c') =
      c.1 * c'.1 * F w w + (c.1 * c'.2.1 + c.2.1 * c'.1) * F w e₁ +
      (c.1 * c'.2.2.1 + c.2.2.1 * c'.1) * F w e₂ +
      (c.1 * c'.2.2.2 + c.2.2.2 * c'.1) * F w e₃ + c.2.1 * c'.2.1 * F e₁ e₁ +
      (c.2.1 * c'.2.2.1 + c.2.2.1 * c'.2.1) * F e₁ e₂ +
      (c.2.1 * c'.2.2.2 + c.2.2.2 * c'.2.1) * F e₁ e₃ + c.2.2.1 * c'.2.2.1 * F e₂ e₂ +
      (c.2.2.1 * c'.2.2.2 + c.2.2.2 * c'.2.2.1) * F e₂ e₃ + c.2.2.2 * c'.2.2.2 * F e₃ e₃ := by
    intro c c'
    simp only [quadruple_apply, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      zsmul_eq_mul]
    rw [hF e₁ w, hF e₂ w, hF e₃ w, hF e₂ e₁, hF e₃ e₁, hF e₃ e₂]
    ring
  have hmem : ∀ c ∈ {c | c ∈ fFourEven ++ fFourOdd}, quadruple w e₁ e₂ e₃ c ∈ D 0 ∪ D 1 := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact Or.inl ((h0 _).2 ⟨c, hc, rfl⟩)
    · exact Or.inr ((h1 _).2 ⟨c, hc, rfl⟩)
  refine ⟨fun i => quadruple w e₁ e₂ e₃ (fFourSimple i), fun i => ?_, fun i j => ?_,
    fun β hβ => ?_⟩
  · fin_cases i
    · exact (h1 _).2 ⟨_, by decide, rfl⟩
    · exact (h0 _).2 ⟨_, by decide, rfl⟩
    · exact (h0 _).2 ⟨_, by decide, rfl⟩
    · exact (h0 _).2 ⟨_, by decide, rfl⟩
  · rw [hform, hww, hw₁, hw₂, hw₃, h₁₁, h₂₂, h₃₃, h₁₂, h₁₃, h₂₃]
    fin_cases i <;> fin_cases j <;> simp [fFourSimple, gramF] <;> ring
  · have hc : ∃ c ∈ fFourEven ++ fFourOdd, β = quadruple w e₁ e₂ e₃ c := by
      rcases hβ with hβ | hβ
      · obtain ⟨c, hc, rfl⟩ := (h0 β).1 hβ
        exact ⟨c, List.mem_append_left _ hc, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := (h1 β).1 hβ
        exact ⟨c, List.mem_append_right _ hc, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hc
    rcases isReached_fFour c hc with h | h
    · exact Or.inl (h.map (quadruple w e₁ e₂ e₃) hmem)
    · refine Or.inr ?_
      rw [← map_neg]
      exact h.map (quadruple w e₁ e₂ e₃) hmem

end LieSuperalgebraB
