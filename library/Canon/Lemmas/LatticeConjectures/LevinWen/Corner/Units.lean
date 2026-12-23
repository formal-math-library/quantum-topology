import Canon.Lemmas.LatticeConjectures.Basic
import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Fusion

/-!
# Vacuum strings at a corner

A string of the vacuum label changes nothing: its corner moves are the identity on the states
with the labels of its junctions, turning a channel with the vacuum around is the identity, and
so the changes of variables that fuse a vacuum string with another string are the identity.

## Main results

* `LatticeConjectures.LevinWen.turnGauge_unitL`, `turnGauge_unitR`.
* `LatticeConjectures.LevinWen.leftGauge_unitL`, `leftGauge_unitR`, `rightGauge_unitL`,
  `rightGauge_unitR`.
* `LatticeConjectures.LevinWen.moveL_one`, `moveMid_one`, `moveR_one`.
-/

open Matrix

namespace LatticeConjectures.LevinWen

open FusionTheory

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-! ### The turn -/

/-- Turning around a channel of a string and a vacuum string laid first is the identity. -/
theorem turnGauge_unitL (s : M) (ν : T.V (T.dual T.one) (T.dual s) (T.dual s)) :
    turnGauge T s T.one s ν (T.unitL s) = 1 := by
  classical
  have key : ∀ {o : M} (_ : o = T.one) (q : T.V o T.one T.one) (ν : T.V o (T.dual s) (T.dual s)),
      ∑ n : T.V (T.dual s) s o, star (T.bendRight (T.cupRev s) o (T.dual s) ν n) *
        T.vacuumMove q (T.cupRev s) n (T.unitL s) = 1 := by
    intro o ho q ν
    subst ho
    obtain rfl := T.unitL_unique T.one q
    obtain rfl := T.unitR_unique (T.dual s) ν
    have := T.subsingleton_V_one (T.dual s) s
    rw [Fintype.sum_subsingleton _ (T.cupRev s)]
    simp only [FusionTheory.bendRight, FusionTheory.vacuumMove, of_apply]
    rw [← T.unitR_one, T.F_vacuum_left, if_pos rfl, T.unitR_one, T.F_vacuum_right, if_pos rfl,
      star_one, one_mul]
  have hd : (Real.sqrt (T.qdim s * T.qdim T.one / T.qdim s) : ℝ) = 1 := by
    rw [qdim_vacuum, mul_one, div_self (T.qdim_pos s).ne', Real.sqrt_one]
  rw [turnGauge, Matrix.smul_apply, hd, Complex.ofReal_one, one_smul, turnEntry, Matrix.mul_apply]
  exact key (dual_vacuum T) (T.cupRev T.one) ν

/-- Turning around a channel of a vacuum string laid last and a string is the identity. -/
theorem turnGauge_unitR (t : M) (ν : T.V (T.dual t) (T.dual T.one) (T.dual t)) :
    turnGauge T T.one t t ν (T.unitR t) = 1 := by
  classical
  have key : ∀ {o : M} (_ : o = T.one) (q : T.V o T.one T.one) (ν : T.V (T.dual t) o (T.dual t)),
      ∑ n : T.V (T.dual t) T.one (T.dual t), star (T.bendRight q (T.dual t) (T.dual t) ν n) *
        T.vacuumMove (T.cupRev t) (T.cupRev t) n (T.unitR t) = 1 := by
    intro o ho q ν
    subst ho
    obtain rfl := T.unitL_unique T.one q
    obtain rfl := T.unitL_unique (T.dual t) ν
    rw [Fintype.sum_eq_single (T.unitL (T.dual t)) fun n hn => absurd (T.unitL_unique _ n) hn]
    simp only [FusionTheory.bendRight, FusionTheory.vacuumMove, of_apply]
    rw [T.triangle, mul_one, T.F_vacuum_right, if_pos rfl, star_one]
  rw [turnGauge, Matrix.smul_apply, qdim_vacuum, one_mul, div_self (T.qdim_pos t).ne',
    Real.sqrt_one, Complex.ofReal_one, one_smul, turnEntry, Matrix.mul_apply]
  exact key (dual_vacuum T) (T.cupRev T.one) ν

/-! ### The changes of variables -/

/-- On the left of an edge a vacuum string laid first changes nothing. -/
theorem leftGauge_unitL {s a a'' : M} (φ χ : T.V s a a'') :
    leftGauge T φ (T.unitR a) (T.unitL s) χ = if χ = φ then 1 else 0 :=
  T.F_vacuum_middle s a a'' χ φ

/-- On the left of an edge a vacuum string laid last changes nothing. -/
theorem leftGauge_unitR {t a a' : M} (ψ χ : T.V t a a') :
    leftGauge T (T.unitR a') ψ (T.unitR t) χ = if χ = ψ then 1 else 0 :=
  T.F_vacuum_left t a a' χ ψ

/-- On the right of an edge a vacuum string laid first changes nothing. -/
theorem rightGauge_unitL {s a a'' : M} (χ' g : T.V a (T.dual s) a'')
    (χ : T.V a (T.dual T.one) a) :
    rightGauge T χ' χ (T.unitL s) g = if g = χ' then 1 else 0 := by
  classical
  have key : ∀ {o : M} (_ : o = T.one) (χ : T.V a o a) (ν : T.V o (T.dual s) (T.dual s)),
      T.F a o (T.dual s) a'' ⟨a, χ, χ'⟩ ⟨T.dual s, g, ν⟩ = if g = χ' then 1 else 0 := by
    intro o ho χ ν
    subst ho
    obtain rfl := T.unitL_unique a χ
    obtain rfl := T.unitR_unique (T.dual s) ν
    rw [T.F_vacuum_middle]
    exact if_congr eq_comm rfl rfl
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : T.V (T.dual T.one) (T.dual s) (T.dual s), ∀ ν, ν = ν₀ := by
    rw [dual_vacuum]
    exact ⟨T.unitR _, T.unitR_unique _⟩
  rw [rightGauge, Fintype.sum_eq_single ν₀ fun ν hν => absurd (hν₀ ν) hν, turnGauge_unitL, one_mul,
    rightTreeGauge, key (dual_vacuum T) χ ν₀]
  split_ifs <;> simp

/-- On the right of an edge a vacuum string laid last changes nothing. -/
theorem rightGauge_unitR {t a a'' : M} (χ g : T.V a (T.dual t) a'')
    (χ' : T.V a'' (T.dual T.one) a'') :
    rightGauge T χ' χ (T.unitR t) g = if g = χ then 1 else 0 := by
  classical
  have key : ∀ {o : M} (_ : o = T.one) (χ' : T.V a'' o a'') (ν : T.V (T.dual t) o (T.dual t)),
      T.F a (T.dual t) o a'' ⟨a'', χ, χ'⟩ ⟨T.dual t, g, ν⟩ = if g = χ then 1 else 0 := by
    intro o ho χ' ν
    subst ho
    obtain rfl := T.unitL_unique a'' χ'
    obtain rfl := T.unitL_unique (T.dual t) ν
    rw [T.F_vacuum_right]
    exact if_congr eq_comm rfl rfl
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : T.V (T.dual t) (T.dual T.one) (T.dual t), ∀ ν, ν = ν₀ := by
    rw [dual_vacuum]
    exact ⟨T.unitL _, T.unitL_unique _⟩
  rw [rightGauge, Fintype.sum_eq_single ν₀ fun ν hν => absurd (hν₀ ν) hν, turnGauge_unitR, one_mul,
    rightTreeGauge, key (dual_vacuum T) χ' ν₀]
  split_ifs <;> simp

/-! ### The moves -/

/-- A diagonal matrix is the sum of its diagonal entries. -/
private theorem diagonal_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n] (f : n → ℂ) :
    Matrix.diagonal f = ∑ y, Matrix.single y y (f y) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply]
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl, Fintype.sum_eq_single i] <;> simp +contextual
  · rw [if_neg h, Finset.sum_eq_zero fun y _ => if_neg fun hy => h (hy.1.symm.trans hy.2)]

/-- The ratio of equal vertex weights is one. -/
theorem vertexWeight_div_self (a b c : M) : T.vertexWeight a b c / T.vertexWeight a b c = 1 := by
  refine div_self ?_
  have := T.qdim_pos a
  have := T.qdim_pos b
  have := T.qdim_pos c
  unfold vertexWeight
  positivity

/-- A vacuum string at the corner between the first leg and the root changes nothing. -/
theorem moveL_one (a c : M) :
    T.moveL T.one (some ⟨a, a, T.unitR a⟩) (some ⟨c, c, T.unitR c⟩) =
      Matrix.diagonal fun x => if x.1 = a ∧ x.2.2.1 = c then 1 else 0 := by
  classical
  rw [diagonal_eq_sum_single]
  simp only [moveL, Fintype.sum_sigma]
  symm
  rw [Fintype.sum_eq_single a fun a' ha => by simp [ha]]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single c fun c' hc => by simp [hc]]
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  rw [Fintype.sum_eq_single x]
  · simp [vertexWeight_div_self, T.F_vacuum_left]
  · intro y hy
    simp [T.F_vacuum_left, hy]

/-- A vacuum string at the corner between the second leg and the root changes nothing. -/
theorem moveR_one (b c : M) (χb : T.V b (T.dual T.one) b) (χc : T.V c (T.dual T.one) c) :
    T.moveR T.one (some ⟨b, b, χb⟩) (some ⟨c, c, χc⟩) =
      Matrix.diagonal fun x => if x.2.1 = b ∧ x.2.2.1 = c then 1 else 0 := by
  classical
  have key : ∀ {o : M} (_ : o = T.one) (χb : T.V b o b) (χc : T.V c o c) (a : M)
      (x y : T.V a b c), T.F a b o c ⟨c, x, χc⟩ ⟨b, y, χb⟩ = if x = y then 1 else 0 := by
    intro o ho χb χc a x y
    subst ho
    obtain rfl := T.unitL_unique b χb
    obtain rfl := T.unitL_unique c χc
    exact T.F_vacuum_right a b c x y
  rw [diagonal_eq_sum_single]
  simp only [moveR, Fintype.sum_sigma]
  symm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single b fun b' hb => by simp [hb],
    Fintype.sum_eq_single c fun c' hc => by simp [hc]]
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  rw [Fintype.sum_eq_single x]
  · simp [vertexWeight_div_self, key (dual_vacuum T)]
  · intro y hy
    simp [key (dual_vacuum T), Ne.symm hy]

/-- A vacuum string at the corner between the two legs changes nothing. -/
theorem moveMid_one (a b : M) (χa : T.V a (T.dual T.one) a) :
    T.moveMid T.one (some ⟨a, a, χa⟩) (some ⟨b, b, T.unitR b⟩) =
      Matrix.diagonal fun x => if x.1 = a ∧ x.2.1 = b then 1 else 0 := by
  classical
  have key : ∀ {o : M} (_ : o = T.one) (q : T.V o T.one T.one) (χa : T.V a o a) (c : M)
      (x y : T.V a b c), ∑ χ : T.V o b b,
        T.F o T.one b b ⟨T.one, q, T.unitR b⟩ ⟨b, χ, T.unitR b⟩ *
          star (T.F a o b c ⟨a, χa, y⟩ ⟨b, x, χ⟩) = if y = x then 1 else 0 := by
    intro o ho q χa c x y
    subst ho
    obtain rfl := T.unitL_unique T.one q
    obtain rfl := T.unitL_unique a χa
    rw [Fintype.sum_eq_single (T.unitR b) fun χ hχ => absurd (T.unitR_unique b χ) hχ,
      T.F_vacuum_middle, if_pos rfl, one_mul, T.F_vacuum_middle]
    split_ifs <;> simp
  rw [diagonal_eq_sum_single]
  simp only [moveMid, Fintype.sum_sigma]
  symm
  rw [Fintype.sum_eq_single a fun a' ha => by simp [ha],
    Fintype.sum_eq_single b fun b' hb => by simp [hb]]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
  symm
  rw [Fintype.sum_eq_single x]
  · rw [key (dual_vacuum T) (T.cupRev T.one) χa c x x]
    simp [vertexWeight_div_self, qdim_vacuum]
  · intro y hy
    rw [key (dual_vacuum T) (T.cupRev T.one) χa c x y]
    simp [hy]

end LatticeConjectures.LevinWen
