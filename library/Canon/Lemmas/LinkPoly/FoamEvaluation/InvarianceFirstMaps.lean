/-
The natural maps at a curl and their identities.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstBlocks

/-!
# The maps at a curl

A map of state spaces of webs with integral lattices is given by a matrix between the colourings.
So the dual bases of the colour matrices of a curl are identities of maps built from putting in
a circle, taking it out and the two steps at the curl.  These maps commute with the steps at the
other crossings and shift the degrees by known amounts, so the combinations do too.

* `GlFoam.CurlMaps`: the four maps over all outer choices.
* `GlFoam.CurlMaps.sum_cup_capComb`, `GlFoam.CurlMaps.sum_up_cup_quadCapComb`,
  `GlFoam.CurlMaps.quadCapComb_up_cup` and the same the other way round: the identities.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

variable {N : ℕ}

section Shifted

variable {O : Type} {X Y Z : O → PlaneWeb}
  {stepX : ∀ o o', StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o')}
  {stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o')}
  {stepZ : ∀ o o', StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o')}

open Classical in
/-- The four maps at a curl over all outer choices: `X` are the webs without the circle, `Y` those
of the smoothed and `Z` those of the thick curl. -/
structure CurlMaps (N : ℕ) {O : Type} {X Y Z : O → PlaneWeb}
    (stepX : ∀ o o', StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o'))
    (stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o'))
    (stepZ : ∀ o o', StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o')) where
  /-- The matrices. -/
  entries : ∀ o, CurlEntries N {γ // γ ∈ (X o).colourings N} {γ // γ ∈ (Y o).colourings N}
    {γ // γ ∈ (Z o).colourings N}
  /-- Putting in a circle with dots. -/
  cup : ℕ → ∀ o, StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o)
  /-- Taking it out. -/
  cap : ℕ → ∀ o, StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o)
  /-- The step to the thick curl. -/
  up : ∀ o, StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o)
  /-- The step back. -/
  down : ∀ o, StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o)
  /-- The matrix of putting in. -/
  block_cup : ∀ j o, HasColourBlock (cup j o) ((entries o).cup j)
  /-- The matrix of taking out. -/
  block_cap : ∀ j o, HasColourBlock (cap j o) ((entries o).cap j)
  /-- The matrix of the step. -/
  block_up : ∀ o, HasColourBlock (up o) (entries o).up
  /-- The matrix of the step back. -/
  block_down : ∀ o, HasColourBlock (down o) (entries o).down
  /-- Putting in is natural. -/
  shift_cup : ∀ j : ℕ, IsShiftedFamily stepX stepY (2 * (j : ℤ) - ((N : ℤ) - 1)) (cup j)
  /-- So is taking out. -/
  shift_cap : ∀ j : ℕ, IsShiftedFamily stepY stepX (2 * (j : ℤ) - ((N : ℤ) - 1)) (cap j)
  /-- So is the step. -/
  shift_up : IsShiftedFamily stepY stepZ 1 up
  /-- So is the step back. -/
  shift_down : IsShiftedFamily stepZ stepY 1 down

namespace CurlMaps

variable (m : CurlMaps N stepX stepY stepZ)

/-- A coefficient of `∏ⱼ (T - xⱼ)` as a symmetric polynomial. -/
noncomputable def rootSym (N k : ℕ) : SymPoly N ℤ :=
  ⟨Vinyl.rootCoeff (Fin N) ℤ k, Vinyl.isSymmetric_rootCoeff k⟩

/-- The coefficient of `T ^ k` is homogeneous of degree `N - k`. -/
theorem isHomogeneous_rootSym (N k : ℕ) : (rootSym N k).1.IsHomogeneous (N - k) := by
  simpa [rootSym] using Vinyl.isHomogeneous_rootCoeff (σ := Fin N) (R := ℤ) k

/-- The sign of the circle. -/
noncomputable def circle (o : O) : StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o) :=
  (m.cap (N - 1) o).comp (m.cup 0 o)

/-- The sign through the thick curl. -/
noncomputable def thick (o : O) : StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o) :=
  (m.cap (N - 2) o).comp ((m.down o).comp ((m.up o).comp (m.cup 0 o)))

/-- A dot on the strand. -/
noncomputable def dot (o : O) : Module.End (SymPoly N ℤ) (StateSpace N ℤ (X o)) :=
  (-rootSym N (N - 1)) • LinearMap.id -
    ((m.cap (N - 1) o).comp ((m.down o).comp ((m.up o).comp (m.cup 0 o)))).comp (m.thick o)

/-- Taking out the combination dual to `i` dots. -/
noncomputable def capComb (i : ℕ) (o : O) :
    StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o) :=
  ∑ k ∈ Finset.Icc (i + 1) N, rootSym N k • m.cap (k - (i + 1)) o

/-- Putting in the combination dual to `i` dots. -/
noncomputable def cupComb (i : ℕ) (o : O) :
    StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o) :=
  ∑ k ∈ Finset.Icc (i + 1) N, rootSym N k • m.cup (k - (i + 1)) o

/-- Stepping back and taking out the combination dual to `i` dots. -/
noncomputable def quadCapComb (i : ℕ) (o : O) :
    StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o) :=
  ∑ p ∈ Finset.Icc (i + 1) (N - 1), ∑ k ∈ Finset.Icc (p + 1) N,
    rootSym N k • (m.dot o ^ (k - (p + 1))).comp ((m.cap (p - (i + 1)) o).comp (m.down o))

/-- Putting in the combination dual to `i` dots and stepping. -/
noncomputable def quadCupComb (i : ℕ) (o : O) :
    StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o) :=
  ∑ p ∈ Finset.Icc (i + 1) (N - 1), ∑ k ∈ Finset.Icc (p + 1) N,
    rootSym N k • ((m.up o).comp (m.cup (p - (i + 1)) o)).comp (m.dot o ^ (k - (p + 1)))

open Classical in
/-- The colour block of the sign of the circle is its matrix operation. -/
theorem block_circle (o : O) : HasColourBlock (m.circle o) (m.entries o).circleOp :=
  (m.block_cup 0 o).comp (m.block_cap _ o)

open Classical in
/-- The colour block of the sign through the thick curl is its matrix operation. -/
theorem block_thick (o : O) : HasColourBlock (m.thick o) (m.entries o).thickOp := by
  have h := (((m.block_cup 0 o).comp (m.block_up o)).comp (m.block_down o)).comp
    (m.block_cap (N - 2) o)
  simpa only [thick, LinearMap.comp_assoc, CurlEntries.thickOp] using h

open Classical in
/-- The colour block of the dot on the strand is its matrix. -/
theorem block_dot (o : O) : HasColourBlock (m.dot o) (m.entries o).dot := by
  have h := (m.block_thick o).comp
    ((((m.block_cup 0 o).comp (m.block_up o)).comp (m.block_down o)).comp (m.block_cap (N - 1) o))
  have h' := ((HasColourBlock.id (Γ := X o)).smul (-rootSym N (N - 1))).sub h
  simpa only [dot, LinearMap.comp_assoc, CurlEntries.dot, rootSym, NegMemClass.coe_neg, map_neg,
    nodalCoeff] using h'

open Classical in
/-- The colour block of taking out a dual combination is that combination of matrices. -/
theorem block_capComb (i : ℕ) (o : O) :
    HasColourBlock (m.capComb i o) ((m.entries o).capComb i) :=
  HasColourBlock.sum _ fun k _ => (m.block_cap _ o).smul (rootSym N k)

open Classical in
/-- The colour block of putting in a dual combination is that combination of matrices. -/
theorem block_cupComb (i : ℕ) (o : O) :
    HasColourBlock (m.cupComb i o) ((m.entries o).cupComb i) :=
  HasColourBlock.sum _ fun k _ => (m.block_cup _ o).smul (rootSym N k)

open Classical in
/-- The colour block of stepping back and taking out a combination is the matrix combination. -/
theorem block_quadCapComb (i : ℕ) (o : O) :
    HasColourBlock (m.quadCapComb i o) ((m.entries o).quadComb i) :=
  HasColourBlock.sum _ fun _ _ => HasColourBlock.sum _ fun k _ =>
    (((m.block_down o).comp (m.block_cap _ o)).comp ((m.block_dot o).pow _)).smul (rootSym N k)

open Classical in
/-- The colour block of putting in a combination and stepping is the matrix combination. -/
theorem block_quadCupComb (i : ℕ) (o : O) :
    HasColourBlock (m.quadCupComb i o) ((m.entries o).quadCupComb i) :=
  HasColourBlock.sum _ fun _ _ => HasColourBlock.sum _ fun k _ =>
    (((m.block_dot o).pow _).comp ((m.block_cup _ o).comp (m.block_up o))).smul (rootSym N k)

/-- **Below the top a circle vanishes.** -/
theorem cap_cup_eq_zero {j k : ℕ} (h : j + k + 1 < N) (o : O)
    (x : StateSpace N ℤ (X o)) : m.cap k o (m.cup j o x) = 0 := by
  classical
  have e := (m.block_cup j o).comp (m.block_cap k o)
  rw [(m.entries o).cup_mul_cap_of_lt h] at e
  exact LinearMap.congr_fun (e.unique HasColourBlock.zero) x

/-- The sign squares to one. -/
theorem circle_circle (hN : 1 ≤ N) (o : O) (x : StateSpace N ℤ (X o)) :
    m.circle o (m.circle o x) = x := by
  classical
  have e := (m.block_circle o).comp (m.block_circle o)
  rw [(m.entries o).circleOp_mul_self hN] at e
  exact LinearMap.congr_fun (e.unique HasColourBlock.id) x

/-- **The identity of the smoothed curl through circles.** -/
theorem sum_cup_capComb (hN : 1 ≤ N) (o : O) (y : StateSpace N ℤ (Y o)) :
    ∑ i ∈ Finset.range N, m.cup i o (m.circle o (m.capComb i o y)) = y := by
  classical
  have e := HasColourBlock.sum (Finset.range N) fun i _ =>
    ((m.block_capComb i o).comp (m.block_circle o)).comp (m.block_cup i o)
  rw [(m.entries o).sum_capComb_mul_cup hN] at e
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun (e.unique HasColourBlock.id) y

/-- The same, the other way round. -/
theorem sum_cupComb_cap (hN : 1 ≤ N) (o : O) (y : StateSpace N ℤ (Y o)) :
    ∑ i ∈ Finset.range N, m.cupComb i o (m.circle o (m.cap i o y)) = y := by
  classical
  have e := HasColourBlock.sum (Finset.range N) fun i _ =>
    ((m.block_cap i o).comp (m.block_circle o)).comp (m.block_cupComb i o)
  rw [(m.entries o).sum_cap_mul_cupComb hN] at e
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun (e.unique HasColourBlock.id) y

/-- **The identity of the thick curl through circles.** -/
theorem sum_up_cup_quadCapComb (hN : 2 ≤ N) (o : O) (z : StateSpace N ℤ (Z o)) :
    ∑ i ∈ Finset.range (N - 1), m.up o (m.cup i o (m.thick o (m.quadCapComb i o z))) = z := by
  classical
  have e := HasColourBlock.sum (Finset.range (N - 1)) fun i _ =>
    ((m.block_quadCapComb i o).comp (m.block_thick o)).comp
      ((m.block_cup i o).comp (m.block_up o))
  rw [(m.entries o).sum_quadComb_mul_cup_up hN] at e
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun (e.unique HasColourBlock.id) z

/-- The same, the other way round. -/
theorem sum_quadCupComb_cap_down (hN : 2 ≤ N) (o : O) (z : StateSpace N ℤ (Z o)) :
    ∑ i ∈ Finset.range (N - 1), m.quadCupComb i o (m.thick o (m.cap i o (m.down o z))) = z := by
  classical
  have e := HasColourBlock.sum (Finset.range (N - 1)) fun i _ =>
    ((m.block_down o).comp (m.block_cap i o)).comp
      ((m.block_thick o).comp (m.block_quadCupComb i o))
  rw [(m.entries o).sum_down_cap_mul_quadCupComb hN] at e
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun (e.unique HasColourBlock.id) z

/-- **The duality.** -/
theorem quadCapComb_up_cup (hN : 2 ≤ N) {k i : ℕ} (hk : k < N - 1) (o : O)
    (x : StateSpace N ℤ (X o)) :
    m.thick o (m.quadCapComb i o (m.up o (m.cup k o x))) = if i = k then x else 0 := by
  classical
  have e := ((m.block_cup k o).comp (m.block_up o)).comp
    ((m.block_quadCapComb i o).comp (m.block_thick o))
  rw [(m.entries o).cup_up_mul_quadComb hN hk] at e
  split_ifs at e ⊢ with h
  · exact LinearMap.congr_fun (e.unique HasColourBlock.id) x
  · exact LinearMap.congr_fun (e.unique HasColourBlock.zero) x

/-- The duality, the other way round. -/
theorem cap_down_quadCupComb (hN : 2 ≤ N) {k i : ℕ} (hk : k < N - 1) (o : O)
    (x : StateSpace N ℤ (X o)) :
    m.cap k o (m.down o (m.quadCupComb i o (m.thick o x))) = if i = k then x else 0 := by
  classical
  have e := ((m.block_thick o).comp (m.block_quadCupComb i o)).comp
    ((m.block_down o).comp (m.block_cap k o))
  rw [(m.entries o).quadCupComb_mul_down_cap hN hk] at e
  split_ifs at e ⊢ with h
  · exact LinearMap.congr_fun (e.unique HasColourBlock.id) x
  · exact LinearMap.congr_fun (e.unique HasColourBlock.zero) x

/-- The combination dual to `N - 1` dots takes out without a dot. -/
theorem capComb_top (hN : 1 ≤ N) (o : O) : m.capComb (N - 1) o = m.cap 0 o := by
  rw [capComb, show N - 1 + 1 = N by omega, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    show rootSym N N = 1 from Subtype.ext (by simp [rootSym, Vinyl.rootCoeff]), one_smul]

/-- The combination dual to `N - 1` dots puts in without a dot. -/
theorem cupComb_top (hN : 1 ≤ N) (o : O) : m.cupComb (N - 1) o = m.cup 0 o := by
  rw [cupComb, show N - 1 + 1 = N by omega, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    show rootSym N N = 1 from Subtype.ext (by simp [rootSym, Vinyl.rootCoeff]), one_smul]

/-- The sign of the circle is natural and keeps degrees. -/
theorem shift_circle (hN : 1 ≤ N) : IsShiftedFamily stepX stepX 0 m.circle :=
  ((m.shift_cup 0).comp (m.shift_cap (N - 1))).cast (by push_cast [Nat.cast_sub hN]; ring)

/-- The sign through the thick curl is natural and keeps degrees. -/
theorem shift_thick (hN : 2 ≤ N) : IsShiftedFamily stepX stepX 0 m.thick :=
  ((((m.shift_cup 0).comp m.shift_up).comp m.shift_down).comp (m.shift_cap (N - 2))).cast
    (by push_cast [Nat.cast_sub hN]; ring)

/-- The dot is natural and raises degrees by two. -/
theorem shift_dot (hN : 2 ≤ N) : IsShiftedFamily stepX stepX 2 m.dot := by
  have h₁ := ((IsShiftedFamily.id (stepX := stepX)).smul
    (show (-rootSym N (N - 1)).1.IsHomogeneous (N - (N - 1)) from
      (isHomogeneous_rootSym N (N - 1)).neg)).cast
    (show (0 : ℤ) + 2 * ((N - (N - 1) : ℕ) : ℤ) = 2 by omega)
  exact h₁.sub (((m.shift_thick hN).comp ((((m.shift_cup 0).comp m.shift_up).comp
    m.shift_down).comp (m.shift_cap (N - 1)))).cast (by
      push_cast [Nat.cast_sub (show 1 ≤ N by omega)]
      ring))

/-- Stepping back and taking out a combination is natural, of degree `N - 2 - 2 i`. -/
theorem shift_quadCapComb (hN : 2 ≤ N) (i : ℕ) :
    IsShiftedFamily stepZ stepX ((N : ℤ) - 2 - 2 * i) (m.quadCapComb i) :=
  IsShiftedFamily.sum _ fun p hp => IsShiftedFamily.sum _ fun k hk =>
    (((m.shift_down.comp (m.shift_cap _)).comp ((m.shift_dot hN).pow _)).smul
      (isHomogeneous_rootSym N k)).cast (by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hp
      obtain ⟨h₃, h₄⟩ := Finset.mem_Icc.1 hk
      push_cast [Nat.cast_sub h₁, Nat.cast_sub h₃, Nat.cast_sub h₄]
      ring)

/-- Putting in a combination and stepping is natural, of degree `N - 2 - 2 i`. -/
theorem shift_quadCupComb (hN : 2 ≤ N) (i : ℕ) :
    IsShiftedFamily stepX stepZ ((N : ℤ) - 2 - 2 * i) (m.quadCupComb i) :=
  IsShiftedFamily.sum _ fun p hp => IsShiftedFamily.sum _ fun k hk =>
    (((((m.shift_dot hN).pow _)).comp ((m.shift_cup _).comp m.shift_up)).smul
      (isHomogeneous_rootSym N k)).cast (by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hp
      obtain ⟨h₃, h₄⟩ := Finset.mem_Icc.1 hk
      push_cast [Nat.cast_sub h₁, Nat.cast_sub h₃, Nat.cast_sub h₄]
      ring)

end CurlMaps

end Shifted

end GlFoam
