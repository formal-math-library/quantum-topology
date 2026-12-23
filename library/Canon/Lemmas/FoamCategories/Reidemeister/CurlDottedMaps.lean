/-
The dotted cup and cap at a curl.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstFamily

/-!
# The dotted cup and cap at a curl

The chain maps of a first Reidemeister move put a circle in, or take it out, decorated by the
polynomial that vanishes where the dots on the strand and on the circle differ: over symmetric
polynomials this is `∑ₘ cₘ ∑_{a + b = m - 1} X^a Y^b`, with `cₘ` the coefficients of
`∏ⱼ (T - xⱼ)`, which is `∑_{a + b = N - 1} X^a Y^b` at `x₁ = … = x_N = 0`.

* `FoamCat.CurlMaps.dottedCup`, `FoamCat.CurlMaps.dottedCap`: these maps.
* `FoamCat.CurlMaps.up_dottedCup`, `FoamCat.CurlMaps.dottedCap_down`: they commute with the
  differential of a curl.
* `FoamCat.CurlMaps.exists_homotopy_up`, `FoamCat.CurlMaps.exists_homotopy_down`: with the plain
  cup and cap they give the two splittings of a curl.
* `FoamCat.CurlEntries.dottedCup_eq`, `FoamCat.CurlEntries.dottedCap_eq`: on colourings they are
  the plain cup and cap followed, or preceded, by one decoration of the identity.
-/

open GlFoam LinkPoly.FoamEvaluation

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace CurlEntries

variable {N : ℕ} {G C₀ C₁ : Type*} [Fintype G] [Fintype C₀] [Fintype C₁] [DecidableEq G]
  [DecidableEq C₀] [DecidableEq C₁] (T : GlFoam.CurlEntries N G C₀ C₁)

/-- The coefficient of the `i`-th power of the dot on the circle, as a function of the dot on the
strand. -/
noncomputable def strandCoeff (i : ℕ) : Matrix G G (RatFun (Fin N) ℤ) :=
  ∑ m ∈ Finset.Icc (i + 1) N, nodalCoeff N m • T.dot ^ (m - (i + 1))

/-- The value of the decoration of a curl on a colouring of the smoothed curl. -/
noncomputable def decoration (z : C₀) : RatFun (Fin N) ℤ :=
  let p := T.join.symm z
  if p.2 = T.strand p.1 then ∏ j ∈ Finset.univ.erase p.2, diagonal ℤ p.2 j else 0

/-- The coefficients are those of the nodal polynomial of the variables other than that of the
strand. -/
theorem strandCoeff_eq (hN : 2 ≤ N) (i : ℕ) :
    strandCoeff T i = Matrix.diagonal fun g =>
      (Lagrange.nodal (Finset.univ.erase (T.strand g)) (varFun (N := N))).coeff i := by
  ext g g'
  rw [strandCoeff, T.dot_eq hN]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_pow, Matrix.diagonal_apply,
    Pi.pow_apply, smul_eq_mul]
  by_cases h : g = g'
  · subst h
    simp only [if_true]
    rw [coeff_nodal_erase (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_nodal_univ (Finset.mem_Icc.1 hm).2]
    exact mul_comm _ _
  · simp [h]

/-- **The dotted cup is the cup followed by the decoration.** -/
theorem dottedCup_eq (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range N, strandCoeff T i * T.cup i =
      T.cup 0 * Matrix.diagonal (decoration T) := by
  ext g z
  obtain ⟨⟨g', a⟩, rfl⟩ := T.join.surjective z
  simp only [Matrix.sum_apply, strandCoeff_eq T hN, Matrix.diagonal_mul, Matrix.mul_diagonal,
    T.cup_join, decoration, Equiv.symm_apply_apply, pow_zero, one_mul]
  by_cases hg : g' = g
  · subst hg
    simp only [if_true]
    have h := sum_coeff_nodal_erase_mul_pow (Finset.mem_univ (T.strand g')) (Finset.mem_univ a)
    rw [Finset.card_univ, Fintype.card_fin] at h
    calc _ = T.cupWeight g' a * ∑ i ∈ Finset.range N,
          (Lagrange.nodal (Finset.univ.erase (T.strand g')) varFun).coeff i * varFun a ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [h]
          by_cases ha : a = T.strand g'
          · subst ha; simp
          · simp [ha, Ne.symm ha]
  · simp [hg]

/-- **The dotted cap is the decoration followed by the cap.** -/
theorem dottedCap_eq (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range N, T.cap i * strandCoeff T i =
      Matrix.diagonal (decoration T) * T.cap 0 := by
  have h := congrArg Matrix.transpose (dottedCup_eq T.transpose hN)
  have hc : ∀ i, strandCoeff T.transpose i = strandCoeff T i := fun i => by
    rw [strandCoeff_eq _ hN, strandCoeff_eq _ hN]
    rfl
  simp only [hc, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.diagonal_transpose] at h
  have hd : decoration T.transpose = decoration T := rfl
  rw [hd] at h
  simpa [GlFoam.CurlEntries.transpose, strandCoeff_eq T hN, Matrix.diagonal_transpose] using h

/-- The dotted cup is killed by the step to the thick curl. -/
theorem dottedCup_mul_up (hN : 2 ≤ N) :
    (∑ i ∈ Finset.range N, strandCoeff T i * T.cup i) * T.up = 0 := by
  ext g z
  obtain ⟨q, rfl⟩ := T.thick.surjective z
  rw [dottedCup_eq T hN, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  obtain ⟨p, rfl⟩ := T.join.surjective w
  rw [T.up_join]
  split_ifs with hq
  · subst hq
    simp [decoration, q.2]
  · rw [mul_zero]

/-- The step back from the thick curl is killed by the dotted cap. -/
theorem down_mul_dottedCap (hN : 2 ≤ N) :
    T.down * ∑ i ∈ Finset.range N, T.cap i * strandCoeff T i = 0 := by
  ext z g
  obtain ⟨q, rfl⟩ := T.thick.surjective z
  rw [dottedCap_eq T hN, ← Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  obtain ⟨p, rfl⟩ := T.join.surjective w
  rw [T.down_join]
  split_ifs with hq
  · subst hq
    simp [decoration, q.2]
  · simp

end CurlEntries

namespace CurlMaps

variable {N : ℕ} {O : Type} {X Y Z : O → PlaneWeb}
  {stepX : ∀ o o', StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o')}
  {stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o')}
  {stepZ : ∀ o o', StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o')}
  (m : GlFoam.CurlMaps N stepX stepY stepZ)

/-- The coefficient of the `i`-th power of the dot on the circle, a polynomial in the dot on the
strand. -/
noncomputable def strandCoeff (i : ℕ) (o : O) :
    Module.End (SymPoly N ℤ) (StateSpace N ℤ (X o)) :=
  ∑ k ∈ Finset.Icc (i + 1) N, GlFoam.CurlMaps.rootSym N k • m.dot o ^ (k - (i + 1))

/-- **The dotted cup**: a circle put in with the decoration of a curl. -/
noncomputable def dottedCup (o : O) :
    StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o) :=
  ∑ i ∈ Finset.range N, (m.cup i o).comp (strandCoeff m i o)

/-- **The dotted cap**: a circle taken out with the decoration of a curl. -/
noncomputable def dottedCap (o : O) :
    StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o) :=
  ∑ i ∈ Finset.range N, (strandCoeff m i o).comp (m.cap i o)

open Classical in
/-- The colour block of a coefficient. -/
theorem block_strandCoeff (i : ℕ) (o : O) :
    HasColourBlock (strandCoeff m i o) (CurlEntries.strandCoeff (m.entries o) i) :=
  HasColourBlock.sum _ fun k _ => ((m.block_dot o).pow _).smul (GlFoam.CurlMaps.rootSym N k)

open Classical in
/-- The colour block of the dotted cup. -/
theorem block_dottedCup (o : O) : HasColourBlock (dottedCup m o)
    (∑ i ∈ Finset.range N,
      CurlEntries.strandCoeff (m.entries o) i * (m.entries o).cup i) :=
  HasColourBlock.sum _ fun i _ => (block_strandCoeff m i o).comp (m.block_cup i o)

open Classical in
/-- The colour block of the dotted cap. -/
theorem block_dottedCap (o : O) : HasColourBlock (dottedCap m o)
    (∑ i ∈ Finset.range N,
      (m.entries o).cap i * CurlEntries.strandCoeff (m.entries o) i) :=
  HasColourBlock.sum _ fun i _ => (m.block_cap i o).comp (block_strandCoeff m i o)

/-- **The dotted cup is a cycle**: the step to the thick curl kills it. -/
theorem up_dottedCup (hN : 2 ≤ N) (o : O) (x : StateSpace N ℤ (X o)) :
    m.up o (dottedCup m o x) = 0 := by
  classical
  have e := (block_dottedCup m o).comp (m.block_up o)
  rw [CurlEntries.dottedCup_mul_up _ hN] at e
  exact LinearMap.congr_fun (e.unique HasColourBlock.zero) x

/-- **The dotted cap kills boundaries**: it vanishes on the step back from the thick curl. -/
theorem dottedCap_down (hN : 2 ≤ N) (o : O) (z : StateSpace N ℤ (Z o)) :
    dottedCap m o (m.down o z) = 0 := by
  classical
  have e := (m.block_down o).comp (block_dottedCap m o)
  rw [CurlEntries.down_mul_dottedCap _ hN] at e
  exact LinearMap.congr_fun (e.unique HasColourBlock.zero) z

/-- The top coefficient is one. -/
theorem strandCoeff_top (hN : 1 ≤ N) (o : O) : strandCoeff m (N - 1) o = 1 := by
  rw [strandCoeff, show N - 1 + 1 = N by omega, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, pow_zero, show GlFoam.CurlMaps.rootSym N N = 1 from
      Subtype.ext (by simp [GlFoam.CurlMaps.rootSym, Vinyl.rootCoeff]), one_smul]

/-- **Cap after dotted cup** is the sign of the circle. -/
theorem cap_dottedCup (hN : 1 ≤ N) (o : O) (x : StateSpace N ℤ (X o)) :
    m.cap 0 o (dottedCup m o x) = m.circle o x := by
  simp only [dottedCup, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  rw [Finset.sum_eq_single (N - 1) (fun i hi hne =>
      m.cap_cup_eq_zero (by have := Finset.mem_range.1 hi; omega) o _)
    (fun h => absurd (Finset.mem_range.2 (by omega)) h), strandCoeff_top m hN,
    Module.End.one_apply, m.cap_cup_eq_circle (by omega)]

/-- **Dotted cap after cup** is the sign of the circle. -/
theorem dottedCap_cup (hN : 1 ≤ N) (o : O) (x : StateSpace N ℤ (X o)) :
    dottedCap m o (m.cup 0 o x) = m.circle o x := by
  simp only [dottedCap, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_eq_single (N - 1) (fun i hi hne => by
      rw [m.cap_cup_eq_zero (by have := Finset.mem_range.1 hi; omega) o x, map_zero])
    (fun h => absurd (Finset.mem_range.2 (by omega)) h), strandCoeff_top m hN,
    Module.End.one_apply, m.cap_cup_eq_circle (by omega)]

/-- A coefficient is natural and raises degrees by `2 (N - 1 - i)`. -/
theorem shift_strandCoeff (hN : 2 ≤ N) (i : ℕ) :
    IsShiftedFamily stepX stepX (2 * ((N : ℤ) - 1 - i)) (strandCoeff m i) :=
  IsShiftedFamily.sum _ fun k hk =>
    (((m.shift_dot hN).pow _).smul (GlFoam.CurlMaps.isHomogeneous_rootSym N k)).cast (by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hk
      push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂]
      ring)

/-- The dotted cup is natural, of degree `N - 1`. -/
theorem shift_dottedCup (hN : 2 ≤ N) :
    IsShiftedFamily stepX stepY ((N : ℤ) - 1) (dottedCup m) :=
  IsShiftedFamily.sum _ fun i _ =>
    ((shift_strandCoeff m hN i).comp (m.shift_cup i)).cast (by ring)

/-- The dotted cap is natural, of degree `N - 1`. -/
theorem shift_dottedCap (hN : 2 ≤ N) :
    IsShiftedFamily stepY stepX ((N : ℤ) - 1) (dottedCap m) :=
  IsShiftedFamily.sum _ fun i _ =>
    ((m.shift_cap i).comp (shift_strandCoeff m hN i)).cast (by ring)

/-- **The splitting of a negative curl by dotted cup and cap.**  A section `s` of the step to the
thick curl completes them to a homotopy equivalence. -/
theorem exists_homotopy_up (hN : 2 ≤ N) :
    ∃ s : ∀ o, StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o),
      IsShiftedFamily stepZ stepY (-1) s ∧ (∀ o z, m.up o (s o z) = z) ∧
      ∀ o y, s o (m.up o y) + dottedCup m o (m.circle o (m.cap 0 o y)) = y := by
  have h1 : 1 ≤ N := by omega
  let s := fun o => ∑ k ∈ Finset.range (N - 1),
    (m.cup k o).comp ((m.thick o).comp (m.quadCapComb k o))
  have hs : ∀ o z, m.up o (s o z) = z := fun o z => by
    simp only [s, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    exact m.sum_up_cup_quadCapComb hN o z
  have hcs : ∀ o z, m.cap 0 o (s o z) = 0 := fun o z => by
    simp only [s, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    exact Finset.sum_eq_zero fun k hk =>
      m.cap_cup_eq_zero (by have := Finset.mem_range.1 hk; omega) o _
  refine ⟨s, IsShiftedFamily.sum _ fun k _ => (((m.shift_quadCapComb hN k).comp
    (m.shift_thick hN)).comp (m.shift_cup k)).cast (by ring), hs, fun o y => ?_⟩
  set w := y - s o (m.up o y) - dottedCup m o (m.circle o (m.cap 0 o y)) with hw
  have hu : m.up o w = 0 := by
    rw [hw, map_sub, map_sub, hs, sub_self, zero_sub, up_dottedCup m hN, neg_zero]
  have hc : m.cap 0 o w = 0 := by
    rw [hw, map_sub, map_sub, hcs, sub_zero, cap_dottedCup m h1, m.circle_circle h1, sub_self]
  have h := m.sum_cup_capComb h1 o w
  rw [show Finset.range N = Finset.range (N - 1 + 1) by rw [Nat.sub_add_cancel h1],
    Finset.sum_range_succ, m.capComb_top h1, hc, map_zero, map_zero, add_zero] at h
  have hz : ∀ k < N - 1, m.circle o (m.capComb k o w) = 0 := fun k hk => by
    have h' := congrArg (fun t => m.thick o (m.quadCapComb k o (m.up o t))) h
    simp only [map_sum, hu, map_zero] at h'
    rwa [Finset.sum_eq_single k (fun b hb hbk => by
        rw [m.quadCapComb_up_cup hN (Finset.mem_range.1 hb), if_neg (Ne.symm hbk)])
      (fun hk' => absurd (Finset.mem_range.2 hk) hk'),
      m.quadCapComb_up_cup hN hk, if_pos rfl] at h'
  rw [Finset.sum_eq_zero fun k hk => by rw [hz k (Finset.mem_range.1 hk), map_zero]] at h
  rw [hw, sub_sub, eq_comm, sub_eq_zero] at h
  exact h.symm

/-- **The splitting of a positive curl by cup and dotted cap.**  A retraction `s` of the step back
from the thick curl completes them to a homotopy equivalence. -/
theorem exists_homotopy_down (hN : 2 ≤ N) :
    ∃ s : ∀ o, StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o),
      IsShiftedFamily stepY stepZ (-1) s ∧ (∀ o z, s o (m.down o z) = z) ∧
      ∀ o y, m.down o (s o y) + m.cup 0 o (m.circle o (dottedCap m o y)) = y := by
  have h1 : 1 ≤ N := by omega
  let s := fun o => ∑ k ∈ Finset.range (N - 1),
    (m.quadCupComb k o).comp ((m.thick o).comp (m.cap k o))
  have hs : ∀ o z, s o (m.down o z) = z := fun o z => by
    simp only [s, LinearMap.sum_apply, LinearMap.comp_apply]
    exact m.sum_quadCupComb_cap_down hN o z
  refine ⟨s, IsShiftedFamily.sum _ fun k _ => (((m.shift_cap k).comp (m.shift_thick hN)).comp
    (m.shift_quadCupComb hN k)).cast (by ring), hs, fun o y => ?_⟩
  set w := y - m.down o (s o y) with hw
  have hz : ∀ k < N - 1, m.cap k o w = 0 := fun k hk => by
    simp only [hw, s, LinearMap.sum_apply, LinearMap.comp_apply, map_sub, map_sum]
    rw [Finset.sum_eq_single k (fun b hb hbk => by
        rw [m.cap_down_quadCupComb hN hk, if_neg hbk])
      (fun hb => absurd (Finset.mem_range.2 hk) hb),
      m.cap_down_quadCupComb hN hk, if_pos rfl, sub_self]
  have h := m.sum_cupComb_cap h1 o w
  rw [Finset.sum_eq_single (N - 1) (fun b hb hbk => by
      rw [hz b (by have := Finset.mem_range.1 hb; omega), map_zero, map_zero])
    (fun hb => absurd (Finset.mem_range.2 (by omega)) hb), m.cupComb_top h1] at h
  have hd : dottedCap m o y = dottedCap m o w := by
    rw [hw, map_sub, dottedCap_down m hN, sub_zero]
  have hw' : dottedCap m o w = m.cap (N - 1) o w := by
    conv_lhs => rw [← h, dottedCap_cup m h1, m.circle_circle h1]
  rw [hd, hw', h, hw, add_sub_cancel]

end CurlMaps

end FoamCat
