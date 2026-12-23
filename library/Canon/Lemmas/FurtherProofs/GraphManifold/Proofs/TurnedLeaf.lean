/-
A pair of pants times the circle with two solid tori, glued to itself.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerLaws
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.LensFilling
import Canon.Lemmas.FurtherProofs.GraphManifold.SmallSlopes

/-!
# A leaf glued to itself

A pair of pants times the circle with two solid tori is glued to itself with a large twist.  The
closed manifold is an L-space, if the fillings with L-spaces form intervals: the fillings along the
two integers next to the slope of one of the solid tori are L-spaces, and the rational longitude
does not lie between them.

## Main results

* `GraphManifold.ClosedCode.NoLSpace.drop`: solid tori that may be left out.
* `GraphManifold.smul_mem_fillingSlopes`: fillings along integers.
* `GraphManifold.exists_not_noLSpace_self`: the leaf glued to itself.
-/

open Set
open scoped OnePoint

namespace FurtherProofs.GraphManifold

variable {A B C D : Gluing} {r s t : Code}

/-- A solid torus around an ordinary fibre may be left out. -/
theorem ClosedCode.NoLSpace.drop (hB : |B.1 0 0| = 1)
    (hD : A.1 * D.1 = !![-1, 0; B.1 1 0 * B.1 0 0, 1] * C.1)
    (h : (⟨.node A s B .solid, C, r⟩ : ClosedCode).NoLSpace) :
    (⟨s, D, r⟩ : ClosedCode).NoLSpace := fun Y _ _ hY => by
  obtain ⟨Z, _, hZ⟩ := ClosedCode.exists_realises ⟨.node A s B .solid, C, r⟩
  obtain ⟨e⟩ := (hZ.drop hB hD).nonempty_homeomorph hY
  exact h Y (hZ.congr e)

/-- If a pair of pants times the circle with a solid torus of the slope `c` is filled along an
integer `m`, the remaining tree is filled along the slope `-(m + c)` of the last torus. -/
theorem smul_mem_fillingSlopes {c : ℝ} (hC : C.toGL • (c : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ))
    {m : ℤ} (h : ((m : ℝ) : OnePoint ℝ) ∈
      fillingSlopes ClosedCode.NoLSpace (.node C .solid A t)) :
    A.toGL • ((-(m + c) : ℝ) : OnePoint ℝ) ∈ fillingSlopes ClosedCode.NoLSpace t := by
  obtain ⟨M, hM, h⟩ := h
  have hM1 : |M.1 0 0| = 1 := by
    have h0 := Int.one_le_abs (Gluing.apply_ne_zero hM)
    have h2 : ¬ 2 ≤ |M.1 0 0| := fun h2 => ((Gluing.two_le_abs_iff hM).1 h2).2 m rfl
    omega
  have hMm : (M.1 0 0 : ℝ) * m + M.1 1 0 = 0 := Gluing.smul_coe_eq_zero_iff.1 hM
  have hM2 : (M.1 0 0 : ℝ) * M.1 0 0 = 1 := by
    exact_mod_cast (by rw [← abs_mul_abs_self, hM1, one_mul] : M.1 0 0 * M.1 0 0 = 1)
  let S : Gluing := ⟨!![-1, 0; M.1 1 0 * M.1 0 0, 1], by simp⟩
  let D : Gluing := ⟨A.symm.1 * (S.1 * C.1), by
    rw [Matrix.det_mul, Matrix.det_mul, A.symm.2, C.2, S.2]
    norm_num⟩
  have hD : A.1 * D.1 = S.1 * C.1 := by
    change A.1 * (A.symm.1 * (S.1 * C.1)) = _
    rw [← mul_assoc]
    simp [Gluing.symm, Matrix.mul_adjugate, A.2]
  refine ⟨D, ?_, h.rotate.drop hM1 hD⟩
  have hS : S.toGL • ((-(m + c) : ℝ) : OnePoint ℝ) = (c : OnePoint ℝ) := by
    rw [OnePoint.smul_some_eq_ite, if_neg (by simp [Gluing.toGL, S]), OnePoint.coe_eq_coe]
    simp only [Gluing.toGL, S, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.map_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    linear_combination M.1 0 0 * hMm - m * hM2
  rw [← mul_smul, Gluing.toGL_mul hD, mul_smul, hS, hC]

/-- The turn of a leaf with slopes. -/
theorem smul_turn {k : ℤ} (hA : A.1 = !![-k, 1; 1 - k ^ 2, k]) {x : ℝ} (hx : x + k ≠ 0) :
    A.toGL • (x : OnePoint ℝ) = ((1 / (x + k) - k : ℝ) : OnePoint ℝ) := by
  have h : A.toGL • (x : OnePoint ℝ) = if (A.1 0 1 : ℝ) * x + A.1 1 1 = 0 then ∞ else
      (((A.1 0 0 * x + A.1 1 0) / (A.1 0 1 * x + A.1 1 1) : ℝ) : OnePoint ℝ) :=
    OnePoint.smul_some_eq_ite
  rw [h, hA]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  rw [one_mul, if_neg hx]
  congr 1
  field_simp
  ring

/-- The rational longitude of a node whose subtrees have numbers as longitudes. -/
theorem longitude_node {x y : ℝ} (hx : A.toGL • (x : OnePoint ℝ) = s.longitude)
    (hy : B.toGL • (y : OnePoint ℝ) = t.longitude) :
    (Code.node A s B t).longitude = ((-(x + y) : ℝ) : OnePoint ℝ) := by
  rw [Code.longitude, inv_smul_eq_iff.2 hx.symm, inv_smul_eq_iff.2 hy.symm]
  rfl

/-- The slopes with which a pair of pants times the circle with two solid tori has to be filled are
bounded, if they form an interval. -/
theorem exists_fillingSlopes_subset {b c : ℚ}
    (hb : B.toGL • ((b : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ))
    (hc : C.toGL • ((c : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ))
    (hI : ∀ {q r : ℚ},
      ((q : ℝ) : OnePoint ℝ) ∉ fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid) →
      ((r : ℝ) : OnePoint ℝ) ∉ fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid) →
      fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid) ⊆
          (fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r ∨
        Disjoint (fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid))
          ((fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r)) :
    ∃ N : ℤ, fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid) ⊆
      (fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (-N : ℝ) N := by
  obtain ⟨N, hN⟩ := exists_int_gt |(b + c : ℝ)|
  rw [abs_lt] at hN
  have hint : ∀ m : ℤ, (m + (b + c) : ℝ) ≠ 0 → (((m : ℚ) : ℝ) : OnePoint ℝ) ∉
      fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid) := fun m hm hmem => by
    refine not_noSmallLSpace_of_den_eq_one (t := ![(m : ℚ), b, c]) (fun h => hm ?_) rfl
      ((coe_mem_fillingSlopes_iff (t := ![(m : ℚ), b, c]) (Gluing.hasSlope_iff.2 hb)
        (Gluing.hasSlope_iff.2 hc)).1 hmem)
    rw [Fin.sum_univ_three] at h
    rw [← add_assoc]
    exact_mod_cast h
  refine ⟨N, ?_⟩
  have h := hI (hint (-N) (by push_cast; linarith)) (hint N (by linarith))
  push_cast at h
  refine h.resolve_right fun h => Set.disjoint_left.1 h
    (Code.longitude_mem_fillingSlopes _) ⟨_, ?_, (longitude_node hb hc).symm⟩
  exact ⟨by linarith, by linarith⟩

/-- A pair of pants times the circle with two solid tori, glued to itself so that a slope `x` of the
first becomes the slope `1 / (x + k) - k` of the second, is an L-space for all large `k`. -/
theorem exists_not_noLSpace_self
    (hI : ∀ {c : Code}, c.IsReduced → c ≠ .solid → ∀ {q r : ℚ},
      ((q : ℝ) : OnePoint ℝ) ∉ fillingSlopes ClosedCode.NoLSpace c →
      ((r : ℝ) : OnePoint ℝ) ∉ fillingSlopes ClosedCode.NoLSpace c →
      fillingSlopes ClosedCode.NoLSpace c ⊆ (fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r ∨
        Disjoint (fillingSlopes ClosedCode.NoLSpace c)
          ((fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r))
    {B C : Gluing} (h : (Code.node B .solid C .solid).IsReduced) :
    ∃ k₀ : ℤ, ∀ k, k₀ ≤ k → ∀ A : Gluing, A.1 = !![-k, 1; 1 - k ^ 2, k] →
      ¬ (⟨.node B .solid C .solid, A, .node B .solid C .solid⟩ : ClosedCode).NoLSpace := by
  obtain ⟨b, hb⟩ := Gluing.exists_rat_smul_eq_zero (h.1 rfl)
  obtain ⟨c, hc⟩ := Gluing.exists_rat_smul_eq_zero (h.2.2.1 rfl)
  obtain ⟨N, hN⟩ := exists_fillingSlopes_subset hb hc (hI h (by simp))
  obtain ⟨k₀, hk₀⟩ := exists_int_gt (|(N : ℝ)| + |(b : ℝ)| + |(c : ℝ)| + 3)
  refine ⟨k₀, fun k hk A hA hL => ?_⟩
  have hk' : |(N : ℝ)| + |(b : ℝ)| + |(c : ℝ)| + 3 < k := hk₀.trans_le (mod_cast hk)
  have hN1 := le_abs_self (N : ℝ)
  have hb1 := le_abs_self (b : ℝ)
  have hc1 := le_abs_self (c : ℝ)
  have hN0 := abs_nonneg (N : ℝ)
  have hb0 := abs_nonneg (b : ℝ)
  have hc0 := abs_nonneg (c : ℝ)
  have hone {x : ℝ} (hx : 1 ≤ x) : 1 / x ≤ 1 := (div_le_one (by linarith)).2 hx
  have hfl := Int.floor_le (b : ℝ)
  have hfl' := Int.lt_floor_add_one (b : ℝ)
  -- the filling along the slope of the first solid torus
  have hmem : ((b : ℝ) : OnePoint ℝ) ∈
      fillingSlopes ClosedCode.NoLSpace (.node C .solid A (.node B .solid C .solid)) :=
    ⟨B, hb, hL.rotate⟩
  have hnot : ∀ m : ℤ, (m : ℝ) ≤ b + 1 → (((m : ℚ) : ℝ) : OnePoint ℝ) ∉
      fillingSlopes ClosedCode.NoLSpace (.node C .solid A (.node B .solid C .solid)) :=
    fun m hm hmem => by
      obtain ⟨x, hx, hx'⟩ := hN (smul_mem_fillingSlopes hc hmem)
      rw [smul_turn hA (by linarith), OnePoint.coe_eq_coe] at hx'
      have h1 := hone (x := -(m + c : ℝ) + k) (by linarith)
      linarith [hx.1]
  have hlong : (Code.node C .solid A (.node B .solid C .solid)).longitude =
      ((-(c + (1 / (-(b + c) + k) - k)) : ℝ) : OnePoint ℝ) := by
    refine longitude_node hc ?_
    have h0 : (-(b + c) + k : ℝ) ≠ 0 := by linarith
    rw [smul_turn hA (by rw [sub_add_cancel]; exact one_div_ne_zero h0), longitude_node hb hc,
      sub_add_cancel, one_div_one_div, add_sub_cancel_right]
  have hd := hI (c := .node C .solid A (.node B .solid C .solid))
    ⟨h.2.2.1, trivial, fun h' => by simp at h', h⟩ (by simp) (hnot ⌊(b : ℝ)⌋ (by linarith))
    (hnot (⌊(b : ℝ)⌋ + 1) (by push_cast; linarith))
  push_cast at hd
  rcases hd with hd | hd
  · obtain ⟨x, hx, hx'⟩ := hd (Code.longitude_mem_fillingSlopes _)
    rw [hlong, OnePoint.coe_eq_coe] at hx'
    have h1 := hone (x := -(b + c : ℝ) + k) (by linarith)
    linarith [hx.2]
  · refine Set.disjoint_left.1 hd hmem ⟨b, ⟨hfl.lt_of_ne fun h' => ?_, hfl'⟩, rfl⟩
    exact ((Gluing.two_le_abs_iff hb).1 (h.1 rfl)).2 _ (congrArg _ h'.symm)

end FurtherProofs.GraphManifold
