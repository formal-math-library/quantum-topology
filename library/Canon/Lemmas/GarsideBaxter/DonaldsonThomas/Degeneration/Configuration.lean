import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Monodromy
import Canon.Lemmas.FockGoncharov.Atlas.EdgeClass
import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Canon.Lemmas.FockGoncharov.DualFlag
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Degeneration.Tables

/-!
# Degenerations with prescribed orders

For positive integer orders of the coordinates there are curves of triples and of quadrilaterals
of flags along which the coordinates are led by `t` to these orders, and on which the coordinates
of the dual flags, rotated by one, are led in absolute value by the opposite orders.  These are
the Donaldson–Thomas asymptotics of the triangle and of the quadrilateral.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_triangleDegeneration`: the triangle.
* `GarsideBaxter.DonaldsonThomas.exists_quadDegeneration`: the quadrilateral.
-/

open Filter Topology Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ}

/-- The dual of the flag of a frame. -/
theorem isDualFlag_oppositeFrame_mul (g : GL (Fin m) ℝ) :
    IsDualFlag (g : Flag ℝ m) ((contragredientGL g * oppositeFrame m : GL (Fin m) ℝ) : Flag ℝ m) :=
  isDualFlag_contragredientGL g

/-- The dual of the standard flag is the opposite one. -/
theorem isDualFlag_standard :
    IsDualFlag ((1 : GL (Fin m) ℝ) : Flag ℝ m) ((oppositeFrame m : GL (Fin m) ℝ) : Flag ℝ m) := by
  simpa using isDualFlag_oppositeFrame_mul (1 : GL (Fin m) ℝ)

/-- The opposite frame is its own inverse. -/
theorem oppositeFrame_mul_self : oppositeFrame m * oppositeFrame m = 1 := by
  refine Units.ext ?_
  rw [Units.val_mul, oppositeFrame_coe]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The triple of a frame of monomials with given orders. -/
theorem leads_vertexCoordinate_table {g : ℝ → GL (Fin m) ℝ} {φ : ℕ → ℕ → ℤ} {s : ℕ → ℝ}
    (hg : ∀ᶠ t in 𝓝[>] 0, (g t : Matrix (Fin m) (Fin m) ℝ) = monomialMatrix φ s t)
    (hφ : IsMonge m m φ) (hs : ∀ r, s r ≠ 0) (w : (Fin 3 → ℕ) → ℕ)
    (hgap : ∀ x y z, x + y + z + 3 = m →
      mongeGap φ (x + y + 1) y = w ![x + 1, y + 1, z + 1]) (a : TripleIndex m) :
    Leads (fun t => vertexCoordinate
      (fun i => ((![1, g t, oppositeFrame m] i : GL (Fin m) ℝ) : Flag ℝ m)) a.1) (w a.1) 1 := by
  obtain ⟨x, y, z, hsum, ha⟩ := exists_eq_succ a
  rw [ha, ← hgap x y z hsum]
  exact leads_vertexCoordinate hg hφ hs hsum

/-- **Degenerations of a triangle.** -/
theorem exists_triangleDegeneration (w : TripleIndex m → ℕ) (hw : ∀ a, 0 < w a) :
    ∃ S : ℝ → Fin 3 → Flag ℝ m, (∀ᶠ t in 𝓝[>] 0, IsGenericTriple (S t)) ∧ ∀ a : TripleIndex m,
      Leads (fun t => vertexCoordinate (S t) a.1) (w a) 1 ∧
      ∀ S' : ℝ → Fin 3 → Flag ℝ m, (∀ᶠ t in 𝓝[>] 0, ∀ i, IsDualFlag (S t (i + 1)) (S' t i)) →
        Leads (fun t => |vertexCoordinate (S' t) a.1|) (-(w a : ℤ)) 1 := by
  set W : ℕ → ℕ → ℕ := fun r l => extendWeight w ![r - l, l + 1, m - 1 - r]
  set φ : ℕ → ℕ → ℤ := fun r l => -rectangleSum W r l with hφdef
  have hφ : IsMonge m m φ := isMonge_neg_rectangleSum (fun _ _ => extendWeight_pos hw _) m
  obtain ⟨g, hg⟩ := exists_monomialFrame φ hφ (fun _ => 1) fun _ => one_ne_zero
  refine ⟨fun t i => ((![1, g t, oppositeFrame m] i : GL (Fin m) ℝ) : Flag ℝ m),
    eventually_isGenericTriple hg hφ fun _ => one_ne_zero, fun a => ?_⟩
  have hgap : ∀ x y z, x + y + z + 3 = m →
      mongeGap φ (x + y + 1) y = extendWeight w ![x + 1, y + 1, z + 1] := by
    intro x y z h
    have := rectangleSum_square W (x + y + 1) y
    simp only [W, show x + y + 1 - y = x + 1 by omega,
      show m - 1 - (x + y + 1) = z + 1 by omega] at this
    simp only [mongeGap, hφdef]
    linarith
  refine ⟨extendWeight_coe w a ▸ leads_vertexCoordinate_table hg hφ (fun _ => one_ne_zero) _ hgap a,
    fun S' hS' => ?_⟩
  obtain ⟨x, y, z, hsum, ha⟩ := exists_eq_succ a
  have H := leads_abs_vertexCoordinate_dual hg hφ (s := fun _ => 1) (fun _ => abs_one) hsum
  rw [hgap x y z hsum, ← ha, extendWeight_coe] at H
  refine H.congr' (hS'.mono fun t ht => ?_)
  simp only
  congr 2
  funext i
  refine IsDualFlag.unique ?_ (ht i)
  fin_cases i
  · exact isDualFlag_oppositeFrame_mul (g t)
  · exact isDualFlag_standard.symm
  · exact isDualFlag_standard

/-- **Degenerations of a quadrilateral.** -/
theorem exists_quadDegeneration (w w' : TripleIndex m → ℕ) (hw : ∀ a, 0 < w a)
    (hw' : ∀ a, 0 < w' a) (u : ℕ → ℕ) (hu : ∀ n, 0 < u n) :
    ∃ Q : ℝ → Fin 4 → Flag ℝ m,
      (∀ᶠ t in 𝓝[>] 0, IsGenericTriple ![Q t 0, Q t 2, Q t 3] ∧
        IsGenericTriple ![Q t 2, Q t 0, Q t 1]) ∧
      (∀ a : TripleIndex m,
        Leads (fun t => vertexCoordinate ![Q t 0, Q t 2, Q t 3] a.1) (w a) 1) ∧
      (∀ a : TripleIndex m,
        Leads (fun t => vertexCoordinate ![Q t 2, Q t 0, Q t 1] a.1) (w' a) 1) ∧
      ∀ n, 0 < n → n < m → Leads (fun t => edgeCoordinate (Q t) n) (u n) 1 ∧
        ∀ Q' : ℝ → Fin 4 → Flag ℝ m,
          (∀ᶠ t in 𝓝[>] 0, ∀ i, IsDualFlag (Q t (i + 1)) (Q' t i)) →
          Leads (fun t => |edgeCoordinate (Q' t) n|) (-(u n : ℤ)) 1 := by
  set W : ℕ → ℕ → ℕ := fun r l => extendWeight w' ![m - 1 - r, r - l, l + 1]
  set V : ℕ → ℕ → ℕ := fun i l => extendWeight w ![i + 1, m - 2 - i - l, l + 1]
  set U : ℕ → ℤ := fun i => ∑ r ∈ Finset.range i, (u (r + 1) : ℤ) with hUdef
  set φ : ℕ → ℕ → ℤ := fun r l => -rectangleSum W r l with hφdef
  set ψ : ℕ → ℕ → ℤ := fun i l => U i + rectangleSum V i l with hψdef
  set σ : ℕ → ℝ := fun r => (-1) ^ r with hσ
  have hσ1 : ∀ r, |σ r| = 1 := fun r => by simp [hσ]
  have hσ0 : ∀ r, σ r ≠ 0 := fun r => pow_ne_zero _ (by norm_num)
  have hV : ∀ i b, 0 < V i b := fun _ _ => extendWeight_pos hw _
  have hW : ∀ i b, 0 < W i b := fun _ _ => extendWeight_pos hw' _
  have hφ : IsMonge m m φ := isMonge_neg_rectangleSum hW m
  have hψ : IsMonge m m fun r l => -ψ r l := fun r r' l l' hr _ hl _ => by
    simp only [hψdef]
    linarith [rectangleSum_lt hV hr hl]
  have hψ' : IsMonge m m fun r l => ψ (m - 1 - r) l := fun r r' l l' hr hr' hl _ => by
    simp only [hψdef]
    linarith [rectangleSum_lt hV (show m - 1 - r' < m - 1 - r by omega) hl]
  have hU : ∀ {r r'}, r < r' → U r < U r' := fun {r r'} hr => by
    refine Finset.sum_lt_sum_of_subset (Finset.range_subset_range.2 hr.le)
      (Finset.mem_range.2 hr) (by simp) (by exact_mod_cast hu (r + 1)) fun i _ _ => by positivity
  have hcross : ∀ r r' l l', r < r' → r' < m → l < m → l' < m →
      φ r' l + ψ r l' < φ r l + ψ r' l' := fun r r' l l' hr _ _ _ => by
    simp only [hφdef, hψdef]
    linarith [hU hr, rectangleSum_mono V hr.le l', rectangleSum_mono W hr.le l]
  obtain ⟨g, hg⟩ := exists_monomialFrame φ hφ (fun _ => 1) fun _ => one_ne_zero
  obtain ⟨k, hk⟩ := exists_monomialFrame (fun r l => ψ (m - 1 - r) l) hψ'
    (fun r => σ (m - 1 - r)) fun r => hσ0 _
  have hh : ∀ᶠ t in 𝓝[>] 0, ((oppositeFrame m * k t : GL (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ) = monomialMatrix ψ σ t := by
    filter_upwards [hk] with t ht
    rw [Units.val_mul, oppositeFrame_coe, ht]
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun b _ hb => ?_) (by simp)]
    · simp [monomialMatrix, Matrix.one_apply, Fin.val_rev,
        show m - 1 - (m - ((i : ℕ) + 1)) = i by have := i.isLt; omega]
    · simp [show ¬i = Fin.rev b from fun e => hb (by rw [e, Fin.rev_rev])]
  set Q : ℝ → Fin 4 → Flag ℝ m := fun t i =>
    ((![1, g t, oppositeFrame m, oppositeFrame m * k t] i : GL (Fin m) ℝ) : Flag ℝ m) with hQ
  -- the two triangles in the normal forms
  have hfst : ∀ t, ![Q t 2, Q t 0, Q t 1] = fun i =>
      (fun i => ((![1, g t, oppositeFrame m] i : GL (Fin m) ℝ) : Flag ℝ m)) (2 + i) := fun t => by
    funext i
    fin_cases i <;> rfl
  have hsnd : ∀ t, ![Q t 0, Q t 2, Q t 3] = fun i =>
      (Matrix.ProjGenLinGroup.mk (oppositeFrame m) : PGL(m, ℝ)) •
        (fun i => ((![1, k t, oppositeFrame m] i : GL (Fin m) ℝ) : Flag ℝ m)) (2 + i) := fun t => by
    funext i
    fin_cases i
    · show _ = ((oppositeFrame m * oppositeFrame m : GL (Fin m) ℝ) : Flag ℝ m)
      rw [oppositeFrame_mul_self]
      rfl
    · show _ = ((oppositeFrame m * 1 : GL (Fin m) ℝ) : Flag ℝ m)
      rw [mul_one]
      rfl
    · rfl
  have hrot : ∀ (S : Fin 3 → Flag ℝ m) (a : TripleIndex m), vertexCoordinate
      (fun i => S (2 + i)) a.1 = vertexCoordinate S ![a.1 1, a.1 2, a.1 0] := fun S a => by
    obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
    rw [vertexCoordinate_rotate S 2 hs hpos]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hmem : ∀ a : TripleIndex m, ![a.1 1, a.1 2, a.1 0] ∈
      (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := fun a => by
    obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
    refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_three]
      simp
      omega
    · fin_cases i <;> simp [hpos]
  refine ⟨Q, ?_, fun a => ?_, fun a => ?_, fun n hn hnm => ?_⟩
  · filter_upwards [eventually_isGenericTriple hg hφ fun _ => one_ne_zero,
      eventually_isGenericTriple hk hψ' fun r => hσ0 _] with t h1 h2
    rw [hfst, hsnd]
    exact ⟨isGenericTriple_smul (h2.rotate 2) _, h1.rotate 2⟩
  · refine (leads_vertexCoordinate_table hk hψ' (fun r => hσ0 _)
      (fun b => extendWeight w ![b 2, b 0, b 1]) (fun x y z h => ?_) ⟨_, hmem a⟩).congr'
        (Eventually.of_forall fun t => ?_) |> fun H => by
          rw [show ![(![a.1 1, a.1 2, a.1 0] : Fin 3 → ℕ) 2, (![a.1 1, a.1 2, a.1 0] : Fin 3 → ℕ) 0,
            (![a.1 1, a.1 2, a.1 0] : Fin 3 → ℕ) 1] = a.1 by funext i; fin_cases i <;> rfl,
            extendWeight_coe] at H
          exact H
    · have := rectangleSum_square V z y
      simp only [mongeGap, hψdef]
      rw [show m - 1 - (x + y + 1) = z + 1 by omega, show m - 1 - (x + y + 1 + 1) = z by omega]
      simp only [V, show m - 2 - z - y = x + 1 by omega, Matrix.cons_val] at this ⊢
      linarith
    · rw [hsnd, vertexCoordinate_smul]
      exact (hrot (fun i => ((![1, k t, oppositeFrame m] i : GL (Fin m) ℝ) : Flag ℝ m)) a).symm
  · refine (leads_vertexCoordinate_table hg hφ (fun _ => one_ne_zero)
      (fun b => extendWeight w' ![b 2, b 0, b 1]) (fun x y z h => ?_) ⟨_, hmem a⟩).congr'
        (Eventually.of_forall fun t => ?_) |> fun H => by
          rw [show ![(![a.1 1, a.1 2, a.1 0] : Fin 3 → ℕ) 2, (![a.1 1, a.1 2, a.1 0] : Fin 3 → ℕ) 0,
            (![a.1 1, a.1 2, a.1 0] : Fin 3 → ℕ) 1] = a.1 by funext i; fin_cases i <;> rfl,
            extendWeight_coe] at H
          exact H
    · have := rectangleSum_square W (x + y + 1) y
      simp only [W, show x + y + 1 - y = x + 1 by omega,
        show m - 1 - (x + y + 1) = z + 1 by omega] at this
      simp only [mongeGap, hφdef, Matrix.cons_val]
      linarith
    · rw [hfst]
      exact (hrot (fun i => ((![1, g t, oppositeFrame m] i : GL (Fin m) ℝ) : Flag ℝ m)) a).symm
  · have hstep : edgeStep φ ψ (n - 1) = u n := by
      simp only [edgeStep, hφdef, hψdef, rectangleSum, Finset.range_zero, Finset.sum_empty,
        Finset.sum_const_zero, hUdef, Finset.sum_range_succ]
      rw [show n - 1 + 1 = n by omega]
      ring
    have hab : n - 1 + (m - n - 1) + 2 = m := by omega
    refine ⟨?_, fun Q' hQ' => ?_⟩
    · have H := leads_edgeCoordinate hg hh (fun _ => one_ne_zero) hσ0 hab
      rw [hstep, show n - 1 + 1 = n by omega] at H
      convert H using 1
      have h1 := hσ0 (n - 1)
      conv_rhs => rw [show n = n - 1 + 1 by omega]
      simp only [hσ, pow_succ, Nat.add_sub_cancel]
      field_simp
    · have H := leads_abs_edgeCoordinate_dual hg hh (s := fun _ => 1) (fun _ => abs_one) hσ1 hφ hψ
        hcross hab
      rw [hstep, show n - 1 + 1 = n by omega] at H
      refine H.congr' (hQ'.mono fun t ht => ?_)
      simp only
      congr 2
      funext i
      refine IsDualFlag.unique ?_ (ht i)
      fin_cases i
      · exact isDualFlag_oppositeFrame_mul (g t)
      · exact isDualFlag_standard.symm
      · exact isDualFlag_oppositeFrame_mul (oppositeFrame m * k t)
      · exact isDualFlag_standard

end GarsideBaxter.DonaldsonThomas
