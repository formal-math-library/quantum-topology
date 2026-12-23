/-
The slopes of the fillings of a tree of pieces that are no L-spaces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FillingInterval
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.FillingLines

/-!
# Fillings with L-spaces

The directions of the straight lines over which the lines of a family of curves pass with one sign
form two opposite convex cones.  So the slopes of the fillings of a tree of pieces with L-spaces
form an interval.

## Main results

* `Code.fillingSlopes_interval`: the interval of the fillings.
-/

open Set
open scoped OnePoint MatrixGroups

noncomputable section

namespace FurtherProofs.GraphManifold

open Words

/-- Every direction is a positive multiple of a coprime one. -/
theorem exists_isCoprime_smul {w : Fin 2 → ℤ} (hw : w ≠ 0) :
    ∃ (l : ℤ) (p : Fin 2 → ℤ), 0 < l ∧ IsCoprime (p 0) (p 1) ∧ w = l • p := by
  have h : 0 < Int.gcd (w 0) (w 1) := Int.gcd_pos_iff.2 (by
    by_contra! h
    exact hw (by ext i; fin_cases i; exacts [h.1, h.2]))
  obtain ⟨m, n, h1, h2, h3⟩ := Int.exists_gcd_one h
  refine ⟨Int.gcd (w 0) (w 1), ![m, n], by exact_mod_cast h, Int.isCoprime_iff_gcd_eq_one.2 h1, ?_⟩
  ext i
  fin_cases i
  · exact h2.trans (mul_comm _ _)
  · exact h3.trans (mul_comm _ _)

/-- **The fillings with L-spaces** form an interval. -/
theorem Code.fillingSlopes_interval (c : Code) {q r : ℚ}
    (hq : ((q : ℝ) : OnePoint ℝ) ∉ fillingSlopes ClosedCode.NoLSpace c)
    (hr : ((r : ℝ) : OnePoint ℝ) ∉ fillingSlopes ClosedCode.NoLSpace c) :
    fillingSlopes ClosedCode.NoLSpace c ⊆ (fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r ∨
      Disjoint (fillingSlopes ClosedCode.NoLSpace c)
        ((fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r) := by
  obtain ⟨W, hW⟩ := c.exists_hasCurves 1
  refine fillingSlopes_subset_or_disjoint (Q := fun m => ∃ (l : ℤ) (p : Fin 2 → ℤ), 0 < l ∧
    IsCoprime (p 0) (p 1) ∧ ![m 1, m 0] = l • p ∧ IsOneWay 1 W.lines {ray p}) (fun B => ?_)
    (fun u v w k a b hu hv hk ha hb h hw => ?_) hq hr
  · obtain ⟨G, hG⟩ : ∃ G : Gluing, G.1 = (1 : SL(2, ℤ)).1 * !![-1, 0; 0, 1] := ⟨⟨_, by simp⟩, rfl⟩
    have hv : IsCoprime (![B.1 1 0, B.1 0 0] 0) (![B.1 1 0, B.1 0 0] 1) :=
      ⟨B.1 0 1, -B.1 1 1, by
        show B.1 0 1 * B.1 1 0 + -B.1 1 1 * B.1 0 0 = 1
        linear_combination -B.det_eq⟩
    have hslope : G.toGL • slope ![-B.1 1 0, B.1 0 0] = slope ![B.1 1 0, B.1 0 0] := by
      rw [Gluing.smul_slope G fun h0 => ne_zero_of_isCoprime hv (by
        have h1 := congrFun h0 0
        have h2 := congrFun h0 1
        ext i
        fin_cases i
        exacts [neg_eq_zero.1 h1, h2]), hG]
      simp
    have key : ∀ {v : Fin 2 → ℤ}, IsCoprime (v 0) (v 1) → ((∃ (l : ℤ) (p : Fin 2 → ℤ), 0 < l ∧
        IsCoprime (p 0) (p 1) ∧ v = l • p ∧ IsOneWay 1 W.lines {ray p}) ↔
          IsOneWay 1 W.lines {ray v}) := fun {v} hv =>
      ⟨fun ⟨l, p, hl, hp, hvp, h⟩ =>
        eq_of_smul_eq_smul hv hp one_pos hl ((one_smul _ v).trans hvp) ▸ h,
          fun h => ⟨1, v, one_pos, hv, (one_smul _ v).symm, h⟩⟩
    rw [hW.noLSpace_solid_iff hG, hslope, isGeometry.slope_mem_mixedSlopes_iff hv]
    have e : ![(-B.1.col 0) 1, (-B.1.col 0) 0] = -![B.1 1 0, B.1 0 0] := by simp
    rw [e]
    refine Iff.trans ?_ (and_congr (not_congr (key hv)) (not_congr (key hv.neg_neg))).symm
    constructor
    · exact fun h => ⟨h 1, fun h' =>
        h (-1) (by simpa using isGeometry.isOneWay_ray_neg hv.neg_neg h')⟩
    · rintro ⟨h1, h2⟩ ε h
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact h1 h
      · exact h2 (by simpa using isGeometry.isOneWay_ray_neg hv h)
  · obtain ⟨l, p, hl, hp, hlp, h1⟩ := hu
    obtain ⟨l', p', hl', hp', hlp', h1'⟩ := hv
    obtain ⟨l'', p'', hl'', hp'', hlp''⟩ := exists_isCoprime_smul (w := ![w 1, w 0]) fun h0 =>
      hw <| by
        ext i
        fin_cases i
        exacts [congrFun h0 1, congrFun h0 0]
    refine ⟨l'', p'', hl'', hp'', hlp'', isGeometry.isOneWay_ray ?_ hp hp' hp'' (mul_pos hk hl'')
      (mul_nonneg ha hl.le) (mul_nonneg hb hl'.le) ?_ h1 h1'⟩
    · obtain ⟨u, -, hu⟩ := W.exists_isLine
      exact fun a ha => ⟨_, (hu a ha).choose_spec⟩
    · rw [mul_smul, mul_smul, mul_smul, ← hlp, ← hlp', ← hlp'']
      ext i
      fin_cases i
      exacts [congrFun h 1, congrFun h 0]

end FurtherProofs.GraphManifold
