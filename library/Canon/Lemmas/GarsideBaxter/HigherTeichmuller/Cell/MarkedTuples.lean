/-
The flags of a positive representation at the marked points of a model polygon.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveModel

/-!
# The marked flags of a positive representation

The two marked vertices of a model polygon come with the other ends of their axes, and the first
letter exchanges the two axes.  A positive equivariant map sends them to the positive quadruples
from which the twist is read.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isInPositiveOrder_insert`: two triples with a common side.
* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.isPositiveTuple_start`,
  `isPositiveTuple_half`, `isPositiveTuple_letter`: the three quadruples.
* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.letter_smul`, `smul_of_isAttracting`,
  `loop_smul`: the marked flags are exchanged, and fixed by their loops.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas Projectivization
open GarsideBaxter.Anosov (crossValue isInPositiveOrder_comp isInPositiveOrder_iff)
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

/-- Two positively ordered triples with a common side make a positively ordered quadruple. -/
theorem isInPositiveOrder_insert {a b c d : ℙ ℝ (Fin 2 → ℝ)}
    (h : IsInPositiveOrder ![a, b, c]) (h' : IsInPositiveOrder ![a, c, d]) :
    IsInPositiveOrder ![a, b, c, d] := by
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff _).1 h
  obtain ⟨w', hw', hdet'⟩ := (isInPositiveOrder_iff _).1 h'
  obtain ⟨na, ea⟩ := hw 0
  obtain ⟨nb, eb⟩ := hw 1
  obtain ⟨nc, ec⟩ := hw 2
  obtain ⟨na', ea'⟩ := hw' 0
  obtain ⟨nc', ec'⟩ := hw' 1
  obtain ⟨nd, ed⟩ := hw' 2
  obtain ⟨s, hs⟩ := (mk_eq_mk_iff' ℝ _ _ na' na).1 (ea'.symm.trans ea)
  obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℝ _ _ nc' nc).1 (ec'.symm.trans ec)
  have hs0 : s ≠ 0 := by rintro rfl; exact na' (by simpa using hs.symm)
  have ht0 : t ≠ 0 := by rintro rfl; exact nc' (by simpa using ht.symm)
  have hab := hdet 0 1 (by decide)
  have hac := hdet 0 2 (by decide)
  have hbc := hdet 1 2 (by decide)
  have hac' := hdet' 0 1 (by decide)
  have had' := hdet' 0 2 (by decide)
  have hcd' := hdet' 1 2 (by decide)
  rw [← hs, ← ht] at hac'
  rw [← hs] at had'
  rw [← ht] at hcd'
  simp only [crossValue, Pi.smul_apply, smul_eq_mul] at hab hac hbc hac' had' hcd'
  have hst : 0 < s * t := by nlinarith
  have had : crossValue (w 0) (s • w' 2) < 0 := by
    simp only [crossValue, Pi.smul_apply, smul_eq_mul]
    linarith
  have hcd : crossValue (w 2) (s • w' 2) < 0 := by
    simp only [crossValue, Pi.smul_apply, smul_eq_mul]
    refine neg_of_mul_neg_left (b := t * t) ?_ (mul_self_nonneg t)
    nlinarith
  have hbd : crossValue (w 1) (s • w' 2) < 0 := by
    simp only [crossValue, Pi.smul_apply, smul_eq_mul] at had hcd ⊢
    nlinarith [mul_pos_of_neg_of_neg hbc had, mul_pos_of_neg_of_neg hab hcd]
  refine (isInPositiveOrder_iff _).2 ⟨![w 0, w 1, w 2, s • w' 2], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    exacts [⟨na, ea⟩, ⟨nb, eb⟩, ⟨nc, ec⟩,
      ⟨smul_ne_zero hs0 nd, ed.trans ((mk_eq_mk_iff' ℝ _ _ _ _).2
        ⟨s⁻¹, inv_smul_smul₀ hs0 _⟩)⟩]
  · simp only [crossValue, Pi.smul_apply, smul_eq_mul] at had hcd hbd ⊢
    fin_cases i <;> fin_cases j <;> simp_all

variable {r m : ℕ} {M : PolygonModel r} {ρ : CellGroup r →* RealPGL m}
  {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

/-- The end of the axis at `0` is an endpoint. -/
theorem PolygonModel.endStart_mem (M : PolygonModel r) :
    M.endStart ∈ geodesicEndpoints M.hol :=
  ⟨_, M.attracting_start.2.ne_one, M.attracting_start.2⟩

/-- The end of the axis at the opposite vertex is an endpoint. -/
theorem PolygonModel.endHalf_mem (M : PolygonModel r) : M.endHalf ∈ geodesicEndpoints M.hol :=
  ⟨_, M.attracting_half.2.ne_one, M.attracting_half.2⟩

namespace IsPositiveMapOf

variable (h : IsPositiveMapOf M.hol ρ Ψ)
include h

/-- **The quadruple at the vertex `0`.** -/
theorem isPositiveTuple_start :
    IsPositiveTuple ![Ψ (M.vertex 0), Ψ (M.vertex 1), Ψ (M.vertex 2), Ψ M.endStart] := by
  have key := IsPositiveTuple.rotate (IsPositiveTuple.comp_strictMono (h.2 _ _ (by omega)
      (Fin.forall_fin_succ.2 ⟨M.endStart_mem, M.vertex_mem⟩) M.order_start)
    (f := ![(0 : Fin (4 * r + 7)), ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩])
    (Fin.strictMono_iff_lt_succ.2 fun i => Fin.lt_def.2 (by fin_cases i <;> simp)))
  convert key using 1
  funext i
  fin_cases i <;> rfl

/-- **The quadruple at the vertex opposite to `0`.** -/
theorem isPositiveTuple_half :
    IsPositiveTuple ![Ψ (M.vertex (halfTurn r)), Ψ (M.vertex (halfTurn r + 1)), Ψ (M.vertex 0),
      Ψ M.endHalf] := by
  set x : Fin (4 * r + 7) → ℙ ℝ (Fin 2 → ℝ) :=
    Fin.cons M.endHalf fun j => M.vertex (j + halfTurn r)
  have hmem : ∀ i, x i ∈ geodesicEndpoints M.hol :=
    Fin.forall_fin_succ.2 ⟨M.endHalf_mem, fun _ => M.vertex_mem _⟩
  have key := IsPositiveTuple.rotate (IsPositiveTuple.comp_strictMono
      (h.2 _ x (by omega) hmem M.order_half)
      (f := ![(0 : Fin (4 * r + 6 + 1)), Fin.succ 0, Fin.succ ⟨1, by omega⟩, (halfTurn r).succ])
      (Fin.strictMono_iff_lt_succ.2 fun i => Fin.lt_def.2 (by
        fin_cases i
        exacts [Nat.zero_lt_one, Nat.one_lt_two,
          Nat.succ_lt_succ (show 1 < 2 * r + 3 by omega)])))
  have e1 : halfTurn r + 1 = (⟨1, by omega⟩ : Fin (4 * r + 6)) + halfTurn r := add_comm _ _
  convert key using 1
  funext i
  fin_cases i
  · show Ψ (M.vertex (halfTurn r)) = Ψ (M.vertex (0 + halfTurn r))
    rw [zero_add]
  · exact congrArg (fun j => Ψ (M.vertex j)) e1
  · show Ψ (M.vertex 0) = Ψ (M.vertex (halfTurn r + halfTurn r))
    rw [halfTurn_add_halfTurn]
  · rfl

/-- The first letter moves the axis at `0` to the one at the opposite vertex. -/
theorem letter_smul :
    pglHom ρ (PresentedGroup.of 0) • Ψ (M.vertex 0) = Ψ M.endHalf ∧
      pglHom ρ (PresentedGroup.of 0) • Ψ M.endStart = Ψ (M.vertex (halfTurn r)) := by
  rw [← h.map_smul _ (M.vertex_mem 0), ← h.map_smul _ M.endStart_mem, M.twist.1, M.twist.2.1]
  exact ⟨rfl, rfl⟩

/-- **The quadruple of the first letter.** -/
theorem isPositiveTuple_letter :
    IsPositiveTuple ![Ψ (M.vertex (halfTurn r)), Ψ (M.vertex (halfTurn r + 1)), Ψ M.endHalf,
      pglHom ρ (PresentedGroup.of 0) • Ψ (M.vertex 1)] := by
  set y := M.hol (PresentedGroup.of 0) • M.vertex 1
  set u := M.endHalf
  set v := M.vertex (halfTurn r)
  set v' := M.vertex (halfTurn r + 1)
  have hside : IsInPositiveOrder ![u, v, v'] := by
    convert isInPositiveOrder_comp M.order_half
      (f := ![(0 : Fin (4 * r + 6 + 1)), Fin.succ 0, Fin.succ ⟨1, by omega⟩])
      (Fin.strictMono_iff_lt_succ.2 fun i => Fin.lt_def.2 (by
        fin_cases i
        exacts [Nat.zero_lt_one, Nat.one_lt_two])) using 1
    funext i
    fin_cases i
    · rfl
    · exact congrArg M.vertex (zero_add _).symm
    · exact congrArg M.vertex (add_comm _ (⟨1, by omega⟩ : Fin (4 * r + 6)))
  have hq : IsInPositiveOrder ![u, y, v, v'] := isInPositiveOrder_insert M.twist.2.2 hside
  have hmem : ∀ i, ![u, y, v, v'] i ∈ geodesicEndpoints M.hol := fun i => by
    fin_cases i
    exacts [M.endHalf_mem, map_smul_mem_geodesicEndpoints _ (M.vertex_mem _), M.vertex_mem _,
      M.vertex_mem _]
  convert IsPositiveTuple.rotate_pow (h.2 4 _ (by norm_num) hmem hq) 2 using 1
  funext i
  rw [← h.map_smul _ (M.vertex_mem 1)]
  fin_cases i <;> rfl

/-- An attracting point has a fixed flag. -/
theorem smul_of_isAttracting {γ : CellGroup r} {a : ℙ ℝ (Fin 2 → ℝ)}
    (ha : IsAttracting M.hol γ a) : pglHom ρ γ • Ψ a = Ψ a := by
  rw [← h.map_smul _ ⟨γ, ha.ne_one, ha⟩]
  obtain ⟨N, hN⟩ := QuotientGroup.mk_surjective (M.hol γ)
  rw [← hN, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, ha.smul_eq hN]

/-- **The loops fix their two flags.** -/
theorem loop_smul :
    (pglHom ρ (startLoop r) • Ψ (M.vertex 0) = Ψ (M.vertex 0) ∧
      pglHom ρ (startLoop r) • Ψ M.endStart = Ψ M.endStart) ∧
      pglHom ρ (halfLoop r) • Ψ (M.vertex (halfTurn r)) = Ψ (M.vertex (halfTurn r)) ∧
      pglHom ρ (halfLoop r) • Ψ M.endHalf = Ψ M.endHalf := by
  have inv : ∀ {γ a}, IsAttracting M.hol γ⁻¹ a → pglHom ρ γ • Ψ a = Ψ a := fun ha => by
    have e := h.smul_of_isAttracting ha
    rw [map_inv, inv_smul_eq_iff] at e
    exact e.symm
  exact ⟨⟨h.smul_of_isAttracting M.attracting_start.1, inv M.attracting_start.2⟩,
    h.smul_of_isAttracting M.attracting_half.1, inv M.attracting_half.2⟩

/-- The triples of the two marked sides are generic. -/
theorem isGenericTriple_marked :
    IsGenericTriple ![Ψ (M.vertex 0), Ψ (M.vertex 1), Ψ (M.vertex 2)] ∧
      IsGenericTriple
        ![Ψ (M.vertex (halfTurn r)), Ψ (M.vertex (halfTurn r + 1)), Ψ (M.vertex 0)] := by
  refine ⟨isGenericTriple_of_isPositiveTuple ?_, isGenericTriple_of_isPositiveTuple ?_⟩
  · convert IsPositiveTuple.comp_strictMono h.isPositiveTuple_start (f := ![0, 1, 2])
      (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl
  · convert IsPositiveTuple.comp_strictMono h.isPositiveTuple_half (f := ![0, 1, 2])
      (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl

end IsPositiveMapOf

end GarsideBaxter.HigherTeichmuller
