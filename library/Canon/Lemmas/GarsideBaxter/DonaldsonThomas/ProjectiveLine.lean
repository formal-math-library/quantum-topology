import Canon.Lemmas.FockGoncharov.FlagMinor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Flags in the plane

A complete flag of `K^2` is a point of the projective line.  An element that fixes the point at
infinity acts on the others by an affine map, and the edge function of four flags is their cross
ratio.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.lineFlag`: the flag of the point `z`.
* `GarsideBaxter.DonaldsonThomas.edgeCoordinate_infinity_lineFlag`,
  `GarsideBaxter.DonaldsonThomas.edgeCoordinate_lineFlag`: the edge function.
* `GarsideBaxter.DonaldsonThomas.exists_affine_of_smul_eq`: the elements that fix infinity.
-/

open Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K]

/-- A frame of the point `z` of the projective line. -/
def lineFrame (z : K) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![z, 1; 1, 0] (by simp [det_fin_two])

/-- The flag of the point `z` of the projective line. -/
def lineFlag (z : K) : Flag K 2 := (lineFrame z : Flag K 2)

/-- The flag of the point at infinity. -/
abbrev infinityFlag (K : Type*) [Field K] : Flag K 2 := ((1 : GL (Fin 2) K) : Flag K 2)

/-- Two frames have one flag when their first columns are proportional. -/
theorem flag_eq_iff_det {g g' : GL (Fin 2) K} :
    (g : Flag K 2) = g' ↔
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 * (g' : Matrix (Fin 2) (Fin 2) K) 1 0 =
        (g : Matrix (Fin 2) (Fin 2) K) 1 0 * (g' : Matrix (Fin 2) (Fin 2) K) 0 0 := by
  rw [QuotientGroup.eq]
  have hd : (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have h : ((g⁻¹ * g' : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) K).det⁻¹ *
        ((g : Matrix (Fin 2) (Fin 2) K) 0 0 * (g' : Matrix (Fin 2) (Fin 2) K) 1 0 -
          (g : Matrix (Fin 2) (Fin 2) K) 1 0 * (g' : Matrix (Fin 2) (Fin 2) K) 0 0) := by
    rw [Units.val_mul, coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv',
      adjugate_fin_two, mul_apply, Fin.sum_univ_two]
    simp
    ring
  constructor
  · intro hb
    have h0 : ((g⁻¹ * g' : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 :=
      hb (show (0 : Fin 2) < 1 by decide)
    rw [h0, eq_comm, mul_eq_zero, sub_eq_zero] at h
    exact h.resolve_left (inv_ne_zero hd)
  · intro he i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    show ((g⁻¹ * g' : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    rw [h, he, sub_self, mul_zero]

/-- The points of the line are different. -/
theorem lineFlag_injective : Function.Injective (lineFlag (K := K)) := fun z z' h => by
  have := flag_eq_iff_det.1 h
  simpa [lineFrame] using this

/-- No point of the line is at infinity. -/
theorem lineFlag_ne_infinity (z : K) : lineFlag z ≠ infinityFlag K := fun h => by
  simpa [lineFrame] using flag_eq_iff_det.1 h

/-- A flag is at infinity or a point of the line. -/
theorem eq_infinity_or_lineFlag (F : Flag K 2) : F = infinityFlag K ∨ ∃ z, F = lineFlag z := by
  induction F using QuotientGroup.induction_on with
  | H g =>
    by_cases h : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    · exact .inl (flag_eq_iff_det.2 (by simp [h]))
    · refine .inr ⟨(g : Matrix (Fin 2) (Fin 2) K) 0 0 / (g : Matrix (Fin 2) (Fin 2) K) 1 0,
        flag_eq_iff_det.2 ?_⟩
      simp [lineFrame]
      field_simp

/-- An element that fixes infinity is affine on the line. -/
theorem exists_affine_of_smul_eq {A : PGL(2, K)} (h : A • infinityFlag K = infinityFlag K) :
    ∃ a b : K, a ≠ 0 ∧ ∀ z, A • lineFlag z = lineFlag (a * z + b) := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective A
  have h0 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    have : ((g * 1 : GL (Fin 2) K) : Flag K 2) = infinityFlag K := h
    simpa [eq_comm] using flag_eq_iff_det.1 this
  have hd := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [det_fin_two, h0, mul_zero, sub_zero, mul_ne_zero_iff] at hd
  refine ⟨(g : Matrix (Fin 2) (Fin 2) K) 0 0 / (g : Matrix (Fin 2) (Fin 2) K) 1 1,
    (g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 1,
    div_ne_zero hd.1 hd.2, fun z => ?_⟩
  show ((g * lineFrame z : GL (Fin 2) K) : Flag K 2) = _
  refine flag_eq_iff_det.2 ?_
  simp [lineFrame, mul_apply, Fin.sum_univ_two, h0]
  field_simp [hd.2]

/-- The edge function with the first flag at infinity. -/
theorem edgeCoordinate_infinity_lineFlag (x w v : K) :
    edgeCoordinate ![infinityFlag K, lineFlag x, lineFlag w, lineFlag v] 1 =
      (x - w) / (w - v) := by
  have e : (![infinityFlag K, lineFlag x, lineFlag w, lineFlag v] : Fin 4 → Flag K 2) =
      fun i => ((![1, lineFrame x, lineFrame w, lineFrame v] i : GL (Fin 2) K) : Flag K 2) := by
    funext i; fin_cases i <;> rfl
  rw [e, edgeCoordinate_two]
  simp [lineFrame]

/-- The edge function of four points of the line. -/
theorem edgeCoordinate_lineFlag (u x w v : K) :
    edgeCoordinate ![lineFlag u, lineFlag x, lineFlag w, lineFlag v] 1 =
      (u - v) * (x - w) / ((w - v) * (u - x)) := by
  have e : (![lineFlag u, lineFlag x, lineFlag w, lineFlag v] : Fin 4 → Flag K 2) =
      fun i => ((![lineFrame u, lineFrame x, lineFrame w, lineFrame v] i : GL (Fin 2) K) :
        Flag K 2) := by
    funext i; fin_cases i <;> rfl
  rw [e, edgeCoordinate_two]
  simp [lineFrame]

end GarsideBaxter.DonaldsonThomas
