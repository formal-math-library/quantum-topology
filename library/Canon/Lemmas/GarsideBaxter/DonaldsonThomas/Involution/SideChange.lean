import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideFactor
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.DualFrames

/-!
# The change of a triangle at a side on passing to the dual flags

Along a side the factor by which a triangle changes the edge function on passing to the dual
flags, with the ends of the side exchanged, does not depend on frames; the edge function of the
dual quadrilateral is that of the quadrilateral times the factors of its two triangles.

## Main definition

* `GarsideBaxter.DonaldsonThomas.Involution.sideChange`: the factor of a triangle at a side.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.sideChange_mul`: it only depends on the flags.
* `GarsideBaxter.DonaldsonThomas.Involution.edgeCoordinate_dualFrame`: the edge function of the
  dual quadrilateral.
-/

open Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {K : Type*} [Field K] {m : ℕ}

/-- The factor of a triangle in the change of the edge function at `a` of the side between its
first two corners, on passing to the dual flags and exchanging the ends of the side; the minors
of the side make it independent of the frames. -/
def sideChange (g : Fin 3 → GL (Fin m) K) (a : ℕ) : K :=
  sideFactor (dualFrame (g 0)).val (dualFrame (g 1)).val (dualFrame (g 2)).val (m - a) *
    (frameMinor (fun i => (g i).val) (a + 1) (m - (a + 1)) 0 /
      frameMinor (fun i => (g i).val) (a - 1) (m - (a - 1)) 0) /
    sideFactor (g 0).val (g 1).val (g 2).val a

/-- A side ratio from the minors of three frames. -/
private theorem sideFactor_coe (g : Fin 3 → GL (Fin m) K) (a : ℕ) :
    sideFactor (g 0).val (g 1).val (g 2).val a =
      frameMinor (fun i => (g i).val) a (m - a - 1) 1 /
        frameMinor (fun i => (g i).val) (a - 1) (m - a) 1 := by
  have e : (fun i => (g i).val) = ![(g 0).val, (g 1).val, (g 2).val] := by
    funext i
    fin_cases i <;> rfl
  rw [sideFactor, e]

/-- The factor of a triangle at a side depends only on the flags, up to coordinates. -/
theorem sideChange_mul (A : GL (Fin m) K) (g u : Fin 3 → GL (Fin m) K)
    (hu : ∀ i, u i ∈ borelUpper m K) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    sideChange (fun i => A * g i * u i) a = sideChange g a := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, x + 1 + (y + 1) = m := ⟨m - x - 2, by omega⟩
  choose v hv hdual e using fun i => exists_dualFrame_mul A (g i) (hu i)
  have h := fun n i => diagProd_ne_zero (hu i) n
  have hdet : ∀ B : GL (Fin m) K, B.val.det ≠ 0 := fun B =>
    ((Matrix.isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero
  simp only [sideChange]
  rw [sideFactor_coe (fun i => dualFrame (A * g i * u i)),
    sideFactor_coe (fun i => dualFrame (g i)), sideFactor_coe (fun i => A * g i * u i),
    sideFactor_coe g]
  simp only [hdual, show m - (x + 1) = y + 1 by omega, show m - (x + 1 + 1) = y by omega,
    show x + 1 - 1 = x by omega, show y + 1 - 1 = y by omega, show m - x = y + 1 + 1 by omega,
    show m - (y + 1) = x + 1 by omega]
  rw [frameMinor_change _ (fun i => dualFrame (g i)) v hv (show y + 1 + x + 1 = m by omega),
    frameMinor_change _ (fun i => dualFrame (g i)) v hv (show y + (x + 1) + 1 = m by omega),
    frameMinor_change _ g u hu (show x + 1 + 1 + y + 0 = m by omega),
    frameMinor_change _ g u hu (show x + (y + 1 + 1) + 0 = m by omega),
    frameMinor_change _ g u hu (show x + 1 + y + 1 = m by omega),
    frameMinor_change _ g u hu (show x + (y + 1) + 1 = m by omega)]
  simp only [e, show m - (y + 1) = x + 1 by omega, show m - x = y + 1 + 1 by omega,
    show m - y = x + 1 + 1 by omega, show m - (x + 1) = y + 1 by omega]
  field_simp [h, hdet A, hdet (contragredientGL A)]

/-- **The edge function of the dual quadrilateral.** -/
theorem edgeCoordinate_dualFrame (q : Fin 4 → GL (Fin m) K)
    (h₁ : IsGenericTriple fun i => (![q 0, q 2, q 3] i : Flag K m))
    (h₂ : IsGenericTriple fun i => (![q 2, q 0, q 1] i : Flag K m))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = m) :
    edgeCoordinate (fun i => (dualFrame (q i) : Flag K m)) b =
      edgeCoordinate (fun i => (q i : Flag K m)) a *
        sideChange ![q 0, q 2, q 3] a * sideChange ![q 2, q 0, q 1] b := by
  have hq : (fun i => (q i : Flag K m)) = ![(q 0 : Flag K m), q 1, q 2, q 3] := by
    funext i
    fin_cases i <;> rfl
  have hd : (fun i => (dualFrame (q i) : Flag K m)) =
      ![(dualFrame (q 0) : Flag K m), dualFrame (q 1), dualFrame (q 2), dualFrame (q 3)] := by
    funext i
    fin_cases i <;> rfl
  rw [hq, hd, edgeCoordinate_eq_mul_sideFactor _ _ _ _ hb (by omega),
    edgeCoordinate_eq_mul_sideFactor _ _ _ _ ha (by omega), sideChange, sideChange]
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons,
    show m - (x + 1) = y + 1 by omega, show m - (y + 1) = x + 1 by omega,
    show m - (x + 1 + 1) = y by omega, show m - (y + 1 + 1) = x by omega,
    Nat.add_sub_cancel, show m - x = y + 1 + 1 by omega, show m - y = x + 1 + 1 by omega]
  have hswap : ∀ s t, s + t = m →
      frameMinor (fun i => ((![q 2, q 0, q 1] i : GL (Fin m) K)).val) s t 0 =
        (-1) ^ (s * t) *
          frameMinor (fun i => ((![q 0, q 2, q 3] i : GL (Fin m) K)).val) t s 0 := fun s t hst => by
    simp only [frameMinor, cons_val_zero, cons_val_one, prefixCols_zero, List.append_nil]
    have := rowsDet_append_comm [] (prefixCols (q 2).val s) (prefixCols (q 0).val t) []
      (by simp; omega)
    simpa using this
  rw [hswap _ _ (by omega), hswap _ _ (by omega)]
  have g1 := (isGenericFrames_iff _).2 h₁
  have g2 := (isGenericFrames_iff _).2 h₂
  have n1 : sideFactor (q 0).val (q 2).val (q 3).val (x + 1) ≠ 0 :=
    sideFactor_ne_zero g1 (by omega) (by omega)
  have n2 : sideFactor (q 2).val (q 0).val (q 1).val (y + 1) ≠ 0 :=
    sideFactor_ne_zero g2 (by omega) (by omega)
  have n3 := g1 (x + 1 + 1) y 0 (by omega)
  have n4 := g1 x (y + 1 + 1) 0 (by omega)
  have hs : ((-1 : K) ^ ((y + 1 + 1) * x)) = (-1) ^ (y * (x + 1 + 1)) := by
    refine neg_one_pow_congr ?_
    simp only [Nat.even_iff, mul_add, add_mul, one_mul, mul_one, mul_comm y x]
    omega
  rw [hs]
  field_simp

end GarsideBaxter.DonaldsonThomas.Involution
