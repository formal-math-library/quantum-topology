/-
The braid relation with a distant colour at every weight.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.FarNatural
import Canon.Lemmas.FoamCategories.Foamation.BraidLayers
import Canon.Lemmas.FoamCategories.Foamation.CrossWindows

/-!
# Three strands, one of a colour distant from the other two

* `FoamCat.wordBounded_swap_far`: two neighbouring letters of distant colours may change places.
* `FoamCat.BraidHolds.rotate_iff`: a distant last letter may move to the front.
* `FoamCat.CrossWindow.braidHolds_above`, `FoamCat.CrossWindow.braidHolds_below`: a crossing
  passes a rung to the right, resp. left, of the uprights it touches.
* `FoamCat.braidHolds_far`: the braid relation holds with the distant colour in each place.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i j x y z : Fin (m - 1)}

/-- Neighbouring letters of distant colours may change places in a word through bounded
weights. -/
theorem wordBounded_swap_far {u v : List (Letter (Fin (m - 1)))}
    (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)
    (h : WordBounded n (u ++ (1, i) :: (1, j) :: v) lam) :
    WordBounded n (u ++ (1, j) :: (1, i) :: v) lam := by
  obtain ⟨h₁, hu⟩ := (Translation.good_append (act := act (glRoot m)) _ u).1 h
  obtain ⟨hv, h₂⟩ := (Translation.good_append (act := act (glRoot m)) v
    [((1 : ℤˣ), i), (1, j)]).1 (by simpa using h₁)
  refine (Translation.good_append (act := act (glRoot m)) _ u).2 ⟨?_, ?_⟩
  · simpa using (Translation.good_append (act := act (glRoot m)) v
      [((1 : ℤˣ), j), (1, i)]).2 ⟨hv, wordBounded_far hij h₂⟩
  · simpa only [wordAct_cons, act_E_comm i j] using hu

/-- When the last colour is distant from the other two, it may move to the front, and back. -/
theorem BraidHolds.rotate_iff (hxz : (x : ℕ) + 1 < z ∨ (z : ℕ) + 1 < x)
    (hyz : (y : ℕ) + 1 < z ∨ (z : ℕ) + 1 < y)
    (hxyz : WordBounded n [((1 : ℤˣ), x), (1, y), (1, z)] lam)
    (hzyx : WordBounded n [((1 : ℤˣ), z), (1, y), (1, x)] lam) :
    BraidHolds n k x y z lam ↔ BraidHolds n k z x y lam := by
  have hxzy : WordBounded n [((1 : ℤˣ), x), (1, z), (1, y)] lam :=
    wordBounded_swap_far (u := [(1, x)]) hyz hxyz
  have hzxy : WordBounded n [((1 : ℤˣ), z), (1, x), (1, y)] lam :=
    wordBounded_swap_far (u := []) hxz hxzy
  have hyzx : WordBounded n [((1 : ℤˣ), y), (1, z), (1, x)] lam :=
    wordBounded_swap_far (u := []) hyz.symm hzyx
  have hyxz : WordBounded n [((1 : ℤˣ), y), (1, x), (1, z)] lam :=
    wordBounded_swap_far (u := [(1, y)]) hxz.symm hyzx
  have a₁ := crossLayer_mem (k := k) (u := []) (i := z) (j := x) (v := [(1, y)]) hzxy hxzy
  have a₂ := crossLayer_mem (k := k) (u := [(1, x)]) (i := z) (j := y) (v := []) hxzy.1 hxyz.1
  have a₃ := crossLayer_mem (k := k) (u := [(1, x)]) (i := y) (j := z) (v := []) hxyz.1 hxzy.1
  have a₄ := crossLayer_mem (k := k) (u := []) (i := x) (j := z) (v := [(1, y)]) hxzy hzxy
  have b₁ := crossLayer_mem (k := k) (u := [(1, y)]) (i := x) (j := z) (v := []) hyxz.1 hyzx.1
  have b₂ := crossLayer_mem (k := k) (u := []) (i := y) (j := z) (v := [(1, x)]) hyzx hzyx
  have b₃ := crossLayer_mem (k := k) (u := []) (i := z) (j := y) (v := [(1, x)]) hzyx hyzx
  have b₄ := crossLayer_mem (k := k) (u := [(1, y)]) (i := z) (j := x) (v := []) hyzx.1 hyxz.1
  have c := crossLayer_mem (k := k) (u := []) (i := x) (j := y) (v := [(1, z)]) hxyz hyxz
  have d := crossLayer_mem (k := k) (u := [(1, z)]) (i := x) (j := y) (v := []) hzxy.1 hzyx.1
  have i₁ := crossLayer_mul_far_at (k := k) hxz.symm [] [(1, y)] hzxy
  have i₂ := crossLayer_mul_far_at (k := k) hyz.symm [(1, x)] [] hxzy.1
  have i₃ := crossLayer_mul_far_at (k := k) hyz [(1, x)] [] hxyz.1
  have i₄ := crossLayer_mul_far_at (k := k) hxz [] [(1, y)] hxzy
  have j₁ := crossLayer_mul_far_at (k := k) hxz [(1, y)] [] hyxz.1
  have j₂ := crossLayer_mul_far_at (k := k) hyz [] [(1, x)] hyzx
  have j₃ := crossLayer_mul_far_at (k := k) hyz.symm [] [(1, x)] hzyx
  have j₄ := crossLayer_mul_far_at (k := k) hxz.symm [(1, y)] [] hyzx.1
  simp only [List.cons_append, List.nil_append] at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c d i₁ i₂ i₃ i₄
  simp only [List.cons_append, List.nil_append] at j₁ j₂ j₃ j₄
  have hG := (FoamEq.mul_left a₁ i₂).mul_right a₄
  have hF := (FoamEq.mul_left a₃ i₄).mul_right a₂
  have hH := (FoamEq.mul_left b₁ j₂).mul_right b₄
  have hH' := (FoamEq.mul_left b₃ j₄).mul_right b₂
  simp only [mul_one] at hG hF hH hH'
  constructor <;> intro h
  · have e := FoamEq.turn_outer c (mul_mem_cells a₁ a₂) (one_mem_cells _ _) d (one_mem_cells _ _)
      (mul_mem_cells b₃ b₄)
      (S := crossLayer n k [(1, x)] y z [] lam * crossLayer n k [] x z [(1, y)] lam)
      (C := crossLayer n k [(1, y)] x z [] lam * crossLayer n k [] y z [(1, x)] lam)
      (by simpa only [mul_assoc] using hG.trans i₁) (by simpa only [mul_assoc] using hH.trans j₁)
      (by simpa only [BraidHolds, braidLeft, braidRight, one_mul, mul_one, mul_assoc] using h)
    simpa only [BraidHolds, braidLeft, braidRight, one_mul, mul_one, mul_assoc] using e
  · have e := FoamEq.turn_outer d (mul_mem_cells a₃ a₄) (one_mem_cells _ _) c (one_mem_cells _ _)
      (mul_mem_cells b₁ b₂)
      (S := crossLayer n k [] z x [(1, y)] lam * crossLayer n k [(1, x)] z y [] lam)
      (C := crossLayer n k [] z y [(1, x)] lam * crossLayer n k [(1, y)] z x [] lam)
      (by simpa only [mul_assoc] using hF.trans i₃) (by simpa only [mul_assoc] using hH'.trans j₃)
      (by simpa only [BraidHolds, braidLeft, braidRight, one_mul, mul_one, mul_assoc] using h.symm)
    simpa only [BraidHolds, braidLeft, braidRight, one_mul, mul_one, mul_assoc] using e.symm

/-- The crossing of two colours passes a rung to the right of the uprights it touches. -/
theorem CrossWindow.braidHolds_above (W : CrossWindow n k x y lam) (hxz : (x : ℕ) + 1 < z)
    (hyz : (y : ℕ) + 1 < z) (hxyz : WordBounded n [((1 : ℤˣ), x), (1, y), (1, z)] lam)
    (hzyx : WordBounded n [((1 : ℤˣ), z), (1, y), (1, x)] lam) : BraidHolds n k x y z lam := by
  have hxzy : WordBounded n [((1 : ℤˣ), x), (1, z), (1, y)] lam :=
    wordBounded_swap_far (u := [(1, x)]) (.inl hyz) hxyz
  have hzxy : WordBounded n [((1 : ℤˣ), z), (1, x), (1, y)] lam :=
    wordBounded_swap_far (u := []) (.inl hxz) hxzy
  have hyzx : WordBounded n [((1 : ℤˣ), y), (1, z), (1, x)] lam :=
    wordBounded_swap_far (u := []) (.inr hyz) hzyx
  have hyxz : WordBounded n [((1 : ℤˣ), y), (1, x), (1, z)] lam :=
    wordBounded_swap_far (u := [(1, y)]) (.inr hxz) hyzx
  obtain ⟨h₀, hz, hyz', hxyz'⟩ := wordBounded_three_iff.1 hxyz
  obtain ⟨-, hy, hxy, hzxy'⟩ := wordBounded_three_iff.1 hzxy
  obtain ⟨-, hx, hyx, -⟩ := wordBounded_three_iff.1 hzyx
  obtain ⟨-, -, hxz', hyxz'⟩ := wordBounded_three_iff.1 hyxz
  obtain ⟨L', c, d, R, hd, hL', hc, -⟩ := exists_cut z h₀ hz
  obtain ⟨K, rfl, hR⟩ : ∃ K, L' = W.L ++ W.P ++ K ∧ W.R = K ++ c :: (d + 1) :: R := by
    have e := W.labels_eq.symm.trans hd
    rcases List.append_eq_append_iff.1 e with ⟨K, e₁, e₂⟩ | ⟨K, e₁, e₂⟩
    · exact ⟨K, e₁, e₂⟩
    · have := congrArg List.length e₁
      have := W.right_le
      simp only [List.length_append] at *
      obtain rfl : K = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨[], by simpa using e₁.symm, by simpa using e₂.symm⟩
  have hs := congrArg List.length W.source
  have ht := congrArg List.length W.target
  have hts := congrArg List.length W.between_target
  have hss := congrArg List.length W.between_source
  have l₁ := W.length₁
  have l₂ := W.length₂
  have l₃ := W.length₃
  have l₄ := W.length₄
  simp only [List.length_append, List.length_cons, List.length_nil] at hs ht hts hss l₁ l₂ l₃ l₄ hL'
  obtain ⟨wz, ez⟩ := rungWord_of_cut (by simp; omega) hd h₀ hz
  obtain ⟨wy, ey⟩ := rungWord_of_cut (L := W.L ++ W.A₂) (a := W.a₂) (b := W.b₂)
    (R := W.B₂ ++ K ++ c :: (d + 1) :: R) W.length₂ (hd.trans (by simp [W.source])) h₀ hy
  obtain ⟨wx, ex⟩ := rungWord_of_cut (L := W.L ++ W.A₄) (a := W.a₄) (b := W.b₄)
    (R := W.B₄ ++ K ++ c :: (d + 1) :: R) W.length₄ (hd.trans (by simp [W.target])) h₀ hx
  have ey' : labels (act (glRoot m) (1, y) lam) =
      W.L ++ W.A₁ ++ W.a₁ :: (W.b₁ + 1) :: (W.B₁ ++ K ++ c :: (d + 1) :: R) := by
    rw [ey]
    simpa using congrArg (fun t => W.L ++ t ++ (K ++ c :: (d + 1) :: R)) W.between_source
  have ex' : labels (act (glRoot m) (1, x) lam) =
      W.L ++ W.A₃ ++ W.a₃ :: (W.b₃ + 1) :: (W.B₃ ++ K ++ c :: (d + 1) :: R) := by
    rw [ex]
    simpa using congrArg (fun t => W.L ++ t ++ (K ++ c :: (d + 1) :: R)) W.between_target
  obtain ⟨wzy, ezy⟩ := rungWord_of_cut (L := W.L ++ W.A₂) (a := W.a₂) (b := W.b₂)
    (R := W.B₂ ++ K ++ (c + 1) :: d :: R) W.length₂ (ez.trans (by simp [W.source])) hz hyz'
  obtain ⟨wzx, ezx⟩ := rungWord_of_cut (L := W.L ++ W.A₄) (a := W.a₄) (b := W.b₄)
    (R := W.B₄ ++ K ++ (c + 1) :: d :: R) W.length₄ (ez.trans (by simp [W.target])) hz hxz'
  have ezy' : labels (act (glRoot m) (1, y) (act (glRoot m) (1, z) lam)) =
      W.L ++ W.A₁ ++ W.a₁ :: (W.b₁ + 1) :: (W.B₁ ++ K ++ (c + 1) :: d :: R) := by
    rw [ezy]
    simpa using congrArg (fun t => W.L ++ t ++ (K ++ (c + 1) :: d :: R)) W.between_source
  have ezx' : labels (act (glRoot m) (1, x) (act (glRoot m) (1, z) lam)) =
      W.L ++ W.A₃ ++ W.a₃ :: (W.b₃ + 1) :: (W.B₃ ++ K ++ (c + 1) :: d :: R) := by
    rw [ezx]
    simpa using congrArg (fun t => W.L ++ t ++ (K ++ (c + 1) :: d :: R)) W.between_target
  obtain ⟨wzyx, -⟩ := rungWord_of_cut W.length₁ ezy' hyz' hxyz'
  obtain ⟨wzxy, -⟩ := rungWord_of_cut W.length₃ ezx' hxz' hyxz'
  obtain ⟨wxy, exy⟩ := rungWord_of_cut W.length₁ ey' hy hxy
  obtain ⟨wyx, -⟩ := rungWord_of_cut W.length₃ ex' hx hyx
  obtain ⟨wyxz, -⟩ := rungWord_of_cut (i := z)
    (L := W.L ++ W.A₁ ++ [W.a₁ + 1, W.b₁] ++ W.B₁ ++ K) (a := c) (b := d) (R := R)
    (by simp; omega) (exy.trans (by simp)) hxy hzxy'
  have c₁ := W.image (L' := W.L) (R' := K ++ [c + 1, d] ++ R) rfl (ez.trans (by simp))
  have c₂ := W.image (L' := W.L) (R' := K ++ [c, d + 1] ++ R) rfl (hd.trans (by simp))
  have f₁ := crossFoam_far_of_cut k (i := x) (j := z) (L := W.L ++ W.A₄) (a := W.a₄) (b := W.b₄)
    (K := W.B₄ ++ K) (c := c) (d := d) (R := R) W.length₄ (by simp; omega)
    (hd.trans (by simp [W.target]))
  have f₂ := crossFoam_far_of_cut k (i := y) (j := z) (L := W.L ++ W.A₃) (a := W.a₃) (b := W.b₃)
    (K := W.B₃ ++ K) (c := c) (d := d) (R := R) W.length₃ (by simp; omega) (ex'.trans (by simp))
  have f₃ := crossFoam_far_of_cut k (i := y) (j := z) (L := W.L ++ W.A₂) (a := W.a₂) (b := W.b₂)
    (K := W.B₂ ++ K) (c := c) (d := d) (R := R) W.length₂ (by simp; omega)
    (hd.trans (by simp [W.source]))
  have f₄ := crossFoam_far_of_cut k (i := x) (j := z) (L := W.L ++ W.A₁) (a := W.a₁) (b := W.b₁)
    (K := W.B₁ ++ K) (c := c) (d := d) (R := R) W.length₁ (by simp; omega) (ey'.trans (by simp))
  have ho : weightLabels n lam = some (eraseZeros (W.L ++ W.P ++ K ++ [c, d + 1] ++ R)) := by
    rw [weightLabels, if_pos h₀, hd]
    simp
  have nat := crossFarFoam_natural_left (k := k) (d := d) W.L W.A₁ W.B₁ W.A₂ W.B₂ W.A₃ W.B₃ W.A₄
    W.B₄ K R W.le₁ W.le₂ W.le₃ W.le₄ hc (congrArg eraseZeros W.source)
    (congrArg eraseZeros W.between_source) (congrArg eraseZeros W.target)
    (congrArg eraseZeros W.between_target) (congrArg eraseZeros W.top) W.mem
  simp only [BraidHolds, braidLeft, braidRight, crossLayer, rungWord_cons _ [_, _],
    rungWord_cons _ [_], rungWord_nil, wordAct_cons, wordAct_nil, ho, wz, wy, wx, wzy, wzyx,
    wzxy, wyx, act_E_comm y x, wyxz, c₁, c₂, f₁, f₂, f₃, f₄] at nat ⊢
  simpa only [List.append_assoc, mul_assoc] using nat

/-- The crossing of two colours passes a rung to the left of the uprights it touches. -/
theorem CrossWindow.braidHolds_below (W : CrossWindow n k x y lam) (hxz : (z : ℕ) + 1 < x)
    (hyz : (z : ℕ) + 1 < y) (hzxy : WordBounded n [((1 : ℤˣ), z), (1, x), (1, y)] lam)
    (hyxz : WordBounded n [((1 : ℤˣ), y), (1, x), (1, z)] lam) : BraidHolds n k z x y lam := by
  have hxzy : WordBounded n [((1 : ℤˣ), x), (1, z), (1, y)] lam :=
    wordBounded_swap_far (u := []) (.inl hxz) hzxy
  have hxyz : WordBounded n [((1 : ℤˣ), x), (1, y), (1, z)] lam :=
    wordBounded_swap_far (u := [(1, x)]) (.inl hyz) hxzy
  have hyzx : WordBounded n [((1 : ℤˣ), y), (1, z), (1, x)] lam :=
    wordBounded_swap_far (u := [(1, y)]) (.inr hxz) hyxz
  have hzyx : WordBounded n [((1 : ℤˣ), z), (1, y), (1, x)] lam :=
    wordBounded_swap_far (u := []) (.inr hyz) hyzx
  obtain ⟨h₀, hz, hyz', hxyz'⟩ := wordBounded_three_iff.1 hxyz
  obtain ⟨-, hy, hxy, hzxy'⟩ := wordBounded_three_iff.1 hzxy
  obtain ⟨-, hx, hyx, -⟩ := wordBounded_three_iff.1 hzyx
  obtain ⟨-, -, hxz', hyxz'⟩ := wordBounded_three_iff.1 hyxz
  obtain ⟨L, c, d, R', hd, hL, hc, -⟩ := exists_cut z h₀ hz
  obtain ⟨K, hWL, hd'⟩ : ∃ K, W.L = L ++ c :: (d + 1) :: K ∧
      labels lam = L ++ c :: (d + 1) :: (K ++ W.P ++ W.R) := by
    have e : L ++ [c, d + 1] ++ R' = W.L ++ (W.P ++ W.R) := by
      simpa using hd.symm.trans W.labels_eq
    have := W.le_left
    rcases List.append_eq_append_iff.1 e with ⟨K, e₁, e₂⟩ | ⟨K, e₁, e₂⟩
    · exact ⟨K, by simpa using e₁, hd.trans (by simp [e₂])⟩
    · have := congrArg List.length e₁
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      obtain rfl : K = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨[], by simpa using e₁.symm, hd.trans (by simp at e₂; simp [e₂])⟩
  have l₁ := W.length₁
  have l₂ := W.length₂
  have l₃ := W.length₃
  have l₄ := W.length₄
  simp only [hWL, List.length_append, List.length_cons] at l₁ l₂ l₃ l₄
  obtain ⟨wz, ez⟩ := rungWord_of_cut hL hd' h₀ hz
  obtain ⟨wy, ey⟩ := rungWord_of_cut (i := y) (L := L ++ [c, d + 1] ++ K ++ W.A₂) (a := W.a₂)
    (b := W.b₂) (R := W.B₂ ++ W.R) (by simp; omega) (hd'.trans (by simp [W.source])) h₀ hy
  obtain ⟨wx, ex⟩ := rungWord_of_cut (i := x) (L := L ++ [c, d + 1] ++ K ++ W.A₄) (a := W.a₄)
    (b := W.b₄) (R := W.B₄ ++ W.R) (by simp; omega) (hd'.trans (by simp [W.target])) h₀ hx
  have ey' : labels (act (glRoot m) (1, y) lam) =
      L ++ [c, d + 1] ++ K ++ W.A₁ ++ W.a₁ :: (W.b₁ + 1) :: (W.B₁ ++ W.R) := by
    rw [ey]
    simpa using congrArg (fun t => L ++ [c, d + 1] ++ K ++ t ++ W.R) W.between_source
  have ex' : labels (act (glRoot m) (1, x) lam) =
      L ++ [c, d + 1] ++ K ++ W.A₃ ++ W.a₃ :: (W.b₃ + 1) :: (W.B₃ ++ W.R) := by
    rw [ex]
    simpa using congrArg (fun t => L ++ [c, d + 1] ++ K ++ t ++ W.R) W.between_target
  obtain ⟨-, ezy⟩ := rungWord_of_cut (i := y) (L := L ++ [c + 1, d] ++ K ++ W.A₂) (a := W.a₂)
    (b := W.b₂) (R := W.B₂ ++ W.R) (by simp; omega) (ez.trans (by simp [W.source])) hz hyz'
  obtain ⟨wzx, ezx⟩ := rungWord_of_cut (i := x) (L := L ++ [c + 1, d] ++ K ++ W.A₄) (a := W.a₄)
    (b := W.b₄) (R := W.B₄ ++ W.R) (by simp; omega) (ez.trans (by simp [W.target])) hz hxz'
  have ezy' : labels (act (glRoot m) (1, y) (act (glRoot m) (1, z) lam)) =
      L ++ [c + 1, d] ++ K ++ W.A₁ ++ W.a₁ :: (W.b₁ + 1) :: (W.B₁ ++ W.R) := by
    rw [ezy]
    simpa using congrArg (fun t => L ++ [c + 1, d] ++ K ++ t ++ W.R) W.between_source
  have ezx' : labels (act (glRoot m) (1, x) (act (glRoot m) (1, z) lam)) =
      L ++ [c + 1, d] ++ K ++ W.A₃ ++ W.a₃ :: (W.b₃ + 1) :: (W.B₃ ++ W.R) := by
    rw [ezx]
    simpa using congrArg (fun t => L ++ [c + 1, d] ++ K ++ t ++ W.R) W.between_target
  obtain ⟨wzyx, -⟩ := rungWord_of_cut (i := x) (by simp; omega) ezy' hyz' hxyz'
  obtain ⟨wzxy, -⟩ := rungWord_of_cut (i := y) (by simp; omega) ezx' hxz' hyxz'
  obtain ⟨wxy, exy⟩ := rungWord_of_cut (i := x) (by simp; omega) ey' hy hxy
  obtain ⟨wyxz, -⟩ := rungWord_of_cut (i := z) (L := L) (a := c) (b := d)
    (R := K ++ W.A₁ ++ (W.a₁ + 1) :: W.b₁ :: (W.B₁ ++ W.R)) hL (exy.trans (by simp)) hxy hzxy'
  have c₁ := W.image (L' := L ++ [c + 1, d] ++ K) (R' := W.R) (by simp [hWL])
    (ez.trans (by simp))
  have c₂ := W.image (L' := L ++ [c, d + 1] ++ K) (R' := W.R) (by simp [hWL])
    (hd'.trans (by simp))
  have f₁ := crossFoam_far_of_cut k (i := z) (j := x) (L := L) (a := c) (b := d)
    (K := K ++ W.A₁) (c := W.a₁) (d := W.b₁) (R := W.B₁ ++ W.R) hL (by simp; omega)
    (ey'.trans (by simp))
  have f₂ := crossFoam_far_of_cut k (i := z) (j := y) (L := L) (a := c) (b := d)
    (K := K ++ W.A₂) (c := W.a₂) (d := W.b₂) (R := W.B₂ ++ W.R) hL (by simp; omega)
    (hd'.trans (by simp [W.source]))
  have f₃ := crossFoam_far_of_cut k (i := z) (j := y) (L := L) (a := c) (b := d)
    (K := K ++ W.A₃) (c := W.a₃) (d := W.b₃) (R := W.B₃ ++ W.R) hL (by simp; omega)
    (ex'.trans (by simp))
  have f₄ := crossFoam_far_of_cut k (i := z) (j := x) (L := L) (a := c) (b := d)
    (K := K ++ W.A₄) (c := W.a₄) (d := W.b₄) (R := W.B₄ ++ W.R) hL (by simp; omega)
    (hd'.trans (by simp [W.target]))
  have ho : weightLabels n lam = some (eraseZeros (L ++ [c, d + 1] ++ K ++ W.P ++ W.R)) := by
    rw [weightLabels, if_pos h₀, hd']
    simp
  have nat := crossFarFoam_natural_right (k := k) (d := d) L W.A₁ W.B₁ W.A₂ W.B₂ W.A₃ W.B₃ W.A₄
    W.B₄ K W.R W.le₁ W.le₂ W.le₃ W.le₄ hc (congrArg eraseZeros W.source)
    (congrArg eraseZeros W.between_source) (congrArg eraseZeros W.target)
    (congrArg eraseZeros W.between_target) (congrArg eraseZeros W.top) W.mem
  simp only [BraidHolds, braidLeft, braidRight, crossLayer, rungWord_cons _ [_, _],
    rungWord_cons _ [_], rungWord_nil, wordAct_cons, wordAct_nil, ho, wz, wy, wx, wxy, wzx,
    wzxy, wzyx, act_E_comm z x, act_E_comm z y, wyxz, c₁, c₂, f₁, f₂, f₃, f₄] at nat ⊢
  simpa only [List.append_assoc, mul_assoc] using nat.symm

/-- The braid relation holds with a colour distant from the other two in each place. -/
theorem braidHolds_far (hxz : (x : ℕ) + 1 < z ∨ (z : ℕ) + 1 < x)
    (hyz : (y : ℕ) + 1 < z ∨ (z : ℕ) + 1 < y)
    (hxyz : WordBounded n [((1 : ℤˣ), x), (1, y), (1, z)] lam)
    (hzyx : WordBounded n [((1 : ℤˣ), z), (1, y), (1, x)] lam) :
    BraidHolds n k x y z lam ∧ BraidHolds n k z x y lam ∧ BraidHolds n k x z y lam := by
  have hxzy : WordBounded n [((1 : ℤˣ), x), (1, z), (1, y)] lam :=
    wordBounded_swap_far (u := [(1, x)]) hyz hxyz
  have hzxy : WordBounded n [((1 : ℤˣ), z), (1, x), (1, y)] lam :=
    wordBounded_swap_far (u := []) hxz hxzy
  have hyzx : WordBounded n [((1 : ℤˣ), y), (1, z), (1, x)] lam :=
    wordBounded_swap_far (u := []) hyz.symm hzyx
  have hyxz : WordBounded n [((1 : ℤˣ), y), (1, x), (1, z)] lam :=
    wordBounded_swap_far (u := [(1, y)]) hxz.symm hyzx
  have hzy : z ≠ y := fun h => by subst h; omega
  have hrot := BraidHolds.rotate_iff (k := k) hxz hyz hxyz hzyx
  suffices h : BraidHolds n k x y z lam from
    ⟨h, hrot.1 h, (hrot.1 h).swap_left hxz.symm hzy hzxy hyxz⟩
  by_cases habove : (x : ℕ) + 1 < z ∧ (y : ℕ) + 1 < z
  · obtain ⟨W⟩ := nonempty_crossWindow (k := k) hzxy.1 hzyx.1
    exact W.braidHolds_above habove.1 habove.2 hxyz hzyx
  by_cases hbelow : (z : ℕ) + 1 < x ∧ (z : ℕ) + 1 < y
  · obtain ⟨W⟩ := nonempty_crossWindow (k := k) hzxy.1 hzyx.1
    exact hrot.2 (W.braidHolds_below hbelow.1 hbelow.2 hzxy hyxz)
  -- now all three colours are distant from each other and `z` is the middle one
  obtain ⟨W⟩ := nonempty_crossWindow (k := k) hxyz.1 hxzy.1
  rcases hxz with hlt | hlt
  · exact W.braidHolds_below (by omega) hlt hxyz hzyx
  · exact (BraidHolds.rotate_iff (.inl (by omega)) (.inl hlt) hyzx hxzy).1
      (W.braidHolds_above (by omega) hlt hyzx hxzy)

end FoamCat
