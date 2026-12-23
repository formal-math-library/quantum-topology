/-
The closed braid of two words side by side is the product of the two closed braids.
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.ConfLoopClosure
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Decoration
import Canon.Lemmas.Homfly.FramedSkein.Spanning.ShellRetract
import Canon.Lemmas.Homfly.FramedSkein.Spanning.SideBySideStrands
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Stack

/-!
# Closed braids side by side

Two blocks of strands which keep apart in the radius can be moved apart in the height.  So in
the skein algebra of the annulus the closed braid of two words side by side is the product of the
two closed braids.

## Main results

* `Homfly.TorusLoop.decorate_closure_sideBySide`: the identity on the torus.
* `Homfly.FramedAnnulus.closure_sideBySide`: the identity in the annulus.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped ContDiff

variable {a b : ℕ} (u : List (Fin (a - 1) × Bool)) (v : List (Fin (b - 1) × Bool))

/-- The radius of the strands of the first block. -/
def firstR (k : Fin a) (θ : ℝ) : ℝ := (strandPos (sideBySide u v) (Fin.castAdd b k) θ).1

/-- The height of the strands of the first block. -/
def firstZ (k : Fin a) (θ : ℝ) : ℝ := (strandPos (sideBySide u v) (Fin.castAdd b k) θ).2

/-- The radius of the strands of the last block. -/
def lastR (k : Fin b) (θ : ℝ) : ℝ := (strandPos (sideBySide u v) (Fin.natAdd a k) θ).1

/-- The height of the strands of the last block. -/
def lastZ (k : Fin b) (θ : ℝ) : ℝ := (strandPos (sideBySide u v) (Fin.natAdd a k) θ).2

/-- The first block is a loop of configurations. -/
theorem isConfLoop_first : IsConfLoop (strandPerm u) (firstR u v) (firstZ u v) where
  contDiff_r _ := (contDiff_strandPos _ _).fst
  contDiff_z _ := (contDiff_strandPos _ _).snd
  pos k θ := lt_of_lt_of_le one_pos (one_le_strandPos_fst _ _ θ)
  inj θ k l e e' := Fin.castAdd_injective a b (strandPos_injective _ θ (Prod.ext e e'))
  shift_r k θ := by rw [firstR, firstR, strandPos_add_two_pi, strandPerm_sideBySide_castAdd]
  shift_z k θ := by rw [firstZ, firstZ, strandPos_add_two_pi, strandPerm_sideBySide_castAdd]

/-- The last block is a loop of configurations. -/
theorem isConfLoop_last : IsConfLoop (strandPerm v) (lastR u v) (lastZ u v) where
  contDiff_r _ := (contDiff_strandPos _ _).fst
  contDiff_z _ := (contDiff_strandPos _ _).snd
  pos k θ := lt_of_lt_of_le one_pos (one_le_strandPos_fst _ _ θ)
  inj θ k l e e' := Fin.natAdd_injective b a (strandPos_injective _ θ (Prod.ext e e'))
  shift_r k θ := by rw [lastR, lastR, strandPos_add_two_pi, strandPerm_sideBySide_natAdd]
  shift_z k θ := by rw [lastZ, lastZ, strandPos_add_two_pi, strandPerm_sideBySide_natAdd]

/-- The depth of a point of the first turn. -/
def sideDepth (θ : ℝ) : ℝ := (u.length + v.length : ℕ) * (θ / (2 * Real.pi))

/-- The first block over the first turn. -/
theorem first_of_mem (k : Fin a) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    firstR u v k θ = ((a + b : ℕ) : ℝ) - (strand u k (sideDepth u v θ)).re ∧
      firstZ u v k θ = -(strand u k (sideDepth u v θ)).im := by
  rw [firstR, firstZ, strandPos_of_mem_Icc _ _ hθ.1 hθ.2, strand_sideBySide_castAdd,
    length_sideBySide]
  exact ⟨rfl, rfl⟩

/-- The last block over the first turn. -/
theorem last_of_mem (k : Fin b) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    lastR u v k θ = (b : ℝ) - (strand v k (sideDepth u v θ - u.length)).re ∧
      lastZ u v k θ = -(strand v k (sideDepth u v θ - u.length)).im := by
  rw [lastR, lastZ, strandPos_of_mem_Icc _ _ hθ.1 hθ.2, strand_sideBySide_natAdd,
    length_sideBySide]
  simp only [pagePos, Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im,
    zero_add, sideDepth]
  refine ⟨?_, trivial⟩
  push_cast
  ring

/-- The first block reads the first word. -/
theorem readsOn_first :
    ReadsOn (firstR u v) (firstZ u v) u (Equiv.refl _) 0 (2 * Real.pi) := by
  rcases eq_or_ne u [] with rfl | hne
  · refine ⟨Real.two_pi_pos, fun θ hθ k l hkl => ?_⟩
    rw [(first_of_mem [] v k hθ).1, (first_of_mem [] v l hθ).1]
    simp only [strand_nil, Complex.natCast_re]
    have : ((k : ℕ) : ℝ) < (l : ℕ) := by exact_mod_cast hkl
    linarith
  have hu : (1 : ℝ) ≤ u.length := by exact_mod_cast List.length_pos_iff.2 hne
  have hL : (0 : ℝ) < ((u.length + v.length : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) v.length]
  refine readsOn_of_strand ((a + b : ℕ) : ℝ)
    (div_pos Real.two_pi_pos hL) u _ Real.two_pi_pos ?_ (fun θ hθ k => ?_) fun θ hθ k => ?_
  · rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ hL]
    push_cast
    nlinarith [Real.two_pi_pos, Nat.cast_nonneg (α := ℝ) v.length]
  all_goals
    have e : (θ - 0) / (2 * Real.pi / ((u.length + v.length : ℕ) : ℝ)) = sideDepth u v θ := by
      rw [sideDepth]; field_simp; ring
    rw [Equiv.refl_apply, e]
  exacts [(first_of_mem u v k hθ).1, (first_of_mem u v k hθ).2]

/-- The last block reads the last word. -/
theorem readsOn_last :
    ReadsOn (lastR u v) (lastZ u v) v (Equiv.refl _) 0 (2 * Real.pi) := by
  have hidle : ∀ θ ∈ Icc 0 (2 * Real.pi), sideDepth u v θ - u.length ≤ 0 ∨ v = [] →
      ∀ k l : Fin b, k < l → lastR u v l θ < lastR u v k θ := by
    intro θ hθ hd k l hkl
    rw [(last_of_mem u v k hθ).1, (last_of_mem u v l hθ).1]
    have hk : ∀ k, (strand v k (sideDepth u v θ - u.length)).re = (k : ℕ) := fun k => by
      rcases hd with hd | rfl
      · rw [strand_of_nonpos _ _ hd, Complex.natCast_re]
      · rw [strand_nil, Complex.natCast_re]
    rw [hk, hk]
    have : ((k : ℕ) : ℝ) < (l : ℕ) := by exact_mod_cast hkl
    linarith
  rcases eq_or_ne v [] with rfl | hne
  · exact ⟨Real.two_pi_pos, fun θ hθ k l hkl => hidle θ hθ (Or.inr rfl) k l hkl⟩
  have hv : (1 : ℝ) ≤ v.length := by exact_mod_cast List.length_pos_iff.2 hne
  have hu := Nat.cast_nonneg (α := ℝ) u.length
  have hL : (0 : ℝ) < ((u.length + v.length : ℕ) : ℝ) := by
    push_cast; linarith
  set δ := 2 * Real.pi / ((u.length + v.length : ℕ) : ℝ) with hδ
  have hδ0 : 0 < δ := div_pos Real.two_pi_pos hL
  have hmul : δ * (u.length + v.length : ℝ) = 2 * Real.pi := by
    rw [hδ]; push_cast at hL ⊢; field_simp
  have hdepth : ∀ θ, sideDepth u v θ - u.length = (θ - δ * u.length) / δ := fun θ => by
    rw [sideDepth, hδ]
    field_simp
  have hstart : 0 ≤ δ * u.length := by positivity
  have hlt : δ * u.length < 2 * Real.pi := by nlinarith
  refine ReadsOn.extend_left hstart (fun θ hθ k l hkl =>
    hidle θ ⟨hθ.1, hθ.2.trans hlt.le⟩ (Or.inl ?_) k l hkl) ?_
  · rw [hdepth, div_nonpos_iff]
    exact Or.inr ⟨by linarith [hθ.2], hδ0.le⟩
  refine readsOn_of_strand (b : ℝ) hδ0 v _ hlt (by linarith) (fun θ hθ k => ?_) fun θ hθ k => ?_
  all_goals rw [Equiv.refl_apply, ← hdepth]
  · exact (last_of_mem u v k ⟨hstart.trans hθ.1, hθ.2⟩).1
  · exact (last_of_mem u v k ⟨hstart.trans hθ.1, hθ.2⟩).2

/-- Raising a block of strands which keeps its angles apart from the others does not change the
element. -/
theorem homotopic_raise {n : ℕ} {π : Equiv.Perm (Fin n)} {y h : Fin n → ℝ → ℝ} (H : IsLoop π y h)
    (c : Fin n → ℝ) (hc : ∀ k, c (π k) = c k)
    (hsep : ∀ θ k l, c k ≠ c l → Circle.exp (y k θ) ≠ Circle.exp (y l θ)) :
    Homotopic π y h y fun k θ => h k θ + c k := by
  refine Homotopic.of_pattern H H.contDiff_y (fun k => (H.contDiff_h k).add contDiff_const)
    (fun k θ => by simp) (fun k θ => by rw [H.shift_h, hc]) fun θ k l hkl => ?_
  by_cases he : Circle.exp (y k θ) = Circle.exp (y l θ)
  · left
    have e : c k = c l := by by_contra e; exact hsep θ k l e he
    rw [e, add_sub_add_right_eq_sub]
    exact mul_self_pos.2 (sub_ne_zero.2 fun e' => hkl (H.inj θ k l he e'))
  · exact Or.inr (sameGap_self fun e => he (by rw [Circle.exp_sub, div_eq_one] at e; exact e))

/-- **Closed braids side by side on the torus.** -/
theorem decorate_closure_sideBySide {R : Type*} [CommRing R] (α z δ : R) :
    TorusAlgebra.decorate α z δ 1 (FramedAnnulus.closure α z δ (sideBySide u v)) =
      TorusAlgebra.decorate α z δ 1 (FramedAnnulus.closure α z δ u) *
        TorusAlgebra.decorate α z δ 1 (FramedAnnulus.closure α z δ v) := by
  rw [← element_eq_of_readsOn (isConfLoop_first u v) (readsOn_first u v),
    ← element_eq_of_readsOn (isConfLoop_last u v) (readsOn_last u v), element_word]
  set W := sideBySide u v with hW
  have h₁ : Homotopic (strandPerm u) (fun k θ => Real.arctan (-(firstR u v k θ))) (firstZ u v)
      (fun k θ => Real.arctan (-(firstR u v k θ))) fun k θ => firstZ u v k θ + 3 :=
    homotopic_raise (isLoop_arctan (isConfLoop_first u v)) (fun _ => 3) (fun _ => rfl)
      fun _ _ _ h => absurd rfl h
  obtain ⟨Y, Z, -, -, hYZ, -, -, e₁, e₂⟩ := id h₁
  have H₁ := hYZ 1 (right_mem_Icc.2 zero_le_one)
  rw [e₁, e₂] at H₁
  rw [element_congr (loopClass_eq_of_homotopic h₁ (isLoop_arctan (isConfLoop_first u v)) H₁),
    element_mul H₁ (isLoop_arctan (isConfLoop_last u v)) fun θ i j => ?_]
  swap
  · have e1 := abs_le.1 (strand_abs_im_le W
      ((strandPerm W ^ ⌊θ / (2 * Real.pi)⌋) (Fin.castAdd b i))
      (W.length * Int.fract (θ / (2 * Real.pi))))
    have e2 := abs_le.1 (strand_abs_im_le W
      ((strandPerm W ^ ⌊θ / (2 * Real.pi)⌋) (Fin.natAdd a j))
      (W.length * Int.fract (θ / (2 * Real.pi))))
    simp only [firstZ, lastZ, ← hW, strandPos, pagePos]
    linarith
  -- the whole loop with the first block raised
  have hblock : ∀ k : Fin (a + b), ((strandPerm W k).val < a ↔ k.val < a) := fun k => by
    induction k using Fin.addCases with
    | left k => simp [hW, strandPerm_sideBySide_castAdd]
    | right k => simp [hW, strandPerm_sideBySide_natAdd]
  have hq : ∀ (q : ℤ) (k : Fin (a + b)), (((strandPerm W ^ q) k).val < a ↔ k.val < a) := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ m ih => intro k; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hblock]
    | pred m ih =>
      intro k
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hblock ((strandPerm W)⁻¹ k)]
      simp
  have hw : Homotopic (strandPerm W) (wordY W) (wordH W) (wordY W)
      fun k θ => wordH W k θ + if k.val < a then 3 else 0 := by
    refine homotopic_raise (isLoop_word W) _ (fun k => by simp only [hblock]) fun θ k l hc he => ?_
    obtain ⟨q, τ, hτ, e⟩ := exists_int_mul_add_mem_Ico θ
    rw [e, (add_turns (isLoop_word W) k τ q).1, (add_turns (isLoop_word W) l τ q).1] at he
    generalize hk₁ : (strandPerm W ^ q) k = k₁ at he
    generalize hl₁ : (strandPerm W ^ q) l = l₁ at he
    have hk₂ := hq q k
    have hl₂ := hq q l
    rw [hk₁] at hk₂
    rw [hl₁] at hl₂
    have heq : wordY W k₁ τ = wordY W l₁ τ := eq_of_exp_eq he (by
      have b1 := abs_lt.1 (abs_arctan_lt (-(strandPos W k₁ τ).1))
      have b2 := abs_lt.1 (abs_arctan_lt (-(strandPos W l₁ τ).1))
      rw [abs_lt]
      constructor <;> simp only [wordY] <;> linarith [Real.pi_pos])
    replace heq : (strandPos W k₁ τ).1 = (strandPos W l₁ τ).1 :=
      neg_injective (Real.arctan_injective heq)
    have key : ∀ (i : Fin a) (j : Fin b),
        (strandPos W (Fin.natAdd a j) τ).1 < (strandPos W (Fin.castAdd b i) τ).1 := by
      intro i j
      have hm : τ ∈ Icc 0 (2 * Real.pi) := ⟨hτ.1, hτ.2.le⟩
      have f := (first_of_mem u v i hm).1
      have g := (last_of_mem u v j hm).1
      have r1 := (strand_re_mem u i (sideDepth u v τ)).2
      have r2 := (strand_re_mem v j (sideDepth u v τ - u.length)).1
      simp only [firstR, lastR, ← hW] at f g
      push_cast at f
      linarith
    induction k₁ using Fin.addCases with
    | left i =>
      induction l₁ using Fin.addCases with
      | left j => simp at hk₂ hl₂; exact hc (by rw [if_pos hk₂, if_pos hl₂])
      | right j => exact (key i j).ne' heq
    | right i =>
      induction l₁ using Fin.addCases with
      | left j => exact (key j i).ne heq
      | right j => simp at hk₂ hl₂; exact hc (by rw [if_neg (by omega), if_neg (by omega)])
  obtain ⟨Y', Z', -, -, hYZ', -, -, e₁', e₂'⟩ := id hw
  have H := hYZ' 1 (right_mem_Icc.2 zero_le_one)
  rw [e₁', e₂'] at H
  rw [element_congr (loopClass_eq_of_homotopic hw (isLoop_word W) H)]
  refine (element_congr (loopClass_relabel _ (Equiv.refl _) _ (fun k θ => ?_) fun k θ => ?_)).symm
  · induction k using Fin.addCases <;> simp [firstR, lastR, wordY, hW]
  · induction k using Fin.addCases <;> simp [firstZ, lastZ, wordH, hW]

end Homfly.TorusLoop

namespace Homfly.FramedAnnulus

open Braid

/-- **The closed braid of two words side by side is the product of the closed braids.** -/
theorem closure_sideBySide {R : Type*} [CommRing R] (α z δ : R) {a b : ℕ}
    (u : List (Fin (a - 1) × Bool)) (v : List (Fin (b - 1) × Bool)) :
    closure α z δ (sideBySide u v) = closure α z δ u * closure α z δ v :=
  TorusAlgebra.decorate_one_injective α z δ <| by
    rw [TorusLoop.decorate_closure_sideBySide, TorusAlgebra.decorate_stack]

end Homfly.FramedAnnulus
