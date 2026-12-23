/-
The lists of unknowns and equations of problems with pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OneLevel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PieceValues
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Reindex

/-!
# Lists of unknowns and equations at their places

The added unknowns and equations of a problem with pieces are those of the problem, followed by
those of the pieces in their coordinates.  When blocks of equations are exchanged, the sign of a
problem changes by that of the permutation.

## Main definitions

* `KnotContact.placeImage`, `KnotContact.placeForm`: added unknowns and equations in another
  coordinate.

## Main results

* `KnotContact.EndProblem.assembled_eq_ofLists`: the lists of a problem with pieces.
* `KnotContact.EndOperator.IsCap.exchange`: blocks of equations exchanged.
-/

open FloerAnalysis.Orientation List

noncomputable section

namespace KnotContact

/-- The image of an added unknown in the coordinate `(z - y) / lam`. -/
def placeImage (y lam : ℝ) (φ : ℂ → Vec) (z : ℂ) : Vec :=
  lam⁻¹ • φ ((z - y) / lam)

/-- An added equation in the coordinate `(z - y) / lam`. -/
def placeForm (y lam : ℝ) (q : (ℂ → Vec) → ℝ) (ξ : ℂ → Vec) : ℝ :=
  q fun z => ξ (y + lam * z)

theorem placeImage_placeImage (y lam y' lam' : ℝ) (φ : ℂ → Vec) :
    placeImage y lam (placeImage y' lam' φ) = placeImage (y + lam * y') (lam * lam') φ := by
  funext z
  rcases eq_or_ne lam 0 with rfl | h
  · simp [placeImage]
  simp only [placeImage, smul_smul, mul_inv]
  congr 2
  have h : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
  push_cast
  rw [← div_div]
  congr 1
  field_simp
  ring

theorem placeForm_placeForm (y lam y' lam' : ℝ) (q : (ℂ → Vec) → ℝ) :
    placeForm y lam (placeForm y' lam' q) = placeForm (y + lam * y') (lam * lam') q := by
  funext ξ
  refine congrArg q (funext fun z => congrArg ξ ?_)
  push_cast
  ring

theorem placeImage_zero_one (φ : ℂ → Vec) : placeImage 0 1 φ = φ := by
  funext z
  simp [placeImage]

theorem placeForm_zero_one (q : (ℂ → Vec) → ℝ) : placeForm 0 1 q = q := by
  funext ξ
  simp [placeForm]

theorem placeImage_mem_discTargets {y lam : ℝ} {φ : ℂ → Vec}
    (hφ : φ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) (hlam : 0 < lam) :
    placeImage y lam φ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  have h1 : placeImage y lam φ =
      lam⁻¹ • fun z => φ ((-lam⁻¹ * y : ℝ) + (lam⁻¹ : ℝ) * z) := by
    funext z
    refine congrArg (lam⁻¹ • φ ·) ?_
    push_cast
    ring
  rw [h1]
  exact (discTargetSpace _).smul_mem _ (affine_mem_discTargets hφ (inv_pos.2 hlam) _)

theorem placeImage_comp_placeImage {y lam : ℝ} (h : lam ≠ 0) :
    placeImage (-y / lam) lam⁻¹ ∘ placeImage y lam = id := by
  funext φ
  rw [Function.comp_apply, placeImage_placeImage, inv_mul_cancel₀ h,
    show -y / lam + lam⁻¹ * y = 0 by ring, placeImage_zero_one, id]

theorem placeForm_comp_placeForm {y lam : ℝ} (h : lam ≠ 0) :
    placeForm (-y / lam) lam⁻¹ ∘ placeForm y lam = id := by
  funext q
  rw [Function.comp_apply, placeForm_placeForm, inv_mul_cancel₀ h,
    show -y / lam + lam⁻¹ * y = 0 by ring, placeForm_zero_one, id]

/-- A sequence of lists with the last one apart. -/
theorem flatten_ofFn_eq_append {α : Type*} {n : ℕ} (f : Fin n → List α) {i : Fin n}
    (hi : (i : ℕ) + 1 = n) :
    (ofFn f).flatten = (ofFn fun j => if (j : ℕ) + 1 < n then f j else []).flatten ++ f i := by
  obtain _ | n := n
  · exact i.elim0
  obtain rfl : i = Fin.last n := Fin.ext (Nat.succ_injective hi)
  rw [ofFn_succ', ofFn_succ']
  simp

/-- **The lists of a problem with pieces.** -/
theorem EndProblem.assembled_eq_ofLists {u n a : ℕ} (φ : Fin u → ℂ → Vec)
    (Q : Fin n → (ℂ → Vec) → ℝ) (Z : Fin a → EndProblem) (y lam : Fin a → ℝ)
    (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) :
    assembled φ Q Z y lam T = ofLists T.1 T.2
      (ofFn φ ++ (ofFn fun i => (ofFn (Z i).image).map (placeImage (y i) (lam i))).flatten)
      (ofFn Q ++ (ofFn fun i => (ofFn (Z i).form).map (placeForm (y i) (lam i))).flatten) := by
  simp only [map_ofFn]
  rw [← ofFn_finSigmaFinEquiv fun i => placeImage (y i) (lam i) ∘ (Z i).image,
    ← ofFn_finSigmaFinEquiv fun i => placeForm (y i) (lam i) ∘ (Z i).form, ← ofFn_fin_append,
    ← ofFn_fin_append, ofLists_ofFn]
  rfl

/-- The entries of three lists when the last two are exchanged. -/
theorem get_append_swap {α : Type*} (a b c : List α)
    (h : (a ++ b ++ c).length = (a ++ c ++ b).length)
    (h' : (a ++ c ++ b).length = a.length + c.length + b.length) (i : Fin (a ++ b ++ c).length) :
    (a ++ b ++ c).get i = (a ++ c ++ b).get ((finCongr h').symm.permCongr
      (blockRotation a.length c.length b.length) (Fin.cast h i)) := by
  have h1 : ((finCongr h').symm.permCongr (blockRotation a.length c.length b.length)
      (Fin.cast h i) : ℕ) = if (i : ℕ) < a.length then (i : ℕ) else
        a.length + ((i - a.length) + c.length) % (c.length + b.length) :=
    val_blockRotation (by lia) (Fin.cast (by simp [add_assoc]) i)
  rw [get_eq_getElem, get_eq_getElem]
  simp only [h1]
  have hi : (i : ℕ) < a.length + b.length + c.length := by simpa [add_assoc] using i.2
  obtain ⟨i, hi'⟩ := i
  dsimp only at hi ⊢
  split_ifs with h2
  · rw [getElem_append_left (by rw [length_append]; lia), getElem_append_left h2,
      getElem_append_left (by rw [length_append]; lia), getElem_append_left h2]
  · rcases lt_or_ge i (a.length + b.length) with h3 | h3
    · have h4 : (i - a.length + c.length) % (c.length + b.length) = i - a.length + c.length :=
        Nat.mod_eq_of_lt (by lia)
      rw [getElem_append_left (by rw [length_append]; lia), getElem_append_right (by lia)]
      simp only [h4]
      rw [getElem_append_right (by rw [length_append]; lia)]
      congr 1
      rw [length_append]
      lia
    · have h4 : (i - a.length + c.length) % (c.length + b.length) = i - a.length - b.length := by
        rw [Nat.mod_eq_sub_mod (by lia), Nat.mod_eq_of_lt (by lia)]
        lia
      rw [getElem_append_right (by rw [length_append]; lia)]
      simp only [h4]
      rw [getElem_append_left (by rw [length_append]; lia), getElem_append_right (by lia)]
      congr 1
      rw [length_append]
      lia

namespace EndOperator.IsCap

variable {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {top : EndOperator} {r : Vec}
  {l : List (ℂ → Vec)} {a b c : List ((ℂ → Vec) → ℝ)} {N : ℕ} {A M δ : ℝ} {σ : ℤˣ}

private theorem exchange_last (htop : top.IsCap r)
    (h : let Z := EndProblem.ofLists F B l (a ++ c ++ b)
      Z.IsComparable top r ∧ Z.HasSign top r σ ∧ Z.IsPiece N A M δ) :
    let Z := EndProblem.ofLists F B l (a ++ b ++ c)
    Z.IsComparable top r ∧ Z.HasSign top r ((-1) ^ (b.length * c.length) * σ) ∧
      Z.IsPiece N A M δ := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := htop.exists_realisation
  have h0 : (a ++ b ++ c).length = (a ++ c ++ b).length := by simp; lia
  have h' : (a ++ c ++ b).length = a.length + c.length + b.length := by simp; lia
  let q : Equiv.Perm (Fin (EndProblem.ofLists F B l (a ++ c ++ b)).equations) :=
    (finCongr h').symm.permCongr (blockRotation a.length c.length b.length)
  have hq (i) : (EndProblem.ofLists F B l (a ++ b ++ c)).form i =
    (EndProblem.ofLists F B l (a ++ c ++ b)).form (q (Fin.cast h0 i)) :=
      get_append_swap a b c h0 h' i
  have h1 := h.2.1.reindex R htop.isFramed h.1 (P' := .ofLists F B l (a ++ b ++ c)) rfl rfl rfl h0
    1 q (fun j => rfl) hq
  have h2 : Equiv.Perm.sign q = (-1) ^ (b.length * c.length) :=
    (Equiv.Perm.sign_permCongr _ _).trans (Units.ext (by
      rw [sign_blockRotation]
      push_cast
      rfl))
  rw [map_one, mul_one, h2] at h1
  exact ⟨h.1.reindex rfl rfl (.refl _) ((finCongr h0).trans q) (fun j => rfl) hq, h1,
    h.2.2.reindex (.refl _) ((finCongr h0).trans q) rfl rfl (fun j => rfl) hq⟩

/-- **Blocks of equations exchanged.** -/
theorem exchange (htop : top.IsCap r) {d : List ((ℂ → Vec) → ℝ)}
    (h : let Z := EndProblem.ofLists F B l (a ++ c ++ (b ++ d))
      Z.IsComparable top r ∧ Z.HasSign top r σ ∧ Z.IsPiece N A M δ) :
    let Z := EndProblem.ofLists F B l (a ++ b ++ (c ++ d))
    Z.IsComparable top r ∧ Z.HasSign top r ((-1) ^ (b.length * c.length) * σ) ∧
      Z.IsPiece N A M δ := by
  have h1 := htop.exchange_last h
  rw [← append_assoc a b d] at h1
  have h2 := htop.exchange_last h1
  rw [append_assoc (a ++ b) c d, ← mul_assoc, ← pow_add, length_append] at h2
  have h3 : c.length * d.length + (b.length + d.length) * c.length =
    b.length * c.length + 2 * (c.length * d.length) := by ring
  rwa [h3, pow_add, (even_two_mul _).neg_one_pow, mul_one] at h2

end EndOperator.IsCap

end KnotContact

end
