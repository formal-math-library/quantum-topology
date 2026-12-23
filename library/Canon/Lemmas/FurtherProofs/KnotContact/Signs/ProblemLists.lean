/-
Problems with one end by the lists of their unknowns and equations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.HasSignRule

/-!
# Lists of unknowns and equations

The added unknowns and equations of a problem with one end are written as lists.  Blocks of even
length may be moved, and the sign of the problem does not change.

## Main definitions

* `KnotContact.EndProblem.ofLists F B l L`: the problem with the lists `l` and `L`.

## Main results

* `KnotContact.EndProblem.IsComparable.append_swap`, `KnotContact.EndProblem.HasSign.append_swap`:
  blocks of even length at another place.
-/

open FloerAnalysis.Orientation List SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The list of a sequence with one entry exchanged. -/
theorem ofFn_update {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (a : α) :
    ofFn (Function.update f i a) = (ofFn f).set i a := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  have hk : k < n := by simpa using h₁
  rw [List.getElem_ofFn, List.getElem_set, List.getElem_ofFn]
  obtain rfl | h := eq_or_ne i ⟨k, hk⟩
  · simp
  · rw [Function.update_of_ne h.symm, if_neg fun h' => h (Fin.ext h')]

namespace EndProblem

variable {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}

/-- The problem with the lists `l` of images of the added unknowns and `L` of added equations. -/
def ofLists (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) (l : List (ℂ → Vec))
    (L : List ((ℂ → Vec) → ℝ)) : EndProblem :=
  ⟨F, B, l.length, l.get, L.length, L.get⟩

theorem ofLists_ofFn {m n : ℕ} (ψ : Fin m → ℂ → Vec) (q : Fin n → (ℂ → Vec) → ℝ) :
    ofLists F B (ofFn ψ) (ofFn q) = ⟨F, B, m, ψ, n, q⟩ :=
  congrArg₂ (fun (x : Σ m, Fin m → ℂ → Vec) (y : Σ n, Fin n → (ℂ → Vec) → ℝ) =>
    (⟨F, B, x.1, x.2, y.1, y.2⟩ : EndProblem)) (equivSigmaTuple.apply_symm_apply ⟨m, ψ⟩)
      (equivSigmaTuple.apply_symm_apply ⟨n, q⟩)

/-- An equation exchanged. -/
theorem ofLists_set (l : List (ℂ → Vec)) (L : List ((ℂ → Vec) → ℝ)) (i : Fin L.length)
    (q : (ℂ → Vec) → ℝ) : ofLists F B l (L.set i q) =
      { ofLists F B l L with form := Function.update L.get i q } := by
  have h := ofFn_update L.get i q
  rw [ofFn_get] at h
  rw [← h, ← ofFn_get l, ofLists_ofFn, ofFn_get]
  rfl

/-- Lists in two parts. -/
theorem ofLists_append (l l' : List (ℂ → Vec)) (L L' : List ((ℂ → Vec) → ℝ)) :
    ofLists F B (l ++ l') (L ++ L') = ⟨F, B, l.length + l'.length, Fin.append l.get l'.get,
      L.length + L'.length, Fin.append L.get L'.get⟩ := by
  rw [← ofLists_ofFn, ofFn_fin_append, ofFn_fin_append, ofFn_get, ofFn_get, ofFn_get, ofFn_get]

theorem border_ofLists_append (l l' : List (ℂ → Vec)) (L L' : List ((ℂ → Vec) → ℝ)) :
    (ofLists F B (l ++ l') (L ++ L')).border =
      (ofLists F B l L).border.append (ofLists F B l' L').border := by
  rw [ofLists_append]
  refine congrArg₂ (fun Q M => (⟨l.length + l'.length, L.length + L'.length,
    Fin.append l.get l'.get, Q, M⟩ : Border (ℂ → Vec) (ℂ → Vec)))
    (funext₂ fun ξ i => ?_) (Matrix.ext fun i j => ?_)
  · change Fin.append L.get L'.get i ξ = Fin.append (fun i => L.get i ξ) (fun i => L'.get i ξ) i
    induction i using Fin.addCases <;> simp
  · have h (j : Fin (l.length + l'.length)) : Fin.addCases (motive := fun _ => ℝ) (fun _ => 0)
        (fun _ => 0) j = 0 := by induction j using Fin.addCases <;> simp
    change 0 = Fin.addCases (motive := fun _ => ℝ) (fun _ => Fin.addCases (motive := fun _ => ℝ)
      (fun _ => 0) (fun _ => 0) j) (fun _ => Fin.addCases (motive := fun _ => ℝ) (fun _ => 0)
        (fun _ => 0) j) i
    induction i using Fin.addCases <;> simp [h]

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {top : EndOperator} {r : Vec}
  {a b c : List (ℂ → Vec)} {a' b' c' : List ((ℂ → Vec) → ℝ)}

omit [CompleteSpace W] [CompleteSpace E] in
/-- Blocks of even length at another place. -/
theorem IsComparable.append_swap (R : EndRealisation top r W E)
    (h : (ofLists F B (a ++ c ++ b) (a' ++ c' ++ b')).IsComparable top r) (hb : Even b.length)
    (hb' : Even b'.length) :
    (ofLists F B (a ++ b ++ c) (a' ++ b' ++ c')).IsComparable top r ∧
      relSign (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B)
        (discSections (Fin.elim0 : Fin 0 → ℝ) F r) (discTargets (Fin.elim0 : Fin 0 → ℝ))
        (discForms (Fin.elim0 : Fin 0 → ℝ)) (ofLists F B (a ++ b ++ c) (a' ++ b' ++ c')).border
          (ofLists F B (a ++ c ++ b) (a' ++ c' ++ b')).border = 1 := by
  obtain ⟨U, hU, hD, -⟩ := h.exists_sections R
  have hf := h.isFramed
  rw [IsFramed, ← hU, ← R.coe_target, border_ofLists_append, border_ofLists_append] at hf
  obtain ⟨h1, h2⟩ := relSign_append_swap hD hf
  rw [← border_ofLists_append, ← border_ofLists_append, hU, R.coe_target] at h1
  refine ⟨⟨⟨h.isOver.1, h.isOver.2, h.isOver.3, h.isOver.4⟩, h1, h.exists_gauge, ?_⟩, ?_⟩
  · obtain ⟨ρ, hρ⟩ := h.image_far
    refine ⟨ρ, fun j z hz hr => ?_⟩
    have hj : (a ++ b ++ c).get j ∈ a ++ c ++ b := by
      have := List.get_mem (a ++ b ++ c) j
      simp only [mem_append] at this ⊢
      tauto
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hj
    exact (congrFun hi z).symm.trans (hρ i z hz hr)
  · simp only [← border_ofLists_append, hU, R.coe_target] at h2
    exact h2.trans ((hb.mul_right _).add (hb'.mul_right _)).neg_one_pow

/-- Moving blocks of even length does not change the sign. -/
theorem HasSign.append_swap (R : EndRealisation top r W E) (htop : top.IsFramed r)
    (h : (ofLists F B (a ++ c ++ b) (a' ++ c' ++ b')).IsComparable top r) (hb : Even b.length)
    (hb' : Even b'.length) {σ : ℤˣ}
    (hs : (ofLists F B (a ++ c ++ b) (a' ++ c' ++ b')).HasSign top r σ) :
    (ofLists F B (a ++ b ++ c) (a' ++ b' ++ c')).HasSign top r σ := by
  obtain ⟨h1, h2⟩ := h.append_swap R hb hb'
  rw [← one_mul σ]
  exact hs.of_eq_operator R htop h.isOver h.isFramed h1.isFramed rfl rfl h2

end EndProblem

end KnotContact

end
