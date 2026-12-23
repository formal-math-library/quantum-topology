/-
The corner signature does not depend on the labelling of a diagram.
-/
import Canon.Lemmas.Goeritz.Form
import Canon.Lemmas.Diagram.Iso

/-!
# The corner signature and relabellings

A bijection between two finite sets of points that intertwines the maps defining two spaces of
invariant functions and two weighted sums of squares gives an isometry between the restricted
forms (`Goeritz.sig_restrict_sqForm_congr`).  For two codes of a link diagram that differ by a
relabelling this shows that the corner signatures agree (`Goeritz.cornerSig_eq_of_iso`).
-/

open QuadraticMap Module

namespace Goeritz

section Abstract

variable {H H' : Type*}

/-- A bijection of the points that intertwines two maps identifies the spaces of invariant
functions. -/
def invSpaceCongr (ψ : H ≃ H') {F : H → H} {F' : H' → H'} (hF : ∀ d, F' (ψ d) = ψ (F d)) :
    invSpace F' ≃ₗ[ℝ] invSpace F where
  toFun x := ⟨fun d => (x : H' → ℝ) (ψ d), fun d => by
    show (x : H' → ℝ) (ψ (F d)) = (x : H' → ℝ) (ψ d)
    rw [← hF, x.2 (ψ d)]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun d' => (y : H → ℝ) (ψ.symm d'), fun d' => by
    show (y : H → ℝ) (ψ.symm (F' d')) = (y : H → ℝ) (ψ.symm d')
    have h : ψ.symm (F' d') = F (ψ.symm d') := by
      rw [Equiv.symm_apply_eq, ← hF, Equiv.apply_symm_apply]
    rw [h, y.2]⟩
  left_inv x := Subtype.ext (funext fun d' => by
    show (x : H' → ℝ) (ψ (ψ.symm d')) = (x : H' → ℝ) d'
    rw [Equiv.apply_symm_apply])
  right_inv y := Subtype.ext (funext fun d => by
    show (y : H → ℝ) (ψ.symm (ψ d)) = (y : H → ℝ) d
    rw [Equiv.symm_apply_apply])

/-- The value of `invSpaceCongr`. -/
theorem invSpaceCongr_apply (ψ : H ≃ H') {F : H → H} {F' : H' → H'}
    (hF : ∀ d, F' (ψ d) = ψ (F d)) (x : invSpace F') (d : H) :
    (invSpaceCongr ψ hF x : H → ℝ) d = (x : H' → ℝ) (ψ d) :=
  rfl

variable [Fintype H] [Fintype H']

/-- A bijection of the points that intertwines the maps and the weights keeps the signature of a
weighted sum of squares on the invariant functions. -/
theorem sig_restrict_sqForm_congr (ψ : H ≃ H') {F o : H → H} {F' o' : H' → H'} {w : H → ℝ}
    {w' : H' → ℝ} (hF : ∀ d, F' (ψ d) = ψ (F d)) (ho : ∀ d, o' (ψ d) = ψ (o d))
    (hw : ∀ d, w' (ψ d) = w d) :
    sig ((sqForm o' w').restrict (invSpace F')) = sig ((sqForm o w).restrict (invSpace F)) := by
  refine sig_congr ⟨{ toLinearEquiv := invSpaceCongr ψ hF, map_app' := fun x => ?_ }⟩
  show (sqForm o w).restrict (invSpace F) (invSpaceCongr ψ hF x) = _
  rw [restrict_apply, restrict_apply, sqForm_apply, sqForm_apply]
  refine Fintype.sum_equiv ψ _ _ fun d => ?_
  rw [invSpaceCongr_apply, invSpaceCongr_apply, hw, ho]

end Abstract

open Diagram

/-- The corner signature of a diagram does not depend on the labelling of its crossings and
darts. -/
theorem cornerSig_eq_of_isIsoVia {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) : cornerSig D' = cornerSig D := by
  refine sig_restrict_sqForm_congr h.dartEquiv (fun d => ?_) (fun d => ?_) (fun d => ?_)
  · rw [h.edge_dartEquiv, h.rot_dartEquiv]
  · exact h.opp_dartEquiv d
  · unfold wt
    rw [h.isOver_dartEquiv]

/-- Two codes that differ by a relabelling have the same corner signature. -/
theorem cornerSig_eq_of_iso {D D' : PD} (h : D.Iso D') : cornerSig D' = cornerSig D := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff D D').1 h
  exact cornerSig_eq_of_isIsoVia h

end Goeritz
