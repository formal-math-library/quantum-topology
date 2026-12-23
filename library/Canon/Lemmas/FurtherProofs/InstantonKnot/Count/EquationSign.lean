/-
Operators without further unknowns and equations have the same sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent

/-!
# Signs of operators without further unknowns

## Main results

* `FurtherProofs.InstantonKnot.isInvertible_fst_comp_inr`: without parameters and conditions only
  the equation matters.
* `FurtherProofs.InstantonKnot.sign_eq_of_eq_zero`: operators without further unknowns and
  equations have the same sign.
* `FurtherProofs.InstantonKnot.sign_eq_one`: an operator which is glued from itself twice has the
  sign one.
-/

open scoped ContDiff
open Set Function Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Without parameters and conditions only the equation matters. -/
theorem isInvertible_fst_comp_inr {X Y Λ Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [Unique Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Unique Φ] {L : Λ × X →L[ℝ] Y × Φ}
    (hL : L.IsInvertible) : (.fst ℝ Y Φ ∘L L ∘L .inr ℝ Λ X : X →L[ℝ] Y).IsInvertible := by
  obtain ⟨e, rfl⟩ := hL
  refine ⟨(ContinuousLinearEquiv.uniqueProd ℝ X Λ).symm.trans
    (e.trans (ContinuousLinearEquiv.prodUnique ℝ Y Φ)), ContinuousLinearMap.ext fun x => ?_⟩
  exact congrArg (fun l => (e (l, x)).1) (Subsingleton.elim _ _)

section Signs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F}

/-- Operators without further unknowns and equations have the same sign. -/
theorem sign_eq_of_eq_zero (o : Orientation D) (z : Z) {p q : ℕ} (hp : p = 0) (hq : q = 0)
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S = D z) :
    o.sign z S = o.sign z ((D z).prodMap (.id ℝ (Fin 0 → ℝ))) := by
  subst hp hq
  refine congrArg _ (ContinuousLinearMap.ext fun x => ?_)
  obtain ⟨x, u⟩ := x
  obtain rfl := Subsingleton.elim u 0
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  exact DFunLike.congr_fun hS x

variable {Z₁ Z₂ : Type*} [TopologicalSpace Z₁] [TopologicalSpace Z₂] {D₁ : Z₁ → E →L[ℝ] F}
  {D₂ : Z₂ → E →L[ℝ] F} {ι : Type*} {l : Filter ι} [l.NeBot]
  {P : ι → Pieces E F (E × E) (F × F)} {χ : ι → Z₁ → Z₂ → ℤ}
  {Z' : ι → Type*} [∀ i, TopologicalSpace (Z' i)] {D' : ∀ i, Z' i → E →L[ℝ] F}
  {o' : ∀ i, Orientation (D' i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- **An operator which is glued from itself twice** has the sign one. -/
theorem sign_eq_one (h : Orientation.IsGlued l P χ o' o₁ o₂) {T : E →L[ℝ] F}
    (hT : T.IsInvertible) (hs : IsSplitting l P (fun _ => T) (T.prodMap T)) {z : ∀ i, Z' i}
    {z₁ : Z₁} {z₂ : Z₂} (hz : ∀ i, D' i (z i) = T) (h₁ : D₁ z₁ = T) (h₂ : D₂ z₂ = T)
    (hχ : ∀ i, χ i z₁ z₂ = 1) {o : Orientation D} {w : Z} (hw : D w = T)
    (ho : ∀ i {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      (o' i).sign (z i) S = o.sign w S)
    (ho₁ : ∀ {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), o₁.sign z₁ S = o.sign w S)
    (ho₂ : ∀ {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), o₂.sign z₂ S = o.sign w S) :
    o.sign w (T.prodMap (.id ℝ (Fin 0 → ℝ))) = 1 := by
  have hi : (T.prodMap (.id ℝ (Fin 0 → ℝ))).IsInvertible := hT.prodMap ⟨.refl ℝ _, rfl⟩
  have hc : corner (T.prodMap (.id ℝ (Fin 0 → ℝ))) = T := rfl
  obtain ⟨ε, hε, h3⟩ := h z₁ z₂ 0 0 0 0 _ _ (hc.trans h₁.symm) (hc.trans h₂.symm) hi hi
  obtain ⟨i, h4, h5⟩ := (h3.and (hs ε hε)).exists
  have h6 := h4 (z i) (by rw [hz, h₁, h₂]; exact h5)
  rw [ho, ho₁, ho₂, hz, hχ, sign_eq_of_eq_zero o w rfl rfl (Pieces.corner_glued.trans hw.symm), hw]
    at h6
  have h7 := o.sign_eq_one_or (hc.trans hw.symm) hi
  rcases h7 with h7 | h7
  · exact h7
  · rw [h7] at h6
    norm_num at h6

end Signs

end FurtherProofs.InstantonKnot
