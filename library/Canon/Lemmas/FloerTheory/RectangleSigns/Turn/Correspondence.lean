/-
The signs of the borders of two corresponding operators on heights and sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ColumnSign

/-!
# Corresponding operators

Isomorphisms `P` of the sections and `Q` of the right-hand sides make an operator `D'` on heights
and sections correspond to `D` when `Q (D' (t, w)) = D (κ t, P w + t • Δ)`: the parts in the
sections are conjugate and the height columns differ by the factor `κ` up to the range.  If two
orientations differ by `η` on the borders carried along, then on the height alone they differ by
`η` times the sign of `κ`, and on one equation by this times the signs of the equations on
corresponding kernel vectors.

## Main definitions

* `FloerTheory.RectangleSigns.operatorEquiv`: the isomorphisms as a change of borders.

## Main results

* `FloerTheory.RectangleSigns.bijective_of_correspondence`: bijectivity corresponds.
* `FloerTheory.RectangleSigns.sign_heightBorder_of_correspondence`: the height alone.
* `FloerTheory.RectangleSigns.sign_coordinateBorder_of_correspondence`: one equation.
-/

open Set SingularInstanton FloerAnalysis
open FarTopology.InstantonClosed (BorderEquiv)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {W E W' E' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- Isomorphisms of the unknowns and the right-hand sides carry borders along. -/
def operatorEquiv (P : W' ≃L[ℝ] W) (Q : E' ≃L[ℝ] E) :
    BorderEquiv ((⊤ : Submodule ℝ W') : Set W') ((⊤ : Submodule ℝ E') : Set E') (boundedForms W')
      ((⊤ : Submodule ℝ W) : Set W) ((⊤ : Submodule ℝ E) : Set E) (boundedForms W) where
  unknown := P.toLinearEquiv
  rhs := Q.toLinearEquiv
  mem_unknown _ := Iff.rfl
  mem_rhs _ := Iff.rfl
  mem_form q := by
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨l.comp (P : W' →L[ℝ] W), funext fun u => ?_⟩
      simpa using congrFun hl (P u)
    · rintro ⟨l, rfl⟩
      exact ⟨l.comp (P.symm : W →L[ℝ] W'), rfl⟩

variable {P : W' ≃L[ℝ] W} {Q : E' ≃L[ℝ] E} {D : ℝ × W →L[ℝ] E} {D' : ℝ × W' →L[ℝ] E'} {κ : ℝ}
  {Δ : W}

/-- The operator `D'` read on the sections of `D`. -/
private def carried (P : W' ≃L[ℝ] W) (Q : E' ≃L[ℝ] E) (D' : ℝ × W' →L[ℝ] E') : ℝ × W →L[ℝ] E :=
  (Q : E' →L[ℝ] E).comp
    (D'.comp ((ContinuousLinearMap.id ℝ ℝ).prodMap (P.symm : W →L[ℝ] W')))

variable (h : ∀ t w, Q (D' (t, w)) = D (κ * t, P w + t • Δ))
include h

private theorem carried_eq (t : ℝ) (w : W) :
    carried P Q D' (t, w) = D (κ * t, w + t • Δ) := by
  simpa [carried] using h t (P.symm w)

/-- The parts in the sections are conjugate. -/
theorem apply_inr_of_correspondence (u : W') :
    D.comp (ContinuousLinearMap.inr ℝ ℝ W) (P.toLinearEquiv u) =
      Q.toLinearEquiv (D'.comp (ContinuousLinearMap.inr ℝ ℝ W') u) := by
  simpa using (h 0 u).symm

/-- Bijectivity corresponds. -/
theorem bijective_of_correspondence (hκ : κ ≠ 0) (hD : Function.Bijective D) :
    Function.Bijective D' := by
  have h1 := bijective_of_columnChange (carried_eq h) hκ hD
  have e : ∀ z : ℝ × W', D' z = Q.symm (carried P Q D' (z.1, P z.2)) := fun z => by simp [carried]
  rw [show (D' : ℝ × W' → E') = Q.symm ∘ carried P Q D' ∘ fun z => (z.1, P z.2) from funext e]
  exact Q.symm.bijective.comp (h1.comp ((Function.bijective_id.prodMap P.bijective :)))

variable {s : Border W E → ℤ} {s' : Border W' E' → ℤ} {η : ℤ}
  (hmul : ∀ f g : Border W E,
    f.IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (⊤ : Submodule ℝ W)
      (⊤ : Submodule ℝ E) (boundedForms W) →
    g.IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (⊤ : Submodule ℝ W)
      (⊤ : Submodule ℝ E) (boundedForms W) →
    s g = s f * relSign (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) ((⊤ : Submodule ℝ W) : Set W)
      (⊤ : Submodule ℝ E) (boundedForms W) f g)
  (hturn : ∀ g : Border W' E',
    g.IsFraming (D'.comp (ContinuousLinearMap.inr ℝ ℝ W')) (⊤ : Submodule ℝ W')
      (⊤ : Submodule ℝ E') (boundedForms W') →
    s ((operatorEquiv P Q).push g) = η * s' g)
include hmul hturn

/-- **The height alone**: the relation times the sign of the factor. -/
theorem sign_heightBorder_of_correspondence (hκ : κ ≠ 0) (hD : Function.Bijective D) :
    s (heightBorder D) * (SignType.sign κ : ℤ) = η * s' (heightBorder D') := by
  have hD' := bijective_of_correspondence h hκ hD
  have e : (operatorEquiv P Q).push (heightBorder D') = heightBorder (carried P Q D') := by
    have hc : carried P Q D' (1, 0) = Q (D' (1, 0)) := by simp [carried]
    simp only [heightBorder, hc]
    rfl
  have hg := (isFraming_heightBorder_iff _).2 (bijective_of_columnChange (carried_eq h) hκ hD)
  rw [comp_inr_of_columnChange (carried_eq h)] at hg
  rw [← hturn _ ((isFraming_heightBorder_iff D').2 hD'), e,
    hmul _ _ ((isFraming_heightBorder_iff D).2 hD) hg,
    relSign_heightBorder_columnChange (carried_eq h) hκ hD]

/-- **One equation**: the relation times the signs of the factor and of the equations on the
kernel vectors `(t, w)` and `(κ t, P w + t • Δ)`. -/
theorem sign_coordinateBorder_of_correspondence (hκ : κ ≠ 0) {α α' : ℝ} {g : W →L[ℝ] ℝ}
    {g' : W' →L[ℝ] ℝ}
    (hf : (coordinateBorder D α g).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W))
    (hf' : (coordinateBorder D' α' g').IsFraming (D'.comp (ContinuousLinearMap.inr ℝ ℝ W'))
      ((⊤ : Submodule ℝ W') : Set W') (⊤ : Submodule ℝ E') (boundedForms W'))
    {t : ℝ} {w : W'} (hz : D' (t, w) = 0) (hne : α' * t + g' w ≠ 0) :
    s (coordinateBorder D α g) *
        (SignType.sign (κ * (α' * t + g' w) * (α * (κ * t) + g (P w + t • Δ))) : ℤ) =
      η * s' (coordinateBorder D' α' g') := by
  have e : (operatorEquiv P Q).push (coordinateBorder D' α' g') =
      coordinateBorder (carried P Q D') α' (g'.comp (P.symm : W →L[ℝ] W')) := by
    have hc : carried P Q D' (1, 0) = Q (D' (1, 0)) := by simp [carried]
    simp only [coordinateBorder, hc]
    rfl
  have hg := ((operatorEquiv P Q).isFraming_push_iff (apply_inr_of_correspondence h) _).2 hf'
  rw [e] at hg
  rw [← hturn _ hf', e, hmul _ _ hf hg]
  congr 1
  rw [← comp_inr_of_columnChange (carried_eq h)] at hg
  rw [relSign_coordinateBorder_columnChange (carried_eq h) hκ hf hg (t := t) (w := P w)
    (by simp [carried, hz]) (by simpa using hne)]
  simp

end FloerTheory.RectangleSigns

end
