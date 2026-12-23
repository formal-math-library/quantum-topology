/-
One diagram in every hole of a diagram with boxes.
-/
import Canon.Lemmas.FurtherTheory.ColouredLink.SideBox

/-!
# Filling all holes alike

A diagram with boxes has holes of equal size, and into each of them the same planar arc diagram is
put, all of whose outer points run to its own holes.  The boxes keep their contents.

## Main results

* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_fill`: the operation of the composite.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan BarNatan.ArcDiagram CategoryTheory

noncomputable section

variable {ι κ ι' κ' γ : Type} {k k' a l m : ℕ} (σ : ι × γ ≃ ι') (τ : κ ≃ κ') (hk : k = k')
  (pin : Fin a → γ × Fin l)

/-- Where a marked point of a diagram with boxes is led to when one diagram is put into each of
its holes. -/
def filledEnd : ArcEnd (ι ⊕ₗ κ) (cutSizes (fun _ => a) fun _ => m) k →
    ArcEnd (ι' ⊕ₗ κ') (cutSizes (fun _ => l) fun _ => m) k'
  | Sum.inl q => Sum.inl (Fin.cast hk q)
  | Sum.inr ⟨Sum.inl i, p⟩ => cutOld _ (Sum.inr ⟨σ (i, (pin p).1), (pin p).2⟩)
  | Sum.inr ⟨Sum.inr j, p⟩ => cutBox (fun _ => m) (fun _ => l) k' (τ j) p

/-- The holes inside the holes of a diagram with boxes, nothing being put into the boxes. -/
abbrev filledKind (ι κ γ : Type) (i : ι ⊕ₗ κ) : Type :=
  Sum.elim (fun _ => γ) (fun _ => Fin 1) (ofLex i)

/-- Their sizes. -/
abbrev filledSize (l m : ℕ) : ∀ i : ι ⊕ₗ κ, filledKind ι κ γ i → ℕ
  | Sum.inl _ => fun _ => l
  | Sum.inr _ => fun _ => m + m

variable [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [Fintype ι'] [LinearOrder ι']
  [Fintype κ'] [LinearOrder κ'] [Fintype γ] [LinearOrder γ] {R : Type} [CommRing R]
  {sh : ComplexShape ℤ}

/-- **Filling all holes** of a diagram with boxes with one pinned diagram. -/
theorem nonempty_homotopyEquiv_fill
    (D : ArcDiagram (ι ⊕ₗ κ) (cutSizes (fun _ => a) fun _ => m) k) (hD : D.IsDrawable)
    (G : ArcDiagram γ (fun _ => l) a) (hG : G.IsDrawable)
    (hpin : ∀ p, G.pair (Sum.inl p) = Sum.inr ⟨(pin p).1, (pin p).2⟩)
    (T : ArcDiagram (ι' ⊕ₗ κ') (cutSizes (fun _ => l) fun _ => m) k') (hT : T.IsDrawable)
    (houter : ∀ x, T.pair (filledEnd σ τ hk pin x) = filledEnd σ τ hk pin (D.pair x))
    (hinner : ∀ i g p g' p', G.pair (Sum.inr ⟨g, p⟩) = Sum.inr ⟨g', p'⟩ →
      T.pair (cutOld _ (Sum.inr ⟨σ (i, g), p⟩)) = cutOld _ (Sum.inr ⟨σ (i, g'), p'⟩))
    (hT₀ : T.loops = 0) (hD₀ : D.loops = 0) (hG₀ : G.loops = 0) (hc : StepsByOne sh)
    (X : ι → HomologicalComplex (Mat_ (ShiftedDotted R l)) sh) (hX : ∀ i, boundedAbove (X i))
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh) (hC : boundedAbove C)
    (Ω : ∀ c, HomologicalComplex (Mat_ (ShiftedDotted R
      (cutSizes (fun _ : ι' => l) (fun _ : κ' => m) c))) sh)
    (hΩ : ∀ c, boundedAbove (Ω c)) (hΩX : ∀ i g, Ω (toLex (Sum.inl (σ (i, g)))) = X i)
    (hΩC : ∀ j, Ω (toLex (Sum.inr j)) = C) :
    Nonempty (HomotopyEquiv (T.aboveComplexOp hT hc Ω hΩ)
      (hk ▸ D.aboveComplexOp hD hc
        (boxFill (fun i => G.aboveComplexOp hG hc (fun _ => X i) fun _ => hX i) C)
        (boundedAbove_boxFill (fun i => boundedAbove_aboveComplexOp G hG hc fun _ => hX i)
          hC) : HomologicalComplex (Mat_ (ShiftedDotted R k')) sh)) := by
  subst hk
  let _ : ∀ i : ι ⊕ₗ κ, Fintype (filledKind ι κ γ i) := fun
    | Sum.inl _ => inferInstanceAs (Fintype γ)
    | Sum.inr _ => inferInstanceAs (Fintype (Fin 1))
  let _ : ∀ i : ι ⊕ₗ κ, LinearOrder (filledKind ι κ γ i) := fun
    | Sum.inl _ => inferInstanceAs (LinearOrder γ)
    | Sum.inr _ => inferInstanceAs (LinearOrder (Fin 1))
  let μ : (Σ i : ι ⊕ₗ κ, filledKind ι κ γ i) ≃ ι' ⊕ₗ κ' :=
    { toFun := fun
        | ⟨Sum.inl i, g⟩ => toLex (Sum.inl (σ (i, g)))
        | ⟨Sum.inr j, _⟩ => toLex (Sum.inr (τ j))
      invFun := fun
        | Sum.inl c => ⟨toLex (Sum.inl (σ.symm c).1), (σ.symm c).2⟩
        | Sum.inr j => ⟨toLex (Sum.inr (τ.symm j)), (0 : Fin 1)⟩
      left_inv := by
        rintro ⟨i | j, g⟩
        · exact congrArg (fun x : ι × γ => (⟨toLex (Sum.inl x.1), x.2⟩ :
            Σ i : ι ⊕ₗ κ, filledKind ι κ γ i)) (σ.symm_apply_apply (i, g))
        · obtain rfl : g = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact congrArg (fun j => (⟨toLex (Sum.inr j), (0 : Fin 1)⟩ :
            Σ i : ι ⊕ₗ κ, filledKind ι κ γ i)) (τ.symm_apply_apply j)
      right_inv := by
        rintro (c | j)
        · exact congrArg (fun c => toLex (Sum.inl c)) (σ.apply_symm_apply c)
        · exact congrArg (fun j => toLex (Sum.inr j)) (τ.apply_symm_apply j) }
  have hμ : ∀ x : Σ i : ι ⊕ₗ κ, filledKind ι κ γ i, filledSize l m x.1 x.2 =
      cutSizes (fun _ : ι' => l) (fun _ : κ' => m) (μ x) := by
    rintro ⟨i | j, g⟩ <;> rfl
  let E : ∀ i : ι ⊕ₗ κ, ArcDiagram (filledKind ι κ γ i) (filledSize l m i)
      (cutSizes (fun _ => a) (fun _ => m) i) := fun
    | Sum.inl _ => G
    | Sum.inr _ => radial (m + m)
  have hE : ∀ i, (E i).IsDrawable := fun
    | Sum.inl _ => hG
    | Sum.inr _ => isDrawable_radial (m + m)
  let pin' : ∀ i : ι ⊕ₗ κ, Fin (cutSizes (fun _ => a) (fun _ => m) i) →
      Σ j, Fin (filledSize (γ := γ) l m i j) := fun
    | Sum.inl _ => fun p => ⟨(pin p).1, (pin p).2⟩
    | Sum.inr _ => fun p => ⟨(0 : Fin 1), p⟩
  have hpin' : ∀ i p, (E i).pair (Sum.inl p) = Sum.inr (pin' i p) := fun
    | Sum.inl _ => hpin
    | Sum.inr _ => fun _ => rfl
  let Γ : ∀ i (j : filledKind ι κ γ i),
      HomologicalComplex (Mat_ (ShiftedDotted R (filledSize l m i j))) sh := fun
    | Sum.inl i => fun _ => X i
    | Sum.inr _ => fun _ => C
  have hΓ : ∀ i j, boundedAbove (Γ i j) := fun
    | Sum.inl i => fun _ => hX i
    | Sum.inr _ => fun _ => hC
  have hx : ∀ x, pinnedEnd (k := k) μ hμ pin' x = filledEnd σ τ rfl pin x := by
    rintro (q | ⟨i | j, p⟩) <;> rfl
  obtain ⟨e₁⟩ := nonempty_aboveComplexOp_pinned (R := R) μ hμ D hD E hE pin' hpin' T hT
    (fun x => by rw [hx, hx, houter]) (by
      rintro (i | j) y y' hy
      · exact hinner i _ _ _ _ hy
      · exact absurd hy Sum.inl_ne_inr)
    (by
      rw [hT₀, hD₀, zero_add]
      exact (Finset.sum_eq_zero (by rintro (i | j) - <;> [exact hG₀; rfl])).symm) hc Γ hΓ Ω hΩ (by
      rintro ⟨i | j, g⟩
      · exact heq_of_eq (hΩX i g).symm
      · exact heq_of_eq (hΩC (τ j)).symm)
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_aboveComplexOp D hD hc
    (fun i => boundedAbove_aboveComplexOp (E i) (hE i) hc (hΓ i))
    (boundedAbove_boxFill (fun i => boundedAbove_aboveComplexOp G hG hc fun _ => hX i) hC)
    (by
      rintro (i | j)
      · exact ⟨HomotopyEquiv.refl _⟩
      · exact (nonempty_boundedAboveOperation_radial (R := R) (isDrawable_radial (m + m)) hc
          C hC).map fun r => HomotopyEquiv.ofIso r)
  exact ⟨(HomotopyEquiv.ofIso e₁).trans e₂⟩

end

end ColouredLink

end FurtherTheory
