import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedSteps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Postnikov

/-!
# Objects with given graded pieces

A finite complex of objects of a triangulated category consists of the graded pieces of a filtration
of some object if there are no maps of negative degree from its terms to the later ones.

## Main result

* `FurtherNotions.WebsterWilliamson.exists_isGradedComplex`
-/

open CategoryTheory Limits Pretriangulated WebsterWilliamson StatementNotions.WebsterWilliamson
open scoped ZeroObject

namespace FurtherNotions.WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A step of a filtration, shifted by its index, whose graded pieces are the later terms of a
complex. -/
structure ConvolutionStep (K : CochainComplex C ℤ) (p : ℤ) where
  /-- The object. -/
  S : C
  /-- The map to the graded piece. -/
  v : S ⟶ K.X p
  eq_zero : ∀ j < p, ∀ m < (0 : ℤ), ∀ f : K.X j ⟶ S⟦m⟧, f = 0
  eq_zero_of_comp : ∀ j < p, ∀ f : K.X j ⟶ S, f ≫ v = 0 → f = 0
  exists_lift : ∀ j, j + 1 = p → ∃ u : K.X j ⟶ S, u ≫ v = K.d j p

/-- The previous step. -/
theorem ConvolutionStep.exists_previous {K : CochainComplex C ℤ}
    (hK : ∀ p q, p < q → ∀ n < (0 : ℤ), ∀ f : K.X p ⟶ (K.X q)⟦n⟧, f = 0) (p : ℤ)
    (y : ConvolutionStep K (p + 1)) : ∃ (x : ConvolutionStep K p) (u : K.X p ⟶ y.S)
      (w : y.S ⟶ x.S⟦(1 : ℤ)⟧), Triangle.mk x.v u w ∈ distTriang C ∧ u ≫ y.v = K.d p (p + 1) := by
  obtain ⟨u, hu⟩ := y.exists_lift p rfl
  obtain ⟨S, v, w, hT⟩ := distinguished_cocone_triangle₁ u
  have hT' := inv_rot_of_distTriang _ hT
  refine ⟨⟨S, v, fun j hj m hm f ↦ ?_, fun j hj f hf ↦ ?_, fun j hj ↦ ?_⟩, u, w, hT, hu⟩
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished _ hT' m) f
      (hK j p hj m hm _)
    have h := y.eq_zero j (by lia) (-1 + m) (by lia)
      (g ≫ (shiftFunctorAdd' C (-1) m (-1 + m) rfl).inv.app y.S)
    rw [hg, (cancel_mono ((shiftFunctorAdd' C (-1) m (-1 + m) rfl).inv.app y.S)).1
      (h.trans zero_comp.symm)]
    exact zero_comp
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT' f hf
    rw [hg, y.eq_zero j (by lia) (-1) (by lia) g]
    exact zero_comp
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT (K.d j p)
      (y.eq_zero_of_comp j (by lia) _ ((Category.assoc _ _ _).trans
        ((congrArg (K.d j p ≫ ·) hu).trans (K.d_comp_d _ _ _))))
    exact ⟨g, hg.symm⟩

/-- **Objects with given graded pieces.** A finite complex without maps of negative degree from its
terms to the later ones is the complex of graded pieces of an object. -/
theorem exists_isGradedComplex {K : CochainComplex C ℤ} {a b : ℤ} (ha : ∀ p < a, IsZero (K.X p))
    (hb : ∀ p ≥ b, IsZero (K.X p))
    (hK : ∀ p q, p < q → ∀ n < (0 : ℤ), ∀ f : K.X p ⟶ (K.X q)⟦n⟧, f = 0) :
    ∃ F : C, IsGradedComplex F K := by
  have h₀ : IsZero (0 : C) := isZero_zero C
  obtain ⟨x, hx⟩ := exists_descending
    (X := fun p ↦ {x : ConvolutionStep K p // b ≤ p → IsZero x.S}) (R := fun p x y ↦
      ∃ (u : K.X p ⟶ y.1.S) (w : y.1.S ⟶ x.1.S⟦(1 : ℤ)⟧), Triangle.mk x.1.v u w ∈ distTriang C ∧
        u ≫ y.1.v = K.d p (p + 1)) b
    (fun p hp ↦ ⟨⟨0, 0, fun _ _ m _ _ ↦ ((shiftFunctor C m).map_isZero h₀).eq_of_tgt _ _,
      fun _ _ _ _ ↦ h₀.eq_of_tgt _ _, fun _ _ ↦ ⟨0, (hb p hp).eq_of_tgt _ _⟩⟩, fun _ ↦ h₀⟩)
    (fun p hp ↦ ⟨0, 0, (Triangle.distinguished_iff_of_isZero₁ _ h₀).2
      (isIso_of_isZero _ (hb p hp) h₀), (hb _ (by lia)).eq_of_tgt _ _⟩)
    (fun p y ↦ by
      obtain ⟨x, u, w, hT, hd⟩ := y.1.exists_previous hK p
      exact ⟨⟨x, fun hp ↦ Triangle.isZero₁_of_isZero₂₃ _ hT (hb p hp) (y.2 (by lia))⟩, u, w, hT,
        hd⟩)
  choose u w h hd using hx
  exact ⟨(x a).1.S⟦-a⟧, isGradedComplex_of_steps (fun p ↦ (x p).1.S) (fun p ↦ (x p).1.v) u w h hd
    a b ha (fun p ↦ (x p).2) ((shiftFunctorCompIsoId C (-a) a (by lia)).symm.app _)⟩

end FurtherNotions.WebsterWilliamson
