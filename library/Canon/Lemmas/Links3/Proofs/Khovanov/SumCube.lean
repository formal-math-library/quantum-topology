import Canon.Lemmas.Khovanov.LeeCubeSum
import Canon.Published3.Khovanov.SaddleMap

/-!
# The cube of a connected sum

The proofs describe a smoothing of a diagram by a map from its points to a set of circles, the
official definitions by the relation of lying on one circle.
`KhovanovB.LeeCube.IsSumCube` says that three such cubes of smoothings are those of two diagrams and
of their connected sum at the points `a` and `b`.  This holds exactly when every circle has a point,
the edges of the first two cubes are saddles and in each state the smoothing of the third cube
arises from the disjoint union of the first two by a saddle at `a` and `b`; the edges of the third
cube are then saddles too.

## Main results

* `Published3.Links.SumCube.isSumCube_iff`
-/

open KhovanovB KhovanovB.CubeCommutes KhovanovB.LeeCube

namespace Published3.Links.SumCube

/-- The merges agree. -/
theorem refines_iff {X A B : Type*} {f : X → A} {g : X → B} {p q : X} :
    Refines f g p q ↔ Smoothing.IsMerge (Setoid.ker f) (Setoid.ker g) p q := by
  simp only [Refines, Smoothing.IsMerge, Setoid.ker_def]
  grind

/-- The saddles agree. -/
theorem mergeOrSplit_iff {X A B : Type*} {f : X → A} {g : X → B} {p q : X} :
    MergeOrSplit f g p q ↔ Smoothing.IsSaddle (Setoid.ker f) (Setoid.ker g) p q :=
  or_congr refines_iff refines_iff

/-- Two merges commute: if the circles through `x` and `y` are merged before and after a merge at
`p` and `q`, then the two results also differ by a merge at `p` and `q`. -/
private theorem refines_of_refines {X A B C D : Type*} {f : X → A} {g : X → B} {f' : X → C}
    {g' : X → D} {x y p q : X} (hf : Refines f f' x y) (hg : Refines g g' x y)
    (h : Refines f g p q) : Refines f' g' p q := by
  simp only [Refines] at *
  grind

variable {n₁ n₂ : ℕ} {X₁ X₂ : Type*} {Circ₁ : (Fin n₁ → Bool) → Type*}
  {Circ₂ : (Fin n₂ → Bool) → Type*} {CircB : (Fin (n₁ + n₂) → Bool) → Type*}
  {c₁ : ∀ s, X₁ → Circ₁ s} {c₂ : ∀ s, X₂ → Circ₂ s} {cB : ∀ s, X₁ ⊕ X₂ → CircB s}
  {p₁ q₁ : Fin n₁ → X₁} {p₂ q₂ : Fin n₂ → X₂} {a : X₁} {b : X₂}

/-- The circles through `a` and `b` in the disjoint union are different, so that a saddle at these
points merges them. -/
theorem refines_prodCircleOf_iff (s : Fin (n₁ + n₂) → Bool) :
    Refines (prodCircleOf c₁ c₂ s) (cB s) (.inl a) (.inr b) ↔
      MergeOrSplit (prodCircleOf c₁ c₂ s) (cB s) (.inl a) (.inr b) :=
  ⟨.inl, fun h => h.resolve_right fun h' =>
    Sum.inl_ne_inr ((h'.2.2 _ _).2 (.inr ⟨.inl rfl, .inr rfl⟩))⟩

/-- **The cubes of a connected sum agree.** -/
theorem isSumCube_iff :
    IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b ↔
      ((∀ s, (c₁ s).Surjective) ∧ (∀ s, (c₂ s).Surjective) ∧ ∀ s, (cB s).Surjective) ∧
      (∀ s c, s c = false → Smoothing.IsSaddle (Setoid.ker (c₁ s))
        (Setoid.ker (c₁ (Function.update s c true))) (p₁ c) (q₁ c)) ∧
      (∀ s c, s c = false → Smoothing.IsSaddle (Setoid.ker (c₂ s))
        (Setoid.ker (c₂ (Function.update s c true))) (p₂ c) (q₂ c)) ∧
      ∀ s, Smoothing.IsSaddle (Setoid.ker (prodCircleOf c₁ c₂ s)) (Setoid.ker (cB s)) (.inl a)
        (.inr b) := by
  simp only [← mergeOrSplit_iff, ← refines_prodCircleOf_iff]
  refine ⟨fun h => ⟨⟨h.surj₁, h.surj₂, h.surj⟩, fun s c hc => h.ms₁ s _ c hc rfl,
    fun s c hc => h.ms₂ s _ c hc rfl, h.refines⟩, fun ⟨⟨h₁, h₂, h₃⟩, e₁, e₂, h⟩ => ?_⟩
  have e₁' := fun s s' c hc (hs : s' = Function.update s c true) => hs.symm ▸ e₁ s c hc
  have e₂' := fun s s' c hc (hs : s' = Function.update s c true) => hs.symm ▸ e₂ s c hc
  exact ⟨h₁, h₂, h₃, e₁', e₂', fun s s' c hc hs =>
    (mergeOrSplit_prodCircleOf e₁' e₂' s s' c hc hs).imp (refines_of_refines (h s) (h s'))
      (refines_of_refines (h s') (h s)), h⟩

end Published3.Links.SumCube
