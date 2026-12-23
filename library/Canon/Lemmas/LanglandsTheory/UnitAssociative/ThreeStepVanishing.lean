import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepBracketings
import Canon.Lemmas.LanglandsTheory.UnitAssociative.ThreePoints

/-!
# Some step of a point of three steps has no classes of the top degree

Over a left fibration of spaces, a point over the convolution of three steps has a leaf without
classes of degree `q`, if at all its restrictions over a constant algebra the moves of two steps
are slot injective in degree `q` and the last products of the two bracketings jointly injective.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.exists_forall_mem_boundaries_of_point`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsStatement FactorisationOperad

namespace LanglandsTheory.UnitAssociative

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation toFinPtd.{u + 1})}
  {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k}
  (F : nerve FactorisationOperad.{u + 1} ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- The restrictions of a point `a` to the second operator and to the output in one bracketing,
over a constant algebra. -/
structure IsRestrictedTriangle (σ : ComposableArrows FactorisationOperad.{u + 1} 2)
    (r : Fin (toFinPtd.obj (σ.obj 2)).card) (a b y : W _⦋0⦌) (ρ : SSet.Edge a b)
    (ρy : SSet.Edge a y) (t : W _⦋2⦌) : Prop where
  /-- The operation of the second operator. -/
  operation_b : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
    (partAtLevel toFinPtd σ (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r))
  /-- The first edge forgets the first operator. -/
  operation_ρ : ω.app _ ρ.edge = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map
    (dropFirst (σ := σ) r (le_refl (1 : Fin 3))))
  /-- The first edge has a constant algebra. -/
  algebra_ρ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a)
  /-- The triangle forgets one operator after the other. -/
  operation_t : ω.app _ t = ComposableArrows.mk₂
    ((SubOperation.toOperation σ).map (dropFirst (σ := σ) r (Fin.le_last (1 : Fin 3))))
    ((SubOperation.toOperation σ).map (toLast (σ := σ) r (Fin.le_last (1 : Fin 3))))
  /-- Its first side. -/
  first_side : W.δ 2 t = ρ.edge
  /-- Its long side. -/
  long_side : W.δ 1 t = ρy.edge
  /-- Its algebra is constant. -/
  algebra_t : β.app _ t = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 (β.app _ a))

/-- **A point of three steps has a leaf without classes of degree `q`** if at its restrictions the
first moves are slot injective and the last ones jointly injective in that degree. -/
theorem exists_forall_mem_boundaries_of_point [Algebra ℚ k]
    (hW : SSet.leftFibrations (lift ω β)) (a : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation threeSteps).obj
      (partAtLevel _ threeSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
        (0 : Fin 1)))) (q : ℤ)
    (H₁ : ∀ (i : Fin 2) (b₁ : W _⦋0⦌)
      (hb₁ : ω.app _ b₁ = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
        (partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)))
      (g : partAtLevel _ leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
          (0 : Fin 1) ⟶
        partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)
      (ρ₁ : SSet.Edge a b₁), ω.app _ ρ₁.edge = ComposableArrows.mk₁
        ((SubOperation.toOperation leftSteps).map g) →
      β.app _ ρ₁.edge = (DGAlgebra k).σ 0 (β.app _ a) → ∀ z,
      IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) i b₁
        hb₁).map (sectionAt F hF leftSteps))) z fun _ => q)
    (H₂ : ∀ (y : W _⦋0⦌) (ρy : SSet.Edge a y) (b b' : W _⦋0⦌) (ρ : SSet.Edge a b)
      (ρ' : SSet.Edge a b') (t t' : W _⦋2⦌) (ha₀ hy ha₀' hy')
      (hT : IsRestrictedTriangle (ω := ω) (β := β) leftSteps (0 : Fin 1) a b y ρ ρy t)
      (hT' : IsRestrictedTriangle (ω := ω) (β := β) rightSteps (0 : Fin 1) a b' y ρ' ρy t'),
      β.app _ ρy.edge = (DGAlgebra k).σ 0 (β.app _ a) →
      SmallMovesJointlyInjective (σ := leftSteps) F hF (σ' := rightSteps) (0 : Fin 1)
        (0 : Fin 1) a y ha₀ hy ha₀' hy' b hT.operation_b ρ (W.δ 0 t) b' hT'.operation_b ρ'
        (W.δ 0 t') q) :
    ∃ p, ∀ x : ((vertexTuple ((sectionAt F hF threeSteps).app _
        (pointOf _ a ha).point)).obj p).cycles q,
      x.1 ∈ ((vertexTuple ((sectionAt F hF threeSteps).app _
        (pointOf _ a ha).point)).obj p).boundaries q := by
  have ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel _ leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))) :=
    ha.trans (congrArg _ (toOperation_obj_eq whiskerLeft_bracketings.1
      (x := partAtLevel toFinPtd threeSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
        (0 : Fin 1))
      rfl rfl rfl HEq.rfl).symm)
  obtain ⟨y, ρy, hy, ha₀', hy', hρyβ, ⟨b, ρ, t, hb, hρ, hρβ, ht, ht₂, ht₁, htβ⟩,
    b', ρ', t', hb', hρ', hρ'β, ht', ht₂', ht₁', ht'β⟩ := exists_threePoints hW a ha₀
  exact exists_forall_mem_boundaries_threeSteps F hF hW a y ρy ha ha₀ hy ha₀' hy' b hb ρ hρ hρβ t
    ht ht₂ ht₁ b' hb' ρ' hρ' t' ht' ht₂' ht₁' q H₁
    (H₂ y ρy b b' ρ ρ' t t' ha₀ hy ha₀' hy' ⟨hb, hρ, hρβ, ht, ht₂, ht₁, htβ⟩
      ⟨hb', hρ', hρ'β, ht', ht₂', ht₁', ht'β⟩ hρyβ)

end LanglandsTheory.UnitAssociative

end
