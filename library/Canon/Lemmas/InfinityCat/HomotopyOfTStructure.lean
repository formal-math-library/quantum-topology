import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.Stable.CofibreDiagrams
import Canon.Lemmas.InfinityCat.Stable.SuspensionUnique
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# The homotopy category of a t-structure

A null pushout square of a stable infinity-category gives a distinguished triangle of its
homotopy category, so a t-structure on the infinity-category is one on the triangulated
homotopy category.  This is the converse of `InfinityCat.isTStructure_of_homotopy`
(Lurie, Higher Algebra 1.2.1.4).

## Main results

* `InfinityCat.exists_distTriang_of_isCoexactTriangle`;
* `InfinityCat.IsTStructure.exists_homotopy_tStructure`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityFoundations

noncomputable section

namespace InfinityCat

/-- A triangle with isomorphic objects and the transported maps is distinguished. -/
theorem distinguished_of_iso_objects {A : Type*} [Category A] [HasZeroObject A] [Preadditive A]
    [HasShift A ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] {T : Triangle A}
    (hT : T ∈ distTriang A) {X Y Z : A} (e₁ : T.obj₁ ≅ X) (e₂ : T.obj₂ ≅ Y) (e₃ : T.obj₃ ≅ Z) :
    Triangle.mk (e₁.inv ≫ T.mor₁ ≫ e₂.hom) (e₂.inv ≫ T.mor₂ ≫ e₃.hom)
      (e₃.inv ≫ T.mor₃ ≫ (shiftFunctor A (1 : ℤ)).map e₁.hom) ∈ distTriang A :=
  isomorphic_distinguished T hT _ (Triangle.isoMk _ _ e₁.symm e₂.symm e₃.symm
    (by simp [Triangle.mk]) (by simp [Triangle.mk])
    (by simp [Triangle.mk, ← CategoryTheory.Functor.map_comp]))

variable {C : SSet.{u}} [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
  [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)]
  {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}
  (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang (hoFunctor.obj C) ↔
    IsCofiberTriangle φ T)

include hdist

/-- A coexact triangle gives a distinguished triangle with the same three objects. -/
theorem exists_distTriang_of_isCoexactTriangle (hC : IsStableCategory C)
    {F : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} (hF : IsCoexactTriangle C F) :
    ∃ (a : hoObj (squareCorner C F 0 0) ⟶ hoObj (squareCorner C F 1 0))
      (b : hoObj (squareCorner C F 1 0) ⟶ hoObj (squareCorner C F 1 1))
      (c : hoObj (squareCorner C F 1 1) ⟶ (hoObj (squareCorner C F 0 0))⟦(1 : ℤ)⟧),
      Triangle.mk a b c ∈ distTriang (hoFunctor.obj C) := by
  have := hC.quasicategory
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := homOfVertex F
  obtain ⟨D, hD, htop⟩ := exists_cofibreDiagram hC (squareTop z 0)
  have hv : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
      D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
    refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
    fin_cases a <;> rfl
  have hsq : squareTop (cofiberShapeSquare D 2) 0 = squareTop z 0 := by
    refine Eq.trans ?_ htop
    rw [cofiberShapeSquare, topLeftEdge]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hval : ∀ (w : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2),
      (squareTop w 0).app _ (stdSimplex.obj₀Equiv.symm i) = w.app _ (unitSquareVertex i 0) :=
    fun w i => congrArg (w.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have hc : ∀ i : Fin 2, D.app _ (cofiberShapeVertex i.castSucc 0) = squareCorner C F i 0 :=
    fun i => (hv i 0).symm.trans ((hval _ i).symm.trans
      ((congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))
        hsq).trans (hval z i)))
  obtain ⟨e⟩ := nonempty_iso_corner_of_squareTop_eq hsq ((hv 0 1).symm ▸ hD.isZero_lower) hF.1
    hD.isPushout_left hF.2
  let T : Triangle (hoFunctor.obj C) := hD.triangle φ
  let e₁ : T.obj₁ ≅ hoObj (squareCorner C F 0 0) := eqToIso (congrArg hoObj (hc 0))
  let e₂ : T.obj₂ ≅ hoObj (squareCorner C F 1 0) := eqToIso (congrArg hoObj (hc 1))
  let e₃ : T.obj₃ ≅ hoObj (squareCorner C F 1 1) := eqToIso (congrArg hoObj (hv 1 1).symm) ≪≫ e
  exact ⟨_, _, _, distinguished_of_iso_objects ((hdist T).2 ⟨D, hD, ⟨Iso.refl _⟩⟩) e₁ e₂ e₃⟩

/-- **A t-structure on a stable infinity-category is one on its homotopy category.** -/
theorem IsTStructure.exists_homotopy_tStructure {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q) :
    ∃ t : Triangulated.TStructure (hoFunctor.obj C),
      (∀ x, t.le 0 (hoObj x) ↔ x ∈ P) ∧ ∀ x, t.ge 0 (hoObj x) ↔ x ∈ Q := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  have hP : ∀ {X Y : hoFunctor.obj C}, (X ≅ Y) → X.as.as ∈ P → Y.as.as ∈ P :=
    fun e hX => h.connective_of_iso ⟨e⟩ hX
  have hQ : ∀ {X Y : hoFunctor.obj C}, (X ≅ Y) → X.as.as ∈ Q → Y.as.as ∈ Q :=
    fun e hX => h.coconnective_of_iso ⟨e⟩ hX
  let sh (n a m : ℤ) (hm : a + n = m) (X : hoFunctor.obj C) : X⟦m⟧ ≅ (X⟦a⟧)⟦n⟧ :=
    (shiftFunctorAdd' _ a n m hm).app X
  let t : Triangulated.TStructure (hoFunctor.obj C) :=
    { le := fun n X => (X⟦n⟧).as.as ∈ P
      ge := fun n X => (X⟦n⟧).as.as ∈ Q
      le_isClosedUnderIsomorphisms := fun n =>
        ⟨fun e hX => hP ((shiftFunctor _ n).mapIso e) hX⟩
      ge_isClosedUnderIsomorphisms := fun n =>
        ⟨fun e hX => hQ ((shiftFunctor _ n).mapIso e) hX⟩
      le_shift := fun n a n' hn X hX => hP (sh n' a n hn X) hX
      ge_shift := fun n a n' hn X hX => hQ (sh n' a n hn X) hX
      zero' := fun X Y f hX hY => by
        obtain ⟨q, hq⟩ := exists_isSuspension hC Y.as.as
        obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hq
        exact @Subsingleton.elim _ (h.hom_subsingleton (hP ((shiftFunctorZero _ ℤ).app X) hX)
          (hQ e hY) hq) f 0
      le_zero_le := fun X hX => by
        obtain ⟨y, hy⟩ := exists_isSuspension hC (X⟦(0 : ℤ)⟧).as.as
        obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hy
        exact hP (e.symm ≪≫ (sh 1 0 1 (zero_add 1) X).symm) (h.connective_suspension hy hX)
      ge_one_le := fun X hX => by
        obtain ⟨y, hy⟩ := exists_isSuspension hC (X⟦(0 : ℤ)⟧).as.as
        obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hy
        exact h.coconnective_loop hy (hQ (sh 1 0 1 (zero_add 1) X ≪≫ e) hX)
      exists_triangle_zero_one := fun A => by
        obtain ⟨F, hF, hA, hP₀, y, hy, hs⟩ := h.exists_triangle A.as.as
        obtain ⟨a, b, c, hT⟩ := exists_distTriang_of_isCoexactTriangle hdist hC hF
        obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hs
        let i : hoObj (squareCorner C F 1 0) ≅ A := eqToIso (congrArg hoObj hA)
        exact ⟨hoObj (squareCorner C F 0 0), hoObj (squareCorner C F 1 1),
          hP ((shiftFunctorZero _ ℤ).app _).symm hP₀, hQ e.symm hy, _, _, _,
          distinguished_of_iso_objects hT (Iso.refl _) i (Iso.refl _)⟩ }
  exact ⟨t,
    fun x => ⟨hP ((shiftFunctorZero _ ℤ).app (hoObj x)),
      hP ((shiftFunctorZero _ ℤ).app (hoObj x)).symm⟩,
    fun x => ⟨hQ ((shiftFunctorZero _ ℤ).app (hoObj x)),
      hQ ((shiftFunctorZero _ ℤ).app (hoObj x)).symm⟩⟩

end InfinityCat

end
