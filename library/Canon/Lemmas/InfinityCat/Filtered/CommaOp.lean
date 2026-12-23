import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.AlgebraicTopology.Quasicategory.ConeOpDuality

/-!
# The opposite of the comma object under a vertex

The opposite of the comma object of a vertex `x` and a map `F : B ⟶ Y` is the comma object of
`Fᵒᵖ` and the vertex `x` of `Yᵒᵖ`: an arrow `x ⟶ F b` is an arrow `F b ⟶ x` of `Yᵒᵖ`.

## Main results

* `SSet.nonempty_comma_const_op_iso`: the isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

attribute [local instance] opFunctor_isEquivalence opFunctor_monoidalClosedFunctor

/-- The opposite of the comma object of a vertex and a map is the comma object of the opposite
map and the vertex. -/
theorem nonempty_comma_const_op_iso {B Y : SSet.{u}} (x : Y _⦋0⦌) (F : B ⟶ Y) :
    Nonempty ((comma (const (X := (Δ[0] : SSet.{u})) x) F).op ≅
      comma (opFunctor.map F) (const (X := (Δ[0] : SSet.{u})) (opObjEquiv.symm x))) := by
  let i : (Δ[0] ⊗ B : SSet.{u}).op ⟶ B.op ⊗ Δ[0] :=
    opFunctor.map (snd Δ[0] B) ≫ lift (𝟙 B.op) (stdSimplex.isTerminalObj₀.from B.op)
  have hsnd : IsIso (snd (Δ[0] : SSet.{u}) B) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      lift_snd _ _⟩
  have hlift : IsIso (lift (𝟙 B.op) (stdSimplex.isTerminalObj₀.from B.op)) :=
    ⟨fst _ _, lift_fst _ _,
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have hi : IsIso i := inferInstance
  have := isIso_tensorSelfOpSwap (SimplicialCategory.sHom Δ[0] Y)
  let e₃ := asIso (tensorSelfOpSwap (SimplicialCategory.sHom Δ[0] Y)) ≪≫
    (pointOpIso Y ⊗ᵢ pointOpIso Y)
  have h₁ := opFunctor_map_lift_comp_swap (pointOpIso Y) _ _ _ _ _
    (opFunctor_map_evVertex Y 1) (opFunctor_map_evVertex Y 0)
  have key : ∀ {Q A : SSet.{u}} (a : Q ⟶ A) (b : A ⟶ Y),
      opFunctor.map (a ≫ b ≫ Y.toEHomStdSimplexZero) ≫ (pointOpIso Y).hom =
        opFunctor.map a ≫ opFunctor.map b ≫ Y.op.toEHomStdSimplexZero := fun a b =>
    (congrArg (· ≫ (pointOpIso Y).hom) ((opFunctor.map_comp _ _).trans
      (congrArg (opFunctor.map a ≫ ·) (opFunctor.map_comp _ _)))).trans
      ((Category.assoc _ _ _).trans (congrArg (opFunctor.map a ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (opFunctor.map b ≫ ·)
          (opFunctor_map_toEHomStdSimplexZero Y)))))
  have t₁ : opFunctor.map (snd (Δ[0] : SSet.{u}) B ≫ F ≫ Y.toEHomStdSimplexZero) ≫
      (pointOpIso Y).hom = i ≫ fst B.op Δ[0] ≫ opFunctor.map F ≫ Y.op.toEHomStdSimplexZero := by
    refine (key _ _).trans ((congrArg (opFunctor.map (snd (Δ[0] : SSet.{u}) B) ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)
    rw [lift_fst_assoc, Category.id_comp]
  have hc : ∀ {Q : SSet.{u}} (a : Q ⟶ (Δ[0] : SSet.{u}).op),
      a ≫ opFunctor.map (const x : (Δ[0] : SSet.{u}) ⟶ Y) = const (opObjEquiv.symm x) := fun a =>
    (congrArg (a ≫ ·) (opFunctor_map_const x)).trans (comp_const _ _)
  have t₀ : opFunctor.map (fst (Δ[0] : SSet.{u}) B ≫ const x ≫ Y.toEHomStdSimplexZero) ≫
      (pointOpIso Y).hom =
      i ≫ snd B.op Δ[0] ≫ const (opObjEquiv.symm x) ≫ Y.op.toEHomStdSimplexZero := by
    refine (key _ _).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.op.toEHomStdSimplexZero) (hc _)).trans ?_))
    refine Eq.trans ?_ (congrArg (i ≫ ·) (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ Y.op.toEHomStdSimplexZero)
      ((comp_const _ _).symm.trans (congrArg (i ≫ ·) (comp_const _ _).symm))
  have eT : ∀ {A A' C C' : SSet.{u}} (f : A ⟶ C) (g : A' ⟶ C'),
      f ⊗ₘ g = lift (fst A A' ≫ f) (snd A A' ≫ g) := fun f g =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have h₀ := opFunctor_map_lift_comp_swap (pointOpIso Y) _ _ _ _ i t₁ t₀
  have h₂ := ((congrArg (fun t => opFunctor.map t ≫ tensorSelfOpSwap _ ≫
      ((pointOpIso Y).hom ⊗ₘ (pointOpIso Y).hom))
    (eT ((const x : (Δ[0] : SSet.{u}) ⟶ Y) ≫ Y.toEHomStdSimplexZero)
      (F ≫ Y.toEHomStdSimplexZero)))).trans
    (h₀.trans (congrArg (i ≫ ·) (eT (opFunctor.map F ≫ Y.op.toEHomStdSimplexZero)
      ((const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ Y.op) ≫
        Y.op.toEHomStdSimplexZero)).symm))
  have hiso : IsIso (pullback.map _ _ _ _ (pathOpIso Y).hom i e₃.hom h₁ h₂) :=
    pullback.map_isIso _ _ _ _ _ _ _ _ _
  exact ⟨PreservesPullback.iso opFunctor.{u} _ _ ≪≫ @asIso _ _ _ _ _ hiso⟩

end SSet
