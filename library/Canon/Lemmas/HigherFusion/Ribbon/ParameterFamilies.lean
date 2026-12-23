import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Families over a simplex of parameters

For a diagram of simplicial sets on a category with a functor of parameters to the simplices, the
families over the simplex of parameters of each object form a diagram.  Constant families are
natural, and they are a weak homotopy equivalence, since a simplex contracts to its last vertex.

## Main definitions

* `HigherFusion.ParameterFamily X l n`: the compatible families over `Δ[l] × Δ[n]` of simplices
  of `X`.
* `HigherFusion.parameterFamilies X l`: their simplicial set.
* `HigherFusion.parameterDiagram p X`: the diagram of these.

## Main results

* `HigherFusion.isWeakEquivalence_constFamilies`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace HigherFusion

/-- The compatible families over the simplices of `Δ[l] × Δ[n]` of simplices of `X`. -/
def ParameterFamily (X : SSet.{u}) (l n : ℕ) : Type u :=
  {σ : ∀ p : ℕ, (Fin (p + 1) →o Fin (l + 1)) → (Fin (p + 1) →o Fin (n + 1)) → X _⦋p⦌ //
    ∀ p q (α : Fin (q + 1) →o Fin (p + 1)) θ η,
      X.map (SimplexCategory.mkHom α).op (σ p θ η) =
        σ q (θ.comp α) (η.comp α)}

namespace ParameterFamily

variable {X X' : SSet.{u}} {l l' n n' : ℕ}

/-- Two families with the same simplices are equal. -/
theorem ext' {σ τ : ParameterFamily X l n} (h : ∀ p θ η, σ.1 p θ η = τ.1 p θ η) : σ = τ :=
  Subtype.ext (funext fun p => funext fun θ => funext fun η => h p θ η)

/-- The restriction along an operator. -/
def restrict (φ : Fin (n' + 1) →o Fin (n + 1)) (σ : ParameterFamily X l n) :
    ParameterFamily X l n' :=
  ⟨fun p θ η => σ.1 p θ (φ.comp η), fun p q α θ η => σ.2 p q α θ (φ.comp η)⟩

/-- The image under a map, read along an operator of parameters. -/
def map (f : X ⟶ X') (θ₀ : Fin (l + 1) →o Fin (l' + 1)) (σ : ParameterFamily X l' n) :
    ParameterFamily X' l n :=
  ⟨fun p θ η => f.app _ (σ.1 p (θ₀.comp θ) η), fun p q α θ η =>
    (NatTrans.naturality_apply f _ _).symm.trans (congrArg (f.app _) (σ.2 p q α (θ₀.comp θ) η))⟩

end ParameterFamily

/-- The simplicial set of families over `Δ[l]`. -/
def parameterFamilies (X : SSet.{u}) (l : ℕ) : SSet.{u} where
  obj L := ParameterFamily X l L.unop.len
  map φ := TypeCat.ofHom (ParameterFamily.restrict φ.unop.toOrderHom)

/-- The constant families. -/
def constFamilies (X : SSet.{u}) (l : ℕ) : X ⟶ parameterFamilies X l where
  app L := TypeCat.ofHom fun x =>
    ⟨fun p _ η => X.map (SimplexCategory.mkHom (m := L.unop.len) η).op x,
      fun p q α θ η => (X.map_comp_apply _ _ x).symm⟩
  naturality L L' φ := by
    ext x : 3
    exact ParameterFamily.ext' fun p θ η =>
      (X.map_comp_apply φ (SimplexCategory.mkHom (m := L'.unop.len) η).op x).symm

/-- The value over the last vertex. -/
def lastValue (X : SSet.{u}) (l : ℕ) : parameterFamilies X l ⟶ X where
  app L := TypeCat.ofHom fun σ =>
    σ.1 L.unop.len (OrderHom.const _ (Fin.last l)) OrderHom.id
  naturality L L' φ := by
    ext σ : 3
    exact (σ.2 L.unop.len L'.unop.len φ.unop.toOrderHom (OrderHom.const _ (Fin.last l))
      OrderHom.id).symm

/-- The parameters pushed to the last vertex where a label is one. -/
def pushLast {p l : ℕ} (θ : Fin (p + 1) →o Fin (l + 1)) (e : Fin (p + 1) →o Fin 2) :
    Fin (p + 1) →o Fin (l + 1) where
  toFun j := if e j = 1 then Fin.last l else θ j
  monotone' i j h := by
    by_cases hj : e j = 1
    · simp [hj, Fin.le_last]
    · have hi : e i ≠ 1 := fun hi => hj (le_antisymm (Fin.le_last (e j)) (hi ▸ e.monotone h))
      simp [hi, hj, θ.monotone h]

/-- The contraction of the parameters to the last vertex. -/
def contraction (X : SSet.{u}) (l : ℕ) :
    parameterFamilies X l ⊗ Δ[1] ⟶ parameterFamilies X l where
  app L := TypeCat.ofHom fun z =>
    ⟨fun p θ η => z.1.1 p (pushLast θ ((SSet.stdSimplex.objEquiv z.2).toOrderHom.comp η)) η,
      fun p q α θ η => z.1.2 p q α _ η⟩
  naturality L L' φ := by
    ext z : 3
    exact ParameterFamily.ext' fun _ _ _ => rfl

/-- **Constant families are a weak homotopy equivalence.** -/
theorem isWeakEquivalence_constFamilies (X : SSet.{u}) (l : ℕ) :
    HigherCat.IsWeakEquivalence (constFamilies X l) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (lastValue X l)
    (congrArg HigherCat.HomotopyClass.mk ?_) (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (⟨{ h := contraction X l, h₀ := ?_, h₁ := ?_,
          rel := by
            ext _ ⟨⟨_, hx⟩, _⟩
            simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some).symm
  · ext L x
    exact X.map_id_apply L x
  · ext L σ
    exact ParameterFamily.ext' fun p θ η => rfl
  · ext L σ
    exact ParameterFamily.ext' fun p θ η =>
      (σ.2 L.unop.len p η (OrderHom.const _ (Fin.last l)) OrderHom.id).symm

variable {C : Type} [SmallCategory C]

/-- The diagram of families over the parameters of the objects. -/
def parameterDiagram (p : C ⥤ SimplexCategory) (X : Cᵒᵖ ⥤ SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} where
  obj J := parameterFamilies (X.obj J) (p.obj J.unop).len
  map f :=
    { app := fun L => TypeCat.ofHom (ParameterFamily.map (X.map f) (p.map f.unop).toOrderHom) }
  map_id J := by
    simp only [X.map_id, unop_id, p.map_id]
    rfl
  map_comp f g := by
    simp only [X.map_comp, unop_comp, p.map_comp]
    rfl

/-- The constant families, natural in the object. -/
def constFamiliesMap (p : C ⥤ SimplexCategory) (X : Cᵒᵖ ⥤ SSet.{u}) : X ⟶ parameterDiagram p X where
  app J := constFamilies (X.obj J) (p.obj J.unop).len
  naturality J K f := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ParameterFamily.ext' fun q θ η => (NatTrans.naturality_apply (X.map f) _ x).symm

end HigherFusion
