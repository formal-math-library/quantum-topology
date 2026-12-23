import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.HigherCat.EvaluationArrows
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.HomSpaceFst

/-!
# Equivalent theories with values in a commutative monoid with one object

A symmetric monoidal functor to a commutative monoid, regarded as a category with one object,
assigns an element of the monoid to every morphism of its source.  An equivalence between two
such functors has an element at every object, and the square over a morphism compares the two
values at the morphism.

## Main results

* `HigherCat.symmMonoidalFun.exists_arrowElt_mul_eq_of_isEquivalentObj`: the squares.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The multi-indices with one entry. -/
abbrev singleLine : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
  CategoryTheory.Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0

/-- The vertex `j` of the index of 1-morphisms in one direction. -/
abbrev singleEnd (j : Fin 2) : zeroIndex 1 ⟶ singleLine.obj ⦋1⦌ :=
  (fun _ => SimplexCategory.const _ _ 0 : zeroIndex 1 ⟶ singleLine.obj ⦋0⦌) ≫
    singleLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)

/-- Points of a discrete simplicial set that lie in one path component are equal. -/
theorem eq_of_π₀_mk_eq_discrete {S : Type u} {a b : (discrete.obj S) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : a = b := by
  have h' := congrArg (π₀DiscreteEquiv S) h
  rwa [π₀DiscreteEquiv_mk, π₀DiscreteEquiv_mk] at h'

namespace symmMonoidalFun

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} {N : Type u} [AddCommMonoid N]

/-- The element of the monoid that a morphism of the category with one object is. -/
def arrowElt (e : (((deloopGamma.obj (AddCommMonCat.of N)).obj (1 : ℕ)).obj
    (op (singleLine.obj ⦋1⦌))) _⦋0⦌) : Multiplicative (Fin 1 → N) :=
  GroupNerve.elt (G := Multiplicative (Fin 1 → N)) e

/-- In a triangle the element of the long side is the product of those of the other two. -/
theorem arrowElt_triangle (τ : (((deloopGamma.obj (AddCommMonCat.of N)).obj (1 : ℕ)).obj
    (op (singleLine.obj ⦋2⦌))) _⦋0⦌) :
    arrowElt ((((deloopGamma.obj (AddCommMonCat.of N)).obj (1 : ℕ)).map
        (singleLine.map (SimplexCategory.δ 1)).op).app (op ⦋0⦌) τ) =
      arrowElt ((((deloopGamma.obj (AddCommMonCat.of N)).obj (1 : ℕ)).map
          (singleLine.map (SimplexCategory.δ 0)).op).app (op ⦋0⦌) τ) *
        arrowElt ((((deloopGamma.obj (AddCommMonCat.of N)).obj (1 : ℕ)).map
          (singleLine.map (SimplexCategory.δ 2)).op).app (op ⦋0⦌) τ) :=
  GroupNerve.elt_δ_one (G := Multiplicative (Fin 1 → N)) τ

/-- An equivalence between two functors to a commutative monoid with one object has an element
`η x` at every object `x`, and for a morphism `f` the product of the value of the second functor
at `f` with `η` at the source is the product of `η` at the target with the value of the first. -/
theorem exists_arrowElt_mul_eq_of_isEquivalentObj
    {W Z : (symmMonoidalFun A (deloopGamma.obj (AddCommMonCat.of N))).Obj}
    (h : IsEquivalentObj (symmMonoidalFun A (deloopGamma.obj (AddCommMonCat.of N))) W Z) :
    ∃ η : (A.obj (1 : ℕ)).Obj → Multiplicative (Fin 1 → N),
      ∀ f : ((A.obj (1 : ℕ)).obj (op (singleLine.obj ⦋1⦌))) _⦋0⦌,
        arrowElt ((evalAt _ _ f).app (op ⦋0⦌) Z) *
            η (((A.obj (1 : ℕ)).map (singleEnd 0).op).app (op ⦋0⦌) f) =
          η (((A.obj (1 : ℕ)).map (singleEnd 1).op).app (op ⦋0⦌) f) *
            arrowElt ((evalAt _ _ f).app (op ⦋0⦌) W) := by
  obtain ⟨u, -⟩ := h
  obtain ⟨a, rfl⟩ := Quot.exists_rep u
  let B := deloopGamma.obj (AddCommMonCat.of N)
  let η₀ : ((symmMonoidalFun A B).obj (op (singleLine.obj ⦋1⦌))) _⦋0⦌ :=
    ((symmMonoidalFun A B).homSpaceFst W Z (zeroIndex 0)).app (op ⦋0⦌) a
  refine ⟨fun x => arrowElt ((evalDegenerate B x (𝟙 (singleLine.obj ⦋1⦌))).app (op ⦋0⦌) η₀),
    fun f => ?_⟩
  -- the values at the squares `[1] × [1] ⟶ [1] × [1]`
  let V (s r : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) : Multiplicative (Fin 1 → N) :=
    arrowElt ((evalCell B (((A.obj (1 : ℕ)).map (singleLine.map s).op).app (op ⦋0⦌) f)
      (singleLine.map r)).app (op ⦋0⦌) η₀)
  have tri : ∀ s r : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌,
      V (SimplexCategory.δ 1 ≫ s) (SimplexCategory.δ 1 ≫ r) =
        V (SimplexCategory.δ 0 ≫ s) (SimplexCategory.δ 0 ≫ r) *
          V (SimplexCategory.δ 2 ≫ s) (SimplexCategory.δ 2 ≫ r) := by
    intro s r
    let τ := (evalCell B (((A.obj (1 : ℕ)).map (singleLine.map s).op).app (op ⦋0⦌) f)
      (singleLine.map r)).app (op ⦋0⦌) η₀
    have face : ∀ j : Fin 3, V (SimplexCategory.δ j ≫ s) (SimplexCategory.δ j ≫ r) =
        arrowElt (((B.obj (1 : ℕ)).map (singleLine.map (SimplexCategory.δ j)).op).app
          (op ⦋0⦌) τ) := by
      intro j
      refine congrArg arrowElt (eq_of_π₀_mk_eq_discrete (Eq.symm ?_))
      refine (π₀_mk_map_evalCell B (singleLine.map (SimplexCategory.δ j)) _ _ η₀).trans ?_
      rw [Functor.map_comp singleLine _ r, Functor.map_comp singleLine _ s, op_comp,
        Functor.map_comp]
      rfl
    rw [face, face, face]
    exact arrowElt_triangle τ
  have hid : ((A.obj (1 : ℕ)).map (singleLine.map (𝟙 ⦋1⦌)).op).app (op ⦋0⦌) f = f := by
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hend : ∀ (j : Fin 2) (b : (symmMonoidalFun A B).Obj),
      SSet.π₀.mk (((symmMonoidalFun A B).map
          (singleLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌) η₀) =
        SSet.π₀.mk (((symmMonoidalFun A B).map (toZero (singleLine.obj ⦋0⦌)).op).app (op ⦋0⦌) b) →
      V (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ j) = arrowElt ((evalAt B _ f).app (op ⦋0⦌) b) := by
    intro j b hb
    let c := singleLine.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    have e := congrArg (SSet.mapπ₀ (evalCell B f c)) hb
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    refine congrArg arrowElt (Eq.trans ?_ ((eq_of_π₀_mk_eq_discrete e).trans ?_))
    · rw [hid]
      refine Eq.symm ((congrArg (fun φ => φ.app (op ⦋0⦌) η₀)
        (map_comp_evalCell B (singleLine.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op f c)).trans ?_)
      exact congrArg (fun c' => (evalCell B f c').app (op ⦋0⦌) η₀) (singleLine.map_comp _ _).symm
    · refine (congrArg (fun φ => φ.app (op ⦋0⦌) b)
        (map_comp_evalCell B (toZero (singleLine.obj ⦋0⦌)).op f c)).trans ?_
      exact congrArg (fun c' => (evalCell B f c').app (op ⦋0⦌) b) (hom_zeroIndex_ext _ _)
  have hdeg : ∀ j : Fin 2, V (SimplexCategory.const ⦋1⦌ ⦋1⦌ j) (𝟙 _) =
      arrowElt ((evalDegenerate B (((A.obj (1 : ℕ)).map (singleEnd j).op).app (op ⦋0⦌) f)
        (𝟙 (singleLine.obj ⦋1⦌))).app (op ⦋0⦌) η₀) := by
    intro j
    have hg : toZero (singleLine.obj ⦋1⦌) ≫ singleEnd j =
        singleLine.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ j) := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    have e : ((A.obj (1 : ℕ)).map (singleLine.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ j)).op).app
        (op ⦋0⦌) f = ((A.obj (1 : ℕ)).map (toZero (singleLine.obj ⦋1⦌)).op).app (op ⦋0⦌)
          (((A.obj (1 : ℕ)).map (singleEnd j).op).app (op ⦋0⦌) f) := by
      rw [← hg, op_comp, Functor.map_comp]
      rfl
    have e' : singleLine.map (𝟙 ⦋1⦌) = 𝟙 (singleLine.obj ⦋1⦌) := singleLine.map_id _
    dsimp only [V]
    rw [e, e']
    rfl
  -- the two triangles of the square
  have e₁ : (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌) ≫ SimplexCategory.σ 0 = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_succ (i := 0)
  have e₂ : (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌) ≫ SimplexCategory.σ 1 = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_self (i := 1)
  have e₃ : (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌) ≫ SimplexCategory.σ 0 = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_self (i := 0)
  have e₄ : (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌) ≫ SimplexCategory.σ 1 = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_succ (i := 1)
  have e₅ : (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌) ≫ SimplexCategory.σ 1 =
      SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
    ext i
    fin_cases i <;> rfl
  have e₆ : (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌) ≫ SimplexCategory.σ 0 =
      SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by
    ext i
    fin_cases i <;> rfl
  have h₁ := tri (SimplexCategory.σ 0) (SimplexCategory.σ 1)
  have h₂ := tri (SimplexCategory.σ 1) (SimplexCategory.σ 0)
  rw [e₁, e₂, e₃, e₄, e₅, e₆] at h₁ h₂
  rw [hend 0 W ((symmMonoidalFun A B).π₀_mk_source_homSpaceFst W Z _ a), hdeg] at h₂
  rw [hend 1 Z ((symmMonoidalFun A B).π₀_mk_target_homSpaceFst W Z _ a), hdeg] at h₁
  exact h₁.symm.trans h₂

end symmMonoidalFun

end HigherCat
