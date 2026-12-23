import Canon.Lemmas.DouglasReutter.LineState
import Canon.Lemmas.DouglasReutter.Moves.Basic

/-!
# The 10j symbol of ten 1-morphisms and that of a state

The invariance proof of Douglas and Reutter works with the 10j symbols
`DouglasReutter.Moves.posValue` and `DouglasReutter.Moves.negValue` of ten 1-morphisms, one for each
triangle of a 4-simplex, and five 2-morphisms. The official symbol `DouglasReutter.State.tenJ` takes
the 1-morphisms from a state of an oriented triangulation and its branch from the orientation.

## Main results

* `Published2.Links.TenJ.tenJ_eq`: the symbol of a state is that of its ten 1-morphisms, the
  positive one where the orientation agrees with the order of the vertices.
* `Published2.Links.TenJ.posValue_eq`, `Published2.Links.TenJ.negValue_eq`: conversely the symbol of
  any ten simple 1-morphisms that fit together is that of a state of the 4-simplex.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open DouglasReutter DouglasReutter.Moves

namespace Published2.Links.TenJ

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

section State

variable {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}
  (Γ : State M T.complex.toPreAbstractSimplicialComplex) (oT : T.Orientation 4)
  (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)

open scoped Classical in
/-- The official 10j symbol of a state at a 4-simplex is the symbol of the ten 1-morphisms that the
state puts on the triangles: the positive one if the orientation agrees with the order of the
vertices, and the negative one if it does not. The vectors in the ten associator state spaces are
given by `x` and `y`. -/
theorem tenJ_eq (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ) :
    Γ.tenJ h S oT ξ (Γ.assocVector x y _ ξ.face0) (Γ.assocVector x y _ ξ.face1)
        (Γ.assocVector x y _ ξ.face2) (Γ.assocVector x y _ ξ.face3)
        (Γ.assocVector x y _ ξ.face4) =
      if ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1 then
        posValue h S (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0)
          (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1)
          (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
          (x ξ.face4) (x ξ.face2) (x ξ.face0) (y ξ.face3) (y ξ.face1)
      else
        negValue h S (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0)
          (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1)
          (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
          (x ξ.face1) (x ξ.face3) (y ξ.face0) (y ξ.face2) (y ξ.face4) :=
  Γ.tenJ_assocVector h S oT ξ x y

end State

section Simplex

variable {O : Fin 5 → Fin 5 → B} (hO : ∀ i j, i < j → IsSimple (O i j))
  (t : ∀ i j l, i < j → j < l → (M.tensorObj (O i j) (O j l) ⟶ O i l))
  (ht : ∀ i j l hij hjl, Simple (t i j l hij hjl))

/-- The state of the 4-simplex with given simple objects on the edges and given simple 1-morphisms
on the triangles. -/
def simplexState : State M (⊤ : PreAbstractSimplicialComplex (Fin 5)) where
  obj e := O e.1.1 e.1.2
  hom s := t s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2.1
  isSimple_obj e := hO _ _ e.2.1
  simple_hom s := ht _ _ _ s.2.1 s.2.2.1

/-- The positive 10j symbol of ten simple 1-morphisms that fit together is the official one, for the
sign `+1`, of the state that they form on the 4-simplex. -/
theorem posValue_eq
    (a₄ : assocLeft M (t 0 1 2 (by decide) (by decide)) (t 0 2 3 (by decide) (by decide)) ⟶
      assocRight M (t 1 2 3 (by decide) (by decide)) (t 0 1 3 (by decide) (by decide)))
    (a₂ : assocLeft M (t 0 1 3 (by decide) (by decide)) (t 0 3 4 (by decide) (by decide)) ⟶
      assocRight M (t 1 3 4 (by decide) (by decide)) (t 0 1 4 (by decide) (by decide)))
    (a₀ : assocLeft M (t 1 2 3 (by decide) (by decide)) (t 1 3 4 (by decide) (by decide)) ⟶
      assocRight M (t 2 3 4 (by decide) (by decide)) (t 1 2 4 (by decide) (by decide)))
    (b₃ : assocRight M (t 1 2 4 (by decide) (by decide)) (t 0 1 4 (by decide) (by decide)) ⟶
      assocLeft M (t 0 1 2 (by decide) (by decide)) (t 0 2 4 (by decide) (by decide)))
    (b₁ : assocRight M (t 2 3 4 (by decide) (by decide)) (t 0 2 4 (by decide) (by decide)) ⟶
      assocLeft M (t 0 2 3 (by decide) (by decide)) (t 0 3 4 (by decide) (by decide))) :
    posValue h S _ _ _ _ _ _ _ _ _ _ a₄ a₂ a₀ b₃ b₁ =
      (simplexState hO t ht).tenJOfSign h S fourSimplex true a₀ b₁ a₂ b₃ a₄ :=
  rfl

/-- The negative 10j symbol of ten simple 1-morphisms that fit together is the official one, for the
sign `-1`, of the state that they form on the 4-simplex. -/
theorem negValue_eq
    (a₁ : assocLeft M (t 0 2 3 (by decide) (by decide)) (t 0 3 4 (by decide) (by decide)) ⟶
      assocRight M (t 2 3 4 (by decide) (by decide)) (t 0 2 4 (by decide) (by decide)))
    (a₃ : assocLeft M (t 0 1 2 (by decide) (by decide)) (t 0 2 4 (by decide) (by decide)) ⟶
      assocRight M (t 1 2 4 (by decide) (by decide)) (t 0 1 4 (by decide) (by decide)))
    (b₀ : assocRight M (t 2 3 4 (by decide) (by decide)) (t 1 2 4 (by decide) (by decide)) ⟶
      assocLeft M (t 1 2 3 (by decide) (by decide)) (t 1 3 4 (by decide) (by decide)))
    (b₂ : assocRight M (t 1 3 4 (by decide) (by decide)) (t 0 1 4 (by decide) (by decide)) ⟶
      assocLeft M (t 0 1 3 (by decide) (by decide)) (t 0 3 4 (by decide) (by decide)))
    (b₄ : assocRight M (t 1 2 3 (by decide) (by decide)) (t 0 1 3 (by decide) (by decide)) ⟶
      assocLeft M (t 0 1 2 (by decide) (by decide)) (t 0 2 3 (by decide) (by decide))) :
    negValue h S _ _ _ _ _ _ _ _ _ _ a₁ a₃ b₀ b₂ b₄ =
      (simplexState hO t ht).tenJOfSign h S fourSimplex false b₀ a₁ b₂ a₃ b₄ :=
  rfl

end Simplex

end Published2.Links.TenJ
