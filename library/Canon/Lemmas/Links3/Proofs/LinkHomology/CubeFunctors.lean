import Canon.Bridge.Proofs.LinkHomology.CubeFunctor
import Canon.Lemmas.Bicategory.PosetLax
import Canon.Lemmas.Burnside.CubeOrder
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FunctorIso

/-!
# Functors on the cube with values in the Burnside category

Some proofs record such a functor as span data on the strict inequalities of the cube
(`Canon.LinkHomology.BurnsideCubeFunctor`); officially it is a strictly unitary lax functor. Every
lax functor gives span data (`Burnside.toCubeFunctor`), and all span data arise in this way, up to
isomorphism.

## Main results

* `Published3.Links.CubeFunctors.laxOfCube`: the lax functor of span data.
* `Published3.Links.CubeFunctors.toCubeFunctorIso`: its span data are the given ones.
-/

open CategoryTheory Bicategory Burnside
open Canon.LinkHomology (CubeVertex BurnsideCubeFunctor)

namespace Published3.Links.CubeFunctors

/-- The identification of the composites of equal correspondences, on elements. -/
theorem eqToHom_comp_toEquiv {X Y Z : FiniteSet.{0}} {A A' : X ⟶ Y} {B B' : Y ⟶ Z} (hA : A = A')
    (hB : B = B') (p : (A ≫ B).carrier) :
    (eqToHom (congrArg₂ (· ≫ ·) hA hB) : A ≫ B ⟶ A' ≫ B').toEquiv p =
      ⟨((eqToHom hB : B ⟶ B').toEquiv p.1.1, (eqToHom hA : A ⟶ A').toEquiv p.1.2), by
        rw [(eqToHom hB : B ⟶ B').source_comm, (eqToHom hA : A ⟶ A').target_comm]
        exact p.2⟩ := by
  subst hA hB
  rfl

/-- Identifications after a morphism that lead back to its target cancel. -/
theorem comp_eqToHom_cancel {C : Type*} [Category* C] {X X' Y Z W : C} (e : X' = X) (f : X ⟶ Y)
    (e₁ : Y = Z) (e₂ : Z = W) (e₃ : W = Y) :
    ((eqToHom e ≫ f ≫ eqToHom e₁) ≫ eqToHom e₂) ≫ eqToHom e₃ = eqToHom e ≫ f := by
  subst e e₁ e₂
  simp

attribute [local instance] Burnside.Cube.homOrder

variable {n : ℕ}

/-- In the order of the cube category the vertices decrease. -/
theorem vertex_lt_of_lt {a b : Burnside.Cube n} (h : a < b) : b.vertex < a.vertex :=
  lt_of_le_not_ge h.le h.not_ge

variable (F : BurnsideCubeFunctor n)

/-- The span data on the order of the cube category. -/
def laxData : PosetLax.Data (Burnside.Cube n) FiniteSet.{0} where
  obj v := ⟨F.obj v.vertex, F.finite_obj _⟩
  map {a b} h := ⟨F.hom a.vertex b.vertex (vertex_lt_of_lt h), F.finite_hom _ _ _, F.src, F.tgt⟩
  mapComp h₁ h₂ :=
    ⟨(cubePairEquiv _ _).symm.trans (F.comp (vertex_lt_of_lt h₁) (vertex_lt_of_lt h₂)),
      fun _ => F.src_comp _ _ _, fun _ => F.tgt_comp _ _ _⟩
  assoc h₁ h₂ h₃ := Correspondence.hom_ext fun _ =>
    (F.comp_assoc (vertex_lt_of_lt h₁) (vertex_lt_of_lt h₂) (vertex_lt_of_lt h₃) _ _ _ _ _).symm

/-- **The lax functor of span data.** -/
noncomputable def laxOfCube :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) FiniteSet.{0} :=
  (laxData F).toFunctor

/-- A smaller vertex is larger in the order of the cube category. -/
theorem lt_of_vertex_lt {u v : CubeVertex n} (h : v < u) : (⟨u⟩ : Burnside.Cube n) < ⟨v⟩ :=
  lt_of_le_not_ge h.le h.not_ge

/-- The correspondence of the lax functor along a strict inequality is the given span. -/
noncomputable def laxMapHom {u v : CubeVertex n} (h : v < u) :
    (laxOfCube F).map (cubeArrow h.le).toLoc ⟶ (laxData F).map (lt_of_vertex_lt h) :=
  eqToHom ((laxData F).toFunctor_map_of_lt (cubeArrow h.le).toLoc (lt_of_vertex_lt h))

/-- The span data of the lax functor of span data are the given ones. -/
noncomputable def toCubeFunctorIso :
    BurnsideCubeFunctor.Iso (toCubeFunctor (laxOfCube F)) F where
  obj _ := Equiv.refl _
  hom h := (laxMapHom F h).toEquiv
  src_hom h a := (laxMapHom F h).source_comm a
  tgt_hom h a := (laxMapHom F h).target_comm a
  comp_hom {u v w} huv hvw a b hab := by
    have key : compHom (laxOfCube F) (cubeArrow huv.le) (cubeArrow hvw.le)
          (cubeArrow (hvw.trans huv).le) (Subsingleton.elim _ _) ≫ laxMapHom F (hvw.trans huv) =
        eqToHom (congrArg₂ (· ≫ ·)
            ((laxData F).toFunctor_map_of_lt (cubeArrow huv.le).toLoc (lt_of_vertex_lt huv))
            ((laxData F).toFunctor_map_of_lt (cubeArrow hvw.le).toLoc (lt_of_vertex_lt hvw))) ≫
          (laxData F).mapComp (lt_of_vertex_lt huv) (lt_of_vertex_lt hvw) := by
      unfold compHom castHom laxMapHom laxOfCube
      rw [(laxData F).toFunctor_mapComp_of_lt (cubeArrow huv.le).toLoc (cubeArrow hvw.le).toLoc
        (lt_of_vertex_lt huv) (lt_of_vertex_lt hvw)]
      exact comp_eqToHom_cancel _ _ _ _ _
    let p : ((laxOfCube F).map (cubeArrow huv.le).toLoc ≫
      (laxOfCube F).map (cubeArrow hvw.le).toLoc).carrier := ⟨(b, a), hab.symm⟩
    refine (congrArg (fun η => Correspondence.Hom.toEquiv η p) key).trans ?_
    exact congrArg ((laxData F).mapComp (lt_of_vertex_lt huv) (lt_of_vertex_lt hvw)).toEquiv
      (eqToHom_comp_toEquiv _ _ _)

end Published3.Links.CubeFunctors
