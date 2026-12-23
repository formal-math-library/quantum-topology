import Canon.Bridge.Proofs.LinkHomology.CubeFunctor
import Canon.CategoryTheory.Bicategory.BurnsideCube
import Canon.Lemmas.Bicategory.PosetLax
import Canon.Lemmas.Burnside.CubeLaxIso
import Canon.Lemmas.Burnside.CubeOrder
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FunctorIso

/-!
# Functors from the cube to the Burnside category

The proofs about the Khovanov homotopy type record a functor from the cube to the Burnside category
by its values on the morphisms that are no identities, `Canon.LinkHomology.BurnsideCubeFunctor`.
Officially it is a strictly unitary lax functor, `BurnsideCube.CubeFunctor`.  Forgetting the values
on identities, `Burnside.toCubeFunctor`, turns the official functors into those of the proofs; up to
isomorphism every functor of the proofs arises in this way, from one official functor.

## Main definition

* `Published2.Links.CubeFunctor.toOfficial`: the official functor of a functor of the proofs.

## Main results

* `Published2.Links.CubeFunctor.exists_iso`: every functor of the proofs comes from an official one.
* `Published2.Links.CubeFunctor.nonempty_laxIso_iff`: official functors are isomorphic exactly when
  the functors of the proofs are.
* `Published2.Links.CubeFunctor.nonempty_laxIso_toOfficial`: the round trip from the official
  functors.
-/

namespace Published2.Links.CubeFunctor

open CategoryTheory Bicategory
open Burnside
open Canon.LinkHomology (CubeVertex BurnsideCubeFunctor)

attribute [local instance] Burnside.Cube.homOrder

variable {n : ℕ}

/-- The order of the cube category is the reverse of the order of the coordinates. -/
theorem vertex_lt {a b : Cube n} (h : a < b) : b.vertex < a.vertex :=
  ⟨h.1, h.2⟩

variable (G : BurnsideCubeFunctor n)

/-- The finite set of a functor of the proofs at a vertex, as an object of the Burnside category. -/
def setAt (v : CubeVertex n) : FiniteSet.{0} := ⟨G.obj v, G.finite_obj v⟩

/-- The span of a functor of the proofs over a strict inequality, as a correspondence. -/
def corr {u v : CubeVertex n} (h : v < u) : setAt G u ⟶ setAt G v :=
  (⟨G.hom u v h, G.finite_hom u v h, G.src, G.tgt⟩ : Correspondence _ _)

/-- The comparison bijection of a functor of the proofs, on elements of correspondences. -/
def compEquiv {u v w : CubeVertex n} (h : v < u) (h' : w < v) :
    (corr G h ≫ corr G h').carrier ≃ (corr G (h'.trans h)).carrier where
  toFun p := G.comp h h' ⟨p.1, p.2.symm⟩
  invFun a := ⟨((G.comp h h').symm a).1, ((G.comp h h').symm a).2.symm⟩
  left_inv p := Subtype.ext (by
    show ((G.comp h h').symm (G.comp h h' ⟨p.1, p.2.symm⟩)).1 = p.1
    rw [Equiv.symm_apply_apply])
  right_inv a := (G.comp h h').apply_symm_apply a

/-- The comparison bijection of a functor of the proofs, as a morphism of correspondences. -/
def corrComp {u v w : CubeVertex n} (h : v < u) (h' : w < v) :
    corr G h ≫ corr G h' ⟶ corr G (h'.trans h) :=
  (⟨compEquiv G h h', fun p => G.src_comp h h' ⟨p.1, p.2.symm⟩,
    fun p => G.tgt_comp h h' ⟨p.1, p.2.symm⟩⟩ : Correspondence.Hom _ _)

/-- The data of a functor of the proofs as data on the partially ordered set of the vertices. -/
def data : PosetLax.Data (Cube n) FiniteSet.{0} where
  obj v := setAt G v.vertex
  map h := corr G (vertex_lt h)
  mapComp h₁ h₂ := corrComp G (vertex_lt h₁) (vertex_lt h₂)
  assoc h₁ h₂ h₃ := Correspondence.hom_ext fun p =>
    (G.comp_assoc (vertex_lt h₁) (vertex_lt h₂) (vertex_lt h₃) p.1.2.1.2 p.1.2.1.1 p.1.1
      p.1.2.2.symm p.2.symm).symm

/-- The official functor of a functor of the proofs. -/
noncomputable def toOfficial : BurnsideCube.CubeFunctor.{0} n := (data G).toFunctor

/-- The official functor has the given correspondences over strict inequalities. -/
theorem toOfficial_map {u v : CubeVertex n} (h : v < u) :
    (toOfficial G).map (cubeArrow h.le).toLoc = corr G h :=
  (data G).toFunctor_map_of_lt _ (show (⟨u⟩ : Cube n) < ⟨v⟩ from ⟨h.1, h.2⟩)

/-- Equal correspondences have the same elements. -/
def castEquiv {X Y : FiniteSet.{0}} {A B : X ⟶ Y} (e : A = B) : A.carrier ≃ B.carrier :=
  Equiv.cast (congrArg Correspondence.carrier e)

/-- Equal correspondences have the same source map. -/
theorem source_castEquiv {X Y : FiniteSet.{0}} {A B : X ⟶ Y} (e : A = B) (a : A.carrier) :
    B.source (castEquiv e a) = A.source a := by
  subst e
  rfl

/-- Equal correspondences have the same target map. -/
theorem target_castEquiv {X Y : FiniteSet.{0}} {A B : X ⟶ Y} (e : A = B) (a : A.carrier) :
    B.target (castEquiv e a) = A.target a := by
  subst e
  rfl

/-- A 2-morphism from a composite of correspondences, transported along equalities, has the same
values on elements. -/
theorem castEquiv_toEquiv {X Y Z : FiniteSet.{0}} {A A' : X ⟶ Y} {B B' : Y ⟶ Z} {C C' C'' : X ⟶ Z}
    (eA : A = A') (eB : B = B') (η : A' ≫ B' ⟶ C) (eC : C = C') (eC' : C' = C'') (eC'' : C'' = C)
    (e : A ≫ B = A' ≫ B') (p : (A ≫ B).carrier)
    (h : A'.target (castEquiv eA p.1.2) = B'.source (castEquiv eB p.1.1)) :
    castEquiv eC'' (Correspondence.Hom.toEquiv
      ((eqToHom e ≫ η ≫ eqToHom eC) ≫ eqToHom eC') p) =
        η.toEquiv ⟨(castEquiv eB p.1.1, castEquiv eA p.1.2), h⟩ := by
  subst eA eB eC eC'
  rfl

/-- The official functor of a functor of the proofs gives this functor back. -/
noncomputable def iso : (toCubeFunctor (toOfficial G)).Iso G where
  obj v := Equiv.refl (G.obj v)
  hom h := castEquiv (toOfficial_map G h)
  src_hom h a := source_castEquiv (toOfficial_map G h) a
  tgt_hom h a := target_castEquiv (toOfficial_map G h) a
  comp_hom {u v w} huv hvw a b hab := by
    have h₁ : (⟨u⟩ : Cube n) < ⟨v⟩ := ⟨huv.1, huv.2⟩
    have h₂ : (⟨v⟩ : Cube n) < ⟨w⟩ := ⟨hvw.1, hvw.2⟩
    have key := (data G).toFunctor_mapComp_of_lt (cubeArrow huv.le).toLoc (cubeArrow hvw.le).toLoc
      h₁ h₂
    let F := toOfficial G
    let p : (F.map (cubeArrow huv.le).toLoc ≫ F.map (cubeArrow hvw.le).toLoc).carrier :=
      ⟨(b, a), hab.symm⟩
    refine (congrArg (fun η => castEquiv (toOfficial_map G (hvw.trans huv))
      (Correspondence.Hom.toEquiv (η ≫ castHom F (Subsingleton.elim (cubeArrow huv.le ≫
        cubeArrow hvw.le) (cubeArrow (hvw.trans huv).le))) p)) key).trans ?_
    exact castEquiv_toEquiv (toOfficial_map G huv) (toOfficial_map G hvw)
      (corrComp G huv hvw) (toOfficial_map G (hvw.trans huv)).symm rfl
      (toOfficial_map G (hvw.trans huv))
      (congrArg₂ (· ≫ ·) (toOfficial_map G huv) (toOfficial_map G hvw)) p
      ((target_castEquiv _ _).trans (hab.symm.trans (source_castEquiv _ _).symm))

variable {G}

/-- An isomorphism of official functors gives one of the functors of the proofs. -/
def isoOfLaxIso {F F' : BurnsideCube.CubeFunctor.{0} n} (Ψ : LaxIso F F') :
    (toCubeFunctor F).Iso (toCubeFunctor F') where
  obj v := Ψ.obj ⟨v⟩
  hom h := Ψ.map (cubeArrow h.le)
  src_hom h a := Ψ.source_map (cubeArrow h.le) a
  tgt_hom h a := Ψ.target_map (cubeArrow h.le) a
  comp_hom huv hvw _ _ hab := Ψ.map_compHom (cubeArrow huv.le) (cubeArrow hvw.le)
    (cubeArrow (hvw.trans huv).le) (Subsingleton.elim _ _) ⟨(_, _), hab.symm⟩

/-- An isomorphism of the functors of the proofs comes from one of the official functors. -/
theorem exists_laxIso {F F' : BurnsideCube.CubeFunctor.{0} n}
    (e : (toCubeFunctor F).Iso (toCubeFunctor F')) :
    ∃ Ψ : LaxIso F F', ∀ v, Ψ.obj ⟨v⟩ = e.obj v := by
  let ψ : ∀ ⦃u v : Cube n⦄ (f : u ⟶ v), Cube.IsEdge u v →
      IsoOver F F' (fun v => e.obj v.vertex) f := fun u v f hf =>
    ⟨e.hom hf.lt, e.src_hom hf.lt, e.tgt_hom hf.lt⟩
  obtain ⟨Ψ, hΨ, -⟩ := Cube.exists_laxIso_of_faces ψ fun u m m' w f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂ _ d
      hf hg => IsoOver.comp_eq_comp _ _ _ _ hf hg fun p q hpq => by
    have h₁ := e.comp_hom hf₁.lt hf₂.lt p.1.2 p.1.1 p.2.symm
    have h₂ := e.comp_hom hg₁.lt hg₂.lt q.1.2 q.1.1 q.2.symm
    exact h₁.symm.trans ((congrArg (e.hom (hf₂.lt.trans hf₁.lt)) hpq).trans h₂)
  exact ⟨Ψ, fun v => hΨ ⟨v⟩⟩

/-- Up to isomorphism every functor of the proofs is an official functor without its values on
identities. -/
theorem exists_iso (G : BurnsideCubeFunctor n) :
    ∃ F : BurnsideCube.CubeFunctor.{0} n, Nonempty ((toCubeFunctor F).Iso G) :=
  ⟨toOfficial G, ⟨iso G⟩⟩

/-- Two official functors are isomorphic exactly when the two functors of the proofs are. -/
theorem nonempty_laxIso_iff {F F' : BurnsideCube.CubeFunctor.{0} n} :
    Nonempty (LaxIso F F') ↔ Nonempty ((toCubeFunctor F).Iso (toCubeFunctor F')) :=
  ⟨fun ⟨Ψ⟩ => ⟨isoOfLaxIso Ψ⟩, fun ⟨e⟩ => ⟨(exists_laxIso e).choose⟩⟩

/-- An official functor is determined up to isomorphism by the functor of the proofs. -/
theorem nonempty_laxIso_toOfficial (F : BurnsideCube.CubeFunctor.{0} n) :
    Nonempty (LaxIso (toOfficial (toCubeFunctor F)) F) :=
  nonempty_laxIso_iff.2 ⟨iso (toCubeFunctor F)⟩

end Published2.Links.CubeFunctor
