import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Cone

/-!
# Simplices on joins of ordered sets

A simplex on the elements of `P` followed by those of `Q` consists of simplices on `P` and `Q`,
equivalences from the categories of the first to those of the second, and coherent isomorphisms.
When the first simplex is a composable string this is a composable string of cones over the second.

## Main definitions

* `FurtherProofs.MultifusionClassification.Gluing α β`: the data that join two simplices.
* `FurtherProofs.MultifusionClassification.Gluing.join`: the joined simplex.
* `FurtherProofs.MultifusionClassification.Gluing.ofCones`: the data given by a string of cones.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion HigherFusion.SVectNondegenerate

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {I P Q : Type} [Preorder I] [Preorder P] [Preorder Q]

/-- Simplices with the same data are equal. -/
theorem PseudoSimplex.ext' {σ τ : PseudoSimplex k I} (h : σ.obj = τ.obj)
    (h' : ∀ {i j : I} (h : i ≤ j), HEq (σ.map h) (τ.map h))
    (h'' : ∀ {i j l : I} (h : i ≤ j) (h' : j ≤ l), HEq (σ.comp h h') (τ.comp h h')) : σ = τ := by
  obtain ⟨o, m, c, _⟩ := σ
  obtain ⟨o', m', c', _⟩ := τ
  dsimp only at h
  subst h
  obtain rfl : @m = @m' := by
    funext i j h
    exact eq_of_heq (h' h)
  obtain rfl : @c = @c' := by
    funext i j l h h'
    exact eq_of_heq (h'' h h')
  rfl

/-- The data that join two simplices. -/
structure Gluing (α : PseudoSimplex k P) (β : PseudoSimplex k Q) where
  /-- The equivalences from the categories of the first to those of the second. -/
  map (i : P) (j : Q) : Hom (α.obj i) (β.obj j)
  /-- The isomorphisms for composites with equivalences of the first simplex. -/
  front {i i' : P} (h : i ≤ i') (j : Q) : HomIso ((α.map h).comp (map i' j)) (map i j)
  /-- The isomorphisms for composites with equivalences of the second simplex. -/
  back (i : P) {j j' : Q} (h : j ≤ j') : HomIso ((map i j).comp (β.map h)) (map i j')
  front_front {i i' i'' : P} (h : i ≤ i') (h' : i' ≤ i'') (j : Q) (X : (α.obj i).carrier) :
    (map i'' j).functor.map ((α.comp h h').app X) ≫ (front (h.trans h') j).app X =
      (front h' j).app ((α.map h).functor.obj X) ≫ (front h j).app X
  front_back {i i' : P} (h : i ≤ i') {j j' : Q} (h' : j ≤ j') (X : (α.obj i).carrier) :
    (β.map h').functor.map ((front h j).app X) ≫ (back i h').app X =
      (back i' h').app ((α.map h).functor.obj X) ≫ (front h j').app X
  back_back (i : P) {j j' j'' : Q} (h : j ≤ j') (h' : j' ≤ j'') (X : (α.obj i).carrier) :
    (β.map h').functor.map ((back i h).app X) ≫ (back i h').app X =
      (β.comp h h').app ((map i j).functor.obj X) ≫ (back i (h.trans h')).app X

namespace Gluing

variable {α : PseudoSimplex k P} {β : PseudoSimplex k Q} (G : Gluing α β)

variable (α β) in
/-- The categories of the joined simplex. -/
def joinObj : Join P Q → SVectNondegenerate k
  | .front i => α.obj i
  | .back j => β.obj j

/-- The equivalences of the joined simplex. -/
def joinMap : {i j : Join P Q} → i ≤ j → Hom (joinObj α β i) (joinObj α β j)
  | .front _, .front _, h => α.map h
  | .front i, .back j, _ => G.map i j
  | .back _, .back _, h => β.map h

/-- The isomorphisms of the joined simplex. -/
def joinComp : {i j l : Join P Q} → (h : i ≤ j) → (h' : j ≤ l) →
    HomIso ((G.joinMap h).comp (G.joinMap h')) (G.joinMap (h.trans h'))
  | .front _, .front _, .front _, h, h' => α.comp h h'
  | .front _, .front _, .back j, h, _ => G.front h j
  | .front i, .back _, .back _, _, h' => G.back i h'
  | .back _, .back _, .back _, h, h' => β.comp h h'

/-- The joined simplex. -/
def join : PseudoSimplex k (Join P Q) where
  obj := joinObj α β
  map := G.joinMap
  comp := G.joinComp
  assoc {i j l m} h h' h'' X := by
    match i, j, l, m, h, h', h'', X with
    | .front _, .front _, .front _, .front _, h, h', h'', X => exact α.assoc h h' h'' X
    | .front _, .front _, .front _, .back j, h, h', _, X => exact G.front_front h h' j X
    | .front _, .front _, .back _, .back _, h, _, h', X => exact G.front_back h h' X
    | .front i, .back _, .back _, .back _, _, h, h', X => exact G.back_back i h h' X
    | .back _, .back _, .back _, .back _, h, h', h'', X => exact β.assoc h h' h'' X

/-- The data of a simplex on a join. -/
def ofJoin (τ : PseudoSimplex k (Join P Q)) :
    Gluing (τ.reindex Join.frontHom) (τ.reindex Join.backHom) where
  map i j := τ.map (i := .front i) (j := .back j) trivial
  front h j := τ.comp (i := .front _) (j := .front _) (l := .back j) h trivial
  back i _ _ h := τ.comp (i := .front i) (j := .back _) (l := .back _) trivial h
  front_front h h' j X := τ.assoc (i := .front _) (j := .front _) (l := .front _) (m := .back j)
    h h' trivial X
  front_back h _ _ h' X := τ.assoc (i := .front _) (j := .front _) (l := .back _) (m := .back _)
    h trivial h' X
  back_back i _ _ _ h h' X := τ.assoc (i := .front i) (j := .back _) (l := .back _) (m := .back _)
    trivial h h' X

theorem join_ofJoin (τ : PseudoSimplex k (Join P Q)) : (ofJoin τ).join = τ := by
  refine PseudoSimplex.ext' (funext ?_) ?_ ?_
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) (_ | _) h
    exacts [HEq.rfl, HEq.rfl, h.elim, HEq.rfl]
  · rintro (_ | _) (_ | _) (_ | _) h h'
    exacts [HEq.rfl, HEq.rfl, h'.elim, HEq.rfl, h.elim, h.elim, h'.elim, HEq.rfl]

theorem join_injective : Function.Injective (join : Gluing α β → _) := fun G G' h =>
  eq_of_heq (congr_arg_heq ofJoin h : HEq (ofJoin G.join) (ofJoin G'.join))

end Gluing

section Cones

variable {σ : PseudoSimplex k Q}

variable (σ) in
/-- The category of a cone. -/
@[reducible]
def apex : Cone σ ⥤ SVectNondegenerate k where
  obj γ := γ.pt
  map m := m.map

theorem ConeHom.comp_app_eq {γ γ' : Cone σ} {m m' : γ ⟶ γ'} (h : m = m') (j : Q)
    (X : γ.pt.carrier) : (m.comp j).app X =
      eqToHom (congrArg (fun m : ConeHom γ γ' => (m.map.comp (γ'.map j)).functor.obj X) h) ≫
        (m'.comp j).app X := by
  subst h
  exact (Category.id_comp _).symm

theorem PseudoSimplex.map_ofFunctor_comp_app (c : P ⥤ SVectNondegenerate k) {i j l : P}
    (h : i ≤ j) (h' : j ≤ l) {A : SVectNondegenerate k} (F : Hom (c.obj l) A)
    (X : (c.obj i).carrier) :
    F.functor.map (((PseudoSimplex.ofFunctor c).comp h h').app X) =
      eqToHom (congrArg (fun m : Hom (c.obj i) (c.obj l) => F.functor.obj (m.functor.obj X))
        (c.map_comp (homOfLE h) (homOfLE h')).symm) :=
  (congrArg F.functor.map (HomIso.ofEq_app (c.map_comp (homOfLE h) (homOfLE h')).symm X)).trans
    (eqToHom_map _ _)

/-- The data given by a composable string of cones. -/
def Gluing.ofCones (x : P ⥤ Cone σ) : Gluing (PseudoSimplex.ofFunctor (x ⋙ apex σ)) σ where
  map i j := (x.obj i).map j
  front h j := (x.map (homOfLE h)).comp j
  back i _ _ h := (x.obj i).comp h
  front_front {i i' i''} h h' j X := by
    refine (congrArg₂ (· ≫ ·) (PseudoSimplex.map_ofFunctor_comp_app (x ⋙ apex σ) h h' _ X)
      ((ConeHom.comp_app_eq (x.map_comp (homOfLE h) (homOfLE h')) j X).trans (congrArg (_ ≫ ·)
        (ConeHom.trans_comp_app (x.map (homOfLE h)) (x.map (homOfLE h')) j X)))).trans ?_
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)
  front_back h _ _ h' X := (x.map (homOfLE h)).assoc h' X
  back_back i _ _ _ h h' X := (x.obj i).assoc h h' X

theorem HomIso.app_eq_of_idem {A B : SVectNondegenerate k} {F : Hom A A} (e : F = Hom.id A)
    {K : Hom A B} (a : HomIso (F.comp K) K) (Y : A.carrier)
    {p : K.functor.obj (F.functor.obj (F.functor.obj Y)) = K.functor.obj (F.functor.obj Y)}
    (h : eqToHom p ≫ a.app Y = a.app (F.functor.obj Y) ≫ a.app Y) :
    a.app Y = eqToHom (congrArg (fun m : Hom A A => K.functor.obj (m.functor.obj Y)) e) := by
  subst e
  exact ((cancel_mono (a.app Y)).1 h).symm

/-- The composable string of cones of given data. -/
def Gluing.toCones {c : P ⥤ SVectNondegenerate k} (G : Gluing (PseudoSimplex.ofFunctor c) σ) :
    P ⥤ Cone σ where
  obj i := ⟨c.obj i, G.map i, G.back i, G.back_back i⟩
  map h := ⟨c.map h, G.front (leOfHom h), G.front_back (leOfHom h)⟩
  map_id i := ConeHom.ext (c.map_id i) fun j X => by
    refine (HomIso.app_eq_of_idem (c.map_id i) (G.front le_rfl j) X
      ((congrArg (· ≫ _) (PseudoSimplex.map_ofFunctor_comp_app c le_rfl le_rfl _ X)).symm.trans
        (G.front_front le_rfl le_rfl j X))).trans (Category.comp_id _).symm
  map_comp h h' := ConeHom.ext (c.map_comp h h') fun j X => by
    refine Eq.symm ((congrArg (_ ≫ ·) ((ConeHom.trans_comp_app _ _ j X).trans
      ((G.front_front (leOfHom h) (leOfHom h') j X).symm.trans (congrArg (· ≫ _)
        (PseudoSimplex.map_ofFunctor_comp_app c (leOfHom h) (leOfHom h') _ X))))).trans ?_)
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)

end Cones

end FurtherProofs.MultifusionClassification
