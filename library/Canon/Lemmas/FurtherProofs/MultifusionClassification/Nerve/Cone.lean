import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Pseudo

/-!
# Cones over simplices of the 2-groupoid of braided fusion categories

A cone over a simplex is a category with compatible equivalences to all categories of the simplex,
which agree up to coherent isomorphisms.  Morphisms of cones are compatible equivalences that
commute with the projections up to coherent isomorphisms.

## Main definitions

* `FurtherProofs.MultifusionClassification.Cone σ`: the category of cones over `σ`.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion HigherFusion.SVectNondegenerate

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k]

variable {I J : Type} [Preorder I] [Preorder J] (σ : PseudoSimplex k I)

/-- A category with compatible equivalences to all categories of a simplex. -/
structure Cone where
  /-- The category. -/
  pt : SVectNondegenerate k
  /-- The equivalences. -/
  map (i : I) : Hom pt (σ.obj i)
  /-- The isomorphisms between them. -/
  comp {i j : I} (h : i ≤ j) : HomIso ((map i).comp (σ.map h)) (map j)
  assoc {i j l : I} (h : i ≤ j) (h' : j ≤ l) (X : pt.carrier) :
    (σ.map h').functor.map ((comp h).app X) ≫ (comp h').app X =
      (σ.comp h h').app ((map i).functor.obj X) ≫ (comp (h.trans h')).app X

variable {σ}

/-- A compatible equivalence that commutes with the projections up to isomorphism. -/
structure ConeHom (γ γ' : Cone σ) where
  /-- The equivalence. -/
  map : Hom γ.pt γ'.pt
  /-- The isomorphisms. -/
  comp (i : I) : HomIso (map.comp (γ'.map i)) (γ.map i)
  assoc {i j : I} (h : i ≤ j) (X : γ.pt.carrier) :
    (σ.map h).functor.map ((comp i).app X) ≫ (γ.comp h).app X =
      (γ'.comp h).app (map.functor.obj X) ≫ (comp j).app X

namespace ConeHom

variable {γ γ' δ δ' : Cone σ}

theorem ext {m m' : ConeHom γ γ'} (h : m.map = m'.map)
    (h' : ∀ i X, (m.comp i).app X =
      eqToHom (congrArg (fun F : Hom γ.pt γ'.pt => (F.comp (γ'.map i)).functor.obj X) h) ≫
        (m'.comp i).app X) : m = m' := by
  obtain ⟨m, c, _⟩ := m
  obtain ⟨m', c', _⟩ := m'
  dsimp only at h
  subst h
  obtain rfl : c = c' := funext fun i => HomIso.ext fun X => (h' i X).trans (Category.id_comp _)
  rfl

/-- The identity. -/
protected def id (γ : Cone σ) : ConeHom γ γ where
  map := Hom.id γ.pt
  comp i := HomIso.leftUnit (γ.map i)
  assoc h X := by
    refine (congrArg (· ≫ _) ((σ.map h).functor.map_id _)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The composite. -/
protected def trans (m : ConeHom γ γ') (m' : ConeHom γ' δ) : ConeHom γ δ where
  map := m.map.comp m'.map
  comp i := HomIso.paste (m'.comp i) (m.comp i)
  assoc h X := by
    rw [HomIso.paste_app, HomIso.paste_app]
    refine (congrArg (· ≫ _) ((σ.map h).functor.map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (m.assoc h X)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (m'.assoc h (m.map.functor.obj X))).trans (Category.assoc _ _ _))

theorem trans_comp_app (m : ConeHom γ γ') (m' : ConeHom γ' δ) (i : I) (X : γ.pt.carrier) :
    ((m.trans m').comp i).app X = (m'.comp i).app (m.map.functor.obj X) ≫ (m.comp i).app X :=
  HomIso.paste_app (m'.comp i) (m.comp i) X

theorem id_trans (m : ConeHom γ γ') : (ConeHom.id γ).trans m = m :=
  ext (id_comp m.map) fun i X => (trans_comp_app _ m i X).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem trans_id (m : ConeHom γ γ') : m.trans (ConeHom.id γ') = m :=
  ext (comp_id m.map) fun i X => trans_comp_app m _ i X

theorem trans_assoc (m : ConeHom γ γ') (m' : ConeHom γ' δ) (m'' : ConeHom δ δ') :
    (m.trans m').trans m'' = m.trans (m'.trans m'') :=
  ext (comp_assoc m.map m'.map m''.map) fun i X => by
    rw [trans_comp_app, trans_comp_app, trans_comp_app, trans_comp_app]
    exact (Category.assoc _ _ _).symm.trans (Category.id_comp _).symm

end ConeHom

instance : Category (Cone σ) where
  Hom := ConeHom
  id := ConeHom.id
  comp := ConeHom.trans
  id_comp := ConeHom.id_trans
  comp_id := ConeHom.trans_id
  assoc := ConeHom.trans_assoc

end FurtherProofs.MultifusionClassification
