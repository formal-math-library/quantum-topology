/-
The modification law at one 1-morphism is closed under the operations on 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# The modification law at one 1-morphism

For strong transformations `η`, `θ : F ⟶ G` and 2-morphisms between their components at `x` and
`y`, the 1-morphisms `x ⟶ y` at which the law of a modification holds contain the identities and
are closed under composition and retracts.

* `CategoryTheory.Bicategory.SquareComm.of_split_legs`: the law moves back along a split mono of legs.
* `CategoryTheory.Pseudofunctor.StrongTrans.squareComm_id`,
  `CategoryTheory.Pseudofunctor.StrongTrans.squareComm_comp`,
  `CategoryTheory.Pseudofunctor.StrongTrans.squareComm_of_retract`: the closure properties.
* `CategoryTheory.Pseudofunctor.reassocTrans`: a transformation into `(F ⋙ G) ⋙ H`, read as one
  into `F ⋙ (G ⋙ H)`.
-/

universe w w₁ w₂ w₃ v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.SquareComm

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
  {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v}
  {n' : u₂ ≫ x' ≅ x ≫ v₂} {m' : u₂ ≫ y' ≅ y ≫ v₂} {σ : x ⟶ y} {σ' : x' ⟶ y'}

/-- The two sides of the law agree after a 2-cell of legs into legs at which it holds. -/
theorem eq_after_legs {s : u ⟶ u₂} {t : v ⟶ v₂} (hn : LegsComm n n' s t)
    (hm : LegsComm m m' s t) (h : SquareComm n' m' σ σ') :
    (u ◁ σ' ≫ m.hom) ≫ y ◁ t = (n.hom ≫ σ ▷ v) ≫ y ◁ t := by
  unfold LegsComm at hn hm
  unfold SquareComm at h
  rw [Category.assoc, Category.assoc, ← hm, whisker_exchange_assoc, h, reassoc_of% hn,
    whisker_exchange]

/-- The law moves back along a split monomorphism of the second legs. -/
theorem of_split_legs {s : u ⟶ u₂} {t : v ⟶ v₂} {r : v₂ ⟶ v} (htr : t ≫ r = 𝟙 v)
    (hn : LegsComm n n' s t) (hm : LegsComm m m' s t) (h : SquareComm n' m' σ σ') :
    SquareComm n m σ σ' := by
  have e := congrArg (· ≫ y ◁ r) (eq_after_legs hn hm h)
  unfold SquareComm
  simpa only [Category.assoc, ← whiskerLeft_comp, htr, whiskerLeft_id, Category.comp_id] using e

end CategoryTheory.Bicategory.SquareComm

namespace CategoryTheory.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

namespace StrongTrans

variable {F G : B ⥤ᵖ C} (η θ : StrongTrans F G) {a b c : B}

/-- The naturality cell at a composite against the pasting of the two cells. -/
theorem legsComm_mapComp (f : a ⟶ b) (g : b ⟶ c) :
    LegsComm (η.naturality (f ≫ g)) (sqVPaste (η.naturality f) (η.naturality g))
      (F.mapComp f g).hom (G.mapComp f g).hom := by
  unfold LegsComm
  simp [sqVPaste, η.naturality_comp]

/-- The naturality cell at an identity against the unitors. -/
theorem legsComm_mapId (a : B) :
    LegsComm (η.naturality (𝟙 a)) (λ_ (η.app a) ≪≫ (ρ_ (η.app a)).symm)
      (F.mapId a).hom (G.mapId a).hom := by
  unfold LegsComm
  simp [η.naturality_id]

/-- The modification law holds at identities. -/
theorem squareComm_id (σ : η.app a ⟶ θ.app a) :
    SquareComm (η.naturality (𝟙 a)) (θ.naturality (𝟙 a)) σ σ := by
  refine SquareComm.of_split_legs (G.mapId a).hom_inv_id (η.legsComm_mapId a) (θ.legsComm_mapId a) ?_
  simp [SquareComm]

/-- The modification law is closed under composition of 1-morphisms. -/
theorem squareComm_comp {f : a ⟶ b} {g : b ⟶ c} {σa : η.app a ⟶ θ.app a}
    {σb : η.app b ⟶ θ.app b} {σc : η.app c ⟶ θ.app c}
    (hf : SquareComm (η.naturality f) (θ.naturality f) σa σb)
    (hg : SquareComm (η.naturality g) (θ.naturality g) σb σc) :
    SquareComm (η.naturality (f ≫ g)) (θ.naturality (f ≫ g)) σa σc :=
  SquareComm.of_split_legs (G.mapComp f g).hom_inv_id (η.legsComm_mapComp f g)
    (θ.legsComm_mapComp f g) (hf.sqVPaste hg)

/-- The modification law passes to retracts of 1-morphisms. -/
theorem squareComm_of_retract {f f' : a ⟶ b} (i : f ⟶ f') (p : f' ⟶ f) (hip : i ≫ p = 𝟙 f)
    {σa : η.app a ⟶ θ.app a} {σb : η.app b ⟶ θ.app b}
    (h : SquareComm (η.naturality f') (θ.naturality f') σa σb) :
    SquareComm (η.naturality f) (θ.naturality f) σa σb :=
  SquareComm.of_split_legs (t := G.map₂ i) (r := G.map₂ p)
    (by rw [← G.map₂_comp, hip, G.map₂_id])
    (η.naturality_naturality i) (θ.naturality_naturality i) h

end StrongTrans

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₃} [Bicategory.{w₃, v₃} E]
  {P : B ⥤ᵖ E} {F : B ⥤ᵖ C} {G : C ⥤ᵖ D} {H : D ⥤ᵖ E}

set_option backward.isDefEq.respectTransparency false in
/-- A transformation into `(F ⋙ G) ⋙ H` is one into `F ⋙ (G ⋙ H)`. -/
def reassocTrans (σ : P ⟶ (F.comp G).comp H) : P ⟶ F.comp (G.comp H) where
  app := σ.app
  naturality f := σ.naturality f
  naturality_naturality η := σ.naturality_naturality η
  naturality_id a := by
    have h := σ.naturality_id a
    dsimp +instances [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa using h
  naturality_comp f g := by
    have h := σ.naturality_comp f g
    dsimp +instances [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp] at h ⊢
    simpa using h

end CategoryTheory.Pseudofunctor
