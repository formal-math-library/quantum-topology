/-
Pairing the 1-morphisms from two members of a simple group.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.PairLegs
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Lifts

/-!
# Pairing the actions of two charts

For charts `A` and `B` the tensor product of the 1-morphisms given by two functors out of points
is, after the chosen equivalence `X (g * h) ⟶ X g ⊗ X h`, the 1-morphism given by their product.
Through this pairing two lifts determine a lift of their tensor product.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.pairing`: the natural isomorphism.
* `HigherFusion.IsSimpleGroup.tensorLift`: the lift of a tensor product of lifts.
* `HigherFusion.IsSimpleGroup.over_tensor`: tensor products of cells are cells.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {MD : MonoidalBicategory D}
  {G : Type} [Group G] {X : G → D} (hS : IsSimpleGroup k MD X) (hM : MD.IsLinear k)

namespace IsSimpleGroup

variable (A B : Chart k X) {A' B' : Chart k X} {g h : G}

/-- The tensor product of the two actions, from the member of the product degree. -/
@[implicit_reducible]
def tensorEval (g h : G) :
    (point g ⟶ A.shape) × (point h ⟶ B.shape) ⥤ (X (g * h) ⟶ MD.tensorObj A.obj B.obj) where
  obj p := hS.pairHom g h ≫ MD.tensorHom ((A.eval g).obj p.1) ((B.eval h).obj p.2)
  map η := hS.pairHom g h ◁ MD.tensorHom₂ ((A.eval g).map η.1) ((B.eval h).map η.2)
  map_id p := by
    rw [← whiskerLeft_id]
    refine congrArg _ ?_
    refine Eq.trans ?_ (MD.tensor.map₂_id _)
    exact congrArg MD.tensor.map₂
      (Prod.ext ((A.eval g).map_id p.1) ((B.eval h).map_id p.2))
  map_comp η θ := by
    rw [← whiskerLeft_comp]
    refine congrArg _ ?_
    refine Eq.trans ?_ (MD.tensor.map₂_comp _ _)
    exact congrArg MD.tensor.map₂
      (Prod.ext ((A.eval g).map_comp η.1 θ.1) ((B.eval h).map_comp η.2 θ.2))

include hM in
theorem isBiadditive_tensorEval (g h : G) : IsBiadditive (hS.tensorEval A B g h) where
  map_add_left η η' θ := by
    change _ ◁ MD.tensorHom₂ ((A.eval g).map (η + η')) ((B.eval h).map θ) =
      _ ◁ MD.tensorHom₂ _ _ + _ ◁ MD.tensorHom₂ _ _
    have e := hM.map₂_add_smul_left ((A.eval g).map η) ((A.eval g).map η') ((B.eval h).map θ) 1
    simp only [one_smul] at e
    rw [Functor.map_add, e, LocallyLinear.whiskerLeft_add (k := k)]
  map_add_right η θ θ' := by
    change _ ◁ MD.tensorHom₂ ((A.eval g).map η) ((B.eval h).map (θ + θ')) =
      _ ◁ MD.tensorHom₂ _ _ + _ ◁ MD.tensorHom₂ _ _
    have e := hM.map₂_add_smul_right ((A.eval g).map η) ((B.eval h).map θ) ((B.eval h).map θ') 1
    simp only [one_smul] at e
    rw [Functor.map_add, e, LocallyLinear.whiskerLeft_add (k := k)]

theorem isBiadditive_pointTensor_comp {E : Type*} [Category E] [Preadditive E]
    {A B : GradedTwoVect k G} (F : (point (g * h) ⟶ GradedTwoVect.tensorObj A B) ⥤ E) [F.Additive] :
    IsBiadditive (pointTensorFunctor A B g h ⋙ F) where
  map_add_left η η' θ :=
    (congrArg F.map (isBiadditive_pointTensor.map_add_left η η' θ)).trans F.map_add
  map_add_right η θ θ' :=
    (congrArg F.map (isBiadditive_pointTensor.map_add_right η θ θ')).trans F.map_add

include hM

/-- The pairing exists. -/
theorem exists_pairing (g h : G) :
    Nonempty (hS.tensorEval A B g h ≅
      pointTensorFunctor A.shape B.shape g h ⋙ (hS.tensorChart hM A B).eval (g * h)) := by
  let C := hS.tensorChart hM A B
  have t : ∀ (P : Place (point g) A.shape) (Q : Place (point h) B.shape),
      Nonempty (hS.pairHom g h ≫
          MD.tensorHom ((A.eval g).obj (single P)) ((B.eval h).obj (single Q)) ≅
        (C.eval (g * h)).obj (pointTensor (single P) (single Q))) := by
    rintro ⟨⟨⟨⟩, x⟩, hx⟩ ⟨⟨⟨⟩, y⟩, hy⟩
    change A.shape.deg x = g at hx
    change B.shape.deg y = h at hy
    subst hx hy
    exact ⟨whiskerLeftIso _ (MD.tensorHomIso (A.evalLeg x) (B.evalLeg y)) ≪≫
      (C.evalSingle (x, y) rfl).symm ≪≫
      (C.eval _).mapIso (pointTensorSingle x rfl y rfl).symm⟩
  have : (C.eval (g * h)).Additive := inferInstanceAs (realisation _).Additive
  obtain ⟨τ, -⟩ := exists_natIso_of_decomposition
    (fun Z => GradedTwoVect.nonempty_decomposition (X := point g) (Y := A.shape) Z)
    (fun Z => GradedTwoVect.nonempty_decomposition (X := point h) (Y := B.shape) Z)
    (hS.isBiadditive_tensorEval hM A B g h) (isBiadditive_pointTensor_comp (C.eval (g * h)))
    (fun P Q => (t P Q).some) fun {P P' Q Q'} η θ => by
      change hS.pairHom g h ◁ MD.tensorHom₂ ((A.eval g).map η) ((B.eval h).map θ) ≫
          (t P' Q').some.hom =
        (t P Q).some.hom ≫ (C.eval (g * h)).map (pointTensor₂ η θ)
      by_cases hP : P = P'
      · by_cases hQ : Q = Q'
        · subst hP hQ
          obtain ⟨c, rfl⟩ := single_scalar P η
          obtain ⟨d, rfl⟩ := single_scalar Q θ
          have e1 : pointTensor₂ (c • 𝟙 (single P)) (d • 𝟙 (single Q)) = (c * d) • 𝟙 _ := by
            rw [← pointTensor₂_id]
            ext b b'
            simp only [pointTensor₂_mat, smul_mat]
            ring
          have e2 : MD.tensorHom₂ (𝟙 ((A.eval g).obj (single P)))
              (𝟙 ((B.eval h).obj (single Q))) = 𝟙 _ := MD.tensor.map₂_id _
          rw [e1, Functor.map_smul, Functor.map_smul, Functor.map_smul,
            CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id, map₂_smul_left hM, map₂_smul_right hM, e2, smul_smul,
            LocallyLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
            Linear.comp_smul, Category.comp_id]
        · rw [homOrthogonal_single.eq_zero hQ θ, Functor.map_zero, map₂_zero_right hM,
            show pointTensor₂ η (0 : single Q ⟶ single Q') = 0 from hom₂_ext fun _ _ => mul_zero _,
            Functor.map_zero, comp_zero]
          have := precomp_additive k C.obj (hS.pairHom g h)
          exact (congrArg (· ≫ _) ((precomp _ (hS.pairHom g h)).map_zero _ _)).trans zero_comp
      · rw [homOrthogonal_single.eq_zero hP η, Functor.map_zero, map₂_zero_left hM,
          show pointTensor₂ (0 : single P ⟶ single P') θ = 0 from hom₂_ext fun _ _ => zero_mul _,
          Functor.map_zero, comp_zero]
        have := precomp_additive k C.obj (hS.pairHom g h)
        exact (congrArg (· ≫ _) ((precomp _ (hS.pairHom g h)).map_zero _ _)).trans zero_comp
  exact ⟨τ⟩

variable {A B} (u : point g ⟶ A.shape) (w : point h ⟶ B.shape)

/-- The pairing of two functors out of points. -/
def pairing :
    hS.pairHom g h ≫ MD.tensorHom ((A.eval g).obj u) ((B.eval h).obj w) ≅
      ((hS.tensorChart hM A B).eval (g * h)).obj (pointTensor u w) :=
  (hS.exists_pairing hM A B g h).some.app (u, w)

theorem pairing_natural {u u' : point g ⟶ A.shape} {w w' : point h ⟶ B.shape} (η : u ⟶ u')
    (θ : w ⟶ w') :
    hS.pairHom g h ◁ MD.tensorHom₂ ((A.eval g).map η) ((B.eval h).map θ) ≫
        (hS.pairing hM u' w').hom =
      (hS.pairing hM u w).hom ≫
        ((hS.tensorChart hM A B).eval (g * h)).map (pointTensor₂ η θ) :=
  (hS.exists_pairing hM A B g h).some.hom.naturality
    ((η, θ) : ((u, w) : (point g ⟶ A.shape) × (point h ⟶ B.shape)) ⟶ (u', w'))

/-- The action of a tensor product of lifts on a product of functors out of points. -/
def pairSq (p : A ⟶ A') (q : B ⟶ B') :
    ((hS.tensorChart hM A B).eval (g * h)).obj (pointTensor u w) ≫ MD.tensorHom p.hom q.hom ≅
      ((hS.tensorChart hM A' B').eval (g * h)).obj
        (pointTensor u w ≫ tensorMap p.shape q.shape) :=
  whiskerRightIso (hS.pairing hM u w).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (tensorator MD.tensor _ _ _ _ ≪≫ MD.tensorHomIso (p.sq u) (q.sq w)) ≪≫
    hS.pairing hM _ _ ≪≫
    ((hS.tensorChart hM A' B').eval (g * h)).mapIso (pointTensorComp u w p.shape q.shape).symm

theorem pairSq_natural {u u' : point g ⟶ A.shape} {w w' : point h ⟶ B.shape} (η : u ⟶ u')
    (θ : w ⟶ w') (p : A ⟶ A') (q : B ⟶ B') :
    ((hS.tensorChart hM A B).eval (g * h)).map (pointTensor₂ η θ) ▷ MD.tensorHom p.hom q.hom ≫
        (hS.pairSq hM u' w' p q).hom =
      (hS.pairSq hM u w p q).hom ≫ ((hS.tensorChart hM A' B').eval (g * h)).map
        (pointTensor₂ η θ ▷ tensorMap p.shape q.shape) := by
  have e0 : (hS.pairing hM u w).inv ≫ hS.pairHom g h ◁
        MD.tensorHom₂ ((A.eval g).map η) ((B.eval h).map θ) =
      ((hS.tensorChart hM A B).eval (g * h)).map (pointTensor₂ η θ) ≫
        (hS.pairing hM u' w').inv := by
    rw [Iso.eq_comp_inv, Category.assoc, pairing_natural, Iso.inv_hom_id_assoc]
  have e1 : MD.tensorHom₂ ((A.eval g).map η) ((B.eval h).map θ) ▷ MD.tensorHom p.hom q.hom ≫
        (tensorator MD.tensor _ _ _ _).hom ≫ (MD.tensorHomIso (p.sq u') (q.sq w')).hom =
      (tensorator MD.tensor _ _ _ _).hom ≫ (MD.tensorHomIso (p.sq u) (q.sq w)).hom ≫
        MD.tensorHom₂ ((A'.eval g).map (η ▷ p.shape)) ((B'.eval h).map (θ ▷ q.shape)) := by
    change _ ≫ _ ≫ MD.tensorHom₂ (p.sq u').hom (q.sq w').hom =
      _ ≫ MD.tensorHom₂ (p.sq u).hom (q.sq w).hom ≫ _
    rw [← tensorHom₂_comp, ← p.sq_natural, ← q.sq_natural, tensorHom₂_comp,
      tensorHom₂_whiskerRight]
    simp
  have e2 : (pointTensorComp u w p.shape q.shape).inv ≫
        pointTensor₂ η θ ▷ tensorMap p.shape q.shape =
      pointTensor₂ (η ▷ p.shape) (θ ▷ q.shape) ≫
        (pointTensorComp u' w' p.shape q.shape).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← pointTensorComp_natural, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [pairSq, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← e0, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, e1]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (hS.pairing_natural hM (η ▷ p.shape) (θ ▷ q.shape)), ← Functor.map_comp,
    ← Functor.map_comp, e2]

/-- The action of a tensor product of lifts respects pairs of cells. -/
theorem pairSq_natural₂ {p p' : A ⟶ A'} {q q' : B ⟶ B'} (η : p ⟶ p') (θ : q ⟶ q') :
    ((hS.tensorChart hM A B).eval (g * h)).obj (pointTensor u w) ◁
          MD.tensorHom₂ η.hom θ.hom ≫ (hS.pairSq hM u w p' q').hom =
      (hS.pairSq hM u w p q).hom ≫ ((hS.tensorChart hM A' B').eval (g * h)).map
        (pointTensor u w ◁ tensorMap₂ η.shape θ.shape) := by
  have e1 : MD.tensorHom ((A.eval g).obj u) ((B.eval h).obj w) ◁ MD.tensorHom₂ η.hom θ.hom ≫
        (tensorator MD.tensor _ _ _ _).hom ≫ (MD.tensorHomIso (p'.sq u) (q'.sq w)).hom =
      (tensorator MD.tensor _ _ _ _).hom ≫ (MD.tensorHomIso (p.sq u) (q.sq w)).hom ≫
        MD.tensorHom₂ ((A'.eval g).map (u ◁ η.shape)) ((B'.eval h).map (w ◁ θ.shape)) := by
    change _ ≫ _ ≫ MD.tensorHom₂ (p'.sq u).hom (q'.sq w).hom =
      _ ≫ MD.tensorHom₂ (p.sq u).hom (q.sq w).hom ≫ _
    rw [← tensorHom₂_comp, ← η.over, ← θ.over, tensorHom₂_comp, tensorHom₂_whiskerLeft]
    simp
  have e2 : (pointTensorComp u w p.shape q.shape).inv ≫
        pointTensor u w ◁ tensorMap₂ η.shape θ.shape =
      pointTensor₂ (u ◁ η.shape) (w ◁ θ.shape) ≫
        (pointTensorComp u w p'.shape q'.shape).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← pointTensorComp_natural₂, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [pairSq, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, e1]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (hS.pairing_natural hM (u ◁ η.shape) (w ◁ θ.shape)), ← Functor.map_comp,
    ← Functor.map_comp, e2]

/-- The action of a tensor product of lifts at the vector of a pair of summands. -/
def tensorSqAt (p : A ⟶ A') (q : B ⟶ B') (z : (hS.tensorChart hM A B).shape.ι) :
    ∀ {g : G} (hg : (hS.tensorChart hM A B).shape.deg z = g),
      ((hS.tensorChart hM A B).eval g).obj (single (pointPlace z hg)) ≫
          MD.tensorHom p.hom q.hom ≅
        ((hS.tensorChart hM A' B').eval g).obj
          (single (pointPlace z hg) ≫ tensorMap p.shape q.shape)
  | _, rfl =>
    whiskerRightIso
        (((hS.tensorChart hM A B).eval _).mapIso (pointTensorSingle z.1 rfl z.2 rfl).symm) _ ≪≫
      hS.pairSq hM (single (pointPlace z.1 rfl)) (single (pointPlace z.2 rfl)) p q ≪≫
      ((hS.tensorChart hM A' B').eval _).mapIso
        (whiskerRightIso (pointTensorSingle z.1 rfl z.2 rfl) _)

/-- A natural action exists that is `pairSq` on the products. -/
theorem exists_tensorSq (p : A ⟶ A') (q : B ⟶ B') :
    ∃ τ : ∀ g, (hS.tensorChart hM A B).eval g ⋙ postcomp (X g) (MD.tensorHom p.hom q.hom) ≅
        postcomp (point g) (tensorMap p.shape q.shape) ⋙ (hS.tensorChart hM A' B').eval g,
      ∀ (g h : G) (u : point g ⟶ A.shape) (w : point h ⟶ B.shape),
        (τ (g * h)).hom.app (pointTensor u w) = (hS.pairSq hM u w p q).hom := by
  let C := hS.tensorChart hM A B
  let C' := hS.tensorChart hM A' B'
  let T : C.shape ⟶ C'.shape := tensorMap p.shape q.shape
  let f := MD.tensorHom p.hom q.hom
  have : ∀ g, (C.eval g ⋙ postcomp (X g) f).Additive := fun g =>
    have := postcomp_additive k (X g) f
    inferInstance
  have : ∀ g, (postcomp (point g) T ⋙ C'.eval g).Additive := fun g =>
    have := postcomp_additive k (point g) T
    inferInstance
  choose τ hτ using fun g => exists_natIso_of_additive
    (fun Z => GradedTwoVect.nonempty_decomposition (X := point g) (Y := C.shape) Z)
    (C.eval g ⋙ postcomp (X g) f) (postcomp (point g) T ⋙ C'.eval g)
    (fun P => hS.tensorSqAt hM p q P.1.2 P.2) fun {P P'} ζ => by
      change (C.eval g).map ζ ▷ f ≫ _ = _ ≫ (C'.eval g).map (ζ ▷ T)
      by_cases hP : P = P'
      · subst hP
        obtain ⟨c, rfl⟩ := single_scalar P ζ
        rw [Functor.map_smul, CategoryTheory.Functor.map_id, LocallyLinear.smul_whiskerRight,
          id_whiskerRight, LocallyLinear.smul_whiskerRight, id_whiskerRight, Functor.map_smul,
          CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul]
        exact congrArg (c • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)
      · rw [homOrthogonal_single.eq_zero hP ζ]
        exact (congrArg (· ≫ _) ((C.eval g ⋙ postcomp (X g) f).map_zero _ _)).trans
          (zero_comp.trans (comp_zero.symm.trans (congrArg (_ ≫ ·)
            ((postcomp (point g) T ⋙ C'.eval g).map_zero _ _).symm)))
  refine ⟨τ, fun g h u w => ?_⟩
  obtain ⟨du⟩ := GradedTwoVect.nonempty_decomposition u
  obtain ⟨dw⟩ := GradedTwoVect.nonempty_decomposition w
  have hb : IsBiadditive (pointTensorFunctor A.shape B.shape g h ⋙
      C.eval (g * h) ⋙ postcomp (X (g * h)) f) :=
    isBiadditive_pointTensor_comp (C.eval (g * h) ⋙ postcomp (X (g * h)) f)
  refine hb.hom_ext_of_decomposition du dw fun i j => ?_
  change (C.eval _).map (pointTensor₂ (du.ι i) (dw.ι j)) ▷ f ≫ (τ _).hom.app _ =
    (C.eval _).map (pointTensor₂ (du.ι i) (dw.ι j)) ▷ f ≫ (hS.pairSq hM u w p q).hom
  rw [hS.pairSq_natural hM]
  refine ((τ _).hom.naturality (pointTensor₂ (du.ι i) (dw.ι j))).trans ?_
  refine congrArg (· ≫ (C'.eval _).map (pointTensor₂ (du.ι i) (dw.ι j) ▷ T)) ?_
  generalize du.idx i = P, dw.idx j = Q
  obtain ⟨⟨⟨⟩, x⟩, hx⟩ := P
  obtain ⟨⟨⟨⟩, y⟩, hy⟩ := Q
  change A.shape.deg x = g at hx
  change B.shape.deg y = h at hy
  subst hx hy
  have hn := (τ (A.shape.deg x * B.shape.deg y)).hom.naturality
    (pointTensorSingle x rfl y rfl).hom
  have hv : (τ _).hom.app (single (pointPlace (A := C.shape) (x, y) rfl)) =
      (hS.tensorSqAt hM p q (x, y) rfl).hom :=
    hτ _ (pointPlace (A := C.shape) (x, y) rfl)
  erw [hv] at hn
  refine (cancel_mono ((C'.eval _).map ((pointTensorSingle x rfl y rfl).hom ▷ T))).1
    (hn.symm.trans ?_)
  change (C.eval _).map (pointTensorSingle x rfl y rfl).hom ▷ f ≫
      (C.eval _).map (pointTensorSingle x rfl y rfl).inv ▷ f ≫
      (hS.pairSq hM (single (pointPlace x rfl)) (single (pointPlace y rfl)) p q).hom ≫
      (C'.eval _).map ((pointTensorSingle x rfl y rfl).hom ▷ T) = _
  rw [← comp_whiskerRight_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]
  rfl

variable (p : A ⟶ A') (q : B ⟶ B')

/-- The tensor product of two lifts. -/
@[implicit_reducible]
def tensorLift : hS.tensorChart hM A B ⟶ hS.tensorChart hM A' B' where
  hom := MD.tensorHom p.hom q.hom
  shape := tensorMap p.shape q.shape
  sq {g} v := ((hS.exists_tensorSq hM p q).choose g).app v
  sq_natural {g _ _} ζ := ((hS.exists_tensorSq hM p q).choose g).hom.naturality ζ

theorem tensorLift_sq :
    ((hS.tensorLift hM p q).sq (pointTensor u w)).hom = (hS.pairSq hM u w p q).hom :=
  (hS.exists_tensorSq hM p q).choose_spec g h u w

end IsSimpleGroup

end HigherFusion

end
