/-
Endomorphisms in a dualizable completed linear category have generalised inverses.
-/
import Canon.Lemmas.HandleCalculus.Dualizable.Dual
import Canon.Lemmas.HandleCalculus.Dualizable.UnitScalar

/-!
# Regularity in a dualizable completed linear category

Let a Cauchy complete linear category `A` have, for the completed tensor product, a dual with one
snake.  The coevaluation of the generator `1` is a direct summand of a finite sum of pure tensors
`x ⊠ y`, so by the snake every object `a` is, naturally, a direct summand of a finite sum of
objects `x ⊠ ev (y ⊠ a)`, which are values of functors through the unit category.  So the
endomorphisms in `A` have generalised inverses.

* `HandleCalculus.exists_split_of_snake`: the identity through the unit category.
* `HandleCalculus.DualIf.exists_genInverse_completed`: the endomorphisms of every 1-cell from the
  unit into `A` have generalised inverses.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped TensorProduct CategoryTheory.Prod

universe u

namespace HandleCalculus

open CompletedTensor

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k)

/-- Pure tensors of morphisms are additive in the first variable. -/
theorem pureHom_sum_left {C D : TwoVect.{u, u, u + 1} k} {x x' : Ob C} {y y' : Ob D} {n : ℕ}
    (f : Fin n → (x ⟶ x')) (g : y ⟶ y') :
    V.box.pureHom (∑ i, f i) g = ∑ i, V.box.pureHom (f i) g := by
  obtain ⟨e, he⟩ := (V.box.isCompletedProduct C D).exists_homEquiv x x' y y'
  show (V.box.box C D).map (Prod.mkHom (∑ i, f i) g) = ∑ i, (V.box.box C D).map (Prod.mkHom (f i) g)
  simp only [← he, TensorProduct.sum_tmul, map_sum]

/-- Pure tensors with a fixed object on the left are linear in the morphism. -/
theorem sectR_box_linear {C D : TwoVect.{u, u, u + 1} k} (z : Ob C) :
    ∃ _ : (Prod.sectR z (Ob D) ⋙ V.box.box C D).Additive,
      (Prod.sectR z (Ob D) ⋙ V.box.box C D).Linear k := by
  choose e he using fun x y => (V.box.isCompletedProduct C D).exists_homEquiv z z x y
  refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f c => ?_⟩⟩
  · show (V.box.box C D).map (Prod.mkHom (𝟙 z) (f + g)) =
      (V.box.box C D).map (Prod.mkHom (𝟙 z) f) + (V.box.box C D).map (Prod.mkHom (𝟙 z) g)
    rw [← he, ← he, ← he, TensorProduct.tmul_add, map_add]
  · show (V.box.box C D).map (Prod.mkHom (𝟙 z) (c • f)) =
      c • (V.box.box C D).map (Prod.mkHom (𝟙 z) f)
    rw [← he, ← he, TensorProduct.tmul_smul, map_smul]

/-- A natural family of morphisms through functors into a category in which endomorphisms have
generalised inverses, summing to the identity, gives generalised inverses of endomorphisms. -/
theorem exists_genInverse_of_split {A U : Type (u + 1)} [Category.{u} A] [Preadditive A]
    [Category.{u} U] (hU : ∀ (z : U) (g : z ⟶ z), ∃ h, g ≫ h ≫ g = g) {n : ℕ}
    (F : Fin n → A ⥤ U) (G : Fin n → U ⥤ A) (p : ∀ i, 𝟭 A ⟶ F i ⋙ G i)
    (s : ∀ i, F i ⋙ G i ⟶ 𝟭 A) (hps : ∀ a, ∑ i, (p i).app a ≫ (s i).app a = 𝟙 a)
    {a : A} (f : a ⟶ a) : ∃ g, f ≫ g ≫ f = f := by
  choose h hh using fun i => hU ((F i).obj a) ((F i).map f)
  refine ⟨∑ i, (p i).app a ≫ (G i).map (h i) ≫ (s i).app a, ?_⟩
  have key : ∀ i, f ≫ ((p i).app a ≫ (G i).map (h i) ≫ (s i).app a) ≫ f =
      f ≫ (p i).app a ≫ (s i).app a := fun i => by
    have hp := (p i).naturality f
    have hs := (s i).naturality f
    simp only [Functor.id_map, Functor.comp_map] at hp hs
    simp only [Category.assoc]
    rw [← hs, reassoc_of% hp, reassoc_of% hp, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, hh]
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [key]
  rw [← Preadditive.comp_sum, hps, Category.comp_id]

variable {V} {A : TwoVect.{u, u, u + 1} k}

/-- By a snake through the completed tensor product every object is, naturally, a direct summand
of a finite sum of values of functors through the unit category. -/
theorem exists_split_of_snake {A' : TwoVect.{u, u, u + 1} k}
    (coev' : V.monoidal.tensorUnit.unit ⟶ V.monoidal.tensorObj A A')
    (ev' : V.monoidal.tensorObj A' A ⟶ V.monoidal.tensorUnit.unit)
    (Φ' : V.monoidal.tensorHom coev' (𝟙 A) ≫ V.monoidal.assocApp A A' A ≫
      V.monoidal.tensorHom (𝟙 A) ev' ≫ V.monoidal.tensorUnit.rApp A ≅
        V.monoidal.tensorUnit.lApp A) :
    ∃ (n : ℕ) (F : Fin n → Ob A ⥤ Ob V.monoidal.tensorUnit.unit)
      (G : Fin n → Ob V.monoidal.tensorUnit.unit ⥤ Ob A) (p : ∀ i, 𝟭 (Ob A) ⟶ F i ⋙ G i)
      (s : ∀ i, F i ⋙ G i ⟶ 𝟭 (Ob A)),
      (∀ i, ∃ _ : (F i).Additive, (F i).Linear k) ∧ (∀ i, (G i).Additive) ∧
        ∀ a, ∑ i, (p i).app a ≫ (s i).app a = 𝟙 a := by
  obtain ⟨n, x, y, into, back, hZ⟩ :=
    (V.box.isCompletedProduct A A').exists_retract ((linFunctor coev').obj V.unitObj)
  let H := linFunctor (V.monoidal.assocApp A A' A ≫
    V.monoidal.tensorHom (𝟙 A) ev' ≫ V.monoidal.tensorUnit.rApp A)
  have : H.Additive := linFunctor_additive _
  let P : Ob A ⥤ Ob (V.monoidal.tensorObj V.monoidal.tensorUnit.unit A) :=
    Prod.sectR V.unitObj (Ob A) ⋙ V.box.box _ A
  let Q (z : Ob (V.monoidal.tensorObj A A')) :
      Ob A ⥤ Ob (V.monoidal.tensorObj (V.monoidal.tensorObj A A') A) :=
    Prod.sectR z (Ob A) ⋙ V.box.box _ A
  -- the identity is the snake at `1 ⊠ a`
  let α : 𝟭 (Ob A) ≅ Q ((linFunctor coev').obj V.unitObj) ⋙ H :=
    NatIso.ofComponents (fun b => (V.leftPure b).symm ≪≫ (appIso Φ' (P.obj b)).symm ≪≫
      H.mapIso (V.box.mapPure coev' (𝟙 A) V.unitObj b)) fun {b c} g => by
        have h1 := V.leftPure_natural g
        have h2 := Φ'.inv.hom.toNatTrans.naturality (V.box.pureHom (𝟙 V.unitObj) g)
        have h3 := (V.box.boxMap coev' (𝟙 A)).hom.naturality (𝟙 V.unitObj ×ₘ g)
        have h3' := congrArg H.map h3
        rw [H.map_comp, H.map_comp] at h3'
        change g ≫ (V.leftPure c).inv ≫ cellApp Φ'.inv (P.obj c) ≫
            H.map (V.box.mapPure coev' (𝟙 A) V.unitObj c).hom =
          ((V.leftPure b).inv ≫ cellApp Φ'.inv (P.obj b) ≫
            H.map (V.box.mapPure coev' (𝟙 A) V.unitObj b).hom) ≫
              H.map (V.box.pureHom (𝟙 ((linFunctor coev').obj V.unitObj)) g)
        have h1' : g ≫ (V.leftPure c).inv = (V.leftPure b).inv ≫
            (linFunctor (V.monoidal.tensorUnit.lApp A)).map (V.box.pureHom (𝟙 V.unitObj) g) :=
          (Iso.eq_inv_comp _).2 (by rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id,
            Category.comp_id])
        rw [← Category.assoc g, h1', Category.assoc, Category.assoc]
        refine (congrArg ((V.leftPure b).inv ≫ ·) ?_).trans (congrArg _ (Category.assoc _ _ _).symm)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ?_)
        refine (Category.assoc _ _ _).trans (congrArg (cellApp Φ'.inv (P.obj b) ≫ ·) ?_)
        refine h3'.trans (congrArg (H.map _ ≫ ·) (congrArg H.map ?_))
        show (V.box.box _ A).map
            ((linFunctor coev').map (𝟙 V.unitObj) ×ₘ (linFunctor (𝟙 A)).map g) =
          (V.box.box _ A).map (𝟙 ((linFunctor coev').obj V.unitObj) ×ₘ g)
        rw [(linFunctor coev').map_id]
        rfl
  -- `(x ⊠ y) ⊠ a` goes to `x ⊠ ev (y ⊠ a)` and into `A`
  let F (i : Fin n) : Ob A ⥤ Ob V.monoidal.tensorUnit.unit :=
    (Prod.sectR (y i) (Ob A) ⋙ V.box.box A' A) ⋙ linFunctor ev'
  let G (i : Fin n) : Ob V.monoidal.tensorUnit.unit ⥤ Ob A :=
    (Prod.sectR (x i) _ ⋙ V.box.box A _) ⋙ linFunctor (V.monoidal.tensorUnit.rApp A)
  let L := linFunctor (V.monoidal.tensorHom (𝟙 A) ev')
  let r := linFunctor (V.monoidal.tensorUnit.rApp A)
  let e (i : Fin n) : Q (V.box.pure (x i) (y i)) ⋙ H ≅ F i ⋙ G i :=
    NatIso.ofComponents (fun b => r.mapIso (L.mapIso (V.assocPure (x i) (y i) b) ≪≫
      V.box.mapPure (𝟙 A) ev' (x i) (V.box.pure (y i) b))) fun {b c} g => by
        have h1 := V.assocPure_natural (𝟙 (x i)) (𝟙 (y i)) g
        have h2 := (V.box.boxMap (𝟙 A) ev').hom.naturality
          (𝟙 (x i) ×ₘ V.box.pureHom (𝟙 (y i)) g)
        change r.map (L.map ((linFunctor (V.monoidal.assocApp A A' A)).map
              (V.box.pureHom (𝟙 (V.box.pure (x i) (y i))) g))) ≫
            r.map (L.map (V.assocPure (x i) (y i) c).hom ≫
              (V.box.mapPure (𝟙 A) ev' (x i) (V.box.pure (y i) c)).hom) =
          r.map (L.map (V.assocPure (x i) (y i) b).hom ≫
              (V.box.mapPure (𝟙 A) ev' (x i) (V.box.pure (y i) b)).hom) ≫
            r.map (V.box.pureHom (𝟙 (x i)) ((linFunctor ev').map (V.box.pureHom (𝟙 (y i)) g)))
        rw [show 𝟙 (V.box.pure (x i) (y i)) = V.box.pureHom (𝟙 (x i)) (𝟙 (y i)) from
          ((V.box.box A A').map_id (x i, y i)).symm, ← r.map_comp, ← r.map_comp,
          ← Category.assoc, ← L.map_comp, h1, L.map_comp, Category.assoc, Category.assoc]
        exact congrArg (fun t => r.map (L.map (V.assocPure (x i) (y i) b).hom ≫ t)) h2
  let into' (i : Fin n) : Q ((linFunctor coev').obj V.unitObj) ⟶ Q (V.box.pure (x i) (y i)) :=
    { app := fun b => V.box.pureHom (into i) (𝟙 b)
      naturality := fun b c g => by
        show (V.box.box _ A).map _ ≫ (V.box.box _ A).map _ =
          (V.box.box _ A).map _ ≫ (V.box.box _ A).map _
        exact ((V.box.box _ A).map_comp _ _).symm.trans
          ((congrArg _ (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm))).trans
              ((V.box.box _ A).map_comp _ _)) }
  let back' (i : Fin n) : Q (V.box.pure (x i) (y i)) ⟶ Q ((linFunctor coev').obj V.unitObj) :=
    { app := fun b => V.box.pureHom (back i) (𝟙 b)
      naturality := fun b c g => by
        show (V.box.box _ A).map _ ≫ (V.box.box _ A).map _ =
          (V.box.box _ A).map _ ≫ (V.box.box _ A).map _
        exact ((V.box.box _ A).map_comp _ _).symm.trans
          ((congrArg _ (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm))).trans
              ((V.box.box _ A).map_comp _ _)) }
  refine ⟨n, F, G, fun i => α.hom ≫ Functor.whiskerRight (into' i) H ≫ (e i).hom,
    fun i => (e i).inv ≫ Functor.whiskerRight (back' i) H ≫ α.inv, fun i => ?_, fun i => ?_,
    fun b => ?_⟩
  · obtain ⟨_, _⟩ := sectR_box_linear V (D := A) (y i)
    exact ⟨inferInstanceAs ((Prod.sectR (y i) (Ob A) ⋙ V.box.box A' A) ⋙ linFunctor ev').Additive,
      inferInstanceAs (((Prod.sectR (y i) (Ob A) ⋙ V.box.box A' A) ⋙ linFunctor ev').Linear k)⟩
  · obtain ⟨_, _⟩ := sectR_box_linear V (D := V.monoidal.tensorUnit.unit) (x i)
    exact inferInstanceAs
      ((Prod.sectR (x i) _ ⋙ V.box.box A _) ⋙ linFunctor (V.monoidal.tensorUnit.rApp A)).Additive
  have hsum : ∑ i, H.map ((into' i).app b) ≫ H.map ((back' i).app b) = 𝟙 _ := by
    simp only [← H.map_comp, ← Functor.map_sum]
    refine (congrArg H.map ?_).trans (H.map_id _)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((pureHom_sum_left V (fun i => into i ≫ back i) (𝟙 b)).symm.trans ?_)
    · exact ((V.box.box _ A).map_comp _ _).symm.trans
        (congrArg _ (Prod.ext rfl (Category.id_comp _)))
    · exact (congrArg (fun t => V.box.pureHom t (𝟙 b)) hZ).trans ((V.box.box _ A).map_id _)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc (H.map _) (H.map _), ← Preadditive.sum_comp, hsum]
  simp

/-- A snake through the completed tensor product gives generalised inverses of endomorphisms. -/
theorem exists_genInverse_of_snake {A' : TwoVect.{u, u, u + 1} k}
    (coev' : V.monoidal.tensorUnit.unit ⟶ V.monoidal.tensorObj A A')
    (ev' : V.monoidal.tensorObj A' A ⟶ V.monoidal.tensorUnit.unit)
    (Φ' : V.monoidal.tensorHom coev' (𝟙 A) ≫ V.monoidal.assocApp A A' A ≫
      V.monoidal.tensorHom (𝟙 A) ev' ≫ V.monoidal.tensorUnit.rApp A ≅
        V.monoidal.tensorUnit.lApp A)
    {a : Ob A} (f : a ⟶ a) : ∃ g, f ≫ g ≫ f = f := by
  obtain ⟨n, F, G, p, s, -, -, hps⟩ := exists_split_of_snake coev' ev' Φ'
  exact exists_genInverse_of_split (fun z g => V.exists_genInverse_unit g) F G p s hps f

/-- In a dualizable completed linear category the endomorphisms have generalised inverses. -/
theorem DualIf.exists_genInverse_obj (h : DualIf V.toSymMonBicat A) {a : Ob A} (f : a ⟶ a) :
    ∃ g, f ≫ g ≫ f = f := by
  obtain ⟨A', coev, ev, -, -, -, -, ⟨Φ⟩⟩ := h
  exact exists_genInverse_of_snake (A' := A') coev ev Φ f

/-- **In a dualizable completed linear category the endomorphisms of every 1-cell from the unit
have generalised inverses.** -/
theorem DualIf.exists_genInverse_completed (h : DualIf V.toSymMonBicat A)
    (X : V.monoidal.tensorUnit.unit ⟶ A) (R : X ⟶ X) : ∃ S : X ⟶ X, R ≫ S ≫ R = R := by
  have := linFunctor_additive X
  have := linFunctor_linear X
  obtain ⟨g, hg⟩ := h.exists_genInverse_obj (cellApp R V.unitObj)
  choose n into back hz using V.unitObj_generates
  let XF := linFunctor X
  have hc : ∀ c : V.unitObj ⟶ V.unitObj, XF.map c ≫ g = g ≫ XF.map c := fun c => by
    obtain ⟨c, rfl⟩ := V.exists_smul_unitObj c
    rw [XF.map_smul, XF.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id]
  have hnat : ∀ {z z' : Ob V.monoidal.tensorUnit.unit} (t : z ⟶ z'),
      XF.map t ≫ ∑ j, XF.map (into z' j) ≫ g ≫ XF.map (back z' j) =
        (∑ i, XF.map (into z i) ≫ g ≫ XF.map (back z i)) ≫ XF.map t := fun {z z'} t => by
    have h1 : ∀ j, XF.map t ≫ XF.map (into z' j) ≫ g ≫ XF.map (back z' j) =
        ∑ i, XF.map (into z i) ≫ XF.map (back z i ≫ t ≫ into z' j) ≫ g ≫ XF.map (back z' j) := by
      intro j
      conv_lhs => rw [← Category.id_comp t, ← hz z, Preadditive.sum_comp, XF.map_sum,
        Preadditive.sum_comp]
      simp only [XF.map_comp, Category.assoc]
    have h2 : ∀ i, XF.map (into z i) ≫ g ≫ XF.map (back z i) ≫ XF.map t =
        ∑ j, XF.map (into z i) ≫ g ≫ XF.map (back z i ≫ t ≫ into z' j) ≫ XF.map (back z' j) := by
      intro i
      conv_lhs => rw [← Category.comp_id t, ← hz z', Preadditive.comp_sum, XF.map_sum]
      simp only [Preadditive.comp_sum, XF.map_comp, Category.assoc]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, h1, h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [reassoc_of% (hc (back z i ≫ t ≫ into z' j))]
  let σ : XF ⟶ XF :=
    { app := fun z => ∑ i, XF.map (into z i) ≫ g ≫ XF.map (back z i)
      naturality := fun z z' t => hnat t }
  refine ⟨InducedBicategory.mkHom₂ σ.toCatHom₂, ?_⟩
  have hR : ∀ {z z' : Ob V.monoidal.tensorUnit.unit} (t : z ⟶ z'),
      XF.map t ≫ cellApp R z' = cellApp R z ≫ XF.map t := fun t => R.hom.toNatTrans.naturality t
  have happ : ∀ z, cellApp R z ≫ σ.app z ≫ cellApp R z = cellApp R z := fun z => by
    simp only [σ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    have h3 : ∀ i, cellApp R z ≫ XF.map (into z i) ≫ g ≫ XF.map (back z i) ≫ cellApp R z =
        XF.map (into z i ≫ back z i) ≫ cellApp R z := fun i => by
      rw [hR, ← reassoc_of% (hR (into z i)), reassoc_of% hg, ← hR, XF.map_comp, Category.assoc]
    simp only [h3]
    rw [← Preadditive.sum_comp, ← XF.map_sum, hz, XF.map_id, Category.id_comp]
  exact InducedBicategory.Hom₂.ext (Cat.Hom₂.ext (NatTrans.ext (funext happ)))

end HandleCalculus
