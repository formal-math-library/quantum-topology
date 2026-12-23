/-
Ind-completion of the composites of central algebras in finitely cocomplete categories.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndRelativeProduct

/-!
# Ind-completion of composites of central algebras

* `HigherFusion.CentralAlgC.Composite.ind`: the ind-completion of a composite of central algebras is
  a composite of their ind-completions.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

namespace HigherFusion.CentralAlgC

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensorCatC k} {C : CentralAlgC A₁ A₂}
  {D : CentralAlgC A₂ A₃} {E : CentralAlgC A₁ A₃}

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal
attribute [local instance] CentralAlgC.leftAction CentralAlgC.rightAction CentralAlg.leftAction
  CentralAlg.rightAction

variable (T : BalancedFunctor k A₂.carrier C.carrier D.carrier E.carrier)

section Central

variable {T} (θ : ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
  Functor.uncurry.obj T.functor ≅ E.functor ⋙ Center.forget E.carrier)

theorem centralIso_naturality {a a' : A₁.carrier} (f : a ⟶ a') {b b' : A₃.carrier} (g : b ⟶ b') :
    (Functor.uncurry.obj T.functor).map (Prod.mkHom
        ((Functor.uncurry.obj (centralCurry C.functor)).map (Prod.mkHom f (𝟙 (𝟙_ A₂.carrier))))
        ((Functor.uncurry.obj (centralCurry D.functor)).map (Prod.mkHom (𝟙 (𝟙_ A₂.carrier)) g))) ≫
          θ.hom.app (a', b') =
      θ.hom.app (a, b) ≫ (Functor.uncurry.obj (centralCurry E.functor)).map (Prod.mkHom f g) := by
  rw [uncurry_centralCurry_map, uncurry_centralCurry_map, uncurry_centralCurry_map]
  exact θ.hom.naturality (Prod.mkHom f g)

theorem centralIso_inv_naturality {a a' : A₁.carrier} (f : a ⟶ a') {b b' : A₃.carrier}
    (g : b ⟶ b') :
    (Functor.uncurry.obj (centralCurry E.functor)).map (Prod.mkHom f g) ≫ θ.inv.app (a', b') =
      θ.inv.app (a, b) ≫ (Functor.uncurry.obj T.functor).map (Prod.mkHom
        ((Functor.uncurry.obj (centralCurry C.functor)).map (Prod.mkHom f (𝟙 (𝟙_ A₂.carrier))))
        ((Functor.uncurry.obj (centralCurry D.functor)).map
          (Prod.mkHom (𝟙 (𝟙_ A₂.carrier)) g))) := by
  rw [uncurry_centralCurry_map, uncurry_centralCurry_map, uncurry_centralCurry_map]
  exact θ.inv.naturality (Prod.mkHom f g)

/-- The isomorphism of central functors at two diagrams, index by index. -/
noncomputable def indCentralIsoApp (a : IndDiagram A₁.carrier) (b : IndDiagram A₃.carrier) :
    mapObj₂ T.functor (mapObj₂ (centralCurry C.functor) a (𝟙_ _))
        (mapObj₂ (centralCurry D.functor) (𝟙_ _) b) ≅ mapObj₂ (centralCurry E.functor) a b where
  hom := level (fun i => (i.1.1, i.2.2)) (fun i => θ.hom.app (a.F.obj i.1.1, b.F.obj i.2.2))
    fun u => ⟨(u.1.1, u.2.2), centralIso_naturality θ (a.F.map u.1.1) (b.F.map u.2.2)⟩
  inv := level (fun i => ((i.1, ⟨⟨⟩⟩), (⟨⟨⟩⟩, i.2))) (fun i => θ.inv.app (a.F.obj i.1, b.F.obj i.2))
    fun u => ⟨((u.1, 𝟙 _), (𝟙 _, u.2)), centralIso_inv_naturality θ (a.F.map u.1) (b.F.map u.2)⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Iso.hom_inv_id_app θ _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Iso.inv_hom_id_app θ _)

theorem rep_indCentralIsoApp (a : IndDiagram A₁.carrier) (b : IndDiagram A₃.carrier) (i : a.J)
    (j : b.J) : Rep (X := mapObj₂ T.functor (mapObj₂ (centralCurry C.functor) a (𝟙_ _))
        (mapObj₂ (centralCurry D.functor) (𝟙_ _) b)) (Y := mapObj₂ (centralCurry E.functor) a b)
      (j := ((i, ⟨⟨⟩⟩), (⟨⟨⟩⟩, j))) (k := (i, j)) (indCentralIsoApp θ a b).hom
      (θ.hom.app (a.F.obj i, b.F.obj j)) :=
  rfl

/-- The isomorphism of central functors, index by index. -/
noncomputable def indCentralIso :
    ((C.ind.left ⋙ Center.forget C.ind.carrier).prod (D.ind.right ⋙ Center.forget D.ind.carrier)) ⋙
        Functor.uncurry.obj (indBalanced T).functor ≅ E.ind.functor ⋙ Center.forget E.ind.carrier :=
  NatIso.ofComponents (fun p => indCentralIsoApp θ p.1 p.2) fun {p p'} s => hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s.1 i.1.1
    obtain ⟨_, g, hg⟩ := exists_rep s.2 i.2.2
    exact ((rep_uncurry_map T.functor
      (rep_uncurry_centralCurry_map C.functor (s := Prod.mkHom s.1 (𝟙 (𝟙_ (IndDiagram A₂.carrier))))
        hf (Rep.id (𝟙_ (IndDiagram A₂.carrier)) ⟨⟨⟩⟩))
      (rep_uncurry_centralCurry_map D.functor (s := Prod.mkHom (𝟙 (𝟙_ (IndDiagram A₂.carrier))) s.2)
        (Rep.id (𝟙_ (IndDiagram A₂.carrier)) ⟨⟨⟩⟩) hg)).comp
          (rep_indCentralIsoApp θ p'.1 p'.2 _ _)).eq
      ((rep_indCentralIsoApp θ p.1 p.2 i.1.1 i.2.2).comp
        (rep_uncurry_centralCurry_map E.functor hf hg)) (θ.hom.naturality (Prod.mkHom f g))

end Central

section Monoidal

variable [(Functor.uncurry.obj T.functor).Monoidal]

theorem indBalanced_tensor_left
    (h : ∀ (c₁ c₂ : C.carrier) (a : A₂.carrier) (d₁ d₂ : D.carrier),
      ((T.balancing c₁ a d₁).hom ▷ (Functor.uncurry.obj T.functor).obj (c₂, d₂)) ≫
          μ (Functor.uncurry.obj T.functor) (c₁, a ⊙ₗ d₁) (c₂, d₂) =
        μ (Functor.uncurry.obj T.functor) (c₁ ⊙ᵣ a, d₁) (c₂, d₂) ≫
          (Functor.uncurry.obj T.functor).map
            (Prod.mkHom ((α_ c₁ (C.right.obj a).1 c₂).hom ≫
              (c₁ ◁ ((C.right.obj a).2.β c₂).hom) ≫ (α_ c₁ c₂ (C.right.obj a).1).inv)
              (𝟙 (d₁ ⊗ d₂))) ≫
            (T.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
              (Functor.uncurry.obj T.functor).map
                (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (D.left.obj a).1 d₁ d₂).inv))
    (X X' : IndDiagram C.carrier) (a : IndDiagram A₂.carrier) (Y Y' : IndDiagram D.carrier) :
    ((indBalancing T X a Y).hom ▷ mapObj₂ T.functor X' Y') ≫
        (tensorator T.functor (X, mapObj₂ (centralCurry D.functor) a (𝟙_ _) ⊗ Y) (X', Y')).hom =
      (tensorator T.functor (X ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) a, Y) (X', Y')).hom ≫
        (Functor.uncurry.obj (map₂ T.functor)).map
          (Prod.mkHom ((α_ X (mapObj₂ (centralCurry C.functor) (𝟙_ _) a) X').hom ≫
            (X ◁ (halfBraidingIso C.functor (𝟙_ _) a X').hom) ≫
              (α_ X X' (mapObj₂ (centralCurry C.functor) (𝟙_ _) a)).inv) (𝟙 (Y ⊗ Y'))) ≫
          (indBalancing T (X ⊗ X') a (Y ⊗ Y')).hom ≫
            (Functor.uncurry.obj (map₂ T.functor)).map (Prod.mkHom (𝟙 (X ⊗ X'))
              (α_ (mapObj₂ (centralCurry D.functor) a (𝟙_ _)) Y Y').inv) :=
  let P := mapObj₂ (centralCurry C.functor) (𝟙_ (IndDiagram A₁.carrier)) a
  let Q := mapObj₂ (centralCurry D.functor) a (𝟙_ (IndDiagram A₃.carrier))
  hom_ext fun i => ((rep_whiskerRight (rep_indBalancing T X a Y i.1.1.1 i.1.1.2.2 i.1.2)
    (mapObj₂ T.functor X' Y') i.2).comp
      (rep_tensorator T.functor (X, Q ⊗ Y) (X', Y') _ _ _ _)).eq
    ((rep_tensorator T.functor (X ⊗ P, Y) (X', Y') i.1.1 i.1.2 i.2.1 i.2.2).comp
      ((rep_uncurry_map T.functor ((rep_associator X P X' i.1.1.1 i.1.1.2 i.2.1).comp
        ((rep_whiskerLeft X i.1.1.1 (rep_halfBraidingIso C.functor (𝟙_ _) a X' ⟨⟨⟩⟩ i.1.1.2.2
          i.2.1)).comp (rep_associator_inv X X' P _ _ _)))
            (Rep.id (Y ⊗ Y') (i.1.2, i.2.2))).comp
        ((rep_indBalancing T (X ⊗ X') a (Y ⊗ Y') _ _ _).comp
          (rep_uncurry_map T.functor (Rep.id (X ⊗ X') _) (rep_associator_inv Q Y Y' _ _ _)))))
    (h (X.F.obj i.1.1.1) (X'.F.obj i.2.1) (a.F.obj i.1.1.2.2) (Y.F.obj i.1.2) (Y'.F.obj i.2.2))

theorem indBalanced_tensor_right
    (h : ∀ (c₁ c₂ : C.carrier) (a : A₂.carrier) (d₁ d₂ : D.carrier),
      ((Functor.uncurry.obj T.functor).obj (c₁, d₁) ◁ (T.balancing c₂ a d₂).hom) ≫
          μ (Functor.uncurry.obj T.functor) (c₁, d₁) (c₂, a ⊙ₗ d₂) =
        μ (Functor.uncurry.obj T.functor) (c₁, d₁) (c₂ ⊙ᵣ a, d₂) ≫
          (Functor.uncurry.obj T.functor).map
            (Prod.mkHom (α_ c₁ c₂ (C.right.obj a).1).inv (𝟙 (d₁ ⊗ d₂))) ≫
            (T.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
              (Functor.uncurry.obj T.functor).map
                (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) ((α_ (D.left.obj a).1 d₁ d₂).inv ≫
                  (((D.left.obj a).2.β d₁).hom ▷ d₂) ≫ (α_ d₁ (D.left.obj a).1 d₂).hom)))
    (X X' : IndDiagram C.carrier) (a : IndDiagram A₂.carrier) (Y Y' : IndDiagram D.carrier) :
    (mapObj₂ T.functor X Y ◁ (indBalancing T X' a Y').hom) ≫
        (tensorator T.functor (X, Y) (X', mapObj₂ (centralCurry D.functor) a (𝟙_ _) ⊗ Y')).hom =
      (tensorator T.functor (X, Y) (X' ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) a, Y')).hom ≫
        (Functor.uncurry.obj (map₂ T.functor)).map
          (Prod.mkHom (α_ X X' (mapObj₂ (centralCurry C.functor) (𝟙_ _) a)).inv (𝟙 (Y ⊗ Y'))) ≫
          (indBalancing T (X ⊗ X') a (Y ⊗ Y')).hom ≫
            (Functor.uncurry.obj (map₂ T.functor)).map (Prod.mkHom (𝟙 (X ⊗ X'))
              ((α_ (mapObj₂ (centralCurry D.functor) a (𝟙_ _)) Y Y').inv ≫
                ((halfBraidingIso D.functor a (𝟙_ _) Y).hom ▷ Y') ≫
                  (α_ Y (mapObj₂ (centralCurry D.functor) a (𝟙_ _)) Y').hom)) :=
  let P := mapObj₂ (centralCurry C.functor) (𝟙_ (IndDiagram A₁.carrier)) a
  let Q := mapObj₂ (centralCurry D.functor) a (𝟙_ (IndDiagram A₃.carrier))
  hom_ext fun i => ((rep_whiskerLeft (mapObj₂ T.functor X Y) i.1
    (rep_indBalancing T X' a Y' i.2.1.1 i.2.1.2.2 i.2.2)).comp
      (rep_tensorator T.functor (X, Y) (X', Q ⊗ Y') _ _ _ _)).eq
    ((rep_tensorator T.functor (X, Y) (X' ⊗ P, Y') i.1.1 i.1.2 i.2.1 i.2.2).comp
      ((rep_uncurry_map T.functor (rep_associator_inv X X' P i.1.1 i.2.1.1 i.2.1.2)
        (Rep.id (Y ⊗ Y') (i.1.2, i.2.2))).comp
        ((rep_indBalancing T (X ⊗ X') a (Y ⊗ Y') _ _ _).comp
          (rep_uncurry_map T.functor (Rep.id (X ⊗ X') _)
            ((rep_associator_inv Q Y Y' _ _ _).comp
              ((rep_whiskerRight (rep_halfBraidingIso D.functor a (𝟙_ _) Y i.2.1.2.2 ⟨⟨⟩⟩ i.1.2) Y'
                i.2.2).comp (rep_associator Y Q Y' _ _ _)))))))
    (h (X.F.obj i.1.1) (X'.F.obj i.2.1.1) (a.F.obj i.2.1.2.2) (Y.F.obj i.1.2) (Y'.F.obj i.2.2))

/-- The isomorphism of central functors is monoidal on diagrams. -/
theorem isMonoidal_indCentralIso
    {θ : ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
      Functor.uncurry.obj T.functor ≅ E.functor ⋙ Center.forget E.carrier}
    (h : NatTrans.IsMonoidal θ.hom) :
    letI : (Functor.uncurry.obj (indBalanced T).functor).Monoidal := monoidalUncurry T.functor
    NatTrans.IsMonoidal (indCentralIso θ).hom :=
  letI : (Functor.uncurry.obj (indBalanced T).functor).Monoidal := monoidalUncurry T.functor
  { unit := hom_ext fun _ => (Rep.comp (Rep.comp (rep_unit T.functor) (rep_uncurry_map T.functor
        (Rep.comp (Rep.id (𝟙_ (IndDiagram C.carrier)) ⟨⟨⟩⟩) (rep_left_ε (D := C)))
        (Rep.comp (Rep.id (𝟙_ (IndDiagram D.carrier)) ⟨⟨⟩⟩) (rep_right_ε (C := D)))))
          (rep_indCentralIsoApp θ (𝟙_ _) (𝟙_ _) ⟨⟨⟩⟩ ⟨⟨⟩⟩)).eq
        (Rep.comp (Rep.id (𝟙_ (IndDiagram E.carrier)) ⟨⟨⟩⟩) (rep_centralUnit E.functor)) h.unit
    tensor := fun (p q : IndDiagram A₁.carrier × IndDiagram A₃.carrier) =>
      let X (a : IndDiagram A₁.carrier) := mapObj₂ (centralCurry C.functor) a (𝟙_ _)
      let Y (b : IndDiagram A₃.carrier) := mapObj₂ (centralCurry D.functor) (𝟙_ _) b
      hom_ext fun i => (Rep.comp (Rep.comp
        (rep_tensorator T.functor (X p.1, Y p.2) (X q.1, Y q.2) i.1.1 i.1.2 i.2.1 i.2.2)
        (rep_uncurry_map T.functor
          (Rep.comp (Rep.id (X p.1 ⊗ X q.1) (i.1.1, i.2.1))
            (rep_left_μ (D := C) p.1 q.1 i.1.1.1 i.2.1.1))
          (Rep.comp (Rep.id (Y p.2 ⊗ Y q.2) (i.1.2, i.2.2))
            (rep_right_μ (C := D) p.2 q.2 i.1.2.2 i.2.2.2))))
              (rep_indCentralIsoApp θ (p.1 ⊗ q.1) (p.2 ⊗ q.2) _ _)).eq
        (Rep.comp (rep_tensorHom (rep_indCentralIsoApp θ p.1 p.2 i.1.1.1 i.1.2.2)
          (rep_indCentralIsoApp θ q.1 q.2 i.2.1.1 i.2.2.2)) (Rep.comp
            (Rep.id (mapObj₂ (centralCurry E.functor) p.1 p.2 ⊗
              mapObj₂ (centralCurry E.functor) q.1 q.2) _)
            (rep_centralTensorator E.functor p q _ _ _ _)))
        (h.tensor (p.1.F.obj i.1.1.1, p.2.F.obj i.1.2.2) (q.1.F.obj i.2.1.1, q.2.F.obj i.2.2.2)) }

theorem indCentralIso_halfBraiding
    {θ : ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
      Functor.uncurry.obj T.functor ≅ E.functor ⋙ Center.forget E.carrier}
    (h : ∀ (p : A₁.carrier × A₃.bop.carrier) (c : C.carrier) (d : D.carrier),
      (θ.hom.app p ▷ (Functor.uncurry.obj T.functor).obj (c, d)) ≫
          ((E.functor.obj p).2.β ((Functor.uncurry.obj T.functor).obj (c, d))).hom =
        μ (Functor.uncurry.obj T.functor) ((C.left.obj p.1).1, (D.right.obj p.2).1) (c, d) ≫
          (Functor.uncurry.obj T.functor).map
            (Prod.mkHom ((C.left.obj p.1).2.β c).hom ((D.right.obj p.2).2.β d).hom) ≫
            δ (Functor.uncurry.obj T.functor) (c, d) ((C.left.obj p.1).1, (D.right.obj p.2).1) ≫
              ((Functor.uncurry.obj T.functor).obj (c, d) ◁ θ.hom.app p))
    (a : IndDiagram A₁.carrier) (b : IndDiagram A₃.carrier) (X : IndDiagram C.carrier)
    (Y : IndDiagram D.carrier) :
    ((indCentralIsoApp θ a b).hom ▷ mapObj₂ T.functor X Y) ≫
        (halfBraidingIso E.functor a b (mapObj₂ T.functor X Y)).hom =
      (tensorator T.functor (mapObj₂ (centralCurry C.functor) a (𝟙_ _),
          mapObj₂ (centralCurry D.functor) (𝟙_ _) b) (X, Y)).hom ≫
        (Functor.uncurry.obj (map₂ T.functor)).map
          (Prod.mkHom (halfBraidingIso C.functor a (𝟙_ _) X).hom
            (halfBraidingIso D.functor (𝟙_ _) b Y).hom) ≫
          (tensorator T.functor (X, Y) (mapObj₂ (centralCurry C.functor) a (𝟙_ _),
            mapObj₂ (centralCurry D.functor) (𝟙_ _) b)).inv ≫
            (mapObj₂ T.functor X Y ◁ (indCentralIsoApp θ a b).hom) :=
  let P := mapObj₂ (centralCurry C.functor) a (𝟙_ (IndDiagram A₂.carrier))
  let Q := mapObj₂ (centralCurry D.functor) (𝟙_ (IndDiagram A₂.carrier)) b
  hom_ext fun i => (Rep.comp (rep_whiskerRight (rep_indCentralIsoApp θ a b i.1.1.1 i.1.2.2)
    (mapObj₂ T.functor X Y) i.2) (rep_halfBraidingIso E.functor a b _ _ _ _)).eq
    (Rep.comp (rep_tensorator T.functor (P, Q) (X, Y) i.1.1 i.1.2 i.2.1 i.2.2)
      (Rep.comp (rep_uncurry_map T.functor (rep_halfBraidingIso C.functor a (𝟙_ _) X _ _ _)
        (rep_halfBraidingIso D.functor (𝟙_ _) b Y _ _ _))
          (Rep.comp (rep_tensorator_inv T.functor (X, Y) (P, Q) _ _ _ _)
            (rep_whiskerLeft (mapObj₂ T.functor X Y) i.2 (rep_indCentralIsoApp θ a b _ _)))))
    (h (a.F.obj i.1.1.1, b.F.obj i.1.2.2) (X.F.obj i.2.1) (Y.F.obj i.2.2))

end Monoidal

/-- The ind-completion of a composite of central algebras. -/
noncomputable def Composite.ind (c : Composite C D E) : CentralAlg.Composite C.ind D.ind E.ind :=
  letI := c.monoidal
  { balanced := indBalanced c.balanced
    isRelativeDeligneKellyProduct :=
      isRelativeDeligneKellyProduct_indBalanced _ c.isRelativeDeligneKellyProduct
    monoidal := monoidalUncurry c.balanced.functor
    balancing_tensor_left := indBalanced_tensor_left c.balanced c.balancing_tensor_left
    balancing_tensor_right := indBalanced_tensor_right c.balanced c.balancing_tensor_right
    centralIso := indCentralIso c.centralIso
    centralIso_isMonoidal := isMonoidal_indCentralIso _ c.centralIso_isMonoidal
    centralIso_halfBraiding := fun p => indCentralIso_halfBraiding _ c.centralIso_halfBraiding p.1
      p.2 }

end HigherFusion.CentralAlgC
