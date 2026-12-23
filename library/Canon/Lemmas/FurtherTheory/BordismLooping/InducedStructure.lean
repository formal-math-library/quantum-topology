import Canon.FurtherTheory.HomotopyFunctor
import Canon.Lemmas.FurtherTheory.BordismLooping.InducedFunctor

/-!
# The induced structure of functors on homotopy categories

The functor on homotopy categories of a map of `Γ`-objects has the symmetric monoidal structure that
the map induces. A functor that followed by an equivalence of such kind is isomorphic to another one
is symmetric monoidal in one way for which the isomorphism is monoidal.

## Main results

* `FurtherTheory.exists_isInducedMonoidal`
* `FurtherTheory.exists_braided_isMonoidal_hom`
* `FurtherTheory.isHomotopyFunctor_of_comp_iso`
* `FurtherTheory.IsHomotopyFunctor.nonempty_braided`
-/

universe u v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge

namespace FurtherTheory

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] (Φ : C ⥤ D)
  (μ : ∀ X Y : C, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y))

/-- A functor between braided monoidal categories with a unit isomorphism and a natural tensorator
that is compatible with the associators, the left unitors and the braidings is a braided monoidal
functor with this unit isomorphism and this tensorator. -/
theorem exists_braided_of_tensorator (η : 𝟙_ D ≅ Φ.obj (𝟙_ C))
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    (ha : ∀ X Y Z : C, (μ X Y).hom ▷ Φ.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ Φ.map (α_ X Y Z).hom =
      (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ Φ.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom)
    (hl : ∀ X : C, (λ_ (Φ.obj X)).hom =
      η.hom ▷ Φ.obj X ≫ (μ (𝟙_ C) X).hom ≫ Φ.map (λ_ X).hom)
    (hb : ∀ X Y : C, (μ X Y).hom ≫ Φ.map (β_ X Y).hom =
      (β_ (Φ.obj X) (Φ.obj Y)).hom ≫ (μ Y X).hom) :
    ∃ _ : Φ.Braided, Functor.LaxMonoidal.ε Φ = η.hom ∧
      ∀ X Y, Functor.LaxMonoidal.μ Φ X Y = (μ X Y).hom :=
  letI : Φ.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := η
      μIso := μ
      μIso_hom_natural_left := fun f X' => Functor.tensorator_natural_left Φ μ hμ f X'
      μIso_hom_natural_right := fun X' f => Functor.tensorator_natural_right Φ μ hμ X' f
      associativity := ha
      left_unitality := hl
      right_unitality := Functor.tensorator_rightUnitor Φ μ η hl hb }
  ⟨{ braided := hb }, rfl, fun _ _ => rfl⟩

end

/-- The functor on homotopy categories of a map of `Γ`-objects has the symmetric monoidal structure
that the map induces: the tensorator and the unit of `InducedComparisons.nonempty_braided_map`. -/
theorem exists_isInducedMonoidal
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (A'.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A'.obj (1 : ℕ)))]
    (cA : InducedComparisons A) (cB : InducedComparisons A') (Z : A ⟶ A') :
    ∃ _ : (hoCat.map (Z.app (1 : ℕ))).Braided, IsInducedMonoidal cA cB Z := by
  have hP : SegalDiagram (hoDiagram A) := fun k =>
    cA.isSymmetricMonoidal.isEquivalence_hoSegalFunctor k
  obtain ⟨-, τ, ε, hα, hβ, hu⟩ := cA
  obtain ⟨-, τ', ε', hα', hβ', hu'⟩ := cB
  have := isEquivalence_segalPair_of_segalDiagram hP
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  let Φ := hoCat.map (Z.app (1 : ℕ))
  let W := (Functor.whiskeringLeft _ _ (hoCat (A'.obj (1 : ℕ)))).obj P
  -- at lifts of pairs: the comparison of the target, then that of the source backwards
  let η₂ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)) ⋙ Φ).prod'
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)) ⋙ Φ) ⋙ tensor _ ≅
      hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) ⋙ Φ :=
    tensorNatIsoOfEq (hoCat_map_comp_app Z _) (hoCat_map_comp_app Z _) (hoCat_map_comp_app Z _)
      (Functor.isoWhiskerLeft (hoCat.map (Z.app (2 : ℕ))) τ')
  let θ : P ⋙ (Φ.prod Φ ⋙ tensor _) ≅ P ⋙ (tensor _ ⋙ Φ) :=
    η₂ ≪≫ Functor.isoWhiskerRight τ.symm Φ
  let ν : Φ.prod Φ ⋙ tensor _ ≅ tensor _ ⋙ Φ := W.preimageIso θ
  have hν : ∀ S : hoCat (A.obj (2 : ℕ)),
      ν.hom.app (P.obj S) ≫ Φ.map (τ.hom.app S) = η₂.hom.app S := fun S => by
    rw [show ν.hom.app (P.obj S) = θ.hom.app S from
      congrArg (fun t => NatTrans.app t S) (W.map_preimage θ.hom)]
    simp [θ, ← Φ.map_comp]
  let μ : ∀ X Y, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y) := fun X Y => ν.app (X, Y)
  have hμ : ∀ {X X' Y Y' : hoCat (A.obj (1 : ℕ))} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g) := fun f g =>
    ν.hom.naturality (Prod.mkHom f g)
  -- along every morphism into `⟨2⟩` the comparison of the source goes to that of the target
  have K : ∀ {k : SegalGamma} (f : k ⟶ (2 : ℕ)) {a b c : k ⟶ (1 : ℕ)}
      (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
      (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj k)),
      (μ _ _).hom ≫ Φ.map (tensorIsoAt A τ f ha hb hc T).hom =
        (eqToHom (hoCat_map_app_obj Z a T) ⊗ₘ eqToHom (hoCat_map_app_obj Z b T)) ≫
          (tensorIsoAt A' τ' f ha hb hc ((hoCat.map (Z.app k)).obj T)).hom ≫
            eqToHom (hoCat_map_app_obj Z c T).symm := by
    intro k f a b c ha hb hc T
    simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, eqToIso.hom,
      Iso.app_hom, Iso.symm_hom, eqToIso.inv, Φ.map_comp, Category.assoc, eqToHom_map,
      eqToHom_trans, tensorHom_comp_tensorHom_assoc]
    rw [← Category.assoc (μ _ _).hom, ← hμ, Category.assoc, eqToHom_map, eqToHom_map]
    erw [← Category.assoc (μ _ _).hom, hν]
    simp only [η₂, tensorNatIsoOfEq, NatIso.ofComponents_hom_app, Iso.trans_hom, tensorIso_hom,
      eqToIso.hom, Iso.app_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Category.assoc, eqToHom_trans, tensorHom_comp_tensorHom_assoc]
    exact tensor_app_of_eq τ' (hoCat_map_app_obj Z f T) _ _ _ _ _ _
  -- units
  let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
  let p₀ := (hoCat.map (A.map f₀)).obj (𝟙_ (hoCat (A.obj (1 : ℕ))))
  let η : 𝟙_ (hoCat (A'.obj (1 : ℕ))) ≅ Φ.obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) :=
    ε'.app ((hoCat.map (Z.app (0 : ℕ))).obj p₀) ≪≫
      eqToIso (hoCat_map_app_obj Z (SegalGamma.unitHom (1 : ℕ)) p₀).symm ≪≫
      Φ.mapIso (ε.app p₀).symm
  have hη : ∀ q : hoCat (A.obj (0 : ℕ)), η.hom ≫ Φ.map (ε.hom.app q) =
      ε'.hom.app ((hoCat.map (Z.app (0 : ℕ))).obj q) ≫
        eqToHom (hoCat_map_app_obj Z (SegalGamma.unitHom (1 : ℕ)) q).symm := by
    intro q
    let u : p₀ ⟶ q := (hP.zeroIso p₀ q).hom
    have e₁ := ε.hom.naturality u
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at e₁
    have e₂ := ε'.hom.naturality ((hoCat.map (Z.app (0 : ℕ))).map u)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at e₂
    have e₃ := Functor.congr_hom (hoCat_map_comp_app Z (SegalGamma.unitHom (1 : ℕ))) u
    simp only [Functor.comp_map] at e₃
    simp only [η, Iso.trans_hom, Iso.app_hom, eqToIso.hom, Functor.mapIso_hom, Iso.symm_hom,
      Iso.app_inv, Category.assoc, ← Φ.map_comp]
    rw [e₁, Iso.inv_hom_id_app_assoc, e₂, Category.assoc, e₃]
    simp
  obtain ⟨b, hε, hb⟩ := exists_braided_of_tensorator Φ μ η hμ
    (by
      intro X Y Z'
      obtain ⟨T, ⟨e⟩⟩ := (hP 3).essSurj.mem_essImage ![X, Y, Z']
      refine Functor.tensorator_assoc_of_iso Φ μ hμ (Pi.isoApp e 0).symm (Pi.isoApp e 1).symm
        (Pi.isoApp e 2).symm ?_
      refine Functor.tensorator_assoc_of_comparison Φ μ hμ _ _ _ _ _ _ _ _ (K _ _ _ _ T)
        (K _ _ _ _ T) (K _ _ _ _ T) (K _ _ _ _ T) (hα T) ?_
      exact assoc_of_eq (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T)
        (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T)
        (hoCat_map_app_obj Z _ T) _ _ _ _ (hα' ((hoCat.map (Z.app (3 : ℕ))).obj T)))
    (by
      intro X
      refine Functor.tensorator_leftUnitor_of_comparison Φ μ η hμ _ _ _ _
        ((ε'.hom.app ((hoCat.map (A'.map f₀)).obj (Φ.obj X)) ≫
          (hoGammaCompIso A' f₀ (SegalGamma.unitHom (1 : ℕ)) rfl (Φ.obj X)).inv) ≫
            eqToHom (hoCat_map_app_obj Z (f₀ ≫ SegalGamma.unitHom (1 : ℕ)) X).symm) _
        ?_ (K _ _ _ _ X) (hu X) ?_
      · rw [Φ.map_comp, ← Category.assoc, hη]
        simp only [hoGammaCompIso, eqToIso.inv, eqToHom_map, Category.assoc, eqToHom_trans]
        exact const_app_of_eq ε' (hoCat_map_app_obj Z f₀ X) _ _
      · have key := leftUnitor_expr_of_eq (rfl : Φ.obj X = Φ.obj X)
          (hoCat_map_app_obj Z (f₀ ≫ SegalGamma.unitHom (1 : ℕ)) X)
          (hoCat_map_app_obj Z (𝟙 _) X) (hoCat_map_app_obj Z (𝟙 _) X) _ _ _ _ (hu' (Φ.obj X))
        simp only [hoGammaIdIso, eqToIso.inv, eqToIso.hom, eqToHom_map, eqToHom_trans] at key ⊢
        exact key)
    (by
      intro X Y
      let T := P.objPreimage (X, Y)
      let e : P.obj T ≅ (X, Y) := P.objObjPreimageIso (X, Y)
      refine Functor.tensorator_braiding_of_iso Φ μ hμ ((CategoryTheory.Prod.fst _ _).mapIso e).symm
        ((CategoryTheory.Prod.snd _ _).mapIso e).symm ?_
      refine Functor.tensorator_braiding_of_comparison Φ μ (τ.hom.app T) _ (η₂.hom.app T) _ (hν T)
        (K _ _ _ _ T) (hβ T) ?_
      exact braiding_of_eq (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T)
        (hoCat_map_app_obj Z _ T) _ _ (hβ' ((hoCat.map (Z.app (2 : ℕ))).obj T)))
  refine ⟨b, fun S => ?_, fun S => ?_⟩
  · refine (congrArg (· ≫ Φ.map (τ.hom.app S)) (hb _ _)).trans ((hν S).trans ?_)
    simp [η₂, tensorNatIsoOfEq, hoNatIso]
  · refine (congrArg (· ≫ Φ.map (ε.hom.app S)) hε).trans ((hη S).trans ?_)
    simp [hoNatIso]

/-- A functor `G` that followed by a braided monoidal equivalence `F` is isomorphic to a braided
monoidal functor is braided monoidal, with a structure for which the isomorphism is monoidal. -/
theorem exists_braided_isMonoidal_hom {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E] {G : C ⥤ D}
    {X : C ⥤ E} (F : D ≌ E) [F.functor.Braided] [X.Braided] (γ : G ⋙ F.functor ≅ X) :
    ∃ _ : G.Braided, NatTrans.IsMonoidal γ.hom := by
  let _ := TensorCat.inverseBraided F
  have := TensorCat.isMonoidal_inverseMonoidal F
  let e : X ⋙ F.inverse ≅ G := Functor.isoWhiskerRight γ.symm F.inverse ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G F.unitIso.symm ≪≫ Functor.rightUnitor _
  let _ : G.Monoidal := Functor.Monoidal.transport e
  have : NatTrans.IsMonoidal e.hom := Functor.Monoidal.natTransIsMonoidal_of_transport e
  refine ⟨{ braided := (Functor.LaxBraided.ofNatIso e).braided }, ?_⟩
  have h : γ.hom = Functor.whiskerRight e.inv F.functor ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft X F.counit ≫ (Functor.rightUnitor _).hom := by
    ext x
    simp [e]
  rw [h]
  infer_instance

/-- A functor on homotopy categories that followed by the functor of a levelwise weak equivalence
`w` of symmetric monoidal Segal spaces is isomorphic to that of a map `Z`, where `Φ` followed by `w`
is homotopic to `Z`, is the one that `Φ` induces. -/
theorem isHomotopyFunctor_of_comp_iso {A T T' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hT' : IsSymmetricMonoidal T') {w : T ⟶ T'} (hw : ∀ m K, IsWeakEquivalence ((w.app m).app K))
    {Φ : SymmMonoidalFunctor A T} {Z : A ⟶ T'}
    (hZ : SSet.π₀.mk (X := (symmMonoidalFun A T').core) (symmMonoidalFun.postcompObj w Φ) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans Z))
    {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))}
    (γ : G ⋙ hoCat.map (w.app (1 : ℕ)) ≅ hoCat.map (Z.app (1 : ℕ))) : IsHomotopyFunctor Φ G := by
  refine ⟨T', w, Z, γ, hT', hw, hZ, ?_⟩
  intro _ _ _ _ _ _ _ _ _ cA cT cT'
  have := isEquivalence_hoCat_map_app cT.isSymmetricMonoidal hT' w hw
  obtain ⟨bw, hbw⟩ := exists_isInducedMonoidal cT cT' w
  obtain ⟨bZ, hbZ⟩ := exists_isInducedMonoidal cA cT' Z
  let F := (hoCat.map (w.app (1 : ℕ))).asEquivalence
  let _ : F.functor.Braided := bw
  obtain ⟨bG, hG⟩ := exists_braided_isMonoidal_hom F γ
  exact ⟨bG, bw, bZ, hbw, hbZ, hG⟩

/-- The functor that a symmetric monoidal functor induces is symmetric monoidal, for all structures
that symmetric monoidal Segal spaces induce. -/
theorem IsHomotopyFunctor.nonempty_braided {A T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    {Φ : SymmMonoidalFunctor A T} {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))}
    (h : IsHomotopyFunctor Φ G) (hA : IsSymmetricMonoidal A) (hT : IsSymmetricMonoidal T)
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (T.obj (1 : ℕ)))] [SymmetricCategory (hoCat (T.obj (1 : ℕ)))]
    (hsA : Nonempty (InducedComparisons A)) (hsT : Nonempty (InducedComparisons T)) :
    Nonempty G.Braided := by
  obtain ⟨T', w, Z, γ, hT', hw, -⟩ := h
  exact nonempty_braided_of_comp_hoCat_map_iso hA hT hT' w hw Z γ hsA hsT

end FurtherTheory
