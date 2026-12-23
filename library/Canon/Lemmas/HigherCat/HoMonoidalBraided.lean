import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.CategoryTheory.BraidedTensorator

/-!
# Maps of Γ-objects give braided functors

A natural transformation `Z : A ⟶ A'` out of a symmetric monoidal Segal space carries a symmetric
monoidal structure induced by `A` to every one induced by `A'`: the functor of homotopy categories
at `⟨1⟩` is braided monoidal. The comparison of tensor products is the one at lifts of pairs to
`⟨2⟩`, and its compatibilities are checked at objects over `⟨3⟩`, `⟨2⟩` and `⟨1⟩`.

## Main results

* `HigherCat.InducedComparisons.nonempty_braided_map`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat.Bridge

section Transport

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- An expression of the associator moved along equalities of the objects. -/
theorem assoc_of_eq {X₁ X₂ X₃ X₁₂ X₂₃ X₁₂₃ Y₁ Y₂ Y₃ Y₁₂ Y₂₃ Y₁₂₃ : C} (h₁ : X₁ = Y₁)
    (h₂ : X₂ = Y₂) (h₃ : X₃ = Y₃) (h₁₂ : X₁₂ = Y₁₂) (h₂₃ : X₂₃ = Y₂₃) (h₁₂₃ : X₁₂₃ = Y₁₂₃)
    (s₁₂ : Y₁ ⊗ Y₂ ⟶ Y₁₂) (s₁₂₃ : Y₁₂ ⊗ Y₃ ⟶ Y₁₂₃) (s₂₃ : Y₂ ⊗ Y₃ ⟶ Y₂₃)
    (s₁₂₃' : Y₁ ⊗ Y₂₃ ⟶ Y₁₂₃)
    (h : (α_ Y₁ Y₂ Y₃).hom ≫ Y₁ ◁ s₂₃ ≫ s₁₂₃' = s₁₂ ▷ Y₃ ≫ s₁₂₃) :
    (α_ X₁ X₂ X₃).hom ≫
        X₁ ◁ ((eqToHom h₂ ⊗ₘ eqToHom h₃) ≫ s₂₃ ≫ eqToHom h₂₃.symm) ≫
          ((eqToHom h₁ ⊗ₘ eqToHom h₂₃) ≫ s₁₂₃' ≫ eqToHom h₁₂₃.symm) =
      ((eqToHom h₁ ⊗ₘ eqToHom h₂) ≫ s₁₂ ≫ eqToHom h₁₂.symm) ▷ X₃ ≫
        ((eqToHom h₁₂ ⊗ₘ eqToHom h₃) ≫ s₁₂₃ ≫ eqToHom h₁₂₃.symm) := by
  subst h₁ h₂ h₃ h₁₂ h₂₃ h₁₂₃
  simpa using h

/-- An expression of the braiding moved along equalities of the objects. -/
theorem braiding_of_eq [BraidedCategory C] {X₁ X₂ X Y₁ Y₂ Y : C} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂)
    (h : X = Y) (s : Y₁ ⊗ Y₂ ⟶ Y) (s' : Y₂ ⊗ Y₁ ⟶ Y) (e : (β_ Y₁ Y₂).hom ≫ s' = s) :
    (β_ X₁ X₂).hom ≫ ((eqToHom h₂ ⊗ₘ eqToHom h₁) ≫ s' ≫ eqToHom h.symm) =
      (eqToHom h₁ ⊗ₘ eqToHom h₂) ≫ s ≫ eqToHom h.symm := by
  subst h₁ h₂ h
  simpa using e

/-- An expression of the left unitor through a morphism out of the unit moved along equalities of
the objects. -/
theorem leftUnitor_expr_of_eq {X Y Z Z' W V W' V' : C} (hX : X = Y) (hZ : Z = Z') (hW : W = V)
    (hW' : W' = V') (z : 𝟙_ C ⟶ Z') (i' : Y ⟶ V) (s : Z' ⊗ V ⟶ V') (j' : V' ⟶ Y)
    (e : (λ_ Y).hom = (z ⊗ₘ i') ≫ s ≫ j') :
    (λ_ X).hom = ((z ≫ eqToHom hZ.symm) ⊗ₘ (eqToHom hX ≫ i' ≫ eqToHom hW.symm)) ≫
      ((eqToHom hZ ⊗ₘ eqToHom hW) ≫ s ≫ eqToHom hW'.symm) ≫
        (eqToHom hW' ≫ j' ≫ eqToHom hX.symm) := by
  subst hX hZ hW hW'
  simpa using e

/-- Components at equal objects of a comparison out of a tensor product agree up to identities. -/
theorem tensor_app_of_eq {D : Type*} [Category D] {F G H : D ⥤ C}
    (η : F.prod' G ⋙ tensor C ≅ H) {S S' : D} (hS : S = S') {a b c : C} (ha : a = F.obj S)
    (hb : b = G.obj S) (hc : H.obj S = c) (ha' : a = F.obj S') (hb' : b = G.obj S')
    (hc' : H.obj S' = c) :
    (eqToHom ha ⊗ₘ eqToHom hb) ≫ η.hom.app S ≫ eqToHom hc =
      (eqToHom ha' ⊗ₘ eqToHom hb') ≫ η.hom.app S' ≫ eqToHom hc' := by
  subst hS
  rfl

omit [MonoidalCategory C] in
/-- Components at equal objects of a comparison out of a constant functor agree up to
identities. -/
theorem const_app_of_eq {D : Type*} [Category D] {x : C} {H : D ⥤ C}
    (η : (Functor.const D).obj x ≅ H) {S S' : D} (hS : S = S') {c : C} (hc : H.obj S = c)
    (hc' : H.obj S' = c) : η.hom.app S ≫ eqToHom hc = η.hom.app S' ≫ eqToHom hc' := by
  subst hS
  rfl

end Transport

/-- A natural isomorphism out of a tensor product moved along equalities of functors. -/
noncomputable def tensorNatIsoOfEq {D C : Type*} [Category D] [Category C] [MonoidalCategory C]
    {F F' G G' H H' : D ⥤ C} (hF : F = F') (hG : G = G') (hH : H = H')
    (η : F'.prod' G' ⋙ tensor C ≅ H') : F.prod' G ⋙ tensor C ≅ H :=
  NatIso.ofComponents
    (fun W => (eqToIso (Functor.congr_obj hF W) ⊗ᵢ eqToIso (Functor.congr_obj hG W)) ≪≫
      η.app W ≪≫ eqToIso (Functor.congr_obj hH W).symm)
    (by
      subst hF hG hH
      intro X Y f
      simpa using η.hom.naturality f)

variable {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (Z : A ⟶ A')

/-- The functors of homotopy categories of a natural transformation of Γ-objects commute with
those induced by the morphisms of `Γ`. -/
theorem hoCat_map_comp_app {k l : SegalGamma} (f : k ⟶ l) :
    hoCat.map (A.map f) ⋙ hoCat.map (Z.app l) = hoCat.map (Z.app k) ⋙ hoCat.map (A'.map f) := by
  rw [← hoCat.map_comp, ← hoCat.map_comp, Z.naturality]

/-- The same equality, on objects. -/
theorem hoCat_map_app_obj {k l : SegalGamma} (f : k ⟶ l) (T : hoCat (A.obj k)) :
    (hoCat.map (Z.app l)).obj ((hoCat.map (A.map f)).obj T) =
      (hoCat.map (A'.map f)).obj ((hoCat.map (Z.app k)).obj T) :=
  Functor.congr_obj (hoCat_map_comp_app Z f) T

/-- The functor to pairs given by the two Segal morphisms is an equivalence when the homotopy
categories form a diagram with invertible Segal functors. -/
theorem isEquivalence_segalPair_of_segalDiagram
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hP : SegalDiagram (hoDiagram A)) :
    ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))).IsEquivalence :=
  hP.isEquivalence_pair

/-- The functor to pairs given by the two Segal morphisms of a symmetric monoidal Segal space is
an equivalence. -/
theorem isEquivalence_segalPair {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hA : IsSymmetricMonoidal A) :
    ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))).IsEquivalence :=
  isEquivalence_segalPair_of_segalDiagram fun m => hA.isEquivalence_hoSegalFunctor m

end HigherCat.Bridge

namespace HigherCat

open Bridge

/-- A natural transformation out of a `Γ`-object whose homotopy categories have invertible Segal
functors is braided monoidal at `⟨1⟩`, for any two induced structures, in any number of
directions. -/
theorem InducedComparisons.nonempty_braided_map_of_segalDiagram {n : ℕ}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    [m : MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [s : SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) (hP : SegalDiagram (hoDiagram A))
    [m' : MonoidalCategory (hoCat (A'.obj (1 : ℕ)))]
    [s' : SymmetricCategory (hoCat (A'.obj (1 : ℕ)))] (h' : Nonempty (InducedComparisons A'))
    (Z : A ⟶ A') : Nonempty (hoCat.map (Z.app (1 : ℕ))).Braided := by
  obtain ⟨⟨-, τ, ε, hα, hβ, hu⟩⟩ := h
  obtain ⟨⟨-, τ', ε', hα', hβ', hu'⟩⟩ := h'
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
  refine Functor.nonempty_braided_of_tensorator Φ μ η hμ ?_ ?_ ?_
  · intro X Y Z'
    obtain ⟨T, ⟨e⟩⟩ := (hP 3).essSurj.mem_essImage ![X, Y, Z']
    refine Functor.tensorator_assoc_of_iso Φ μ hμ (Pi.isoApp e 0).symm (Pi.isoApp e 1).symm
      (Pi.isoApp e 2).symm ?_
    refine Functor.tensorator_assoc_of_comparison Φ μ hμ _ _ _ _ _ _ _ _ (K _ _ _ _ T)
      (K _ _ _ _ T) (K _ _ _ _ T) (K _ _ _ _ T) (hα T) ?_
    exact assoc_of_eq (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T)
      (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T)
      (hoCat_map_app_obj Z _ T) _ _ _ _ (hα' ((hoCat.map (Z.app (3 : ℕ))).obj T))
  · intro X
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
      exact key
  · intro X Y
    let T := P.objPreimage (X, Y)
    let e : P.obj T ≅ (X, Y) := P.objObjPreimageIso (X, Y)
    refine Functor.tensorator_braiding_of_iso Φ μ hμ ((CategoryTheory.Prod.fst _ _).mapIso e).symm
      ((CategoryTheory.Prod.snd _ _).mapIso e).symm ?_
    refine Functor.tensorator_braiding_of_comparison Φ μ (τ.hom.app T) _ (η₂.hom.app T) _ (hν T)
      (K _ _ _ _ T) (hβ T) ?_
    exact braiding_of_eq (hoCat_map_app_obj Z _ T) (hoCat_map_app_obj Z _ T)
      (hoCat_map_app_obj Z _ T) _ _ (hβ' ((hoCat.map (Z.app (2 : ℕ))).obj T))

/-- A natural transformation out of a symmetric monoidal Segal space is braided monoidal on
homotopy categories at `⟨1⟩`, for any two induced structures. -/
theorem InducedComparisons.nonempty_braided_map
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    [m : MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [s : SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) (hA : IsSymmetricMonoidal A)
    [m' : MonoidalCategory (hoCat (A'.obj (1 : ℕ)))]
    [s' : SymmetricCategory (hoCat (A'.obj (1 : ℕ)))] (h' : Nonempty (InducedComparisons A')) (Z : A ⟶ A') :
    Nonempty (hoCat.map (Z.app (1 : ℕ))).Braided :=
  InducedComparisons.nonempty_braided_map_of_segalDiagram h
    (fun k => hA.isEquivalence_hoSegalFunctor k) h' Z

end HigherCat
