/-
Symmetric monoidal functors from symmetric monoidal Segal spaces and braided functors.
-/
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.FurtherNotions.HoTensorStructure

/-!
# Tensor structures and braided functors

When the homotopy category of a symmetric monoidal Segal space is given the symmetric monoidal
structure that the space induces, the tensor structures of a functor out of it are the structures of
a braided functor.

## Main results

* `FurtherNotions.HoTensorStructure.nonempty_inducedComparisons_iff`: a symmetric monoidal structure on
  the homotopy category is induced when the identity has a tensor structure.
* `FurtherNotions.HoTensorStructure.exists_braided_of_id`: a tensor structure for such a structure.
* `FurtherNotions.HoTensorStructure.ofBraided`: a braided functor has a tensor structure.
* `FurtherNotions.HoTensorStructure.bijective_ofBraided`: every tensor structure is that of exactly one
  structure of a braided functor.
* `FurtherNotions.HoTensorStructure.eq_of_tensorIso_eq`: the tensor products determine the unit.
-/

universe w v u

open CategoryTheory MonoidalCategory HigherCat

noncomputable section

namespace FurtherNotions.HoTensorStructure

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  {C : Type v} [Category.{w} C] [MonoidalCategory C] (I : InducedComparisons A)
  (V : hoCat (A.obj (1 : ℕ)) ⥤ C)

/-- The tensor products of the values of a monoidal functor. -/
def braidedTensorIso [V.Monoidal] : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor C ≅
    hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) ⋙ V :=
  Functor.isoWhiskerLeft ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))) (Functor.Monoidal.μNatIso V) ≪≫
    Functor.isoWhiskerRight I.tensorIso V

variable {V}

/-- Tensor products along a morphism from `⟨m⟩` to `⟨2⟩`. -/
theorem tensorIsoAt_braided [V.Monoidal] {m : SegalGamma} (f : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj m)) :
    (tensorIsoAt A (braidedTensorIso I V) f ha hb hc T).hom =
      Functor.LaxMonoidal.μ V _ _ ≫
        V.map (HigherCat.tensorIsoAt A I.tensorIso f ha hb hc T).hom := by
  simp only [tensorIsoAt, HigherCat.tensorIsoAt, Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom,
    V.map_comp]
  rw [← Functor.LaxMonoidal.μ_natural_assoc]
  simp [braidedTensorIso]

variable [SymmetricCategory C]

variable (V) in
/-- A braided functor has a tensor structure. -/
def ofBraided [V.Braided] : HoTensorStructure A V where
  tensorIso := braidedTensorIso I V
  unitIso := NatIso.ofComponents (fun T => Functor.Monoidal.εIso V ≪≫ V.mapIso (I.unitIso.app T))
    fun {T T'} f => by
      have h := (I.unitIso.hom.naturality f).symm.trans (Category.id_comp _)
      refine (Category.id_comp _).trans ?_
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.comp_map, Category.assoc,
        ← V.map_comp]
      exact congrArg (fun t => (Functor.Monoidal.εIso V).hom ≫ V.map t) h.symm
  associativity T := by
    simp only [tensorIsoAt_braided]
    exact Functor.comparison_assoc_of_tensorator V (fun X Y => Functor.Monoidal.μIso V X Y)
      (fun f g => Functor.LaxMonoidal.μ_natural V f g) _ _ _ _
      (Functor.LaxMonoidal.associativity V _ _ _) (I.associator_eq T)
  braiding T := by
    rw [tensorIsoAt_braided]
    refine (Functor.comparison_braiding_of_tensorator V (fun X Y => Functor.Monoidal.μIso V X Y) _ _
      (Functor.LaxBraided.braided _ _) (I.braiding_eq T)).trans ?_
    simp [braidedTensorIso]
  unitality X := by
    rw [tensorIsoAt_braided]
    refine (Functor.comparison_leftUnitor_of_tensorator V (fun X Y => Functor.Monoidal.μIso V X Y)
      (Functor.Monoidal.εIso V) (fun f g => Functor.LaxMonoidal.μ_natural V f g) _ _ _ _
      (Functor.LaxMonoidal.left_unitality V X) (I.leftUnitor_eq X)).trans ?_
    simp

omit [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] in
/-- Two tensor structures are equal when their comparisons are. -/
theorem eq_of_app_eq {S S' : HoTensorStructure A V}
    (h : ∀ T, S.tensorIso.hom.app T = S'.tensorIso.hom.app T)
    (h' : ∀ p, S.unitIso.hom.app p = S'.unitIso.hom.app p) : S = S' := by
  obtain ⟨τ, ε, _, _, _⟩ := S
  obtain ⟨τ', ε', _, _, _⟩ := S'
  obtain rfl : τ = τ' := Iso.ext (NatTrans.ext (funext h))
  obtain rfl : ε = ε' := Iso.ext (NatTrans.ext (funext h'))
  rfl

/-- The comparisons of an induced structure make the identity a symmetric monoidal functor. -/
def ofInducedComparisons : HoTensorStructure A (𝟭 (hoCat (A.obj (1 : ℕ)))) where
  tensorIso := I.tensorIso
  unitIso := I.unitIso
  associativity := I.associator_eq
  braiding := I.braiding_eq
  unitality := I.leftUnitor_eq

/-- A symmetric monoidal structure is induced by `A` exactly when `A` is a symmetric monoidal Segal
space and the identity is a symmetric monoidal functor. -/
theorem nonempty_inducedComparisons_iff : Nonempty (InducedComparisons A) ↔
    IsSymmetricMonoidal A ∧ Nonempty (HoTensorStructure A (𝟭 (hoCat (A.obj (1 : ℕ))))) :=
  ⟨fun ⟨I⟩ => ⟨I.isSymmetricMonoidal, ⟨ofInducedComparisons I⟩⟩, fun ⟨hA, ⟨J⟩⟩ =>
    ⟨⟨hA, J.tensorIso, J.unitIso, J.associativity, J.braiding, J.unitality⟩⟩⟩

/-- A functor with a tensor structure is braided for every symmetric monoidal structure on the
homotopy category for which the identity has one. -/
theorem exists_braided_of_id (hP : SegalDiagram (hoDiagram A))
    (I : HoTensorStructure A (𝟭 (hoCat (A.obj (1 : ℕ))))) (S : HoTensorStructure A V) :
    ∃ _ : V.Braided, (∀ T, Functor.LaxMonoidal.μ V _ _ ≫ V.map (I.tensorIso.hom.app T) =
        S.tensorIso.hom.app T) ∧
      ∀ p, Functor.LaxMonoidal.ε V ≫ V.map (I.unitIso.hom.app p) = S.unitIso.hom.app p := by
  obtain ⟨τ, ε, hα, hβ, hu⟩ := I
  change (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙ tensor _ ≅
    hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) at τ
  change (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ _) ≅
    hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ))) at ε
  have := Bridge.isEquivalence_segalPair_of_segalDiagram hP
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  let W := (Functor.whiskeringLeft _ _ C).obj P
  let θ : P ⋙ (V.prod V ⋙ tensor C) ≅ P ⋙ (tensor _ ⋙ V) :=
    S.tensorIso ≪≫ Functor.isoWhiskerRight τ.symm V
  let ν : V.prod V ⋙ tensor C ≅ tensor _ ⋙ V := W.preimageIso θ
  have hν : ∀ T : hoCat (A.obj (2 : ℕ)),
      ν.hom.app (P.obj T) ≫ V.map (τ.hom.app T) = S.tensorIso.hom.app T := fun T => by
    rw [show ν.hom.app (P.obj T) = θ.hom.app T from
      congrArg (fun t => NatTrans.app t T) (W.map_preimage θ.hom)]
    simp [θ, ← V.map_comp]
  let μ : ∀ X Y, V.obj X ⊗ V.obj Y ≅ V.obj (X ⊗ Y) := fun X Y => ν.app (X, Y)
  have hμ : ∀ {X X' Y Y' : hoCat (A.obj (1 : ℕ))} (f : X ⟶ X') (g : Y ⟶ Y'),
      (V.map f ⊗ₘ V.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ V.map (f ⊗ₘ g) := fun f g =>
    ν.hom.naturality (Prod.mkHom f g)
  have K : ∀ {k : SegalGamma} (f : k ⟶ (2 : ℕ)) {a b c : k ⟶ (1 : ℕ)}
      (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
      (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj k)),
      (μ _ _).hom ≫ V.map (HigherCat.tensorIsoAt A τ f ha hb hc T).hom =
        (tensorIsoAt A S.tensorIso f ha hb hc T).hom := by
    intro k f a b c ha hb hc T
    simp only [tensorIsoAt, HigherCat.tensorIsoAt, Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom,
      V.map_comp]
    rw [← Category.assoc (μ _ _).hom, ← hμ, Category.assoc, ← Category.assoc (μ _ _).hom]
    exact congrArg (fun t => (V.map (hoGammaCompIso A f _ ha T).hom ⊗ₘ
      V.map (hoGammaCompIso A f _ hb T).hom) ≫ t ≫ V.map (hoGammaCompIso A f _ hc T).symm.hom)
      (hν ((hoCat.map (A.map f)).obj T))
  let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
  let p₀ := (hoCat.map (A.map f₀)).obj (𝟙_ (hoCat (A.obj (1 : ℕ))))
  let η : 𝟙_ C ≅ V.obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) :=
    S.unitIso.app p₀ ≪≫ V.mapIso (ε.app p₀).symm
  have hη : ∀ q : hoCat (A.obj (0 : ℕ)),
      η.hom ≫ V.map (ε.hom.app q) = S.unitIso.hom.app q := by
    intro q
    let u : p₀ ⟶ q := (hP.zeroIso p₀ q).hom
    have e₁ := (ε.hom.naturality u).symm.trans (Category.id_comp _)
    have e₂ := (S.unitIso.hom.naturality u).symm.trans (Category.id_comp _)
    simp only [η, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
      Category.assoc, ← V.map_comp]
    rw [← e₁, Iso.inv_hom_id_app_assoc]
    exact e₂
  have ha : ∀ X Y Z : hoCat (A.obj (1 : ℕ)),
      (μ X Y).hom ▷ V.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ V.map (α_ X Y Z).hom =
        (α_ _ _ _).hom ≫ V.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom := by
    intro X Y Z
    obtain ⟨T, ⟨e⟩⟩ := (hP 3).essSurj.mem_essImage ![X, Y, Z]
    refine Functor.tensorator_assoc_of_iso V μ hμ (Pi.isoApp e 0).symm (Pi.isoApp e 1).symm
      (Pi.isoApp e 2).symm ?_
    exact Functor.tensorator_assoc_of_comparison V μ hμ _ _ _ _ _ _ _ _ (K _ _ _ _ T)
      (K _ _ _ _ T) (K _ _ _ _ T) (K _ _ _ _ T) (hα T) (S.associativity T)
  have hl : ∀ X, (λ_ (V.obj X)).hom = η.hom ▷ V.obj X ≫ (μ (𝟙_ _) X).hom ≫ V.map (λ_ X).hom := by
    intro X
    refine Functor.tensorator_leftUnitor_of_comparison V μ η hμ _ _ _ _ _ _ ?_ (K _ _ _ _ X)
      (hu X) (S.unitality X)
    rw [V.map_comp, ← Category.assoc, hη]
    rfl
  have hb : ∀ X Y, (μ X Y).hom ≫ V.map (β_ X Y).hom = (β_ _ _).hom ≫ (μ Y X).hom := by
    intro X Y
    let T := P.objPreimage (X, Y)
    let e : P.obj T ≅ (X, Y) := P.objObjPreimageIso (X, Y)
    refine Functor.tensorator_braiding_of_iso V μ hμ ((CategoryTheory.Prod.fst _ _).mapIso e).symm
      ((CategoryTheory.Prod.snd _ _).mapIso e).symm ?_
    exact Functor.tensorator_braiding_of_comparison V μ (τ.hom.app T) _
      (S.tensorIso.hom.app T) _ (hν T) (K _ _ _ _ T) (hβ T) (S.braiding T)
  let M : V.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := η
      μIso := μ
      μIso_hom_natural_left := fun f X' => Functor.tensorator_natural_left V μ hμ f X'
      μIso_hom_natural_right := fun X' f => Functor.tensorator_natural_right V μ hμ X' f
      associativity := ha
      left_unitality := hl
      right_unitality := Functor.tensorator_rightUnitor V μ η hl hb }
  exact ⟨{ braided := hb }, hν, hη⟩

/-- Every tensor structure is that of a braided functor. -/
theorem exists_ofBraided_eq (hP : SegalDiagram (hoDiagram A)) (S : HoTensorStructure A V) :
    ∃ _ : V.Braided, ofBraided I V = S :=
  (exists_braided_of_id hP (ofInducedComparisons I) S).imp fun _ h => eq_of_app_eq h.1 h.2

omit [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] in
/-- Two tensor structures with the same tensor products have the same unit. -/
theorem eq_of_tensorIso_eq {S S' : HoTensorStructure A V} (h : S.tensorIso = S'.tensorIso) :
    S = S' := by
  refine eq_of_app_eq (fun T => by rw [h]) fun p => ?_
  have h₁ := (S.unitality ((hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj p)).symm.trans
    (S'.unitality ((hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj p))
  rw [h, cancel_mono, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, cancel_mono]
    at h₁
  have hq : (hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj
      ((hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj p) = p := by
    change (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ))) ⋙
      hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj p = p
    rw [← hoCat.map_comp, ← A.map_comp, SegalGamma.hom_ext (f := SegalGamma.unitHom (1 : ℕ) ≫
      SegalGamma.ofFun (m' := 0) ![0]) (g := 𝟙 _) (by decide), A.map_id, hoCat.map_id]
    rfl
  have h₂ {X Y Z : C} (e : Z ≅ 𝟙_ C) {f g : X ⟶ Y} (h : f ▷ Z = g ▷ Z) : f = g := by
    refine (whiskerRight_iff f g).1 ?_
    rw [← cancel_epi (X ◁ e.hom), whisker_exchange, whisker_exchange, h]
  have h₃ := h₂ (S.unitIso.app p).symm h₁
  rw [cancel_mono, hq] at h₃
  exact h₃

omit [SymmetricCategory C] in
/-- A monoidal structure is determined by its tensor products and its unit. -/
theorem monoidal_ext {D : Type*} [Category* D] [MonoidalCategory D] {F : D ⥤ C}
    {S S' : F.Monoidal} (h : ∀ X Y, S.μ X Y = S'.μ X Y) (h' : S.ε = S'.ε) : S = S' :=
  Functor.Monoidal.ext h' (funext fun X => funext (h X))
    ((Iso.inv_eq_inv (@Functor.Monoidal.εIso _ _ _ _ _ _ F S)
      (@Functor.Monoidal.εIso _ _ _ _ _ _ F S')).2 h')
    (funext fun X => funext fun Y => (Iso.inv_eq_inv (@Functor.Monoidal.μIso _ _ _ _ _ _ F S X Y)
      (@Functor.Monoidal.μIso _ _ _ _ _ _ F S' X Y)).2 (h X Y))

/-- The tensor structures of a functor are its braided structures. -/
theorem bijective_ofBraided (hP : SegalDiagram (hoDiagram A)) :
    Function.Bijective fun _ : V.Braided => ofBraided I V := by
  refine ⟨fun B B' h => ?_, fun S => exists_ofBraided_eq I hP S⟩
  have := Bridge.isEquivalence_segalPair_of_segalDiagram hP
  let W := (Functor.whiskeringLeft _ _ C).obj
    ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))))
  have hμ : (@Functor.Monoidal.μNatIso _ _ _ _ _ _ V B.toMonoidal).hom =
      (@Functor.Monoidal.μNatIso _ _ _ _ _ _ V B'.toMonoidal).hom :=
    W.map_injective (NatTrans.ext (funext fun T => (cancel_mono (V.map (I.tensorIso.hom.app T))).1
        (congrArg (fun S => S.tensorIso.hom.app T) h)))
  have hε : B.ε = B'.ε :=
    have p := (hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj (𝟙_ _)
    (cancel_mono (V.map (I.unitIso.hom.app p))).1 (congrArg (fun S => S.unitIso.hom.app p) h)
  have := monoidal_ext (fun X Y => congrArg (fun t => NatTrans.app t (X, Y)) hμ) hε
  cases B
  cases B'
  subst this
  rfl

end FurtherNotions.HoTensorStructure
