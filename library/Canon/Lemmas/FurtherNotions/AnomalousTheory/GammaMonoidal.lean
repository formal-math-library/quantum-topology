/-
Symmetric monoidal functors out of the homotopy category of a functor from Segal's category.
-/
import Canon.Lemmas.Checks.StateSpaceProduct.Readings
import Canon.Lemmas.HigherCat.HoMonoidalBraided

/-!
# Symmetric monoidal functors out of a `Γ`-object

Let `E` be a functor from Segal's category `Γ` to simplicial spaces, for example one of bordisms,
and `V` a functor from the homotopy category of `E⟨1⟩` to a symmetric monoidal category.  An object
over `⟨2⟩` has two parts and a sum, its fold, so `V` is symmetric monoidal when it turns these sums
into tensor products, naturally and compatibly with the associators, the symmetries and the units.
No tensor product on the homotopy category of `E⟨1⟩` is needed.

* `Supplements.GammaMonoidal V`: a symmetric monoidal structure on `V`.
* `Supplements.GammaMonoidal.ofInducedComparisons`: that of the identity for a symmetric monoidal `E`.
* `Supplements.GammaMonoidal.precomp`: that of a composite with a map of functors from `Γ`.
* `Supplements.GammaMonoidal.comp`: that of a composite with a braided functor.
-/

universe v

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open Checks.StateSpaceProduct

namespace Supplements

variable {E E' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 1}
  {C : Type*} [Category* C] [MonoidalCategory C]

/-- The comparison `τ` of the product of the values at the two parts of an object over `⟨2⟩` with
the value at its fold, along a morphism `f` to `⟨2⟩`. -/
noncomputable def comparisonAt {V : hoCat (E.obj (1 : ℕ)) ⥤ C}
    (τ : (hoCat.map (E.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
          (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor C ≅
        hoCat.map (E.map (SegalGamma.ofFun ![1, 1])) ⋙ V)
    {m : SegalGamma} (f : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (E.obj m)) :
    V.obj ((hoCat.map (E.map a)).obj T) ⊗ V.obj ((hoCat.map (E.map b)).obj T) ≅
      V.obj ((hoCat.map (E.map c)).obj T) :=
  (V.mapIso (hoGammaCompIso E f _ ha T) ⊗ᵢ V.mapIso (hoGammaCompIso E f _ hb T)) ≪≫
    τ.app ((hoCat.map (E.map f)).obj T) ≪≫ V.mapIso (hoGammaCompIso E f _ hc T).symm

variable [SymmetricCategory C]

/-- A symmetric monoidal structure on a functor `V` out of the homotopy category of `E⟨1⟩`, for a
functor `E` out of `Γ`: natural isomorphisms from the tensor product of the values at the two parts
of an object over `⟨2⟩` to the value at its fold and from the unit to the value at an object that
comes from `⟨0⟩`, compatible with the associator over `⟨3⟩`, the braiding and the left unitor. -/
structure GammaMonoidal (V : hoCat (E.obj (1 : ℕ)) ⥤ C) where
  /-- The tensor product of the values at the two parts is the value at the fold. -/
  tensorIso : (hoCat.map (E.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
      (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor C ≅
    hoCat.map (E.map (SegalGamma.ofFun ![1, 1])) ⋙ V
  /-- The unit is the value at an object that comes from `⟨0⟩`. -/
  unitIso : (Functor.const (hoCat (E.obj (0 : ℕ)))).obj (𝟙_ C) ≅
    hoCat.map (E.map (SegalGamma.unitHom (1 : ℕ))) ⋙ V
  /-- The associator compares the two ways to fold an object over `⟨3⟩`. -/
  associator_eq : ∀ T : hoCat (E.obj (3 : ℕ)),
    (α_ (V.obj ((hoCat.map (E.map (SegalGamma.segalMorphism 3 0))).obj T))
          (V.obj ((hoCat.map (E.map (SegalGamma.segalMorphism 3 1))).obj T))
          (V.obj ((hoCat.map (E.map (SegalGamma.segalMorphism 3 2))).obj T))).hom ≫
        (V.obj ((hoCat.map (E.map (SegalGamma.segalMorphism 3 0))).obj T) ◁
          (comparisonAt tensorIso (SegalGamma.ofFun ![0, 1, 2])
            (a := SegalGamma.segalMorphism 3 1) (b := SegalGamma.segalMorphism 3 2)
            (c := SegalGamma.ofFun ![0, 1, 1]) (SegalGamma.hom_ext (by decide))
            (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom) ≫
        (comparisonAt tensorIso (SegalGamma.ofFun ![1, 2, 2])
          (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.ofFun ![0, 1, 1])
          (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom =
      ((comparisonAt tensorIso (SegalGamma.ofFun ![1, 2, 0])
          (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.segalMorphism 3 1)
          (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom ▷
          V.obj ((hoCat.map (E.map (SegalGamma.segalMorphism 3 2))).obj T)) ≫
        (comparisonAt tensorIso (SegalGamma.ofFun ![1, 1, 2])
          (a := SegalGamma.ofFun ![1, 1, 0]) (b := SegalGamma.segalMorphism 3 2)
          (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom
  /-- The braiding comes from the exchange of the two elements of `⟨2⟩`. -/
  braiding_eq : ∀ T : hoCat (E.obj (2 : ℕ)),
    (β_ (V.obj ((hoCat.map (E.map (SegalGamma.segalMorphism 2 0))).obj T))
          (V.obj ((hoCat.map (E.map (SegalGamma.segalMorphism 2 1))).obj T))).hom ≫
        (comparisonAt tensorIso (SegalGamma.ofFun ![2, 1])
          (a := SegalGamma.segalMorphism 2 1) (b := SegalGamma.segalMorphism 2 0)
          (c := SegalGamma.ofFun ![1, 1]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom =
      tensorIso.hom.app T
  /-- The left unitor comes from the inclusion of the second element in `⟨2⟩`. -/
  leftUnitor_eq : ∀ X : hoCat (E.obj (1 : ℕ)),
    (λ_ (V.obj X)).hom =
      ((unitIso.hom.app ((hoCat.map (E.map (SegalGamma.ofFun (m' := 0) ![0]))).obj X) ≫
            V.map (hoGammaCompIso E (SegalGamma.ofFun (m' := 0) ![0]) (SegalGamma.unitHom (1 : ℕ))
              rfl X).inv) ⊗ₘ V.map (hoGammaIdIso E X).inv) ≫
        (comparisonAt tensorIso (SegalGamma.ofFun ![2])
          (a := SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ)) (b := 𝟙 _)
          (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) X).hom ≫
        V.map (hoGammaIdIso E X).hom

namespace GammaMonoidal

variable {V : hoCat (E'.obj (1 : ℕ)) ⥤ C}

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A map of `Γ`-objects acts on homotopy categories naturally. -/
theorem hoCat_map_comp_app' (Φ : E ⟶ E') (V : hoCat (E'.obj (1 : ℕ)) ⥤ C) {k : SegalGamma}
    (f : k ⟶ (1 : ℕ)) :
    hoCat.map (E.map f) ⋙ hoCat.map (Φ.app (1 : ℕ)) ⋙ V =
      hoCat.map (Φ.app k) ⋙ hoCat.map (E'.map f) ⋙ V := by
  rw [← Functor.assoc, hoCat_map_comp_app, Functor.assoc]

omit [SymmetricCategory C] in
/-- The comparison of a pulled back functor along a morphism to `⟨2⟩`. -/
theorem comparisonAt_tensorNatIsoOfEq (Φ : E ⟶ E')
    (τ : (hoCat.map (E'.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
          (hoCat.map (E'.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor C ≅
        hoCat.map (E'.map (SegalGamma.ofFun ![1, 1])) ⋙ V)
    {m : SegalGamma} (f : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (E.obj m)) :
    (comparisonAt (V := hoCat.map (Φ.app (1 : ℕ)) ⋙ V)
      (tensorNatIsoOfEq (hoCat_map_comp_app' Φ V _) (hoCat_map_comp_app' Φ V _)
        (hoCat_map_comp_app' Φ V _) (Functor.isoWhiskerLeft (hoCat.map (Φ.app (2 : ℕ))) τ))
      f ha hb hc T).hom =
    (eqToHom (congrArg V.obj (hoCat_map_app_obj Φ a T)) ⊗ₘ
      eqToHom (congrArg V.obj (hoCat_map_app_obj Φ b T))) ≫
        (comparisonAt τ f ha hb hc ((hoCat.map (Φ.app m)).obj T)).hom ≫
          eqToHom (congrArg V.obj (hoCat_map_app_obj Φ c T)).symm := by
  simp only [comparisonAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom,
    eqToIso.hom, Iso.app_hom, Iso.symm_hom, eqToIso.inv, Category.assoc, eqToHom_map,
    eqToHom_trans, tensorHom_comp_tensorHom_assoc, tensorNatIsoOfEq, NatIso.ofComponents_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  exact tensor_app_of_eq τ (hoCat_map_app_obj Φ f T) _ _ _ _ _ _

/-- Comparisons pulled back along a map of `Γ`-objects. -/
noncomputable def precomp (h : GammaMonoidal V) (Φ : E ⟶ E') :
    GammaMonoidal (hoCat.map (Φ.app (1 : ℕ)) ⋙ V) where
  tensorIso := tensorNatIsoOfEq (hoCat_map_comp_app' Φ V _) (hoCat_map_comp_app' Φ V _)
    (hoCat_map_comp_app' Φ V _) (Functor.isoWhiskerLeft (hoCat.map (Φ.app (2 : ℕ))) h.tensorIso)
  unitIso := Functor.isoWhiskerLeft (hoCat.map (Φ.app (0 : ℕ))) h.unitIso ≪≫
    eqToIso (hoCat_map_comp_app' Φ V _).symm
  associator_eq T := by
    rw [comparisonAt_tensorNatIsoOfEq, comparisonAt_tensorNatIsoOfEq,
      comparisonAt_tensorNatIsoOfEq, comparisonAt_tensorNatIsoOfEq]
    exact assoc_of_eq (congrArg V.obj (hoCat_map_app_obj Φ _ T))
      (congrArg V.obj (hoCat_map_app_obj Φ _ T)) (congrArg V.obj (hoCat_map_app_obj Φ _ T))
      (congrArg V.obj (hoCat_map_app_obj Φ _ T)) (congrArg V.obj (hoCat_map_app_obj Φ _ T))
      (congrArg V.obj (hoCat_map_app_obj Φ _ T)) _ _ _ _
      (h.associator_eq ((hoCat.map (Φ.app (3 : ℕ))).obj T))
  braiding_eq T := by
    rw [comparisonAt_tensorNatIsoOfEq]
    exact braiding_of_eq (congrArg V.obj (hoCat_map_app_obj Φ _ T))
      (congrArg V.obj (hoCat_map_app_obj Φ _ T)) (congrArg V.obj (hoCat_map_app_obj Φ _ T)) _ _
      (h.braiding_eq ((hoCat.map (Φ.app (2 : ℕ))).obj T))
  leftUnitor_eq X := by
    rw [comparisonAt_tensorNatIsoOfEq]
    let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
    have key := leftUnitor_expr_of_eq (rfl : V.obj ((hoCat.map (Φ.app (1 : ℕ))).obj X) = _)
        (congrArg V.obj (hoCat_map_app_obj Φ (f₀ ≫ SegalGamma.unitHom (1 : ℕ)) X))
        (congrArg V.obj (hoCat_map_app_obj Φ (𝟙 _) X))
        (congrArg V.obj (hoCat_map_app_obj Φ (𝟙 _) X)) _ _ _ _
        (h.leftUnitor_eq ((hoCat.map (Φ.app (1 : ℕ))).obj X))
    simp only [hoGammaIdIso, hoGammaCompIso, eqToIso.inv, eqToIso.hom, eqToHom_map, eqToHom_trans,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
      eqToHom_app, Category.assoc] at key ⊢
    refine key.trans (congrArg (fun z => (z ⊗ₘ _) ≫ _) ?_)
    exact const_app_of_eq h.unitIso (hoCat_map_app_obj Φ f₀ X).symm _ _

section Postcompose

variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
  {W : hoCat (E.obj (1 : ℕ)) ⥤ C} (U : C ⥤ D) [U.Braided]

open Functor.LaxMonoidal Functor.Monoidal

/-- The comparison followed by a monoidal functor. -/
noncomputable def tensorIsoComp
    (τ : (hoCat.map (E.map (SegalGamma.segalMorphism 2 0)) ⋙ W).prod'
          (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)) ⋙ W) ⋙ tensor C ≅
        hoCat.map (E.map (SegalGamma.ofFun ![1, 1])) ⋙ W) :
    (hoCat.map (E.map (SegalGamma.segalMorphism 2 0)) ⋙ W ⋙ U).prod'
          (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)) ⋙ W ⋙ U) ⋙ tensor D ≅
        hoCat.map (E.map (SegalGamma.ofFun ![1, 1])) ⋙ W ⋙ U :=
  NatIso.ofComponents (fun T => μIso U _ _ ≪≫ U.mapIso (τ.app T)) fun {T T'} φ => by
    have h := τ.hom.naturality φ
    simp only [Functor.comp_map, Functor.prod'_map, tensor_map] at h
    simp only [Functor.comp_map, Functor.prod'_map, tensor_map, Iso.trans_hom, μIso_hom,
      Functor.mapIso_hom, Iso.app_hom, Category.assoc]
    rw [← Functor.map_comp, ← h, Functor.map_comp, ← μ_natural_assoc]
    rfl

/-- The comparison of a composite with a monoidal functor along a morphism to `⟨2⟩`. -/
theorem comparisonAt_tensorIsoComp (τ) {m : SegalGamma} (f : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (E.obj m)) :
    (comparisonAt (V := W ⋙ U) (tensorIsoComp U τ) f ha hb hc T).hom =
      μ U _ _ ≫ U.map (comparisonAt τ f ha hb hc T).hom := by
  simp [comparisonAt, tensorIsoComp, μ_natural_assoc]

omit [SymmetricCategory C] [SymmetricCategory D] in
/-- An expression of the associator goes to one under a monoidal functor. -/
theorem assoc_map (U : C ⥤ D) [U.Monoidal] {X₁ X₂ X₃ X₁₂ X₂₃ X₁₂₃ : C} (s₁₂ : X₁ ⊗ X₂ ⟶ X₁₂)
    (s₁₂₃ : X₁₂ ⊗ X₃ ⟶ X₁₂₃) (s₂₃ : X₂ ⊗ X₃ ⟶ X₂₃) (s₁₂₃' : X₁ ⊗ X₂₃ ⟶ X₁₂₃)
    (h : (α_ X₁ X₂ X₃).hom ≫ X₁ ◁ s₂₃ ≫ s₁₂₃' = s₁₂ ▷ X₃ ≫ s₁₂₃) :
    (α_ (U.obj X₁) (U.obj X₂) (U.obj X₃)).hom ≫ U.obj X₁ ◁ (μ U _ _ ≫ U.map s₂₃) ≫
        μ U _ _ ≫ U.map s₁₂₃' =
      (μ U _ _ ≫ U.map s₁₂) ▷ U.obj X₃ ≫ μ U _ _ ≫ U.map s₁₂₃ := by
  have h' := congrArg U.map h
  simp only [Functor.map_comp] at h'
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [μ_natural_right_assoc, μ_natural_left_assoc, ← h', associativity_assoc]

/-- An expression of the braiding goes to one under a braided functor. -/
theorem braiding_map {X₁ X₂ X : C} (s : X₁ ⊗ X₂ ⟶ X) (s' : X₂ ⊗ X₁ ⟶ X)
    (h : (β_ X₁ X₂).hom ≫ s' = s) :
    (β_ (U.obj X₁) (U.obj X₂)).hom ≫ μ U _ _ ≫ U.map s' = μ U _ _ ≫ U.map s := by
  rw [← h, Functor.map_comp, ← Functor.LaxBraided.braided_assoc]

omit [SymmetricCategory C] [SymmetricCategory D] in
/-- An expression of the left unitor goes to one under a monoidal functor. -/
theorem leftUnitor_map (U : C ⥤ D) [U.Monoidal] {X Z W V : C} (z : 𝟙_ C ⟶ Z) (i : X ⟶ W)
    (s : Z ⊗ W ⟶ V) (j : V ⟶ X) (h : (λ_ X).hom = (z ⊗ₘ i) ≫ s ≫ j) :
    (λ_ (U.obj X)).hom = ((ε U ≫ U.map z) ⊗ₘ U.map i) ≫ (μ U _ _ ≫ U.map s) ≫ U.map j := by
  rw [left_unitality, h]
  simp only [Functor.map_comp, Category.assoc]
  rw [← μ_natural_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- Comparisons followed by a braided functor. -/
noncomputable def comp (h : GammaMonoidal W) : GammaMonoidal (W ⋙ U) where
  tensorIso := tensorIsoComp U h.tensorIso
  unitIso := NatIso.ofComponents (F := (Functor.const _).obj (𝟙_ D))
    (G := (Functor.const (hoCat (E.obj (0 : ℕ)))).obj (𝟙_ C) ⋙ U) (fun _ => εIso U) (by simp) ≪≫
    Functor.isoWhiskerRight h.unitIso U
  associator_eq T := by
    simp only [comparisonAt_tensorIsoComp]
    exact assoc_map U _ _ _ _ (h.associator_eq T)
  braiding_eq T := by
    simp only [comparisonAt_tensorIsoComp]
    exact braiding_map U _ _ (h.braiding_eq T)
  leftUnitor_eq X := by
    simp only [comparisonAt_tensorIsoComp]
    refine (leftUnitor_map U _ _ _ _ (h.leftUnitor_eq X)).trans ?_
    simp

end Postcompose

/-- The comparisons of a symmetric monoidal structure read off a `Γ`-object. -/
noncomputable def ofInducedComparisons [MonoidalCategory (hoCat (E.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (E.obj (1 : ℕ)))] (h : InducedComparisons E) :
    GammaMonoidal (𝟭 (hoCat (E.obj (1 : ℕ)))) where
  tensorIso := h.tensorIso
  unitIso := h.unitIso
  associator_eq := h.associator_eq
  braiding_eq := h.braiding_eq
  leftUnitor_eq := h.leftUnitor_eq

end GammaMonoidal

end Supplements
