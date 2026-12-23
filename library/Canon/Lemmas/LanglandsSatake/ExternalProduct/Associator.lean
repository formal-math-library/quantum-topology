import Canon.LanglandsSatake.ExternalProduct
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Convolution.CarriedSections
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorPullback
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Generated
import Canon.Lemmas.LanglandsSatake.ExternalProduct.MapPairing
import Canon.Lemmas.LanglandsSatake.Fibre.TensorMiddleSwap
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackComposition

/-!
# The associator of external products

The inverse image of `M ⊠ (N ⊠ L)` along the associativity of products of spaces is `(M ⊠ N) ⊠ L`:
inverse images compose and commute with tensor products over the functions, which are associative.

## Main results

* `LanglandsSatake.tensorAssociator_sectionTensor`: `a ⊗ (b ⊗ c) ↦ (a ⊗ b) ⊗ c`.
* `LanglandsSatake.externalProductAssociator`: the associator, with
  `LanglandsSatake.isPairingAssociator_externalProductAssociator` and its naturality.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands
open scoped TensorProduct

open ClassicalLanglands.DerivedTensor (moduleGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k]

section Tensor

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (A B C : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The symmetry exchanges the factors of a tensor of sections. -/
theorem tensorSwap_sectionTensor {U : X.left.Opens} (a : DSections A U) (b : DSections B U) :
    (tensorSwap A B).val.app (op U) (sectionTensor A B U a b) = sectionTensor B A U b a :=
  SheafOfModules.eq_of_moduleGerm_eq fun x hx => by
    refine ((exists_tensorSwap A B).choose_spec U x hx _).trans ?_
    rw [← tensorStalkMap_germ A B hx a b, swapStalk_tmul, tensorStalkMap_germ]
    rfl

/-- The exchange of the last two of three factors on tensors of sections. -/
theorem tensorMiddleSwap_sectionTensor {U : X.left.Opens} (a : DSections A U) (b : DSections B U)
    (c : DSections C U) :
    (tensorMiddleSwap A B C).val.app (op U)
        (sectionTensor _ C U (sectionTensor A B U a b) c) =
      sectionTensor _ B U (sectionTensor A C U a c) b :=
  SheafOfModules.eq_of_moduleGerm_eq fun x hx => by
    refine ((exists_tensorMiddleSwap A B C).choose_spec U x hx _).trans ?_
    have key : ∀ (A B C : SheafOfModules.{u} (differentialOperatorSheaf X)) (a : DSections A U)
        (b : DSections B U) (c : DSections C U),
        moduleGerm (tensorOverFunctions (tensorOverFunctions A B) C).val U x hx
            (sectionTensor _ C U (sectionTensor A B U a b) c) =
          tensorTripleEquiv A B C x
            (((show StalkModule X A x from moduleGerm A.val U x hx a) ⊗ₜ
              (show StalkModule X B x from moduleGerm B.val U x hx b)) ⊗ₜ
                (show StalkModule X C x from moduleGerm C.val U x hx c)) := fun A B C a b c =>
      (tensorStalkMap_germ (tensorOverFunctions A B) C hx _ c).symm.trans
        (congrArg (fun w : DerivedTensor.stalkObj (tensorOverFunctions A B).val x =>
          tensorStalkMap (tensorOverFunctions A B) C x (w ⊗ₜ moduleGerm C.val U x hx c))
          (tensorStalkMap_germ A B hx a b).symm)
    rw [key, middleSwapStalk_tensorTripleEquiv, TensorProduct.rightComm_tmul]
    exact (key A C B a c b).symm

/-- A tensor product of isomorphisms. -/
def tensorIso {A A' B B' : SheafOfModules.{u} (differentialOperatorSheaf X)} (ρ : A ≅ A')
    (σ : B ≅ B') : tensorOverFunctions A B ≅ tensorOverFunctions A' B' :=
  ((tensorFunctor X).mapIso ρ).app B ≪≫ ((tensorFunctor X).obj A').mapIso σ

omit [CharZero k] [Smooth X.hom] in
/-- The tensor product of isomorphisms on tensors of sections. -/
theorem tensorIso_hom_sectionTensor {A A' B B' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (ρ : A ≅ A') (σ : B ≅ B') {U : X.left.Opens} (a : DSections A U) (b : DSections B U) :
    (tensorIso ρ σ).hom.val.app (op U) (sectionTensor A B U a b) =
      sectionTensor A' B' U (ρ.hom.val.app (op U) a) (σ.hom.val.app (op U) b) :=
  (congrArg (fun z => (((tensorFunctor X).obj A').mapIso σ).hom.val.app (op U) z)
    (tensorModules_map_sectionTensor ρ.hom (𝟙 B) a b)).trans
    (tensorModules_map_sectionTensor (𝟙 A') σ.hom _ b)

/-- The exchange of the factors of a tensor product. -/
def tensorSwapIso : tensorOverFunctions A B ≅ tensorOverFunctions B A :=
  asIso (tensorSwap A B)

/-- The exchange of the last two of three factors. -/
def tensorMiddleSwapIso :
    tensorOverFunctions (tensorOverFunctions A B) C ≅
      tensorOverFunctions (tensorOverFunctions A C) B :=
  asIso (tensorMiddleSwap A B C)

/-- `A ⊗ (B ⊗ C) ≅ (A ⊗ B) ⊗ C`. -/
def tensorAssociator :
    tensorOverFunctions A (tensorOverFunctions B C) ≅
      tensorOverFunctions (tensorOverFunctions A B) C :=
  tensorSwapIso A (tensorOverFunctions B C) ≪≫ tensorMiddleSwapIso B C A ≪≫
    tensorIso (tensorSwapIso B A) (Iso.refl C)

omit [CharZero k] [Smooth X.hom] in
/-- A composite of two isomorphisms on a section. -/
theorem trans_hom_app_eq {E E₁ E₂ : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : E ≅ E₁)
    (g : E₁ ≅ E₂) {U : X.left.Opens} {s : DSections E U} {s₁ : DSections E₁ U}
    {s₂ : DSections E₂ U} (e₁ : f.hom.val.app (op U) s = s₁) (e₂ : g.hom.val.app (op U) s₁ = s₂) :
    (f ≪≫ g).hom.val.app (op U) s = s₂ :=
  (congrArg (fun z => g.hom.val.app (op U) z) e₁).trans e₂

/-- The exchange of the factors on a tensor of sections. -/
theorem tensorSwapIso_sectionTensor {U : X.left.Opens} (a : DSections A U) (b : DSections B U) :
    (tensorSwapIso A B).hom.val.app (op U) (sectionTensor A B U a b) = sectionTensor B A U b a :=
  tensorSwap_sectionTensor A B a b

/-- **`a ⊗ (b ⊗ c) ↦ (a ⊗ b) ⊗ c`.** -/
theorem tensorAssociator_sectionTensor {U : X.left.Opens} (a : DSections A U) (b : DSections B U)
    (c : DSections C U) :
    (tensorAssociator A B C).hom.val.app (op U)
        (sectionTensor A _ U a (sectionTensor B C U b c)) =
      sectionTensor _ C U (sectionTensor A B U a b) c :=
  trans_hom_app_eq (tensorSwapIso A (tensorOverFunctions B C))
    (tensorMiddleSwapIso B C A ≪≫ tensorIso (tensorSwapIso B A) (Iso.refl C))
    (tensorSwapIso_sectionTensor A (tensorOverFunctions B C) a (sectionTensor B C U b c))
    (trans_hom_app_eq (tensorMiddleSwapIso B C A) (tensorIso (tensorSwapIso B A) (Iso.refl C))
      (tensorMiddleSwap_sectionTensor B C A b c a)
      ((tensorIso_hom_sectionTensor (tensorSwapIso B A) (Iso.refl C) _ c).trans
        (congrArg (fun z => sectionTensor _ C U z c) (tensorSwapIso_sectionTensor B A b a))))

end Tensor

section Carried

variable {X Y Z : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E' : SheafOfModules.{u} (differentialOperatorSheaf X)} {V : Y.left.Opens} {s : DSections E V}
  {V' : X.left.Opens} {s' : DSections E' V'}

omit [CharZero k] in
/-- A smaller section is carried where the section is. -/
theorem Carries.restrict {α : (modulePullback f).obj E ⟶ E'} (h : Carries f α s s')
    {V₀ : Y.left.Opens} (i : V₀ ≤ V) : Carries f α (restrictDSection E i s) s' := by
  have hV := h.choose
  refine ⟨((Opens.map f.left.base).map (homOfLE i)).le.trans hV, ?_⟩
  exact (congrArg (fun z => α.val.app (op (f.left ⁻¹ᵁ V₀)) z)
    (transferUnitOn_restrict f E le_rfl i s)).trans (h.app _ _)

omit [CharZero k] in
/-- The inverse of an isomorphism takes a carried section back. -/
theorem Carries.inv_app {e : (modulePullback f).obj E ≅ E'} (h : Carries f e.hom s s')
    {W : X.left.Opens} (hW : W ≤ f.left ⁻¹ᵁ V) (hW' : W ≤ V') :
    e.inv.val.app (op W) (restrictDSection E' hW' s') = transferUnitOn f E hW s :=
  (congrArg (fun z => e.inv.val.app (op W) z) (h.app hW hW').symm).trans
    (congrArg (fun a => a.val.app (op W) (transferUnitOn f E hW s)) e.hom_inv_id)

omit [CharZero k] in
/-- A comparison of inverse images followed by a map. -/
theorem Carries.comparison {g : Y ⟶ Z} {h : X ⟶ Z}
    {G : SheafOfModules.{u} (differentialOperatorSheaf Z)} {T : Z.left.Opens} {t : DSections G T}
    {γ : (modulePullback f).obj ((modulePullback g).obj G) ⟶ (modulePullback h).obj G}
    (hγ : Carries f γ (transferUnitOn g G le_rfl t) (transferUnitOn h G le_rfl t))
    {α : (modulePullback h).obj G ⟶ E'} (hα : Carries h α t s') :
    Carries f (γ ≫ α) (transferUnitOn g G le_rfl t) s' := by
  obtain ⟨hT, e⟩ := hγ
  refine ⟨hT.trans hα.choose, ?_⟩
  exact (congrArg (fun z => α.val.app (op (f.left ⁻¹ᵁ (g.left ⁻¹ᵁ T))) z)
    (e.trans (restrict_transferUnitOn h G le_rfl hT t))).trans (hα.app _ _)

/-- A square of maps commutes when the carried sections of generators correspond. -/
theorem Carries.square_ext [Smooth Y.hom] {E₀ : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {E₀' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {S : Set (Σ V : Y.left.Opens, DSections E₀ V)} (hS : IsGeneratedBy E₀ S)
    {θ : (modulePullback f).obj E₀ ⟶ E₀'} {θ' : (modulePullback f).obj E ⟶ E'} {g : E₀ ⟶ E}
    {g' : E₀' ⟶ E'}
    (h : ∀ t ∈ S, ∃ (V' : X.left.Opens) (s₀ : DSections E₀' V') (s' : DSections E' V'),
      Carries f θ t.2 s₀ ∧ Carries f θ' (g.val.app (op t.1) t.2) s' ∧
        g'.val.app (op V') s₀ = s') :
    (modulePullback f).map g ≫ θ' = θ ≫ g' :=
  Carries.hom_ext hS fun t ht => by
    obtain ⟨V', s₀, s', h₀, ⟨hV, e⟩, e'⟩ := h t ht
    refine ⟨V', s', ⟨hV, ?_⟩, e' ▸ h₀.postcomp g'⟩
    exact (congrArg (fun z => θ'.val.app (op (f.left ⁻¹ᵁ t.1)) z)
      (sheafTensor_map_sheafTmul (transferBimodule f) ⟨t.1, le_rfl⟩ g.val
        (pullbackOperator f _) t.2)).trans e

/-- Inverse images compose: `1 ⊗ (1 ⊗ m) ↦ 1 ⊗ m`. -/
theorem exists_compareIso [Smooth Y.hom] [Smooth Z.hom] {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ ρ : (modulePullback f).obj ((modulePullback g).obj M) ≅ (modulePullback h).obj M,
      ∀ (V : Z.left.Opens) (m : DSections M V),
        Carries f ρ.hom (transferUnitOn g M le_rfl m) (transferUnitOn h M le_rfl m) := by
  subst e
  refine ⟨(transferPullbackCompIso f g).app M, fun V m => ⟨le_rfl, ?_⟩⟩
  refine Eq.trans ?_ (restrictDSection_self _ _ _).symm
  exact (transferPullbackCompIso_hom_sheafTmul f g ⟨_, le_rfl⟩ ⟨V, le_rfl⟩
    (pullbackOperator f (f.left ⁻¹ᵁ (g.left ⁻¹ᵁ V))) (pullbackOperator g (g.left ⁻¹ᵁ V)) m).trans
      (congrArg (fun z => sheafTmul (transferBimodule (f ≫ g)) (M := M.val) ⟨V, le_rfl⟩ z m)
        (composeOperators_pullbackOperator le_rfl))

/-- Inverse images along the sides of a square agree: `1 ⊗ (1 ⊗ m) ↦ 1 ⊗ (1 ⊗ m)`. -/
theorem exists_squareIso {Y' : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth Y'.hom]
    [Smooth Z.hom] {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (e : f ≫ g = f' ≫ g')
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ ρ : (modulePullback f).obj ((modulePullback g).obj M) ≅
        (modulePullback f').obj ((modulePullback g').obj M),
      ∀ (V : Z.left.Opens) (m : DSections M V),
        Carries f ρ.hom (transferUnitOn g M le_rfl m)
          (transferUnitOn f' _ le_rfl (transferUnitOn g' M le_rfl m)) := by
  obtain ⟨ρ, hρ⟩ := exists_compareIso (h := f ≫ g) rfl M
  obtain ⟨σ, hσ⟩ := exists_compareIso (f := f') (g := g') (h := f ≫ g) e.symm M
  refine ⟨ρ ≪≫ σ.symm, fun V m => ?_⟩
  obtain ⟨hV, ev⟩ := hρ V m
  have hV' : f.left ⁻¹ᵁ (g.left ⁻¹ᵁ V) ≤ f'.left ⁻¹ᵁ (g'.left ⁻¹ᵁ V) := fun x hx =>
    (congrArg (fun a : X ⟶ Z => a.left x ∈ V) e.symm).mpr hx
  refine ⟨hV', (congrArg (fun z => σ.inv.val.app (op _) z) ev).trans ?_⟩
  exact ((hσ V m).inv_app hV' hV).trans (restrict_transferUnitOn f' _ le_rfl hV' _).symm

/-- The inverse image of a tensor product of sections that are carried. -/
theorem exists_tensorCarriesIso [Smooth X.hom] [Smooth Y.hom]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {A' B' : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : X ⟶ Y)
    (ρ : (modulePullback f).obj A ≅ A') (σ : (modulePullback f).obj B ≅ B') :
    ∃ e : (modulePullback f).obj (tensorOverFunctions A B) ≅ tensorOverFunctions A' B',
      ∀ (U : Y.left.Opens) (s : DSections A U) (t : DSections B U) (U₁ U₂ : X.left.Opens)
        (s' : DSections A' U₁) (t' : DSections B' U₂),
        Carries f ρ.hom s s' → Carries f σ.hom t t' →
          Carries f e.hom (sectionTensor A B U s t) (sectionTensor A' B' (U₁ ⊓ U₂)
            (restrictDSection A' inf_le_left s') (restrictDSection B' inf_le_right t')) := by
  obtain ⟨e, he⟩ := exists_tensorPullbackIso f A B
  -- Spelling the factors as in `e` keeps the kernel from unfolding them.
  refine ⟨e ≪≫ tensorIso (A := transferPullback f A) (B := transferPullback f B) ρ σ, ?_⟩
  rintro U s t U₁ U₂ s' t' ⟨h₁, e₁⟩ ⟨h₂, e₂⟩
  refine ⟨le_inf h₁ h₂, ?_⟩
  refine (trans_hom_app_eq e _ (he U s t) (tensorIso_hom_sectionTensor
    (A := transferPullback f A) (B := transferPullback f B) ρ σ _ _)).trans ?_
  rw [e₁, e₂, ← sectionTensor_restrict, restrictDSection_restrictDSection,
    restrictDSection_restrictDSection]

end Carried

section Pairings

variable {A B C P Q W Z : Over (Spec (CommRingCat.of k))} [Smooth A.hom] [Smooth B.hom]
  [Smooth C.hom] [Smooth P.hom] [Smooth Q.hom] [Smooth W.hom] [Smooth Z.hom]
  (pA : P ⟶ A) (pB : P ⟶ B) (qP : Z ⟶ P) (qC : Z ⟶ C) (rB : Q ⟶ B) (rC : Q ⟶ C) (sA : W ⟶ A)
  (sQ : W ⟶ Q) (F : Z ⟶ W)
  (M : SheafOfModules.{u} (differentialOperatorSheaf A))
  (N : SheafOfModules.{u} (differentialOperatorSheaf B))
  (L : SheafOfModules.{u} (differentialOperatorSheaf C))

omit [CharZero k] [Smooth A.hom] [Smooth B.hom] [Smooth P.hom] in
/-- The pairing of the units on sections. -/
theorem pairingOfMaps_transferUnit_app [CharZero k] [Smooth A.hom] [Smooth B.hom] (U : A.left.Opens)
    (V : B.left.Opens) (m : DSections M U) (n : DSections N V) :
    (pairingOfMaps (transferUnit pA M) (transferUnit pB N)).app U V m n =
      sectionTensor (transferPullback pA M) (transferPullback pB N) _
        (restrictDSection _ inf_le_left (transferUnitOn pA M le_rfl m))
        (restrictDSection _ inf_le_right (transferUnitOn pB N le_rfl n)) := rfl

omit [CharZero k] [Smooth Z.hom] in
/-- A composite on sections. -/
theorem comp_app {E E' E'' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (f : E ⟶ E')
    (g : E' ⟶ E'') (T : Z.left.Opens) (s : DSections E T) :
    (f ≫ g).val.app (op T) s = g.val.app (op T) (f.val.app (op T) s) := rfl

omit [CharZero k] [Smooth A.hom] [Smooth B.hom] [Smooth C.hom] [Smooth Z.hom] in
/-- A tensor of two restricted sections on a smaller open. -/
theorem sectionTensor_restrict₂ {E E' : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {T T₁ T₂ : Z.left.Opens} (h : T ≤ T₁ ⊓ T₂) (a : DSections E T₁) (b : DSections E' T₂) :
    restrictDSection _ h (sectionTensor E E' (T₁ ⊓ T₂) (restrictDSection E inf_le_left a)
        (restrictDSection E' inf_le_right b)) =
      sectionTensor E E' T (restrictDSection E (h.trans inf_le_left) a)
        (restrictDSection E' (h.trans inf_le_right) b) := by
  rw [← sectionTensor_restrict, restrictDSection_restrictDSection,
    restrictDSection_restrictDSection]

/-- Inverse images commute with the bracketing on the right. -/
theorem exists_rightBracketIso (hA : F ≫ sA = qP ≫ pA) (hB : (F ≫ sQ) ≫ rB = qP ≫ pB)
    (hC : (F ≫ sQ) ≫ rC = qC) :
    ∃ e : (modulePullback F).obj (tensorOverFunctions (transferPullback sA M) (transferPullback sQ
          (tensorOverFunctions (transferPullback rB N) (transferPullback rC L)))) ≅
        tensorOverFunctions (transferPullback qP (transferPullback pA M)) (tensorOverFunctions
          (transferPullback qP (transferPullback pB N)) (transferPullback qC L)),
      ∀ (T : Z.left.Opens) (U : A.left.Opens) (V : B.left.Opens) (V' : C.left.Opens)
        (m : DSections M U) (n : DSections N V) (l : DSections L V')
        (hW : T ≤ F.left ⁻¹ᵁ (sA.left ⁻¹ᵁ U ⊓ sQ.left ⁻¹ᵁ (rB.left ⁻¹ᵁ V ⊓ rC.left ⁻¹ᵁ V')))
        (h₁ : T ≤ qP.left ⁻¹ᵁ (pA.left ⁻¹ᵁ U)) (h₂ : T ≤ qP.left ⁻¹ᵁ (pB.left ⁻¹ᵁ V))
        (h₃ : T ≤ qC.left ⁻¹ᵁ V'),
        e.hom.val.app (op T) (transferUnitOn F _ hW
            ((pairingOfMaps (transferUnit sA M) (transferUnit sQ _)).app U _ m
              ((pairingOfMaps (transferUnit rB N) (transferUnit rC L)).app V V' n l))) =
          sectionTensor _ _ T (transferUnitOn qP _ h₁ (transferUnitOn pA M le_rfl m))
            (sectionTensor _ _ T (transferUnitOn qP _ h₂ (transferUnitOn pB N le_rfl n))
              (transferUnitOn qC L h₃ l)) := by
  obtain ⟨ρM, hM⟩ := exists_squareIso hA M
  obtain ⟨ρN, hN⟩ := exists_squareIso hB N
  obtain ⟨ρL, hL⟩ := exists_compareIso hC L
  obtain ⟨c, hc⟩ := exists_compareIso (f := F) (g := sQ) rfl
    (tensorOverFunctions (transferPullback rB N) (transferPullback rC L))
  obtain ⟨e₂, he₂⟩ := exists_tensorCarriesIso (F ≫ sQ) ρN ρL
  obtain ⟨e₁, he₁⟩ := exists_tensorCarriesIso F ρM (c ≪≫ e₂)
  refine ⟨e₁, fun T U V V' m n l hW h₁ h₂ h₃ => ?_⟩
  have k₂ := hc _ (sectionTensor (transferPullback rB N) (transferPullback rC L) _
    (restrictDSection _ (inf_le_left : rB.left ⁻¹ᵁ V ⊓ rC.left ⁻¹ᵁ V' ≤ _)
      (transferUnitOn rB N le_rfl n))
    (restrictDSection _ (inf_le_right : rB.left ⁻¹ᵁ V ⊓ rC.left ⁻¹ᵁ V' ≤ _)
      (transferUnitOn rC L le_rfl l)))
  have k₁ := he₁ (sA.left ⁻¹ᵁ U ⊓ _) _ _ _ _ _ _ ((hM U m).restrict inf_le_left)
    ((k₂.comparison (he₂ _ _ _ _ _ _ _ ((hN V n).restrict inf_le_left)
      ((hL V' l).restrict inf_le_right))).restrict inf_le_right)
  rw [pairingOfMaps_transferUnit_app, pairingOfMaps_transferUnit_app]
  refine (k₁.app hW (le_inf h₁ (le_inf h₂ h₃))).trans ?_
  rw [sectionTensor_restrict₂, sectionTensor_restrict₂, restrict_transferUnitOn,
    restrict_transferUnitOn, restrict_transferUnitOn]

/-- The inverse image of a tensor product, backwards on units. -/
theorem exists_leftBracketIso :
    ∃ e : tensorOverFunctions (transferPullback qP (transferPullback pA M))
          (transferPullback qP (transferPullback pB N)) ≅
        transferPullback qP (tensorOverFunctions (transferPullback pA M) (transferPullback pB N)),
      ∀ (T : Z.left.Opens) (U : A.left.Opens) (V : B.left.Opens) (m : DSections M U)
        (n : DSections N V) (hP : T ≤ qP.left ⁻¹ᵁ (pA.left ⁻¹ᵁ U ⊓ pB.left ⁻¹ᵁ V))
        (h₁ : T ≤ qP.left ⁻¹ᵁ (pA.left ⁻¹ᵁ U)) (h₂ : T ≤ qP.left ⁻¹ᵁ (pB.left ⁻¹ᵁ V)),
        e.hom.val.app (op T) (sectionTensor _ _ T
            (transferUnitOn qP _ h₁ (transferUnitOn pA M le_rfl m))
            (transferUnitOn qP _ h₂ (transferUnitOn pB N le_rfl n))) =
          transferUnitOn qP _ hP
            ((pairingOfMaps (transferUnit pA M) (transferUnit pB N)).app U V m n) := by
  obtain ⟨e₃, he₃⟩ := exists_tensorCarriesIso qP
    (Iso.refl ((modulePullback qP).obj (transferPullback pA M)))
    (Iso.refl ((modulePullback qP).obj (transferPullback pB N)))
  refine ⟨e₃.symm, fun T U V m n hP h₁ h₂ => ?_⟩
  have k₃ := he₃ (pA.left ⁻¹ᵁ U ⊓ pB.left ⁻¹ᵁ V) _ _ _ _ _ _
    ((carries_id qP (transferPullback pA M) (transferUnitOn pA M le_rfl m)).restrict inf_le_left)
    ((carries_id qP (transferPullback pB N) (transferUnitOn pB N le_rfl n)).restrict inf_le_right)
  have v := k₃.inv_app hP (le_inf h₁ h₂)
  rw [sectionTensor_restrict₂, restrict_transferUnitOn, restrict_transferUnitOn] at v
  exact v

/-- The two bracketings of a tensor product of three inverse images along a map. -/
theorem exists_pairingAssociatorIso (hA : F ≫ sA = qP ≫ pA) (hB : (F ≫ sQ) ≫ rB = qP ≫ pB)
    (hC : (F ≫ sQ) ≫ rC = qC) :
    ∃ θ : (modulePullback F).obj (tensorOverFunctions (transferPullback sA M) (transferPullback sQ
          (tensorOverFunctions (transferPullback rB N) (transferPullback rC L)))) ≅
        tensorOverFunctions (transferPullback qP
          (tensorOverFunctions (transferPullback pA M) (transferPullback pB N)))
          (transferPullback qC L),
      IsPairingAssociator F (pairingOfMaps (transferUnit pA M) (transferUnit pB N))
        (pairingOfMaps (transferUnit qP _) (transferUnit qC L))
        (pairingOfMaps (transferUnit rB N) (transferUnit rC L))
        (pairingOfMaps (transferUnit sA M) (transferUnit sQ _)) θ.hom := by
  obtain ⟨e, he⟩ := exists_rightBracketIso pA pB qP qC rB rC sA sQ F M N L hA hB hC
  obtain ⟨e', he'⟩ := exists_leftBracketIso pA pB qP M N
  refine ⟨e ≪≫ tensorAssociator _ _ _ ≪≫ tensorIso e' (Iso.refl _),
    fun T U V V' m n l hW hW' => ?_⟩
  have hP : T ≤ qP.left ⁻¹ᵁ (pA.left ⁻¹ᵁ U ⊓ pB.left ⁻¹ᵁ V) := hW'.trans inf_le_left
  have h₁ : T ≤ qP.left ⁻¹ᵁ (pA.left ⁻¹ᵁ U) :=
    hP.trans ((Opens.map qP.left.base).map (homOfLE inf_le_left)).le
  have h₂ : T ≤ qP.left ⁻¹ᵁ (pB.left ⁻¹ᵁ V) :=
    hP.trans ((Opens.map qP.left.base).map (homOfLE inf_le_right)).le
  have h₃ : T ≤ qC.left ⁻¹ᵁ V' := hW'.trans inf_le_right
  rw [Iso.trans_hom, Iso.trans_hom, comp_app, comp_app]
  refine (congrArg (fun z => (tensorIso e' (Iso.refl _)).hom.val.app (op T)
    ((tensorAssociator _ _ _).hom.val.app (op T) z)) (he T U V V' m n l hW h₁ h₂ h₃)).trans ?_
  refine (congrArg (fun z => (tensorIso e' (Iso.refl _)).hom.val.app (op T) z)
    (tensorAssociator_sectionTensor _ _ _ _ _ _)).trans ?_
  refine (tensorIso_hom_sectionTensor e' (Iso.refl _) _ _).trans ?_
  rw [he' T U V m n hP h₁ h₂, pairingOfMaps_transferUnit_app qP qC, sectionTensor_restrict₂,
    restrict_transferUnitOn, restrict_transferUnitOn]
  rfl

/-- The two bracketings, at targets of pairings equal to the tensor products. -/
theorem exists_pairingAssociator_of_heq (hA : F ≫ sA = qP ≫ pA) (hB : (F ≫ sQ) ≫ rB = qP ≫ pB)
    (hC : (F ≫ sQ) ≫ rC = qC) {EP : SheafOfModules.{u} (differentialOperatorSheaf P)}
    {EQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
    {EZ : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {EW : SheafOfModules.{u} (differentialOperatorSheaf W)}
    {φP : DModulePairing pA pB M N EP} {φQ : DModulePairing rB rC N L EQ}
    {φZ : DModulePairing qP qC EP L EZ} {φW : DModulePairing sA sQ M EQ EW}
    (eP : EP = tensorOverFunctions (transferPullback pA M) (transferPullback pB N))
    (eQ : EQ = tensorOverFunctions (transferPullback rB N) (transferPullback rC L))
    (eZ : EZ = tensorOverFunctions (transferPullback qP EP) (transferPullback qC L))
    (eW : EW = tensorOverFunctions (transferPullback sA M) (transferPullback sQ EQ))
    (hP : HEq φP (pairingOfMaps (transferUnit pA M) (transferUnit pB N)))
    (hQ : HEq φQ (pairingOfMaps (transferUnit rB N) (transferUnit rC L)))
    (hZ : HEq φZ (pairingOfMaps (transferUnit qP EP) (transferUnit qC L)))
    (hW : HEq φW (pairingOfMaps (transferUnit sA M) (transferUnit sQ EQ))) :
    ∃ θ : (modulePullback F).obj EW ≅ EZ, IsPairingAssociator F φP φZ φQ φW θ.hom := by
  subst eP eQ eZ eW
  cases hP; cases hQ; cases hZ; cases hW
  exact exists_pairingAssociatorIso pA pB qP qC rB rC sA sQ F M N L hA hB hC

end Pairings

section External

variable (P Q R : Over (Spec (CommRingCat.of k))) [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom]
  [Smooth (P ⨯ Q).hom] [Smooth (Q ⨯ R).hom] [Smooth ((P ⨯ Q) ⨯ R).hom]
  [Smooth (P ⨯ (Q ⨯ R)).hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf P))
  (N : SheafOfModules.{u} (differentialOperatorSheaf Q))
  (L : SheafOfModules.{u} (differentialOperatorSheaf R))

/-- The inverse image of `M ⊠ (N ⊠ L)` along the associativity is `(M ⊠ N) ⊠ L`. -/
theorem exists_externalProductAssociator :
    ∃ θ : (modulePullback (prod.associator P Q R).hom).obj
          (((externalProduct P (Q ⨯ R)).obj M).obj (((externalProduct Q R).obj N).obj L)) ≅
        ((externalProduct (P ⨯ Q) R).obj (((externalProduct P Q).obj M).obj N)).obj L,
      IsPairingAssociator (prod.associator P Q R).hom (externalPairing P Q M N)
        (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj M).obj N) L)
        (externalPairing Q R N L)
        (externalPairing P (Q ⨯ R) M (((externalProduct Q R).obj N).obj L)) θ.hom :=
  exists_pairingAssociator_of_heq prod.fst prod.snd prod.fst prod.snd prod.fst prod.snd prod.fst
    prod.snd (prod.associator P Q R).hom M N L (by simp) (by simp) (by simp)
    (externalProduct_obj_obj_eq M N) (externalProduct_obj_obj_eq N L)
    (externalProduct_obj_obj_eq _ L) (externalProduct_obj_obj_eq M _)
    (externalPairing_heq M N) (externalPairing_heq N L) (externalPairing_heq _ L)
    (externalPairing_heq M _)

/-- An isomorphism of the two bracketings of an external product with the values of the associator
on sections. As a structure it keeps the kernel from comparing two spellings of the bracketings at
the choice below. -/
structure AssociatorData where
  /-- The isomorphism. -/
  iso : (modulePullback (prod.associator P Q R).hom).obj
        (((externalProduct P (Q ⨯ R)).obj M).obj (((externalProduct Q R).obj N).obj L)) ≅
      ((externalProduct (P ⨯ Q) R).obj (((externalProduct P Q).obj M).obj N)).obj L
  /-- It takes `1 ⊗ (m ⊠ (n ⊠ l))` to `(m ⊠ n) ⊠ l`. -/
  isPairingAssociator : IsPairingAssociator (prod.associator P Q R).hom (externalPairing P Q M N)
      (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj M).obj N) L)
      (externalPairing Q R N L)
      (externalPairing P (Q ⨯ R) M (((externalProduct Q R).obj N).obj L)) iso.hom

/-- The bracketings are compared by some isomorphism. -/
theorem nonempty_associatorData : Nonempty (AssociatorData P Q R M N L) :=
  let ⟨θ, h⟩ := exists_externalProductAssociator P Q R M N L
  ⟨⟨θ, h⟩⟩

/-- **The associator of external products.** -/
def externalProductAssociator :
    (modulePullback (prod.associator P Q R).hom).obj
        (((externalProduct P (Q ⨯ R)).obj M).obj (((externalProduct Q R).obj N).obj L)) ≅
      ((externalProduct (P ⨯ Q) R).obj (((externalProduct P Q).obj M).obj N)).obj L :=
  (Classical.choice (nonempty_associatorData P Q R M N L)).iso

/-- The associator takes `1 ⊗ (m ⊠ (n ⊠ l))` to `(m ⊠ n) ⊠ l`. -/
theorem isPairingAssociator_externalProductAssociator :
    IsPairingAssociator (prod.associator P Q R).hom (externalPairing P Q M N)
      (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj M).obj N) L)
      (externalPairing Q R N L)
      (externalPairing P (Q ⨯ R) M (((externalProduct Q R).obj N).obj L))
      (externalProductAssociator P Q R M N L).hom :=
  (Classical.choice (nonempty_associatorData P Q R M N L)).isPairingAssociator

/-- The associator carries `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l`. -/
theorem carries_externalProductAssociator {U : P.left.Opens} (m : DSections M U) {V : Q.left.Opens}
    (n : DSections N V) {W : R.left.Opens} (l : DSections L W) :
    Carries (prod.associator P Q R).hom (externalProductAssociator P Q R M N L).hom
      ((externalPairing P (Q ⨯ R) M (((externalProduct Q R).obj N).obj L)).app U _ m
        ((externalPairing Q R N L).app V W n l))
      ((externalPairing (P ⨯ Q) R (((externalProduct P Q).obj M).obj N) L).app _ W
        ((externalPairing P Q M N).app U V m n) l) :=
  Carries.associator (isPairingAssociator_externalProductAssociator P Q R M N L) (by simp)
    (by simp) (by simp) m n l

variable {M N L} {M' : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {N' : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {L' : SheafOfModules.{u} (differentialOperatorSheaf R)}

/-- **The associator is natural in the three modules.** -/
theorem externalProductAssociator_naturality (a : M ⟶ M') (b : N ⟶ N') (c : L ⟶ L') :
    (modulePullback (prod.associator P Q R).hom).map
        (((externalProduct P (Q ⨯ R)).map a).app _ ≫ ((externalProduct P (Q ⨯ R)).obj M').map
          (((externalProduct Q R).map b).app L ≫ ((externalProduct Q R).obj N').map c)) ≫
      (externalProductAssociator P Q R M' N' L').hom =
    (externalProductAssociator P Q R M N L).hom ≫
      (((externalProduct (P ⨯ Q) R).map
          (((externalProduct P Q).map a).app N ≫ ((externalProduct P Q).obj M').map b)).app L ≫
        ((externalProduct (P ⨯ Q) R).obj _).map c) := by
  refine Carries.square_ext (IsGeneratedBy.pairing _ (isGeneratedBy_univ M)
    (isGeneratedBy_externalPairing Q R N L) (isGeneratedBy_externalPairing P (Q ⨯ R) M _)) ?_
  rintro _ ⟨⟨U, m⟩, -, _, ⟨⟨V, n⟩, -, ⟨W, l⟩, -, rfl⟩, rfl⟩
  refine ⟨_, _, (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj M').obj N') L').app _ W
    ((externalPairing P Q M' N').app U V (a.val.app (op U) m) (b.val.app (op V) n))
      (c.val.app (op W) l), carries_externalProductAssociator P Q R M N L m n l, ?_, ?_⟩
  rotate_left
  · exact (externalProduct_map_externalPairing
      (((externalProduct P Q).map a).app N ≫ ((externalProduct P Q).obj M').map b) c _ W
        ((externalPairing P Q M N).app U V m n) l).trans
      (congrArg (fun z => (externalPairing (P ⨯ Q) R _ L').app _ W z (c.val.app (op W) l))
        (externalProduct_map_externalPairing a b U V m n))
  have hg := (externalProduct_map_externalPairing a
    (((externalProduct Q R).map b).app L ≫ ((externalProduct Q R).obj N').map c) U _ m
      ((externalPairing Q R N L).app V W n l)).trans
    (congrArg ((externalPairing P (Q ⨯ R) M' _).app U _ (a.val.app (op U) m))
      (externalProduct_map_externalPairing b c V W n l))
  exact hg.symm ▸ carries_externalProductAssociator P Q R M' N' L' (a.val.app (op U) m)
    (b.val.app (op V) n) (c.val.app (op W) l)

end External

end LanglandsSatake

end
