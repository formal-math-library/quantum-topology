import Canon.Lemmas.HigherFusion.GappedBoundary.IndExtension
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.Lemmas.PrTensor.TensorTransportFunctor
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Ind-completions of a braided category are braided equivalent

Two braided linear functors that exhibit braided tensor categories of the presentable setting as
ind-completions of one braided category differ by a braided linear equivalence
(`HigherFusion.IndExtension.exists_braided_equivalence`).
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HigherFusion.IndExtension

variable {k : Type u} [Field k] {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] {X X' : PrTensor.BrTensCat k}
  (I : B ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k]
  (I' : B ⥤ X'.carrier) [I'.Braided] [I'.Additive] [I'.Linear k]

omit [I.Additive] [I'.Additive] in
/-- Two ind-completions of a braided linear category among the braided tensor categories of the
presentable setting are equivalent by a braided linear equivalence. -/
theorem exists_braided_equivalence (hI : PrTensor.IsIndCompletion I)
    (hI' : PrTensor.IsIndCompletion I') :
    ∃ (E : X.carrier ≌ X'.carrier) (_ : E.functor.Additive) (_ : E.functor.Linear k),
      Nonempty E.functor.Braided := by
  have := hI.full
  have := hI.faithful
  have := hI.hasFilteredColimits
  have := hI'.full
  have := hI'.faithful
  have := hI'.hasFilteredColimits
  obtain ⟨E₁, ⟨e₁⟩⟩ := PrTensorLemmas.exists_equivalence_ind hI.isFinitelyPresentable_obj
    hI.exists_isColimit
  obtain ⟨E₂, ⟨e₂⟩⟩ := PrTensorLemmas.exists_equivalence_ind hI'.isFinitelyPresentable_obj
    hI'.exists_isColimit
  let E := E₁.trans E₂.symm
  let F := E.functor
  let θ : I ⋙ F ≅ I' := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (e₁ ≪≫ e₂.symm) E₂.inverse ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft I' E₂.unitIso.symm ≪≫ Functor.rightUnitor I'
  have hp := X.isPrTensor
  have hp' := X'.isPrTensor
  have := hp.preservesColimits_tensorLeft
  have := hp.preservesColimits_tensorRight
  have := hp'.preservesColimits_tensorLeft
  have := hp'.preservesColimits_tensorRight
  have pF : PreservesFilteredColimitsOfSize.{u, u} F :=
    ⟨fun J _ _ => inferInstance⟩
  let T := F ⋙ curriedTensor X'.carrier ⋙ (Functor.whiskeringLeft _ _ _).obj F
  let S := curriedTensor X.carrier ⋙ (Functor.whiskeringRight _ _ _).obj F
  have : ∀ x, PreservesFilteredColimitsOfSize.{u, u} (T.obj x) := fun x =>
    ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J (F ⋙ tensorLeft (F.obj x)))⟩
  have : ∀ x, PreservesFilteredColimitsOfSize.{u, u} (S.obj x) := fun x =>
    ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J (tensorLeft x ⋙ F))⟩
  have : ∀ y, PreservesFilteredColimitsOfSize.{u, u} (T.flip.obj y) := fun y =>
    ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J (F ⋙ tensorRight (F.obj y)))⟩
  have : ∀ y, PreservesFilteredColimitsOfSize.{u, u} (S.flip.obj y) := fun y =>
    ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J (tensorRight y ⋙ F))⟩
  obtain ⟨ν, hν⟩ := exists_iso₂ hI (T := T) (S := S)
    (fun a => NatIso.ofComponents (fun b => Transport.imageTensorIso I I' F θ a b)
      fun {b b'} g => Transport.imageTensorIso_naturality_snd I I' F θ a (θ.hom.naturality g)
        (μ_natural_right I a g) (μ_natural_right I' a g) (θ.hom.naturality (a ◁ g)))
    (fun f b => Transport.imageTensorIso_naturality_fst I I' F θ b (θ.hom.naturality f)
      (μ_natural_left I f b) (μ_natural_left I' f b) (θ.hom.naturality (f ▷ b)))
  let m : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y) := fun x y => (ν.app x).app y
  have hm : ∀ a b, (m (I.obj a) (I.obj b)).hom = (Transport.imageTensorIso I I' F θ a b).hom := hν
  have n₁ : ∀ {x x' : X.carrier} (f : x ⟶ x') (y : X.carrier),
      F.map f ▷ F.obj y ≫ (m x' y).hom = (m x y).hom ≫ F.map (f ▷ y) :=
    fun f y => congrArg (fun t => NatTrans.app t y) (ν.hom.naturality f)
  have n₂ : ∀ (x : X.carrier) {y y' : X.carrier} (g : y ⟶ y'),
      F.obj x ◁ F.map g ≫ (m x y').hom = (m x y).hom ≫ F.map (x ◁ g) :=
    fun x _ _ g => (ν.hom.app x).naturality g
  let l (x y z : X.carrier) := (m x y).hom ▷ F.obj z ≫ (m (x ⊗ y) z).hom ≫
    F.map (α_ x y z).hom
  let r (x y z : X.carrier) := (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫
    F.obj x ◁ (m y z).hom ≫ (m x (y ⊗ z)).hom
  have h₁ : ∀ a b z, l (I.obj a) (I.obj b) z = r (I.obj a) (I.obj b) z := fun a b => by
    let G := F ⋙ tensorLeft (F.obj (I.obj a) ⊗ F.obj (I.obj b))
    have : PreservesFilteredColimitsOfSize.{u, u} G := ⟨fun J _ _ => inferInstance⟩
    exact fun z => congrArg (fun t => NatTrans.app t z) (hom_ext hI (G := G)
      (H := tensorLeft (I.obj b) ⋙ tensorLeft (I.obj a) ⋙ F)
      (θ := { app := fun z => l (I.obj a) (I.obj b) z
              naturality := fun z z' g => by
                change (F.obj _ ⊗ F.obj _) ◁ F.map g ≫ l _ _ z' =
                  l _ _ z ≫ F.map (I.obj a ◁ I.obj b ◁ g)
                simp only [l, Category.assoc]
                rw [whisker_exchange_assoc, reassoc_of% n₂, ← F.map_comp, ← F.map_comp,
                  associator_naturality_right] })
      (θ' := { app := fun z => r (I.obj a) (I.obj b) z
               naturality := fun z z' g => by
                change (F.obj _ ⊗ F.obj _) ◁ F.map g ≫ r _ _ z' =
                  r _ _ z ≫ F.map (I.obj a ◁ I.obj b ◁ g)
                simp only [r, Category.assoc]
                rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
                  n₂, MonoidalCategory.whiskerLeft_comp_assoc, n₂] })
      fun c => Transport.associativity_image I I' F θ m hm a b c (n₁ _ _) (n₂ _ _))
  have h₂ : ∀ a y z, l (I.obj a) y z = r (I.obj a) y z := fun a y z => by
    let G := F ⋙ tensorLeft (F.obj (I.obj a)) ⋙ tensorRight (F.obj z)
    have : PreservesFilteredColimitsOfSize.{u, u} G := ⟨fun J _ _ => inferInstance⟩
    exact congrArg (fun t => NatTrans.app t y) (hom_ext hI (G := G)
      (H := tensorRight z ⋙ tensorLeft (I.obj a) ⋙ F)
      (θ := { app := fun y => l (I.obj a) y z
              naturality := fun y y' g => by
                change (F.obj _ ◁ F.map g) ▷ F.obj z ≫ l _ y' z = l _ y z ≫ F.map (I.obj a ◁ g ▷ z)
                simp only [l, Category.assoc]
                rw [← comp_whiskerRight_assoc, n₂, comp_whiskerRight_assoc, reassoc_of% n₁,
                  ← F.map_comp, ← F.map_comp, associator_naturality_middle] })
      (θ' := { app := fun y => r (I.obj a) y z
               naturality := fun y y' g => by
                change (F.obj _ ◁ F.map g) ▷ F.obj z ≫ r _ y' z = r _ y z ≫ F.map (I.obj a ◁ g ▷ z)
                simp only [r, Category.assoc]
                rw [associator_naturality_middle_assoc,
                  ← MonoidalCategory.whiskerLeft_comp_assoc, n₁,
                  MonoidalCategory.whiskerLeft_comp_assoc, n₂] })
      fun b => h₁ a b z)
  have h₃ : ∀ x y z, l x y z = r x y z := fun x y z => by
    let G := F ⋙ tensorRight (F.obj y) ⋙ tensorRight (F.obj z)
    have : PreservesFilteredColimitsOfSize.{u, u} G := ⟨fun J _ _ => inferInstance⟩
    exact congrArg (fun t => NatTrans.app t x) (hom_ext hI (G := G)
      (H := tensorRight (y ⊗ z) ⋙ F)
      (θ := { app := fun x => l x y z
              naturality := fun x x' g => by
                change (F.map g ▷ F.obj y) ▷ F.obj z ≫ l x' y z = l x y z ≫ F.map (g ▷ (y ⊗ z))
                simp only [l, Category.assoc]
                rw [← comp_whiskerRight_assoc, n₁, comp_whiskerRight_assoc, reassoc_of% n₁,
                  ← F.map_comp, ← F.map_comp, associator_naturality_left] })
      (θ' := { app := fun x => r x y z
               naturality := fun x x' g => by
                change (F.map g ▷ F.obj y) ▷ F.obj z ≫ r x' y z = r x y z ≫ F.map (g ▷ (y ⊗ z))
                simp only [r, Category.assoc]
                rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, n₁] })
      fun a => h₂ a y z)
  let u₀ := Transport.unitComparison I I' F θ
  have hleft : ∀ x, (λ_ (F.obj x)).hom = u₀.hom ▷ F.obj x ≫ (m (𝟙_ _) x).hom ≫
      F.map (λ_ x).hom := by
    let G := F ⋙ tensorLeft (𝟙_ X'.carrier)
    have : PreservesFilteredColimitsOfSize.{u, u} G := ⟨fun J _ _ => inferInstance⟩
    exact fun x => congrArg (fun t => NatTrans.app t x) (hom_ext hI (G := G) (H := F)
      (θ := { app := fun x => (λ_ (F.obj x)).hom
              naturality := fun _ _ g => leftUnitor_naturality _ })
      (θ' := { app := fun x => u₀.hom ▷ F.obj x ≫ (m (𝟙_ _) x).hom ≫ F.map (λ_ x).hom
               naturality := fun x x' g => by
                change 𝟙_ _ ◁ F.map g ≫ _ = _ ≫ F.map g
                simp only [Category.assoc]
                rw [whisker_exchange_assoc, reassoc_of% n₂, ← F.map_comp, ← F.map_comp,
                  leftUnitor_naturality] })
      fun a => Transport.left_unitality_image I I' F θ m hm a (n₁ _ _))
  have hright : ∀ x, (ρ_ (F.obj x)).hom = F.obj x ◁ u₀.hom ≫ (m x (𝟙_ _)).hom ≫
      F.map (ρ_ x).hom := by
    let G := F ⋙ tensorRight (𝟙_ X'.carrier)
    have : PreservesFilteredColimitsOfSize.{u, u} G := ⟨fun J _ _ => inferInstance⟩
    exact fun x => congrArg (fun t => NatTrans.app t x) (hom_ext hI (G := G) (H := F)
      (θ := { app := fun x => (ρ_ (F.obj x)).hom
              naturality := fun _ _ g => rightUnitor_naturality _ })
      (θ' := { app := fun x => F.obj x ◁ u₀.hom ≫ (m x (𝟙_ _)).hom ≫ F.map (ρ_ x).hom
               naturality := fun x x' g => by
                change F.map g ▷ 𝟙_ _ ≫ _ = _ ≫ F.map g
                simp only [Category.assoc]
                rw [← whisker_exchange_assoc, reassoc_of% n₁, ← F.map_comp, ← F.map_comp,
                  rightUnitor_naturality] })
      fun a => Transport.right_unitality_image I I' F θ m hm a (n₂ _ _))
  let inst : F.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := u₀
      μIso := m
      μIso_hom_natural_left := n₁
      μIso_hom_natural_right := fun x g => n₂ x g
      associativity := h₃
      left_unitality := hleft
      right_unitality := hright }
  have hbim : ∀ a b, (m (I.obj a) (I.obj b)).hom ≫ F.map (β_ (I.obj a) (I.obj b)).hom =
      (β_ (F.obj (I.obj a)) (F.obj (I.obj b))).hom ≫ (m (I.obj b) (I.obj a)).hom := fun a b => by
    have hb := θ.hom.naturality (β_ a b).hom
    dsimp at hb
    rw [← cancel_mono (F.map (μ I b a) ≫ θ.hom.app (b ⊗ a)), Category.assoc, Category.assoc,
      hm, hm, Transport.imageTensorIso_hom_comp, ← F.map_comp_assoc,
      ← Functor.LaxBraided.braided, F.map_comp_assoc, hb,
      Transport.imageTensorIso_hom_comp_assoc, Functor.LaxBraided.braided,
      ← BraidedCategory.braiding_naturality_assoc]
  have hb₁ : ∀ a y, (m (I.obj a) y).hom ≫ F.map (β_ (I.obj a) y).hom =
      (β_ (F.obj (I.obj a)) (F.obj y)).hom ≫ (m y (I.obj a)).hom := by
    intro a
    let G := F ⋙ tensorLeft (F.obj (I.obj a))
    have : PreservesFilteredColimitsOfSize.{u, u} G := ⟨fun J _ _ => inferInstance⟩
    exact fun y => congrArg (fun t => NatTrans.app t y) (hom_ext hI (G := G)
      (H := tensorRight (I.obj a) ⋙ F)
      (θ := { app := fun y => (m (I.obj a) y).hom ≫ F.map (β_ (I.obj a) y).hom
              naturality := fun y y' g => by
                change F.obj _ ◁ F.map g ≫ _ = _ ≫ F.map (g ▷ I.obj a)
                rw [reassoc_of% n₂, ← F.map_comp, BraidedCategory.braiding_naturality_right,
                  F.map_comp, Category.assoc] })
      (θ' := { app := fun y => (β_ (F.obj (I.obj a)) (F.obj y)).hom ≫ (m y (I.obj a)).hom
               naturality := fun y y' g => by
                change F.obj _ ◁ F.map g ≫ _ = _ ≫ F.map (g ▷ I.obj a)
                rw [BraidedCategory.braiding_naturality_right_assoc, n₁, Category.assoc] })
      fun b => hbim a b)
  have hb₂ : ∀ x y, (m x y).hom ≫ F.map (β_ x y).hom =
      (β_ (F.obj x) (F.obj y)).hom ≫ (m y x).hom := fun x y => by
    let G := F ⋙ tensorRight (F.obj y)
    have : PreservesFilteredColimitsOfSize.{u, u} G := ⟨fun J _ _ => inferInstance⟩
    exact congrArg (fun t => NatTrans.app t x) (hom_ext hI (G := G) (H := tensorLeft y ⋙ F)
      (θ := { app := fun x => (m x y).hom ≫ F.map (β_ x y).hom
              naturality := fun x x' g => by
                change F.map g ▷ F.obj y ≫ _ = _ ≫ F.map (y ◁ g)
                rw [reassoc_of% n₁, ← F.map_comp, BraidedCategory.braiding_naturality_left,
                  F.map_comp, Category.assoc] })
      (θ' := { app := fun x => (β_ (F.obj x) (F.obj y)).hom ≫ (m y x).hom
               naturality := fun x x' g => by
                change F.map g ▷ F.obj y ≫ _ = _ ≫ F.map (y ◁ g)
                rw [BraidedCategory.braiding_naturality_left_assoc, n₂, Category.assoc] })
      fun a => hb₁ a y)
  have := hp.monoidalPreadditiveB
  have := hp'.monoidalPreadditiveB
  have := PrTensorLemmas.hasColimits_of_isLocallyPresentable hp.locallyPresentable
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := X.carrier)
  have hadd : F.Additive := Functor.additive_of_preserves_binary_products F
  have hlin : F.Linear k := ⟨fun {x y} f c => by
    have hc : (Functor.whiskerRight (c • 𝟙 (𝟭 X.carrier)) F) = c • 𝟙 F := hom_ext hI fun a => by
      have h := θ.hom.naturality (c • 𝟙 a)
      dsimp at h ⊢
      rw [I.map_smul, I'.map_smul, I.map_id, I'.map_id] at h
      rw [← cancel_mono (θ.hom.app a), h]
      simp
    have h := congrArg (fun t => F.map f ≫ NatTrans.app t y) hc
    simpa [← F.map_comp] using h⟩
  exact ⟨E, hadd, hlin, ⟨{ braided := hb₂ }⟩⟩

end HigherFusion.IndExtension
