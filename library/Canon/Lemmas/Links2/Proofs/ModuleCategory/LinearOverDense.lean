import Canon.BraidedDualizability.TensDuality.Proofs.Dense
import Canon.Lemmas.TensorCat.Dual.LinearOverComp

/-!
# Left linearity from dense generators

Let `U : X ⥤ W` be a monoidal functor that is dense for cocontinuous functors, and let `W` act
cocontinuously from the left on `M` and on `L`. A cocontinuous linear functor `F : M ⥤ L` that
commutes with the actions of the generators `U x` commutes with the actions of `W`, by isomorphisms
that extend the given ones (`Published2.Links.ModuleCategory.exists_leftLinearOver_of_dense`). For
right actions this is `BraidedDualizability.TensBridge.exists_rightLinearOver_of_dense`.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Published2.Links.ModuleCategory

open BraidedDualizability.TensDual

universe u

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction W M]
  [MonoidalLeftAction X M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction W L]
  [IsLocallyPresentable.{u} L]
  {U : X ⥤ W} [U.Monoidal] {F : M ⥤ L}

/-- A cocontinuous linear functor that commutes with the left actions of dense generators commutes
with the left actions, by isomorphisms that extend the given ones. -/
theorem exists_leftLinearOver_of_dense
    (hM : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W M))
    (hL : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W L))
    (hW : PrTensor.IsCocontinuousBilinear k (curriedTensor W))
    (hU : IsCocontDense k U) (hF : PrTensor.IsCocontinuousLinear k F)
    (r : LeftLinearOver U (𝟭 M)) (r₂ : LeftLinearOver U F) :
    ∃ r' : LeftLinearOver (𝟭 W) F, ∀ x m,
      F.map (r.iso x m).hom ≫ (r'.iso (U.obj x) m).hom = (r₂.iso x m).hom := by
  obtain ⟨ρ, ρl, ρr, ρa, ρu, hρ⟩ : ∃ ρ : ∀ (x : X) (m : M), x ⊙ₗ m ≅ U.obj x ⊙ₗ m,
      (∀ {x x' : X} (f : x ⟶ x') (m : M),
        f ⊵ₗ m ≫ (ρ x' m).hom = (ρ x m).hom ≫ U.map f ⊵ₗ m) ∧
      (∀ (x : X) {m m' : M} (g : m ⟶ m'),
        x ⊴ₗ g ≫ (ρ x m').hom = (ρ x m).hom ≫ U.obj x ⊴ₗ g) ∧
      (∀ (x x' : X) (m : M),
        (ρ (x ⊗ x') m).hom ≫ δ U x x' ⊵ₗ m ≫ (αₗ (U.obj x) (U.obj x') m).hom =
          (αₗ x x' m).hom ≫ (ρ x (x' ⊙ₗ m)).hom ≫ U.obj x ⊴ₗ (ρ x' m).hom) ∧
      (∀ m : M, (ρ (𝟙_ X) m).hom ≫ η U ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom) ∧
      ∀ x m, r.iso x m = ρ x m :=
    ⟨r.iso, r.naturality_left, r.naturality_right, r.associativity, r.unitality, fun _ _ => rfl⟩
  obtain ⟨σ, σl, σr, σa, σu, hσ⟩ : ∃ σ : ∀ (x : X) (m : M), F.obj (x ⊙ₗ m) ≅ U.obj x ⊙ₗ F.obj m,
      (∀ {x x' : X} (f : x ⟶ x') (m : M),
        F.map (f ⊵ₗ m) ≫ (σ x' m).hom = (σ x m).hom ≫ U.map f ⊵ₗ F.obj m) ∧
      (∀ (x : X) {m m' : M} (g : m ⟶ m'),
        F.map (x ⊴ₗ g) ≫ (σ x m').hom = (σ x m).hom ≫ U.obj x ⊴ₗ F.map g) ∧
      (∀ (x x' : X) (m : M),
        (σ (x ⊗ x') m).hom ≫ δ U x x' ⊵ₗ F.obj m ≫ (αₗ (U.obj x) (U.obj x') (F.obj m)).hom =
          F.map (αₗ x x' m).hom ≫ (σ x (x' ⊙ₗ m)).hom ≫ U.obj x ⊴ₗ (σ x' m).hom) ∧
      (∀ m : M, (σ (𝟙_ X) m).hom ≫ η U ⊵ₗ F.obj m ≫ (λₗ (F.obj m)).hom = F.map (λₗ m).hom) ∧
      ∀ x m, r₂.iso x m = σ x m :=
    ⟨r₂.iso, r₂.naturality_left, r₂.naturality_right, r₂.associativity, r₂.unitality,
      fun _ _ => rfl⟩
  have h₁ : ∀ m : M, PrTensor.IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction W M).flip.obj m ⋙ F) := fun m => (hM.2 m).comp k hF
  have h₂ : ∀ m : M, PrTensor.IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction W L).flip.obj (F.obj m)) := fun m => hL.2 _
  have key : ∀ m : M, ∃ γ : ∀ w : W, F.obj (w ⊙ₗ m) ≅ w ⊙ₗ F.obj m,
      (∀ {w w' : W} (f : w ⟶ w'),
        F.map (f ⊵ₗ m) ≫ (γ w').hom = (γ w).hom ≫ f ⊵ₗ F.obj m) ∧
      ∀ x, (γ (U.obj x)).hom = F.map (ρ x m).inv ≫ (σ x m).hom := by
    intro m
    obtain ⟨γ, hγ⟩ := hU.exists_natIso (h₁ m) (h₂ m)
      (fun x => F.mapIso (ρ x m).symm ≪≫ σ x m) (fun {x x'} f => by
        change F.map (U.map f ⊵ₗ m) ≫ F.map (ρ x' m).inv ≫ (σ x' m).hom =
          (F.map (ρ x m).inv ≫ (σ x m).hom) ≫ U.map f ⊵ₗ F.obj m
        have n : U.map f ⊵ₗ m ≫ (ρ x' m).inv = (ρ x m).inv ≫ f ⊵ₗ m := by
          rw [Iso.comp_inv_eq, Category.assoc, ρl, Iso.inv_hom_id_assoc]
        rw [← F.map_comp_assoc, n, F.map_comp_assoc, Category.assoc, σl])
    exact ⟨fun w => γ.app w, fun f => γ.hom.naturality f, hγ⟩
  choose γ nat₂ hγ using key
  have nat₁ : ∀ {m m' : M} (g : m ⟶ m') (w : W),
      F.map (w ⊴ₗ g) ≫ (γ m' w).hom = (γ m w).hom ≫ w ⊴ₗ F.map g := by
    intro m m' g w
    have e₁ : ∀ {w₁ w₂ : W} (f : w₁ ⟶ w₂),
        F.map (f ⊵ₗ m) ≫ F.map (w₂ ⊴ₗ g) ≫ (γ m' w₂).hom =
          (F.map (w₁ ⊴ₗ g) ≫ (γ m' w₁).hom) ≫ f ⊵ₗ F.obj m' := fun f => by
      rw [← F.map_comp_assoc, ← MonoidalLeftAction.action_exchange, F.map_comp_assoc, nat₂,
        Category.assoc]
    have e₂ : ∀ {w₁ w₂ : W} (f : w₁ ⟶ w₂),
        F.map (f ⊵ₗ m) ≫ (γ m w₂).hom ≫ w₂ ⊴ₗ F.map g =
          ((γ m w₁).hom ≫ w₁ ⊴ₗ F.map g) ≫ f ⊵ₗ F.obj m' := fun f => by
      rw [reassoc_of% (nat₂ m f), ← MonoidalLeftAction.action_exchange, Category.assoc]
    let a : (MonoidalLeftAction.curriedAction W M).flip.obj m ⋙ F ⟶
        (MonoidalLeftAction.curriedAction W L).flip.obj (F.obj m') :=
      { app := fun w => F.map (w ⊴ₗ g) ≫ (γ m' w).hom
        naturality := fun _ _ f => e₁ f }
    let b : (MonoidalLeftAction.curriedAction W M).flip.obj m ⋙ F ⟶
        (MonoidalLeftAction.curriedAction W L).flip.obj (F.obj m') :=
      { app := fun w => (γ m w).hom ≫ w ⊴ₗ F.map g
        naturality := fun _ _ f => e₂ f }
    refine congr_app (hU.natTrans_ext (h₁ m) (h₂ m') (γ := a) (γ' := b) fun x => ?_) w
    change F.map (U.obj x ⊴ₗ g) ≫ (γ m' (U.obj x)).hom =
      (γ m (U.obj x)).hom ≫ U.obj x ⊴ₗ F.map g
    have n : U.obj x ⊴ₗ g ≫ (ρ x m').inv = (ρ x m).inv ≫ x ⊴ₗ g := by
      rw [Iso.comp_inv_eq, Category.assoc, ρr, Iso.inv_hom_id_assoc]
    rw [hγ, hγ, ← F.map_comp_assoc, n, F.map_comp_assoc, Category.assoc, σr]
  have assoc : ∀ (w w' : W) (m : M),
      (γ m (w ⊗ w')).hom ≫ (αₗ w w' (F.obj m)).hom =
        F.map (αₗ w w' m).hom ≫ (γ (w' ⊙ₗ m) w).hom ≫ w ⊴ₗ (γ m w').hom := by
    intro w w' m
    have a₁ : ∀ (w : W) {w₁ w₂ : W} (f : w₁ ⟶ w₂),
        F.map ((w ◁ f) ⊵ₗ m) ≫ (γ m (w ⊗ w₂)).hom ≫ (αₗ w w₂ (F.obj m)).hom =
          ((γ m (w ⊗ w₁)).hom ≫ (αₗ w w₁ (F.obj m)).hom) ≫ w ⊴ₗ (f ⊵ₗ F.obj m) :=
        fun w w₁ w₂ f => by
      rw [reassoc_of% (nat₂ m (w ◁ f)), Category.assoc]
      simp
    have a₂ : ∀ {w₁ w₂ : W} (f : w₁ ⟶ w₂) (w' : W),
        F.map ((f ▷ w') ⊵ₗ m) ≫ (γ m (w₂ ⊗ w')).hom ≫ (αₗ w₂ w' (F.obj m)).hom =
          ((γ m (w₁ ⊗ w')).hom ≫ (αₗ w₁ w' (F.obj m)).hom) ≫ f ⊵ₗ (w' ⊙ₗ F.obj m) :=
        fun {w₁ w₂} f w' => by
      rw [reassoc_of% (nat₂ m (f ▷ w')), Category.assoc]
      simp
    have b₁ : ∀ (w : W) {w₁ w₂ : W} (f : w₁ ⟶ w₂),
        F.map ((w ◁ f) ⊵ₗ m) ≫ F.map (αₗ w w₂ m).hom ≫ (γ (w₂ ⊙ₗ m) w).hom ≫
            w ⊴ₗ (γ m w₂).hom =
          (F.map (αₗ w w₁ m).hom ≫ (γ (w₁ ⊙ₗ m) w).hom ≫ w ⊴ₗ (γ m w₁).hom) ≫
              w ⊴ₗ (f ⊵ₗ F.obj m) := fun w w₁ w₂ f => by
      have e : (w ◁ f) ⊵ₗ m ≫ (αₗ w w₂ m).hom = (αₗ w w₁ m).hom ≫ w ⊴ₗ (f ⊵ₗ m) := by simp
      rw [← F.map_comp_assoc, e, F.map_comp_assoc, reassoc_of% (nat₁ (f ⊵ₗ m) w),
        ← MonoidalLeftAction.actionHomRight_comp, nat₂, MonoidalLeftAction.actionHomRight_comp]
      simp only [Category.assoc]
    have b₂ : ∀ {w₁ w₂ : W} (f : w₁ ⟶ w₂) (w' : W),
        F.map ((f ▷ w') ⊵ₗ m) ≫ F.map (αₗ w₂ w' m).hom ≫ (γ (w' ⊙ₗ m) w₂).hom ≫
            w₂ ⊴ₗ (γ m w').hom =
          (F.map (αₗ w₁ w' m).hom ≫ (γ (w' ⊙ₗ m) w₁).hom ≫ w₁ ⊴ₗ (γ m w').hom) ≫
              f ⊵ₗ (w' ⊙ₗ F.obj m) := fun {w₁ w₂} f w' => by
      have e : (f ▷ w') ⊵ₗ m ≫ (αₗ w₂ w' m).hom = (αₗ w₁ w' m).hom ≫ f ⊵ₗ (w' ⊙ₗ m) := by simp
      rw [← F.map_comp_assoc, e, F.map_comp_assoc, reassoc_of% (nat₂ (w' ⊙ₗ m) f),
        ← MonoidalLeftAction.action_exchange]
      simp only [Category.assoc]
    let S : W ⥤ W ⥤ L := curriedTensor W ⋙ (Functor.whiskeringRight W W L).obj
      ((MonoidalLeftAction.curriedAction W M).flip.obj m ⋙ F)
    let T : W ⥤ W ⥤ L := MonoidalLeftAction.curriedAction W L ⋙
      (Functor.whiskeringLeft W L L).obj ((MonoidalLeftAction.curriedAction W L).flip.obj (F.obj m))
    let a : S ⟶ T :=
      { app := fun w =>
          { app := fun w' => (γ m (w ⊗ w')).hom ≫ (αₗ w w' (F.obj m)).hom
            naturality := fun _ _ f => a₁ w f }
        naturality := fun _ _ f => NatTrans.ext (funext fun w' => a₂ f w') }
    let b : S ⟶ T :=
      { app := fun w =>
          { app := fun w' =>
              F.map (αₗ w w' m).hom ≫ (γ (w' ⊙ₗ m) w).hom ≫ w ⊴ₗ (γ m w').hom
            naturality := fun _ _ f => b₁ w f }
        naturality := fun _ _ f => NatTrans.ext (funext fun w' => b₂ f w') }
    have hS : PrTensor.IsCocontinuousBilinear k S :=
      ⟨fun w => (hW.1 w).comp k (h₁ m), fun w => (hW.2 w).comp k (h₁ m)⟩
    have hT : PrTensor.IsCocontinuousBilinear k T :=
      ⟨fun w => (h₂ m).comp k (hL.1 w), fun w' => hL.2 (w' ⊙ₗ F.obj m)⟩
    have hab : a = b := hU.natTrans_ext₂ hU hS hT fun x x' => by
      change (γ m (U.obj x ⊗ U.obj x')).hom ≫ (αₗ (U.obj x) (U.obj x') (F.obj m)).hom =
        F.map (αₗ (U.obj x) (U.obj x') m).hom ≫ (γ (U.obj x' ⊙ₗ m) (U.obj x)).hom ≫
          U.obj x ⊴ₗ (γ m (U.obj x')).hom
      have N := nat₂ m (δ U x x')
      have P := nat₁ (ρ x' m).inv (U.obj x)
      have A := σa x x' m
      have R := congrArg F.map (ρa x x' m)
      simp only [Functor.map_comp] at R
      rw [← cancel_epi (F.map (δ U x x' ⊵ₗ m)), reassoc_of% N, hγ,
        ← cancel_epi (F.map (ρ (x ⊗ x') m).hom)]
      simp only [Category.assoc]
      rw [← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp, A, reassoc_of% R,
        hγ m x', MonoidalLeftAction.actionHomRight_comp, reassoc_of% (P.symm),
        ← F.map_comp_assoc (U.obj x ⊴ₗ (ρ x' m).hom), ← MonoidalLeftAction.actionHomRight_comp,
        Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, F.map_id, Category.id_comp, hγ,
        Category.assoc, ← F.map_comp_assoc (ρ x (x' ⊙ₗ m)).hom, Iso.hom_inv_id]
      simp
    exact congr_app (congr_app hab w) w'
  have unit : ∀ m : M, (γ m (𝟙_ W)).hom ≫ (λₗ (F.obj m)).hom = F.map (λₗ m).hom := by
    intro m
    have N := nat₂ m (η U)
    have R := congrArg F.map (ρu m)
    simp only [Functor.map_comp] at R
    rw [← cancel_epi (F.map (η U ⊵ₗ m)), reassoc_of% N, hγ,
      ← cancel_epi (F.map (ρ (𝟙_ X) m).hom), R]
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp, σu]
  refine ⟨{ iso := fun w m => γ m w
            naturality_left := fun f m => nat₂ m f
            naturality_right := fun w _ _ g => nat₁ g w
            associativity := fun w w' m => by simpa using assoc w w' m
            unitality := fun m => by simpa using unit m }, fun x m => ?_⟩
  change F.map (r.iso x m).hom ≫ (γ m (U.obj x)).hom = _
  rw [hρ, hσ, hγ, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp]

end Published2.Links.ModuleCategory
