/-
Bimodule categories restricted along a monoidal equivalence, and the two actions of the centre.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.KongZheng.UniverseLift
import Canon.TensorCat.BimoduleCentreFactors
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Restriction of bimodule categories and the actions of the centre

Let `e` be a monoidal equivalence from a finite tensor category `C` to a small one `C₀`. A small
bimodule category `M₀` over `C₀` becomes one over `C`, on which a central object `z` of `C` acts as
its image in the centre of `C₀`.

* `FurtherTheory.CentreAutoequivalence.restrict`: both actions restricted along a functor.
* `FurtherTheory.CentreAutoequivalence.restrictSmall`: the bimodule category over `C` given by `M₀`.
* `FurtherTheory.CentreAutoequivalence.exists_iso_restrictSmall`: a monoidal comparison of the
  right action of the centre with the left one passes from `M₀` to it.
* `FurtherTheory.CentreAutoequivalence.exists_actCenterMap_restrictSmall`: so does fullness of the
  left action.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.CenterTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe w v u

namespace FurtherTheory.CentreAutoequivalence

variable {k : Type w} [Field k]

section Restrict

variable {C C' : FinTensorCat.{w, v, u} k} (U : C.carrier ⥤ C'.carrier) [U.Monoidal]
  (M : FinBimodCat k C' C')

attribute [local instance] endofunctorMonoidalCategory in
/-- The left action restricted along `U`. -/
@[instance_reducible]
def restrictLeftAction : MonoidalLeftAction C.carrier M.carrier :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (U ⋙ MonoidalLeftAction.curriedActionMop C'.carrier M.carrier)

attribute [local instance] endofunctorMonoidalCategory in
/-- The right action restricted along `U`. -/
@[instance_reducible]
def restrictRightAction : MonoidalRightAction C.carrier M.carrier :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (U ⋙ MonoidalRightAction.curriedAction C'.carrier M.carrier)

/-- The middle associators of a bimodule category with both actions restricted. -/
@[instance_reducible]
def restrictBimodule :
    letI := restrictLeftAction U M
    letI := restrictRightAction U M
    BimoduleCategory C.carrier C.carrier M.carrier :=
  letI := restrictLeftAction U M
  letI := restrictRightAction U M
  { middleAssocIso := fun a m b => BimoduleCategory.middleAssocIso (U.obj a) m (U.obj b)
    middleAssocIso_hom_naturality := fun f g h => by
      have e := BimoduleCategory.middleAssocIso_hom_naturality (U.map f) g (U.map h)
      simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] at e
      exact e
    pentagon_left := fun a a' m b => by
      change (δ U a a' ⊵ₗ m ≫ (αₗ (U.obj a) (U.obj a') m).hom) ⊵ᵣ U.obj b ≫ _ ≫ _ =
        _ ≫ δ U a a' ⊵ₗ (m ⊙ᵣ U.obj b) ≫ (αₗ (U.obj a) (U.obj a') (m ⊙ᵣ U.obj b)).hom
      rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
        ← reassoc_of% (BimoduleCategory.actionHomLeft_middleAssocIso_hom (δ U a a') m (U.obj b)),
        ← BimoduleCategory.pentagon_left]
      rfl
    pentagon_right := fun a m b b' => by
      change _ ≫ U.obj a ⊴ₗ (m ⊴ᵣ δ U b b' ≫ (αᵣ m (U.obj b) (U.obj b')).hom) =
        ((U.obj a ⊙ₗ m) ⊴ᵣ δ U b b' ≫ (αᵣ (U.obj a ⊙ₗ m) (U.obj b) (U.obj b')).hom) ≫ _ ≫ _
      rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
        ← reassoc_of% (BimoduleCategory.actionHomRight_middleAssocIso_hom (U.obj a) m (δ U b b')),
        BimoduleCategory.pentagon_right]
      rfl
    triangle_left := fun m b => by
      change _ ≫ η U ⊵ₗ (m ⊙ᵣ U.obj b) ≫ (λₗ (m ⊙ᵣ U.obj b)).hom =
        (η U ⊵ₗ m ≫ (λₗ m).hom) ⊵ᵣ U.obj b
      rw [MonoidalRightAction.comp_actionHomLeft, ← BimoduleCategory.triangle_left,
        reassoc_of% (BimoduleCategory.actionHomLeft_middleAssocIso_hom (η U) m (U.obj b))]
    triangle_right := fun a m => by
      change _ ≫ U.obj a ⊴ₗ (m ⊴ᵣ η U ≫ (ρᵣ m).hom) =
        (U.obj a ⊙ₗ m) ⊴ᵣ η U ≫ (ρᵣ (U.obj a ⊙ₗ m)).hom
      rw [MonoidalLeftAction.actionHomRight_comp, ← BimoduleCategory.triangle_right,
        reassoc_of% (BimoduleCategory.actionHomRight_middleAssocIso_hom (U.obj a) m (η U))] }

/-- The bimodule category `M` with both actions restricted along `U`. -/
@[reducible]
def restrict (hU : IsRightExactLinear k U) : FinBimodCat k C C where
  carrier := M.carrier
  leftAction := restrictLeftAction U M
  rightAction := restrictRightAction U M
  bimodule := restrictBimodule U M
  isFiniteAbelian := M.isFiniteAbelian
  leftAction_bilinear :=
    ⟨fun a => M.leftAction_bilinear.1 (U.obj a), fun m => hU.comp (M.leftAction_bilinear.2 m)⟩
  rightAction_bilinear :=
    ⟨fun a => M.rightAction_bilinear.1 (U.obj a), fun m => hU.comp (M.rightAction_bilinear.2 m)⟩

end Restrict

variable {C : FinTensorCat.{w, v, v + 1} k} {C₀ : FinTensorCat.{w, v, v} k}
  (e : C.carrier ≌ C₀.carrier)

section Generate

variable {M₀ : FinBimodCat k C₀ C₀} {F G : M₀ ⟶ M₀} (η : F.toFunctor ⟶ G.toFunctor)

include e

/-- A transformation that commutes with the left lineators at the images of the objects of `C`
commutes with all of them. -/
theorem left_of_functor_obj (h : ∀ (c : C.carrier) (m : M₀.carrier),
      δₗ F.toFunctor (e.functor.obj c) m ≫ e.functor.obj c ⊴ₗ η.app m =
        η.app (e.functor.obj c ⊙ₗ m) ≫ δₗ G.toFunctor (e.functor.obj c) m)
    (c : C₀.carrier) (m : M₀.carrier) :
    δₗ F.toFunctor c m ≫ c ⊴ₗ η.app m = η.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m := by
  let i : e.functor.obj (e.inverse.obj c) ⟶ c := e.counitIso.hom.app c
  have : IsIso i := inferInstanceAs (IsIso (e.counitIso.hom.app c))
  rw [← cancel_epi (F.toFunctor.map (i ⊵ₗ m)), δₗ_naturality_left_assoc,
    ← MonoidalLeftAction.action_exchange, reassoc_of% (h _ m), η.naturality_assoc,
    δₗ_naturality_left]

/-- A transformation that commutes with the right lineators at the images of the objects of `C`
commutes with all of them. -/
theorem right_of_functor_obj (h : ∀ (m : M₀.carrier) (d : C.carrier),
      δᵣ F.toFunctor m (e.functor.obj d) ≫ η.app m ⊵ᵣ e.functor.obj d =
        η.app (m ⊙ᵣ e.functor.obj d) ≫ δᵣ G.toFunctor m (e.functor.obj d))
    (m : M₀.carrier) (d : C₀.carrier) :
    δᵣ F.toFunctor m d ≫ η.app m ⊵ᵣ d = η.app (m ⊙ᵣ d) ≫ δᵣ G.toFunctor m d := by
  let i : e.functor.obj (e.inverse.obj d) ⟶ d := e.counitIso.hom.app d
  have : IsIso i := inferInstanceAs (IsIso (e.counitIso.hom.app d))
  rw [← cancel_epi (F.toFunctor.map (m ⊴ᵣ i)), δᵣ_naturality_right_assoc,
    MonoidalRightAction.action_exchange, reassoc_of% (h m _), η.naturality_assoc,
    δᵣ_naturality_right]

end Generate

variable [e.functor.Monoidal] (M₀ : FinBimodCat k C₀ C₀)
  (he : IsRightExactLinear k (e.functor ⋙ C₀.uliftUp))

/-- The bimodule category over `C` given by a small bimodule category over `C₀`. -/
abbrev restrictSmall : FinBimodCat k C C :=
  restrict (e.functor ⋙ C₀.uliftUp) M₀.ulift he

/-- The left lineators of a central object acting from the left are those of its image. -/
theorem δₗ_actCenterObj_restrictSmall (z : Center C.carrier) (c : C.carrier) (m : M₀.carrier) :
    (δₗ ((restrictSmall e M₀ he).actCenterObj z).toFunctor c
      (⟨m⟩ : (restrictSmall e M₀ he).carrier) : _) =
      (show _ from δₗ (M₀.actCenterObj ((centerFunctor e).obj z)).toFunctor
        (e.functor.obj c) m) := by
  let E := e.functor
  change ((αₗ (E.obj z.1) (E.obj c) m).inv ≫ (𝟙 _ ≫ μ E z.1 c) ⊵ₗ m) ≫ E.map (z.2.β c).hom ⊵ₗ m ≫
      (δ E c z.1 ≫ 𝟙 _) ⊵ₗ m ≫ (αₗ (E.obj c) (E.obj z.1) m).hom =
    (αₗ (E.obj z.1) (E.obj c) m).inv ≫ (pushIso e z.2 (E.obj c)).hom ⊵ₗ m ≫
      (αₗ (E.obj c) (E.obj z.1) m).hom
  rw [pushIso_functor_obj]
  simp [E]

/-- The right lineators of a central object acting from the right are those of its image. -/
theorem δᵣ_actCenterRightObj_restrictSmall (z : Center C.carrier) (m : M₀.carrier)
    (d : C.carrier) :
    (δᵣ ((restrictSmall e M₀ he).actCenterRightObj z).toFunctor
      (⟨m⟩ : (restrictSmall e M₀ he).carrier) d : _) =
      (show _ from δᵣ (M₀.actCenterRightObj ((centerFunctor e).obj z)).toFunctor m
        (e.functor.obj d)) := by
  let E := e.functor
  change ((αᵣ m (E.obj d) (E.obj z.1)).inv ≫ m ⊴ᵣ (𝟙 _ ≫ μ E d z.1)) ≫
      m ⊴ᵣ E.map (z.2.β d).inv ≫ m ⊴ᵣ (δ E z.1 d ≫ 𝟙 _) ≫ (αᵣ m (E.obj z.1) (E.obj d)).hom =
    (αᵣ m (E.obj d) (E.obj z.1)).inv ≫ m ⊴ᵣ (pushIso e z.2 (E.obj d)).inv ≫
      (αᵣ m (E.obj z.1) (E.obj d)).hom
  have h : (pushIso e z.2 (E.obj d)).inv = μ E d z.1 ≫ E.map (z.2.β d).inv ≫ δ E z.1 d := by
    rw [← cancel_epi (pushIso e z.2 (E.obj d)).hom, Iso.hom_inv_id, pushIso_functor_obj]
    simp [E, ← Functor.map_comp_assoc]
  rw [h]
  simp [E]

/-- If the centre of `C₀` acts fully on `M₀` from the left, so does the centre of `C`. -/
theorem exists_actCenterMap_restrictSmall
    (h : ∀ {z z' : Center C₀.carrier} (η : M₀.actCenterObj z ⟶ M₀.actCenterObj z'),
      ∃ f : z ⟶ z', M₀.actCenterMap f = η) {z z' : Center C.carrier}
    (η : (restrictSmall e M₀ he).actCenterObj z ⟶ (restrictSmall e M₀ he).actCenterObj z') :
    ∃ f : z ⟶ z', (restrictSmall e M₀ he).actCenterMap f = η := by
  let η₀ : (M₀.actCenterObj ((centerFunctor e).obj z)).toFunctor ⟶
      (M₀.actCenterObj ((centerFunctor e).obj z')).toFunctor :=
    { app := fun m => η.1.app ⟨m⟩
      naturality := fun {m m'} g => η.1.naturality (X := ⟨m⟩) (Y := ⟨m'⟩) g }
  obtain ⟨f, hf⟩ := h (⟨η₀, left_of_functor_obj e η₀ fun c m =>
      (congrArg (· ≫ _) (δₗ_actCenterObj_restrictSmall e M₀ he z c m)).symm.trans
        ((η.2.1 c ⟨m⟩).trans
          (congrArg (_ ≫ ·) (δₗ_actCenterObj_restrictSmall e M₀ he z' c m))),
    right_of_functor_obj e η₀ fun m d => η.2.2 ⟨m⟩ d⟩ :
      M₀.actCenterObj ((centerFunctor e).obj z) ⟶ M₀.actCenterObj ((centerFunctor e).obj z'))
  obtain ⟨g, rfl⟩ := (centerFunctor e).map_surjective f
  refine ⟨g, BimoduleFunctor.hom_ext ?_⟩
  ext m
  exact congrArg (fun t => t.1.app m.down) hf

/-- The functor between the centres given by `e`. -/
abbrev centreFunctor : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C₀.carrier := centerFunctor e

/-- The functor between the centres is braided. -/
instance centreFunctorBraided : (centreFunctor e).Braided := centerFunctorBraided e

/-- A monoidal comparison of the two actions of the centre, read over `C₀`, gives one over `C`. -/
theorem exists_iso_restrictSmall (α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier)
    [α.Monoidal]
    (ψ : (α ⋙ centreFunctor e) ⋙ M₀.leftCentreFunctor ⋙ DrinfeldCenter.forget M₀.oppositeEndCat ≅
      centreFunctor e ⋙ M₀.rightCentreFunctor ⋙ DrinfeldCenter.forget M₀.oppositeEndCat)
    [NatTrans.IsMonoidal ψ.hom] :
    ∃ φ : α ⋙ (restrictSmall e M₀ he).leftCentreFunctor ⋙
        DrinfeldCenter.forget (restrictSmall e M₀ he).oppositeEndCat ≅
      (restrictSmall e M₀ he).rightCentreFunctor ⋙
        DrinfeldCenter.forget (restrictSmall e M₀ he).oppositeEndCat,
      NatTrans.IsMonoidal φ.hom := by
  let M := restrictSmall e M₀ he
  let t (w : DrinfeldCenter C.carrier) : M₀.actCenterObj ((centreFunctor e).obj (α.obj w)) ≅
      M₀.actCenterRightObj ((centreFunctor e).obj w) := ψ.app w
  let t' (w : DrinfeldCenter C.carrier) : M.actCenterObj (α.obj w) ≅ M.actCenterRightObj w :=
    FinBimodCat.isoMk₂ (M := M) (N := M) (F := M.actCenterObj (α.obj w))
      (G := M.actCenterRightObj w)
      (fun m => uliftIso ⟨(t w).hom.1.app m.down, (t w).inv.1.app m.down,
        congrArg (fun f => f.1.app m.down) (t w).hom_inv_id,
        congrArg (fun f => f.1.app m.down) (t w).inv_hom_id⟩)
      (fun {m m'} g => (t w).hom.1.naturality g)
      (fun c m =>
        (congrArg (· ≫ _) (δₗ_actCenterObj_restrictSmall e M₀ he (α.obj w) c m.down)).trans
          ((t w).hom.2.1 (e.functor.obj c) m.down))
      (fun m d => ((t w).hom.2.2 m.down (e.functor.obj d)).trans
        (congrArg (_ ≫ ·) (δᵣ_actCenterRightObj_restrictSmall e M₀ he w m.down d)).symm)
  let φ : α ⋙ M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
      M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat :=
    NatIso.ofComponents t' fun {w w'} f => BimoduleFunctor.hom_ext (by
      ext m
      exact congrArg (fun η => η.1.app m.down) (ψ.hom.naturality f))
  let E := e.functor
  refine ⟨φ, BimoduleFunctor.hom_ext ?_, fun a b => BimoduleFunctor.hom_ext ?_⟩
  · ext m
    have h := NatTrans.IsMonoidal.unit (τ := ψ.hom)
    simp only [comp_ε] at h ⊢
    replace h := congrArg (fun η => η.1.app m.down) h
    have h₁ {x : C.carrier} (f : 𝟙_ C.carrier ⟶ x) :
        (𝟙 m.down ≫ (λₗ m.down).inv ≫ (𝟙 _ ≫ ε E) ⊵ₗ m.down) ≫ E.map f ⊵ₗ m.down =
          (𝟙 m.down ≫ (λₗ m.down).inv) ≫ (ε E ≫ E.map f) ⊵ₗ m.down := by simp
    have h₂ : (𝟙 m.down ≫ (ρᵣ m.down).inv) ≫ m.down ⊴ᵣ ε E =
        𝟙 m.down ≫ (ρᵣ m.down).inv ≫ m.down ⊴ᵣ (𝟙 _ ≫ ε E) := by simp
    exact (congrArg (· ≫ (t (𝟙_ _)).hom.1.app m.down) (h₁ (ε α).f)).trans (h.trans h₂)
  · ext m
    have h := NatTrans.IsMonoidal.tensor (τ := ψ.hom) a b
    simp only [comp_μ] at h ⊢
    replace h := congrArg (fun η => η.1.app m.down) h
    have h₁ {x : C.carrier} (f : (α.obj a).1 ⊗ (α.obj b).1 ⟶ x) :
        (𝟙 _ ≫ ((αₗ (E.obj (α.obj b).1) (E.obj (α.obj a).1) m.down).inv ≫
          (𝟙 _ ≫ μ E (α.obj b).1 (α.obj a).1) ⊵ₗ m.down) ≫
            E.map ((α.obj b).2.β (α.obj a).1).hom ⊵ₗ m.down) ≫ E.map f ⊵ₗ m.down =
        (𝟙 _ ≫ (αₗ (E.obj (α.obj b).1) (E.obj (α.obj a).1) m.down).inv ≫
          (pushIso e (α.obj b).2 (E.obj (α.obj a).1)).hom ⊵ₗ m.down) ≫
            (μ E (α.obj a).1 (α.obj b).1 ≫ E.map f) ⊵ₗ m.down := by
      rw [pushIso_functor_obj]
      simp [E, ← MonoidalLeftAction.comp_actionHomLeft]
    have h₂ : (𝟙 _ ≫ (αᵣ m.down (E.obj a.1) (E.obj b.1)).inv) ≫ m.down ⊴ᵣ μ E a.1 b.1 =
        𝟙 _ ≫ (αᵣ m.down (E.obj a.1) (E.obj b.1)).inv ≫ m.down ⊴ᵣ (𝟙 _ ≫ μ E a.1 b.1) := by simp
    exact (congrArg (· ≫ (t (a ⊗ b)).hom.1.app m.down) (h₁ (μ α a b).f)).trans
      (h.trans (congrArg ((ψ.hom.app a ⊗ₘ ψ.hom.app b).1.app m.down ≫ ·) h₂))

end FurtherTheory.CentreAutoequivalence
