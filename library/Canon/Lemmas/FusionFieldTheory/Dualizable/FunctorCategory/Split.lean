/-
Idempotent bimodule transformations split.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingAction
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.FinBimodEnd

/-!
# Retracts of bimodule functors

If a functor is a retract, as a functor, of a bimodule functor between finite bimodule
categories with semisimple source and the idempotent is a bimodule transformation, then it is
a bimodule functor and the inclusion and projection are bimodule transformations.  Hence the
category of bimodule functors is idempotent complete.

## Main definitions and results

* `FusionFieldTheory.Dualizable.retractFunctor`: the retract as a bimodule functor.
* `FusionFieldTheory.Dualizable.isIdempotentComplete_hom`: idempotents split.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

namespace FusionFieldTheory.Dualizable

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}
  (F : M ⟶ N) (G : M.carrier ⥤ N.carrier) (ι : G ⟶ F.toFunctor) (π : F.toFunctor ⟶ G)
  (hιπ : ι ≫ π = 𝟙 G) (hπι : IsBimoduleTransformation C.carrier D.carrier (π ≫ ι))

section Retract

include hιπ

/-- The inclusion followed by the projection is the identity on every object. -/
@[reassoc]
theorem retract_ι_π (m : M.carrier) : ι.app m ≫ π.app m = 𝟙 (G.obj m) :=
  NatTrans.congr_app hιπ m

include hπι

/-- The inclusion followed by the left lineator is fixed by the idempotent. -/
@[reassoc]
theorem retract_left_absorb (c : C.carrier) (m : M.carrier) :
    ι.app (c ⊙ₗ m) ≫ δₗ F.toFunctor c m ≫ c ⊴ₗ π.app m ≫ c ⊴ₗ ι.app m =
      ι.app (c ⊙ₗ m) ≫ δₗ F.toFunctor c m := by
  rw [← MonoidalLeftAction.actionHomRight_comp, ← NatTrans.comp_app, hπι.1 c m,
    NatTrans.comp_app, Category.assoc, retract_ι_π_assoc F G ι π hιπ]

/-- The inclusion followed by the right lineator is fixed by the idempotent. -/
@[reassoc]
theorem retract_right_absorb (m : M.carrier) (d : D.carrier) :
    ι.app (m ⊙ᵣ d) ≫ δᵣ F.toFunctor m d ≫ π.app m ⊵ᵣ d ≫ ι.app m ⊵ᵣ d =
      ι.app (m ⊙ᵣ d) ≫ δᵣ F.toFunctor m d := by
  rw [← MonoidalRightAction.comp_actionHomLeft, ← NatTrans.comp_app, hπι.2 m d,
    NatTrans.comp_app, Category.assoc, retract_ι_π_assoc F G ι π hιπ]

/-- The left lineator of the retract. -/
def retractLeftLineator (c : C.carrier) (m : M.carrier) : G.obj (c ⊙ₗ m) ≅ c ⊙ₗ G.obj m where
  hom := ι.app (c ⊙ₗ m) ≫ δₗ F.toFunctor c m ≫ c ⊴ₗ π.app m
  inv := c ⊴ₗ ι.app m ≫ μₗ F.toFunctor c m ≫ π.app (c ⊙ₗ m)
  hom_inv_id := by
    simp only [Category.assoc, retract_left_absorb_assoc F G ι π hιπ hπι,
      Functor.LeftLinear.δₗ_comp_μₗ_assoc, retract_ι_π F G ι π hιπ]
  inv_hom_id := by
    have h : π.app (c ⊙ₗ m) ≫ ι.app (c ⊙ₗ m) ≫ δₗ F.toFunctor c m =
        δₗ F.toFunctor c m ≫ c ⊴ₗ π.app m ≫ c ⊴ₗ ι.app m := by
      rw [← MonoidalLeftAction.actionHomRight_comp, ← NatTrans.comp_app, hπι.1 c m,
        NatTrans.comp_app, Category.assoc]
    simp only [Category.assoc]
    rw [reassoc_of% h, Functor.LeftLinear.μₗ_comp_δₗ_assoc]
    simp only [← MonoidalLeftAction.actionHomRight_comp, Category.comp_id,
      retract_ι_π F G ι π hιπ, MonoidalLeftAction.actionHomRight_id]

/-- The right lineator of the retract. -/
def retractRightLineator (m : M.carrier) (d : D.carrier) : G.obj (m ⊙ᵣ d) ≅ G.obj m ⊙ᵣ d where
  hom := ι.app (m ⊙ᵣ d) ≫ δᵣ F.toFunctor m d ≫ π.app m ⊵ᵣ d
  inv := ι.app m ⊵ᵣ d ≫ μᵣ F.toFunctor m d ≫ π.app (m ⊙ᵣ d)
  hom_inv_id := by
    simp only [Category.assoc, retract_right_absorb_assoc F G ι π hιπ hπι,
      Functor.RightLinear.δᵣ_comp_μᵣ_assoc, retract_ι_π F G ι π hιπ]
  inv_hom_id := by
    have h : π.app (m ⊙ᵣ d) ≫ ι.app (m ⊙ᵣ d) ≫ δᵣ F.toFunctor m d =
        δᵣ F.toFunctor m d ≫ π.app m ⊵ᵣ d ≫ ι.app m ⊵ᵣ d := by
      rw [← MonoidalRightAction.comp_actionHomLeft, ← NatTrans.comp_app, hπι.2 m d,
        NatTrans.comp_app, Category.assoc]
    simp only [Category.assoc]
    rw [reassoc_of% h, Functor.RightLinear.μᵣ_comp_δᵣ_assoc]
    simp only [← MonoidalRightAction.comp_actionHomLeft, Category.comp_id,
      retract_ι_π F G ι π hιπ, MonoidalRightAction.id_actionHomLeft]

/-- The retract of a bimodule functor, as a bimodule functor. -/
def retractFunctor (hG : IsRightExactLinear k G) : M ⟶ N where
  toFunctor := G
  leftLinear := leftLinearOfLineator G (retractLeftLineator F G ι π hιπ hπι)
    (fun f m => by
      simp only [retractLeftLineator, Category.assoc, ι.naturality_assoc,
        δₗ_naturality_left_assoc, MonoidalLeftAction.action_exchange])
    (fun c {m m'} f => by
      simp only [retractLeftLineator, Category.assoc, ι.naturality_assoc,
        δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp, π.naturality])
    (fun c c' m => by
      simp only [retractLeftLineator, Category.assoc, ι.naturality_assoc,
        MonoidalLeftAction.actionHomRight_comp, retract_left_absorb_assoc F G ι π hιπ hπι]
      rw [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, δₗ_associativity_assoc])
    (fun m => by
      simp only [retractLeftLineator, Category.assoc]
      rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc,
        π.naturality, retract_ι_π_assoc F G ι π hιπ])
  rightLinear := rightLinearOfLineator G (retractRightLineator F G ι π hιπ hπι)
    (fun m {d d'} f => by
      simp only [retractRightLineator, Category.assoc, ι.naturality_assoc,
        δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange])
    (fun {m m'} f d => by
      simp only [retractRightLineator, Category.assoc, ι.naturality_assoc,
        δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft, π.naturality])
    (fun m d d' => by
      simp only [retractRightLineator, Category.assoc, ι.naturality_assoc,
        MonoidalRightAction.comp_actionHomLeft, retract_right_absorb_assoc F G ι π hιπ hπι]
      rw [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, δᵣ_associativity_assoc])
    (fun m => by
      simp only [retractRightLineator, Category.assoc]
      rw [← MonoidalRightAction.actionUnitIso_hom_naturality, δᵣ_unitality_hom_assoc,
        π.naturality, retract_ι_π_assoc F G ι π hιπ])
  isRightExactLinear := hG
  middle c m d := by
    change G.map _ ≫ (retractLeftLineator F G ι π hιπ hπι c (m ⊙ᵣ d)).hom ≫
        c ⊴ₗ (retractRightLineator F G ι π hιπ hπι m d).hom =
      (retractRightLineator F G ι π hιπ hπι (c ⊙ₗ m) d).hom ≫
        (retractLeftLineator F G ι π hιπ hπι c m).hom ⊵ᵣ d ≫ _
    simp only [retractLeftLineator, retractRightLineator, Category.assoc, ι.naturality_assoc,
      MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
      retract_left_absorb_assoc F G ι π hιπ hπι, retract_right_absorb_assoc F G ι π hιπ hπι,
      BimoduleCategory.middle_natural]
    rw [reassoc_of% F.middle c m d]

/-- The inclusion of the retract is a bimodule transformation. -/
theorem isBimoduleTransformation_retract_ι (hG : IsRightExactLinear k G) :
    IsBimoduleTransformation C.carrier D.carrier
      (show (retractFunctor F G ι π hιπ hπι hG).toFunctor ⟶ F.toFunctor from ι) :=
  ⟨fun c m => by
    change (retractLeftLineator F G ι π hιπ hπι c m).hom ≫ c ⊴ₗ ι.app m =
      ι.app (c ⊙ₗ m) ≫ δₗ F.toFunctor c m
    simp only [retractLeftLineator, Category.assoc, retract_left_absorb F G ι π hιπ hπι],
  fun m d => by
    change (retractRightLineator F G ι π hιπ hπι m d).hom ≫ ι.app m ⊵ᵣ d =
      ι.app (m ⊙ᵣ d) ≫ δᵣ F.toFunctor m d
    simp only [retractRightLineator, Category.assoc, retract_right_absorb F G ι π hιπ hπι]⟩

/-- The projection to the retract is a bimodule transformation. -/
theorem isBimoduleTransformation_retract_π (hG : IsRightExactLinear k G) :
    IsBimoduleTransformation C.carrier D.carrier
      (show F.toFunctor ⟶ (retractFunctor F G ι π hιπ hπι hG).toFunctor from π) :=
  ⟨fun c m => by
    change δₗ F.toFunctor c m ≫ c ⊴ₗ π.app m =
      π.app (c ⊙ₗ m) ≫ (retractLeftLineator F G ι π hιπ hπι c m).hom
    have h := congrArg (· ≫ c ⊴ₗ π.app m) (hπι.1 c m)
    simp only [NatTrans.comp_app, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
      retract_ι_π F G ι π hιπ, Category.comp_id] at h
    simpa only [retractLeftLineator, Category.assoc] using h,
  fun m d => by
    change δᵣ F.toFunctor m d ≫ π.app m ⊵ᵣ d =
      π.app (m ⊙ᵣ d) ≫ (retractRightLineator F G ι π hιπ hπι m d).hom
    have h := congrArg (· ≫ π.app m ⊵ᵣ d) (hπι.2 m d)
    simp only [NatTrans.comp_app, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
      retract_ι_π F G ι π hιπ, Category.comp_id] at h
    simpa only [retractRightLineator, Category.assoc] using h⟩

end Retract

/-- The category of bimodule functors out of a semisimple bimodule category is idempotent
complete. -/
theorem isIdempotentComplete_hom [IsSemisimple M.carrier] : IsIdempotentComplete (M ⟶ N) := by
  refine ⟨fun F e he => ?_⟩
  have := M.isFiniteAbelian
  have := N.isFiniteAbelian
  have : IsIdempotentComplete N.carrier :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have he' : ∀ m, e.1.app m ≫ e.1.app m = e.1.app m := fun m =>
    congrArg (fun η : F ⟶ F => η.1.app m) he
  choose X i p hip hpi using fun m =>
    IsIdempotentComplete.idempotents_split (F.toFunctor.obj m) (e.1.app m) (he' m)
  have hie : ∀ m, i m ≫ e.1.app m = i m := fun m => by rw [← hpi, reassoc_of% (hip m)]
  have hep : ∀ m, e.1.app m ≫ p m = p m := fun m => by
    rw [← hpi, Category.assoc, hip, Category.comp_id]
  let G : M.carrier ⥤ N.carrier :=
    { obj := X
      map := fun {a b} f => i a ≫ F.toFunctor.map f ≫ p b
      map_id := fun a => by simp [hip]
      map_comp := fun {a b c} f g => by
        simp only [Category.assoc, Functor.map_comp, reassoc_of% (hpi b)]
        rw [← NatTrans.naturality_assoc e.1 g, hep] }
  have hadd : F.toFunctor.Additive := F.isRightExactLinear.1
  have hlin : F.toFunctor.Linear k := F.isRightExactLinear.2.1
  have hGadd : G.Additive := ⟨by intros; simp [G]⟩
  have hGlin : G.Linear k := { map_smul := by intros; simp [G] }
  let ι : G ⟶ F.toFunctor :=
    { app := i
      naturality := fun a b f => by
        change (i a ≫ F.toFunctor.map f ≫ p b) ≫ i b = _
        rw [Category.assoc, Category.assoc, hpi, e.1.naturality, reassoc_of% (hie a)] }
  let π : F.toFunctor ⟶ G :=
    { app := p
      naturality := fun a b f => by
        change _ = p a ≫ i a ≫ F.toFunctor.map f ≫ p b
        rw [reassoc_of% (hpi a), ← e.1.naturality_assoc, hep] }
  have hιπ : ι ≫ π = 𝟙 G := NatTrans.ext (funext hip)
  have hπι : π ≫ ι = e.1 := NatTrans.ext (funext hpi)
  have hb : IsBimoduleTransformation C.carrier D.carrier (π ≫ ι) := hπι.symm ▸ e.2
  have hG : IsRightExactLinear k G :=
    ⟨hGadd, hGlin, preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k G⟩
  exact ⟨retractFunctor F G ι π hιπ hb hG,
    ⟨ι, isBimoduleTransformation_retract_ι F G ι π hιπ hb hG⟩,
    ⟨π, isBimoduleTransformation_retract_π F G ι π hιπ hb hG⟩,
    BimoduleFunctor.hom_ext hιπ, BimoduleFunctor.hom_ext hπι⟩

end FusionFieldTheory.Dualizable
