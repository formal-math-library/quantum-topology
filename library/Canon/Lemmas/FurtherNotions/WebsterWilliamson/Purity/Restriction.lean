import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.InverseImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.LocalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle

/-!
# Inverse images, closed subsets and twists

The inverse image of complexes of sheaves with Frobenius maps commutes with the restriction to a
closed subset. If it preserves complexes without derived sections supported in a closed subset, it
commutes with these sections too. The inverse image of a twisted constant sheaf is the twisted
constant sheaf.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_restrict_restrict_iso`: two restrictions.
* `FurtherNotions.WebsterWilliamson.nonempty_pullback_restrict_iso`
* `FurtherNotions.WebsterWilliamson.nonempty_restrict_pullback_support_iso`
* `FurtherNotions.WebsterWilliamson.nonempty_pullback_twistedConstant_iso`
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions.WebsterWilliamson

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X Y : TopCat.{0}} {φ : X ⟶ X} {ψ : Y ⟶ Y}

section Restrict

variable (Z : InvariantClosed φ)

/-- A complex that is supported in a closed subset and receives a map from `E` that is invertible on
the stalks there is the restriction of `E`. -/
theorem nonempty_restrict_iso {E G : DerivedCategory.Plus (FrobeniusSheaf φ)} (g : E ⟶ G)
    (hG : HasStalksInPlus (Z.1 : Set X) ((forgetPlus φ).obj G))
    (hg : ∀ x ∈ Z.1, IsIso ((stalkPlus ℂ x).map ((forgetPlus φ).map g))) :
    Nonempty ((restrict Z.toSet).rightDerivedFunctorPlus.obj E ≅ G) := by
  obtain ⟨j, hj⟩ := exists_forget_restrictMap Z
  have h₁ : IsIso ((restrict Z.toSet).rightDerivedFunctorPlus.map g) := by
    have : IsIso ((forgetPlus φ).map ((restrict Z.toSet).rightDerivedFunctorPlus.map g)) :=
      (NatIso.isIso_map_iff j g).2 (isIso_cutClosedPlus_map Z.1 _ hg)
    exact isIso_of_reflects_iso _ (forgetPlus φ)
  have h₂ : IsIso ((restrictMap Z).app G) := by
    have h := isIso_cutClosedPlusMap Z.1 hG
    rw [← hj] at h
    have : IsIso ((forgetPlus φ).map ((restrictMap Z).app G)) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (j.app G).isIso_hom h
    exact isIso_of_reflects_iso _ (forgetPlus φ)
  exact ⟨@asIso _ _ _ _ _ h₁ ≪≫ (@asIso _ _ _ _ _ h₂).symm⟩

/-- The restriction is supported in the closed subset. -/
theorem hasStalksIn_restrict (E : DerivedCategory.Plus (FrobeniusSheaf φ)) :
    HasStalksInPlus (Z.1 : Set X)
      ((forgetPlus φ).obj ((restrict Z.toSet).rightDerivedFunctorPlus.obj E)) :=
  (exists_forget_restrictMap Z).elim fun j _ x hx ↦
    (hasStalksIn_cutClosedPlus Z.1 ((forgetPlus φ).obj E) x hx).of_iso
      ((stalkPlus ℂ x).mapIso (j.app E))

/-- The map to the restriction is invertible on the stalks in the closed subset. -/
theorem isIso_stalk_restrictMap (E : DerivedCategory.Plus (FrobeniusSheaf φ)) {x : X}
    (hx : x ∈ Z.1) : IsIso ((stalkPlus ℂ x).map ((forgetPlus φ).map ((restrictMap Z).app E))) :=
  (exists_forget_restrictMap Z).elim fun j hj ↦ by
    have h := isIso_stalk_cutClosedPlusMap Z.1 hx ((forgetPlus φ).obj E)
    rw [← hj, Functor.map_comp] at h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
      ((stalkPlus ℂ x).mapIso (j.app E)).isIso_hom h

variable {Z} in
/-- The restriction to one closed subset and then to another one is the restriction to the
intersection. -/
theorem nonempty_restrict_restrict_iso {S T : InvariantClosed φ} (h : S.1 = Z.1 ⊓ T.1)
    (E : DerivedCategory.Plus (FrobeniusSheaf φ)) :
    Nonempty ((restrict S.toSet).rightDerivedFunctorPlus.obj E ≅
      (restrict T.toSet).rightDerivedFunctorPlus.obj
        ((restrict Z.toSet).rightDerivedFunctorPlus.obj E)) := by
  let F := (restrict Z.toSet).rightDerivedFunctorPlus.obj E
  have hS (x : X) : x ∈ S.1 ↔ x ∈ Z.1 ∧ x ∈ T.1 := by
    rw [h]
    exact Iff.rfl
  refine nonempty_restrict_iso _ ((restrictMap Z).app E ≫ (restrictMap T).app F) (fun x hx ↦ ?_)
    fun x hx ↦ ?_
  · by_cases h : x ∈ T.1
    · have := isIso_stalk_restrictMap T F h
      exact (hasStalksIn_restrict Z E x fun h' ↦ hx ((hS x).2 ⟨h', h⟩)).of_iso
        (asIso ((stalkPlus ℂ x).map ((forgetPlus φ).map ((restrictMap T).app F)))).symm
    · exact hasStalksIn_restrict T F x h
  · rw [Functor.map_comp, Functor.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_stalk_restrictMap Z E ((hS x).1 hx).1)
      (isIso_stalk_restrictMap T F ((hS x).1 hx).2)

end Restrict

section Pullback

variable (f : X ⟶ Y) (hf : φ ≫ f = f ≫ ψ)

/-- The inverse image of complexes of sheaves with Frobenius maps. -/
abbrev pullbackPlus :
    DerivedCategory.Plus (FrobeniusSheaf ψ) ⥤ DerivedCategory.Plus (FrobeniusSheaf φ) :=
  (frobeniusPullback f hf).mapDerivedPlus

/-- The inverse image of complexes, without Frobenius maps. -/
def forgetPullbackIso :
    pullbackPlus f hf ⋙ forgetPlus φ ≅ forgetPlus ψ ⋙ inverseImagePlus ℂ f :=
  Functor.mapDerivedPlusSquare _ _ _ _ (Iso.refl (Endofunctor.Coalgebra.forget _ ⋙
    TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f))

/-- The inverse image of the restriction to a closed subset is the restriction to the preimage. -/
theorem nonempty_pullback_restrict_iso (Z : InvariantClosed ψ)
    (E : DerivedCategory.Plus (FrobeniusSheaf ψ)) :
    Nonempty ((restrict (preimageClosed f hf Z).toSet).rightDerivedFunctorPlus.obj
      ((pullbackPlus f hf).obj E) ≅
        (pullbackPlus f hf).obj ((restrict Z.toSet).rightDerivedFunctorPlus.obj E)) := by
  let i := forgetPullbackIso f hf
  refine nonempty_restrict_iso _ ((pullbackPlus f hf).map ((restrictMap Z).app E)) (fun x hx ↦ ?_)
    fun x hx ↦ ?_
  · exact ((hasStalksIn_restrict Z E).inverseImage f x hx).of_iso
      ((stalkPlus ℂ x).mapIso (i.app _))
  · have := isIso_stalk_restrictMap Z E (x := f x) hx
    exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight i (stalkPlus ℂ x) ≪≫
      Functor.isoWhiskerLeft (forgetPlus ψ) (inverseImageStalkPlusIso (R := ℂ) f x))
        ((restrictMap Z).app E)).2 this

end Pullback

section PullbackSupport

variable (f : X ⟶ Y) (hf : φ ≫ f = f ≫ ψ) (Z : InvariantClosed ψ)
  (E : DerivedCategory.Plus (FrobeniusSheaf ψ))

/-- The inverse image along a map that preserves complexes without derived sections supported in a
closed subset commutes with these sections. -/
theorem nonempty_pullback_support_iso (h : PreservesLocal ℂ f) :
    Nonempty ((pullbackPlus f hf).obj ((kernel (restriction Z.compl)).rightDerivedFunctorPlus.obj E)
      ≅ (kernel (restriction (preimageClosed f hf Z).compl)).rightDerivedFunctorPlus.obj
        ((pullbackPlus f hf).obj E)) :=
  (exists_support_comparison (Z := preimageClosed f hf Z) (forgetPullbackIso f hf)
    (fun _ h ↦ h.inverseImage f) (isIso_supportPlus_map (inverseImagePlus ℂ f) (h Z.1))).elim
      fun b hb ↦ ⟨(@asIso _ _ _ _ (b.app E) (hb.2 E)).symm⟩

/-- The same is true for the inverse image followed by the restriction to a closed subset `T`, if
the restriction of the map to `T` preserves these complexes. -/
theorem nonempty_restrict_pullback_support_iso (T : InvariantClosed φ)
    (h : PreservesLocal ℂ (closedIncl T.1 ≫ f)) :
    Nonempty ((restrict T.toSet).rightDerivedFunctorPlus.obj
        ((pullbackPlus f hf).obj ((kernel (restriction Z.compl)).rightDerivedFunctorPlus.obj E)) ≅
      (kernel (restriction (preimageClosed f hf Z).compl)).rightDerivedFunctorPlus.obj
        ((restrict T.toSet).rightDerivedFunctorPlus.obj ((pullbackPlus f hf).obj E))) := by
  obtain ⟨j, -⟩ := exists_forget_restrictMap T
  refine (exists_support_comparison (W := Z) (Z := preimageClosed f hf Z)
    (P := pullbackPlus f hf ⋙ (restrict T.toSet).rightDerivedFunctorPlus)
    (Q := inverseImagePlus ℂ f ⋙ cutClosedPlus ℂ T.1)
    (Functor.isoWhiskerLeft (pullbackPlus f hf) j ≪≫
      Functor.isoWhiskerRight (forgetPullbackIso f hf) (cutClosedPlus ℂ T.1)) (fun E hE x hx ↦ ?_)
      (isIso_supportPlus_map _ fun E hE ↦ ?_)).elim
        fun b hb ↦ ⟨(@asIso _ _ _ _ (b.app E) (hb.2 E)).symm⟩
  · let F := (inverseImagePlus ℂ f).obj E
    have hF : IsZero ((stalkPlus ℂ x).obj F) := hE.inverseImage f x hx
    by_cases h : x ∈ T.1
    · have := isIso_stalk_cutClosedPlusMap T.1 h F
      exact hF.of_iso (asIso ((stalkPlus ℂ x).map ((cutClosedPlusMap ℂ T.1).app F))).symm
    · exact hasStalksIn_cutClosedPlus T.1 F x h
  · let i := closedIncl T.1
    let D := Z.1.preimage f.hom.continuous
    exact (Functor.map_isZero (directImagePlus ℂ i) (h Z.1 E hE)).of_iso
      ((supportPlus ℂ D).mapIso ((cutClosedPlusIso ℂ T.1).app _) ≪≫
        (RespectsClosed.supportIso (directImageAdjunction ℂ i)
          (respectsClosed_inverseImagePlus i D)).symm.app _ ≪≫
            (directImagePlus ℂ i).mapIso ((supportPlus ℂ _).mapIso
              ((inverseImagePlusCompIso i f).app E)))

end PullbackSupport

section Twist

attribute [local instance] sheafLinear

variable (f : X ⟶ Y) (hf : φ ≫ f = f ≫ ψ)

/-- Scalars move through a linear functor. -/
theorem map_comp_smul_comp {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear ℂ C] [Linear ℂ D] (L : C ⥤ D) [L.Additive] [L.Linear ℂ] {V U : C} {T : D} (s : V ⟶ U)
    (a : L.obj U ⟶ T) (c : ℂ) :
    L.map (s ≫ (c • 𝟙 U)) ≫ a = (L.map s ≫ a) ≫ (c • 𝟙 T) := by
  simp

/-- The inverse image commutes with scaling the Frobenius map. -/
def scalePullbackIso (c : ℂ) (V : FrobeniusSheaf ψ) :
    (frobeniusPullback f hf).obj ((scale _ c).obj V) ≅
      (scale _ c).obj ((frobeniusPullback f hf).obj V) :=
  Endofunctor.Coalgebra.isoMk (Iso.refl _)
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans ((Category.comp_id _).trans
      ((map_comp_smul_comp (TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f) V.str
        ((pullbackPushforward f hf).app V.V) c).trans (Category.id_comp _).symm)))

/-- The inverse image of a twisted constant sheaf is the twisted constant sheaf. -/
theorem nonempty_pullback_twistedConstant_iso (m : ℤ) :
    Nonempty ((pullbackPlus f hf).obj (twistedConstant ψ m) ≅ twistedConstant φ m) :=
  ⟨((pullbackPlus f hf).commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso
    ((singlePlusIso (frobeniusPullback f hf)).app _ ≪≫
      (DerivedCategory.Plus.singleFunctor _ 0).mapIso (scalePullbackIso f hf _ _ ≪≫
        (scale _ _).mapIso (frobeniusPullbackConstantIso f hf)))⟩

end Twist

end FurtherNotions.WebsterWilliamson
