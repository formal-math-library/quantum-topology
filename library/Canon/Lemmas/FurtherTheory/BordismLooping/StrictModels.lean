import Canon.Lemmas.FurtherTheory.BordismLooping.CoherentMorphism
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.FusionFieldTheory.ClosedCells.ResolutionMaps
import Canon.Lemmas.FusionFieldTheory.ClosedValue.Homotopy
import Canon.Lemmas.HigherCat.CobarEvaluation
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.StrictificationPrecomp

/-!
# Homotopic maps of symmetric monoidal Segal spaces

Homotopic maps of `Γ`-objects into a symmetric monoidal Segal space have isomorphic functors on
homotopy categories, and symmetric monoidal functors in one path component have homotopic strict
models, maps of `Γ`-objects to the resolution of the target. Followed by the map to this resolution,
a symmetric monoidal functor lies in the path component of its strict model.

## Main results

* `FurtherTheory.nonempty_hoCat_map_iso_ev`
* `FurtherTheory.isSymmetricMonoidal_resolution`
* `FurtherTheory.exists_homotopy_strictify`
* `FurtherTheory.nonempty_comp_resolutionUnit_iso`
* `FurtherTheory.π₀_mk_postcompObj_resolutionUnit`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory

variable {A T T' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}

/-- Homotopic maps into a symmetric monoidal Segal space have isomorphic functors on homotopy
categories. -/
theorem nonempty_hoCat_map_iso_ev (hT : IsSymmetricMonoidal T) (β : A ⟶ pathGamma T) :
    Nonempty (hoCat.map ((β ≫ pathGamma.ev T 0).app (1 : ℕ)) ≅
      hoCat.map ((β ≫ pathGamma.ev T 1).app (1 : ℕ))) := by
  have kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K) := fun m K =>
    (hT.1 m).1.kanComplex_obj 0 K.unop
  have hw : ∀ m K, IsWeakEquivalence (((constPath T).app m).app K) := fun m K =>
    isWeakEquivalence_pathSpace_const _
  have hP : IsSymmetricMonoidal (pathGamma T) :=
    (FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise (constPath T) kT
      (fun m K => @kanComplex_pathSpace _ (kT m K)) hw).1 hT
  have := isEquivalence_hoCat_map_app hT hP (constPath T) hw
  have he : ∀ i, hoCat.map ((constPath T).app (1 : ℕ)) ⋙
      hoCat.map ((pathGamma.ev T i).app (1 : ℕ)) = 𝟭 _ := fun i => by
    rw [← hoCat.map_comp, ← NatTrans.comp_app, constPath_ev, NatTrans.id_app, hoCat.map_id]
  have hi : ∀ i, Nonempty (hoCat.map ((pathGamma.ev T i).app (1 : ℕ)) ≅
      (hoCat.map ((constPath T).app (1 : ℕ))).inv) := fun i =>
    ⟨(Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (hoCat.map ((constPath T).app (1 : ℕ))).asEquivalence.counitIso.symm _
        ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso (he i)) ≪≫
      Functor.rightUnitor _⟩
  obtain ⟨i₀⟩ := hi 0
  obtain ⟨i₁⟩ := hi 1
  rw [NatTrans.comp_app, NatTrans.comp_app, hoCat.map_comp, hoCat.map_comp]
  exact ⟨Functor.isoWhiskerLeft _ (i₀ ≪≫ i₁.symm)⟩

/-- The resolution of a symmetric monoidal Segal space is one. -/
theorem isSymmetricMonoidal_resolution (hT : IsSymmetricMonoidal T) :
    IsSymmetricMonoidal (symmMonoidalFun.resolution T) :=
  (FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise (symmMonoidalFun.resolutionUnit T)
    (fun m K => (hT.1 m).1.kanComplex_obj 0 K.unop) (fun _ _ => inferInstance)
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app T)).1 hT

/-- Symmetric monoidal functors in one path component have strict models that are homotopic. -/
theorem exists_homotopy_strictify {n : ℕ} {A T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) {Z Z' : (symmMonoidalFun A T).Obj}
    (h : SSet.π₀.mk (X := (symmMonoidalFun A T).core) Z = SSet.π₀.mk Z') :
    ∃ β : A ⟶ pathGamma (symmMonoidalFun.resolution T),
      β ≫ pathGamma.ev _ 0 = symmMonoidalFun.strictify Z ∧
      β ≫ pathGamma.ev _ 1 = symmMonoidalFun.strictify Z' := by
  have : SSet.KanComplex (symmMonoidalFun A T).core :=
    coherentNat.kanComplex_of_kanComplex fun d => kT d.1 d.2
  obtain ⟨ω⟩ := nonempty_edge_of_π₀_mk_eq (symmMonoidalFun A T).core h
  obtain ⟨β, hβ⟩ := FusionFieldTheory.exists_strictify_homotopy ω.edge
  refine ⟨β, ?_, ?_⟩
  · rw [hβ 0, ← SimplexCategory.δ_one_eq_const]
    exact congrArg symmMonoidalFun.strictify ω.src_eq
  · rw [hβ 1, ← SimplexCategory.δ_zero_eq_const]
    exact congrArg symmMonoidalFun.strictify ω.tgt_eq

/-- A functor on homotopy categories that is read off a symmetric monoidal functor `Φ` through a
levelwise weak equivalence `w` of targets is that of the strict model of `Φ`. -/
theorem nonempty_comp_resolutionUnit_iso (hT' : IsSymmetricMonoidal T') {w : T ⟶ T'}
    (hw : ∀ m K, IsWeakEquivalence ((w.app m).app K)) {Φ : (symmMonoidalFun A T).Obj} {Z : A ⟶ T'}
    (hZ : SSet.π₀.mk (X := (symmMonoidalFun A T').core) (symmMonoidalFun.postcompObj w Φ) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans Z))
    {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))}
    (γ : G ⋙ hoCat.map (w.app (1 : ℕ)) ≅ hoCat.map (Z.app (1 : ℕ))) :
    Nonempty (G ⋙ hoCat.map ((symmMonoidalFun.resolutionUnit T).app (1 : ℕ)) ≅
      hoCat.map ((symmMonoidalFun.strictify Φ).app (1 : ℕ))) := by
  have hR := isSymmetricMonoidal_resolution hT'
  let r := FusionFieldTheory.resolutionMap w
  have hu : symmMonoidalFun.resolutionUnit T ≫ r = w ≫ symmMonoidalFun.resolutionUnit T' :=
    FusionFieldTheory.resolutionUnit_comp_resolutionMap w
  have hr : ∀ m K, IsWeakEquivalence ((r.app m).app K) := fun m K => by
    refine (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app T m K).of_comp_left ?_
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, hu]
    exact (hw m K).comp (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app T' m K)
  have hS : IsSymmetricMonoidal (symmMonoidalFun.resolution T) :=
    (FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise r (fun _ _ => inferInstance)
      (fun _ _ => inferInstance) hr).2 hR
  obtain ⟨β, h₀, h₁⟩ := exists_homotopy_strictify
    (fun m K => (hT'.1 m).1.kanComplex_obj 0 K.unop) hZ
  obtain ⟨ε⟩ := nonempty_hoCat_map_iso_ev hR β
  rw [h₀, h₁, FusionFieldTheory.strictify_postcompObj, symmMonoidalFun.strictify_ofNatTrans,
    NatTrans.comp_app, NatTrans.comp_app, hoCat.map_comp, hoCat.map_comp] at ε
  have := isEquivalence_hoCat_map_app hS hR r hr
  refine ⟨((Functor.whiskeringRight _ _ _).obj (hoCat.map (r.app (1 : ℕ)))).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G (eqToIso ?_) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γ _ ≪≫ ε.symm)⟩
  rw [← hoCat.map_comp, ← hoCat.map_comp, ← NatTrans.comp_app, ← NatTrans.comp_app, hu]

/-- Restricted along the transpose of a coherent transformation, evaluation is that
transformation. -/
theorem precomp_transpose_evaluation {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}
    (Z : coherentNat F G _⦋0⦌) :
    (coherentNat.precomp (cobar.transpose Z) G).app (op ⦋0⦌) (cobar.evaluation G) = Z := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  ext r ⟨x, t, κ⟩
  refine congrArg (fun p => (Z.1 n σ).app r p) (Prod.ext ?_ (Prod.ext rfl ?_))
  · change (F.map (𝟙 σ.left)).app r ((SSet.yonedaEquiv.symm x).app r
      (SSet.stdSimplex.objEquiv.symm (𝟙 r.unop))) = x
    rw [F.map_id]
    exact SSet.yonedaEquiv.apply_symm_apply x
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by
      ext : 2
      exact Subsingleton.elim (α := Fin 1) _ _))

section Representation

variable {n : ℕ}

/-- The product with the walking cell of multi-index `0` is no more than the diagram. -/
theorem fst_pointCell (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    fst _ _ ≫ symmMonoidalFun.pointCell F = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun r => ConcreteCategory.hom_ext _ _
    fun p => ?_)
  refine Prod.ext rfl ?_
  obtain ⟨x, ⟨c⟩⟩ := p
  induction c using Quot.ind with
  | _ f => exact congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _)

/-- The map to the cobar resolution of the target that represents a symmetric monoidal functor. -/
def toCobar {A T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Φ : (symmMonoidalFun A T).Obj) :
    A ⟶ symmMonoidalFun.cobarGamma T :=
  curryHom (symmMonoidalFun.pointCell A ≫ cobar.transpose Φ)

/-- Evaluation out of the cobar resolution is universal. -/
theorem objMap_precomp_cobarEval {A T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Φ : (symmMonoidalFun A T).Obj) :
    (coherentNat.precomp (Functor.uncurry.map (toCobar Φ) ▷ _) _).app (op ⦋0⦌)
      (symmMonoidalFun.cobarEval T) = Φ := by
  have h : (Functor.uncurry.map (toCobar Φ) ▷ (CategoryTheory.Prod.snd SegalGamma
      (Fin n → SimplexCategory)ᵒᵖ ⋙ (cell n).obj (zeroIndex n))) ≫
      fst _ _ ≫ symmMonoidalFun.cobarGammaUncurry T = cobar.transpose Φ := ?_
  · refine Eq.trans ?_ (precomp_transpose_evaluation Φ)
    rw [← h, coherentNat.precomp_comp]
    rfl
  have e : Functor.uncurry.map (toCobar Φ) ≫ symmMonoidalFun.cobarGammaUncurry T =
      symmMonoidalFun.pointCell A ≫ cobar.transpose Φ := by
    ext d : 2
    exact Category.comp_id _
  exact (congrArg (fst _ _ ≫ ·) e).trans (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ cobar.transpose Φ) (fst_pointCell A))).trans (Category.id_comp _))

/-- The strict model of a symmetric monoidal functor factors through the cobar resolution. -/
theorem toCobar_comp {A T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Φ : (symmMonoidalFun A T).Obj) :
    toCobar Φ ≫ symmMonoidalFun.cobarToResolution T = symmMonoidalFun.strictify Φ := by
  ext m l : 4
  rfl

/-- The map to the cobar resolution of the target that represents a map `f` is `f` followed by the
unit. -/
theorem toCobar_ofNatTrans {A T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : A ⟶ T) :
    toCobar (symmMonoidalFun.ofNatTrans f) = f ≫ curryHom (cobar.unit (Functor.uncurry.obj T)) := by
  have h : symmMonoidalFun.pointCell A ≫
      cobar.transpose (coherentNat.ofNatTrans (fst _ _ ≫ Functor.uncurry.map f)) =
      Functor.uncurry.map f ≫ cobar.unit (Functor.uncurry.obj T) := by
    rw [cobar.transpose_ofNatTrans]
    have e : symmMonoidalFun.pointCell A ≫ fst _ _ = 𝟙 (Functor.uncurry.obj A) := lift_fst _ _
    simp only [Category.assoc]
    rw [reassoc_of% e]
  exact (congrArg curryHom h).trans (curryHom_comp f _)

/-- A symmetric monoidal functor followed by the map to the resolution of its target lies in the
path component of its strict model. -/
theorem π₀_mk_postcompObj_resolutionUnit {A T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Φ : (symmMonoidalFun A T).Obj) :
    SSet.π₀.mk (X := (symmMonoidalFun A (symmMonoidalFun.resolution T)).core)
        (symmMonoidalFun.postcompObj (symmMonoidalFun.resolutionUnit T) Φ) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (symmMonoidalFun.strictify Φ)) := by
  let η : T ⟶ symmMonoidalFun.cobarGamma T := curryHom (cobar.unit (Functor.uncurry.obj T))
  have hη : ∀ m l, IsWeakEquivalence ((η.app m).app l) := fun m l =>
    cobar.isWeakEquivalence_unit_app (Functor.uncurry.obj T) (m, l)
  have h := (isWeakEquivalence_precomp_app η hη (fun m l => inferInstance :
      ∀ m l, SSet.KanComplex (((symmMonoidalFun.resolution T).obj m).obj l))
    (op (zeroIndex n))).bijective_mapπ₀.1
    (a₁ := SSet.π₀.mk (symmMonoidalFun.postcompObj (symmMonoidalFun.resolutionUnit T)
      (symmMonoidalFun.cobarEval T)))
    (a₂ := SSet.π₀.mk (symmMonoidalFun.ofNatTrans (symmMonoidalFun.cobarToResolution T))) (by
      have e : objMap (symmMonoidalFun.precomp η T) (symmMonoidalFun.cobarEval T) =
          symmMonoidalFun.ofNatTrans (𝟙 T) := by
        rw [← objMap_precomp_cobarEval (symmMonoidalFun.ofNatTrans (𝟙 T)), toCobar_ofNatTrans,
          Category.id_comp]
        rfl
      refine congrArg SSet.π₀.mk ((congrArg (symmMonoidalFun.postcompObj
        (symmMonoidalFun.resolutionUnit T)) e).trans ?_)
      refine (postcompObj_ofNatTrans _ _).trans (Eq.trans ?_ (objMap_precomp_ofNatTrans _ _).symm)
      exact congrArg symmMonoidalFun.ofNatTrans (Category.id_comp _))
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ ((symmMonoidalFun.precomp (toCobar Φ)
    (symmMonoidalFun.resolution T)).app (op (zeroIndex n)))) h).trans ?_)
  · exact congrArg SSet.π₀.mk (congrArg (symmMonoidalFun.postcompObj
      (symmMonoidalFun.resolutionUnit T)) (objMap_precomp_cobarEval Φ)).symm
  · exact congrArg SSet.π₀.mk ((objMap_precomp_ofNatTrans _ _).trans
      (congrArg symmMonoidalFun.ofNatTrans (toCobar_comp Φ)))

end Representation

end FurtherTheory
