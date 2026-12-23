import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.FlabbySupport
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.OverInjective
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Sections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleCovers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SeveralFunctions

/-!
# Smooth base change for supports

The inverse image of an injective sheaf under a smooth map of quotient stacks is flabby, and so
acyclic for the sections with support in a closed substack. The derived sections with support
therefore commute with smooth inverse images.
-/

open CategoryTheory Opposite Abelian WebsterWilliamson QuotientStack Chart
open StatementNotions.EtaleCohomology

noncomputable section

universe w

namespace FurtherNotions.WebsterWilliamson

section

universe v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v} [Ring R]

/-- An injective sheaf has a natural retraction for every cover functor with values in covers. -/
theorem nonempty_retraction_of_injective [HasSheafify J (ModuleCat.{v} R)]
    (I : Sheaf J (ModuleCat.{v} R)) [Injective I] {X : C} (T : CoverFunctor X)
    (hT : ∀ E : Over X, Sieve.generate (Presieve.ofArrows _ fun a ↦ T.π a E) ∈ J E.left) :
    Nonempty (T.Retraction I.obj) := by
  have : Injective I.obj :=
    Injective.injective_of_adjoint (sheafificationAdjunction J (ModuleCat.{v} R)) I
  have h {E E' : Over X} (f : E ⟶ E') (i : T.ι) (x : I.obj.obj (op E'.left)) :
      I.obj.map (T.π i E).op (I.obj.map f.left.op x) =
        I.obj.map (T.map i f).op (I.obj.map (T.π i E').op x) := by
    rw [← ConcreteCategory.comp_apply, ← I.obj.map_comp, ← op_comp, ← T.map_π, op_comp,
      I.obj.map_comp, ConcreteCategory.comp_apply]
  let u : (Over.forget X).op ⋙ I.obj ⟶ T.sections I.obj :=
    { app E := ModuleCat.ofHom (LinearMap.pi fun i ↦ (I.obj.map (T.π i E.unop).op).hom)
      naturality _ _ f :=
        ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun i ↦ h f.unop i x) }
  have h' {E : Over X} {x : I.obj.obj (op E.left)} (hx : ∀ i, I.obj.map (T.π i E).op x = 0) :
      x = 0 := eq_of_map_eq I (hT E) fun i ↦ (hx i).trans (map_zero _).symm
  obtain ⟨r, hr⟩ := exists_comp_eq_of_injective (I := I.obj) u (𝟙 _) fun E x hx ↦ h' (congrFun hx)
  exact ⟨{
    toLinearMap E := (r.app (op E)).hom
    map f x := NatTrans.naturality_apply r f.op x
    restrict E x := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op E)) x }⟩

variable {D : Type*} [Category.{v} D] {u : C ⥤ D} {X : C} {T : CoverFunctor X}
  {T' : CoverFunctor (u.obj X)}

/-- The natural retractions of a presheaf for the covers `T'` give natural retractions of its
inverse image under the functor `u` for the covers `T`, if the functor takes `T` to covers through
which `T'` factors. -/
theorem nonempty_retraction_comp {a : T'.ι → T.ι}
    (θ : ∀ (i : T'.ι) (E : Over X), T'.obj i ((Over.post u).obj E) ⟶ u.obj (T.obj (a i) E))
    (h : ∀ i E, θ i E ≫ u.map (T.π (a i) E) = T'.π i ((Over.post u).obj E))
    (h' : ∀ i {E E' : Over X} (g : E ⟶ E'),
      T'.map i ((Over.post u).map g) ≫ θ i E' = θ i E ≫ u.map (T.map (a i) g))
    {I : Dᵒᵖ ⥤ ModuleCat.{v} R} (r : T'.Retraction I) : Nonempty (T.Retraction (u.op ⋙ I)) :=
  ⟨{ toLinearMap E := r.toLinearMap ((Over.post u).obj E) ∘ₗ LinearMap.pi fun i ↦
      (I.map (θ i E).op).hom ∘ₗ LinearMap.proj (a i)
     map {E E'} g x := by
      refine Eq.trans (congrArg (r.toLinearMap _) (funext fun i ↦ ?_))
        (r.map ((Over.post u).map g) fun i ↦ I.map (θ i E').op (x (a i)))
      change I.map (θ i E).op (I.map (u.map (T.map (a i) g)).op (x (a i))) = I.map _ (I.map _ _)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← I.map_comp,
        ← I.map_comp, ← op_comp, ← op_comp, h']
     restrict E x := by
      refine Eq.trans (congrArg (r.toLinearMap _) (funext fun i ↦ ?_))
        (r.restrict ((Over.post u).obj E) x)
      change I.map (θ i E).op (I.map (u.map (T.π (a i) E)).op x) = _
      rw [← ConcreteCategory.comp_apply, ← I.map_comp, ← op_comp, h]
      rfl }⟩

end

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) {R : Type} [CommRing R]

/-- The inverse image of an injective sheaf under a smooth map has natural retractions for étale
covers. -/
theorem hasRetractions_inverseImage (J : Sheaf (etaleTopology T F) (ModuleCat.{0} R))
    [Injective J] : HasRetractions (etaleCovers S F) ((inverseImage hφ R).obj J).obj := by
  rintro p _ ⟨ι, _, q, f, hf, hcov, rfl⟩
  have hf' (i : ι) : IsEtale ((chartMap hφ).map (f i)) := (hf i).chartMap hφ
  obtain ⟨r⟩ := nonempty_retraction_of_injective J (etaleCoverFunctor hf')
    ((enoughCovers_etaleCovers R).generate_mem ⟨ι, ‹_›, _, _, hf', hcov, rfl⟩)
  have H (i : ι) (E : Over p) := ((hf i).isBaseChange E).chartMap hφ |>.isPullback
    (((hf i).isEtale_projection E).chartMap hφ) (hf' i)
  refine nonempty_retraction_comp (u := chartMap hφ) (T := etaleCoverFunctor hf)
    (T' := etaleCoverFunctor hf') (a := id)
    (fun i E ↦ (H i E).lift _ _ ((hf' i).isPullback ((Over.post (chartMap hφ)).obj E)).w)
    (fun i E ↦ (H i E).lift_fst _ _ _) (fun i E E' g ↦ (H i E').hom_ext ?_ ?_) r
  · have h₁ := (hf' i).baseChangeMap_projection ((Over.post (chartMap hφ)).map g)
    have h₂ := ((chartMap hφ).map_comp _ _).symm.trans ((congrArg (chartMap hφ).map
      ((hf i).baseChangeMap_projection g)).trans ((chartMap hφ).map_comp _ _))
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((H i E').lift_fst _ _ _)).trans <|
      h₁.trans <| (congrArg (· ≫ _) ((H i E).lift_fst _ _ _)).symm.trans <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₂).symm.trans (Category.assoc _ _ _).symm
  · have h₁ := (hf' i).baseChangeMap_toSource ((Over.post (chartMap hφ)).map g)
    have h₂ := ((chartMap hφ).map_comp _ _).symm.trans (congrArg (chartMap hφ).map
      ((hf i).baseChangeMap_toSource g))
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((H i E').lift_snd _ _ _)).trans <|
      h₁.trans <| ((H i E).lift_snd _ _ _).symm.trans <| (congrArg (_ ≫ ·) h₂).symm.trans
        (Category.assoc _ _ _).symm

/-- A smooth map takes étale monomorphisms of charts to monomorphisms. -/
theorem mono_chartMap_map {p q : Chart S F} {f : q ⟶ p} (hf : IsEtale f) [Mono f] :
    Mono ((chartMap hφ).map f) := by
  obtain ⟨t, a, b, ha, H⟩ := hf.exists_isBaseChange f
  have hab : a = b := (cancel_mono f).1 H.1
  have H' := (H.chartMap hφ).isPullback (ha.chartMap hφ) (hf.chartMap hφ)
  refine ⟨fun c d h ↦ ?_⟩
  exact (H'.lift_fst c d h).symm.trans ((congrArg (H'.lift c d h ≫ (chartMap hφ).map ·) hab).trans
    (H'.lift_snd c d h))

/-- The inverse image of an injective sheaf under a smooth map is flabby. -/
theorem isFlabby_inverseImage [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]
    (J : Sheaf (etaleTopology T F) (ModuleCat.{0} R)) [Injective J] :
    IsFlabby ((inverseImage hφ R).obj J) where
  ext_eq_zero x :=
    ext_freeYoneda_eq_zero (enoughCovers_etaleCovers _) (hasRetractions_inverseImage hφ J) x
  exists_map_eq {p q f} hf _ ι r g hg s h := by
    have : Injective J.obj := Injective.injective_of_adjoint (sheafificationAdjunction _ _) J
    have := mono_chartMap_map hφ hf
    obtain ⟨t, ht, ht'⟩ := exists_map_eq_and_forall_of_injective (I := J.obj) ((chartMap hφ).map f)
      (Sieve.generate (Presieve.ofArrows _ fun i ↦ (chartMap hφ).map (g i))) s (by
        rintro E a ⟨_, b, _, ⟨i⟩, e⟩
        obtain ⟨t, c, d, hc, H⟩ := (hg i).exists_isBaseChange f
        have H' := (H.chartMap hφ).isPullback (hc.chartMap hφ) ((hg i).chartMap hφ)
        have h₁ := ConcreteCategory.congr_hom ((congrArg (fun x ↦ J.obj.map x.op)
          (H'.lift_fst a b e.symm)).symm.trans (J.obj.map_comp _ _)) s
        exact h₁.trans ((congrArg (J.obj.map (H'.lift a b e.symm).op).hom (h i t c d H.1)).trans
          (map_zero _)))
    exact ⟨t, ht, fun i ↦ ht' _ ⟨_, 𝟙 _, _, ⟨i⟩, Category.id_comp _⟩⟩

open Charts DerivedCategory _root_.StatementNotions.WebsterWilliamson

variable {U : OpenPart T}

/-- A sheaf that vanishes on an open substack has no maps to the inverse image of a direct image. -/
theorem eq_zero_of_isZero_inverseImage {Y : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
    (hY : Limits.IsZero ((restriction F R (openPreimage φ U)).obj Y))
    {M : Sheaf (openTopology F U) (ModuleCat.{0} R)}
    (f : Y ⟶ (inverseImage hφ R).obj ((directImage F R U).obj M)) : f = 0 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (LinearMap.ext fun y ↦ ?_)))
  obtain ⟨n, q, g, hg, -, hq, H⟩ := exists_isCoveredBy (openPreimage φ U) p.unop
  have H' : IsCoveredBy U fun i ↦ (chartMap hφ).map (g i) :=
    fun B _ _ (b : p.unop.ring →ₐ[k] B) hb ↦
      H B b ((congrArg (· ∈ U.1 B) (φ.onPoints_mapPoint b p.unop.point)).mpr hb)
  refine eq_zero_of_map_eq_zero fun t a ht ↦ H'.map_eq_zero (fun i ↦ (hg i).chartMap hφ)
    (fun i ↦ ?_) a ht
  have h : Y.obj.map (g i).op y = 0 :=
    (ModuleCat.subsingleton_of_isZero (isZero_sections hY (hq i))).elim _ _
  refine (NatTrans.naturality_apply f.hom (g i).op y).symm.trans ?_
  exact (congrArg (f.hom.app _).hom h).trans (map_zero _)

variable (F R U) in
/-- **Smooth base change for supports.**  The derived sections with support in the complement of an
open substack commute with the inverse image under a smooth map. -/
theorem nonempty_closedPart_inverseImage_iso :
    Nonempty (closedPart F R U true ⋙ (inverseImage hφ R).mapDerivedPlus ≅
      (inverseImage hφ R).mapDerivedPlus ⋙ closedPart F R (openPreimage φ U) true) := by
  let _ := HasExt.standard (Sheaf (etaleTopology S F) (ModuleCat.{0} R))
  have h (S : QuotientStack k) (U : OpenPart S) :
      Limits.PreservesFiniteLimits (restriction F R U) :=
    have := (extensionByZeroAdjunction F R U).rightAdjoint_preservesLimits
    inferInstance
  have h' (S : QuotientStack k) (U : OpenPart S) :
      Limits.PreservesFiniteColimits (restriction F R U) :=
    have := (restrictionAdjunction F R U).leftAdjoint_preservesColimits
    inferInstance
  obtain ⟨e⟩ := nonempty_kernel_unit_comp_iso (restrictionAdjunction F R U)
    (restrictionAdjunction F R (openPreimage φ U)) (inverseImage hφ R)
    (fun K hK ↦ (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
      (isZero_restriction_iff_subsingleton K).1 hK _ hp)
    fun Y hY M ↦ eq_zero_of_isZero_inverseImage hφ hY
  have := preservesFiniteLimits_kernel_unit (restrictionAdjunction F R (openPreimage φ U))
  exact nonempty_rightDerived_mapDerivedPlus_iso_of_isAcyclicClass e
    (isAcyclicClass_support F R (openPreimage φ U))
    fun X _ ↦ (isFlabby_inverseImage hφ X).extAcyclic (openPreimage φ U)

end FurtherNotions.WebsterWilliamson
