import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.InfinityCat.EvaluationEquivalence
import Canon.Lemmas.InfinityCat.RelativeNerveConstantsOn
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration

/-!
# Sections of a pointwise right Kan extension

Let `π : U ⥤ I` be a functor and `e` a natural map from `F ∘ π` to `G ∘ π` for diagrams of Kan
complexes `F` and `G` on `I`. If at every object `z` the constants make `F z` the maps to the
relative nerve of `G` from the arrows `z ⟶ π u`, then the sections of `F` are those of `G ∘ π`.
So when `U` has an initial object `u₀` they have the extension properties of `G (π u₀)`.

## Main definitions

* `InfinityCat.RelativeNerve.evaluationFamily`

## Main results

* `InfinityCat.RelativeNerve.exists_comp_eq_sections`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

open Export (relativeNerve)

variable {I U : Type u} [SmallCategory I] [SmallCategory U] (π : U ⥤ I) {F G : I ⥤ SSet.{u}}
  (e : π ⋙ F ⟶ π ⋙ G)

section Family

variable {L : SSet.{u}} (a : L ⟶ relativeNerve F) (v : L ⟶ nerve U)
  (hv : a ≫ Export.relativeNerve.proj F = v ≫ nerveMap π)

/-- The family of the evaluations of a pair of maps over the nerve. -/
def evaluationFamily : Family (v ≫ nerveMap π) G where
  val k l := (e.app (lastObj v l)).app (op k) ((Family.ofHom a hv).val k l)
  compat {k l} ψ x := by
    have hF := (Family.ofHom a hv).compat ψ x
    rw [lastTransition_comp_nerveMap v π ψ x] at hF ⊢
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (e.naturality (lastTransition v ψ x)) (op l)) _).symm.trans ?_
    exact (congrArg ((e.app _).app (op l)) hF).trans (NatTrans.naturality_apply (e.app _) ψ.op _)

end Family

/-- The evaluation on the product of the relative nerve with the nerve of `U`. -/
def evaluation : pullback (Export.relativeNerve.proj F) (nerveMap π) ⟶ relativeNerve G :=
  (evaluationFamily π e (pullback.fst _ _) (pullback.snd _ _) pullback.condition).toHom

/-- The evaluation lies over the nerve. -/
theorem evaluation_proj :
    evaluation π e ≫ Export.relativeNerve.proj G = pullback.snd _ _ ≫ nerveMap π :=
  Family.toHom_proj _

/-- The evaluation is natural in the pair. -/
theorem comp_evaluation {L : SSet.{u}}
    (q : L ⟶ pullback (Export.relativeNerve.proj F) (nerveMap π)) (a : L ⟶ relativeNerve F)
    (v : L ⟶ nerve U) (ha : q ≫ pullback.fst _ _ = a) (hv : q ≫ pullback.snd _ _ = v)
    (h : a ≫ Export.relativeNerve.proj F = v ≫ nerveMap π) :
    q ≫ evaluation π e = (evaluationFamily π e a v h).toHom := by
  subst ha hv
  refine Monadicity.hom_ext (b := (q ≫ pullback.snd _ _) ≫ nerveMap π)
    (by rw [Category.assoc, evaluation_proj, ← Category.assoc]) (Family.toHom_proj _)
    fun k l => ?_
  refine Eq.trans ?_ (congrArg (fun φ : Family _ G => φ.val k l) (Family.ofHom_toHom _)).symm
  refine (Family.ofHom_comp _ (Family.toHom_proj _) q k l).trans ?_
  refine (congrArg (fun φ : Family _ G => φ.val k _) (Family.ofHom_toHom _)).trans ?_
  exact congrArg ((e.app _).app (op k))
    (Family.ofHom_comp (pullback.fst _ _) pullback.condition q k l).symm

/-- Evaluation of the maps over `b` to the relative nerve of `F`. -/
def sectionsEvaluation {M : SSet.{u}} (b : M ⟶ nerve I) :
    mapOver b (Export.relativeNerve.proj F) ⟶
      mapOver (pullback.snd b (nerveMap π) ≫ nerveMap π) (Export.relativeNerve.proj G) :=
  mappingFibration.evaluationMap (K := Over.mk (Export.relativeNerve.proj F))
    (N := Over.mk (nerveMap π)) (W := Over.mk (Export.relativeNerve.proj G))
    (evaluation π e) (evaluation_proj π e) (Over.mk b)

/-- The value of evaluated maps on a pair. -/
theorem whiskerLeft_sectionsEvaluation_ev {M : SSet.{u}} (b : M ⟶ nerve I) :
    (pullback b (nerveMap π) ◁ sectionsEvaluation π e b) ≫ mapOver.ev _ _ =
      pullback.lift ((pullback.fst b (nerveMap π) ▷ _) ≫ mapOver.ev _ _)
        (fst _ _ ≫ pullback.snd b (nerveMap π))
        (by rw [Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, pullback.condition,
          Category.assoc]) ≫ evaluation π e :=
  mappingFibration.whiskerLeft_evaluationMap_ev (K := Over.mk (Export.relativeNerve.proj F))
    (N := Over.mk (nerveMap π)) (W := Over.mk (Export.relativeNerve.proj G))
    (evaluation π e) (evaluation_proj π e) (Over.mk b)

/-- Evaluated maps restricted along a pair are the evaluations of the pair. -/
theorem whiskerLeft_sectionsEvaluation_precomp {L M B : SSet.{u}} (b : M ⟶ nerve I)
    (z₀ : B ⟶ mapOver b (Export.relativeNerve.proj F)) (i : L ⟶ pullback b (nerveMap π))
    {t : L ⟶ nerve I} (hi : i ≫ pullback.snd b (nerveMap π) ≫ nerveMap π = t)
    (a : L ⊗ B ⟶ relativeNerve F) (v : L ⟶ nerve U)
    (ha : ((i ≫ pullback.fst b (nerveMap π)) ▷ B) ≫ (M ◁ z₀) ≫ mapOver.ev _ _ = a)
    (hv : i ≫ pullback.snd b (nerveMap π) = v)
    (hav : a ≫ Export.relativeNerve.proj F = (fst L B ≫ v) ≫ nerveMap π) :
    (L ◁ (z₀ ≫ sectionsEvaluation π e b ≫
        mapOver.precomp i hi (Export.relativeNerve.proj G))) ≫ mapOver.ev _ _ =
      (evaluationFamily π e a (fst L B ≫ v) hav).toHom := by
  let P : pullback b (nerveMap π) ⊗ mapOver b (Export.relativeNerve.proj F) ⟶
      pullback (Export.relativeNerve.proj F) (nerveMap π) :=
    pullback.lift ((pullback.fst b (nerveMap π) ▷ _) ≫ mapOver.ev _ _)
      (fst _ _ ≫ pullback.snd b (nerveMap π))
      (by rw [Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, pullback.condition,
        Category.assoc])
  refine Eq.trans ?_ (comp_evaluation π e ((i ▷ B) ≫ (pullback b (nerveMap π) ◁ z₀) ≫ P) a
    (fst L B ≫ v) ?_ ?_ hav)
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev]
    rw [whisker_exchange_assoc, whiskerLeft_sectionsEvaluation_ev, whisker_exchange_assoc]
  · simp only [P, Category.assoc, pullback.lift_fst, whisker_exchange_assoc, ← ha,
      comp_whiskerRight]
  · simp only [P, Category.assoc, pullback.lift_snd, whiskerLeft_fst_assoc,
      whiskerRight_fst_assoc, hv]

variable (z : I)

/-- The projection of the arrows out of an object. -/
abbrev outProjection : (coyoneda.obj (op z)).Elements ⥤ I :=
  CategoryOfElements.π (coyoneda.obj (op z))

/-- The arrows from an object to objects in the image. -/
abbrev imageProjection : (π ⋙ coyoneda.obj (op z)).Elements ⥤ U :=
  CategoryOfElements.π (π ⋙ coyoneda.obj (op z))

/-- The nerve of the arrows out of an object. -/
abbrev outNerve : SSet.{u} := nerve (coyoneda.obj (op z)).Elements

/-- The nerve of the arrows from an object to objects in the image. -/
abbrev imageNerve : SSet.{u} := nerve (π ⋙ coyoneda.obj (op z)).Elements

/-- The map to the nerve of the arrows out of an object. -/
abbrev outMap : outNerve z ⟶ nerve I := nerveMap (outProjection z)

/-- The map to the nerve of the arrows to objects in the image. -/
abbrev imageMap : imageNerve π z ⟶ nerve I := nerveMap (imageProjection π z ⋙ π)

/-- The values of a diagram along the arrows out of an object are compatible. -/
theorem out_compat {k l : SimplexCategory} (ψ : l ⟶ k)
    (x : (outNerve z).obj (op k)) :
    F.map (lastObj (𝟙 (outNerve z)) ((outNerve z).map ψ.op x)).2 ≫
        F.map (lastTransition (outMap z) ψ x) =
      F.map (lastObj (𝟙 (outNerve z)) x).2 := by
  refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
  refine (congrArg (_ ≫ ·) (lastTransition_comp_nerveMap (𝟙 _) (outProjection z) ψ x)).trans ?_
  exact (lastTransition (𝟙 (outNerve z)) ψ x).2

/-- The evaluations along the arrows to objects in the image are compatible. -/
theorem image_compat {k l : SimplexCategory} (ψ : l ⟶ k)
    (x : (imageNerve π z).obj (op k)) :
    (F.map (lastObj (𝟙 (imageNerve π z)) ((imageNerve π z).map ψ.op x)).2 ≫
        e.app (lastObj (𝟙 (imageNerve π z)) ((imageNerve π z).map ψ.op x)).1) ≫
        G.map (lastTransition (imageMap π z) ψ x) =
      F.map (lastObj (𝟙 (imageNerve π z)) x).2 ≫ e.app (lastObj (𝟙 (imageNerve π z)) x).1 := by
  let g := lastTransition (𝟙 (imageNerve π z)) ψ x
  refine (congrArg (fun f => (F.map _ ≫ e.app _) ≫ G.map f)
    (lastTransition_comp_nerveMap (𝟙 _) (imageProjection π z ⋙ π) ψ x)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (F.map _ ≫ ·) (e.naturality g.1).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.app _) ?_)
  exact (F.map_comp _ _).symm.trans (congrArg F.map g.2)

variable (F) in
/-- The constants of a value along the arrows out of the object. -/
def outConstants : F.obj z ⟶ mapOver (outMap z) (Export.relativeNerve.proj F) :=
  constantsOn (outMap z) (fun _ x => F.map (lastObj (𝟙 (outNerve z)) x).2) (out_compat z)

/-- The constants of a value along the arrows to objects in the image, evaluated. -/
def imageConstants :
    F.obj z ⟶ mapOver (imageMap π z) (Export.relativeNerve.proj G) :=
  constantsOn (imageMap π z)
    (fun _ x => F.map (lastObj (𝟙 (imageNerve π z)) x).2 ≫ e.app (lastObj (𝟙 (imageNerve π z)) x).1) (image_compat π e z)

/-- The identity of an object is initial among the arrows out of it. -/
def isInitialSelf :
    @IsInitial (coyoneda.obj (op z)).Elements _ (Functor.elementsMk _ z (𝟙 z)) :=
  IsInitial.ofUniqueHom (fun x => CategoryOfElements.homMk _ _ x.2 (Category.id_comp _))
    fun _ f => CategoryOfElements.ext _ _ _ ((Category.id_comp f.1).symm.trans f.2)

/-- The identity as a vertex of the arrows out of an object. -/
abbrev selfVertex : (outNerve z) _⦋0⦌ :=
  ComposableArrows.mk₀ (Functor.elementsMk (coyoneda.obj (op z)) z (𝟙 z))

/-- The inclusion of the identity is left anodyne. -/
theorem leftAnodyne_selfVertex : leftAnodyne (SSet.yonedaEquiv.symm (selfVertex z)) :=
  IsStronglyInitial.leftAnodyne fun n σ hσ =>
    nerve_boundary_extension_of_isInitial (isInitialSelf z) n σ hσ

/-- The constants of a value are a weak equivalence. -/
theorem isWeakEquivalence_outConstants (hF : ∀ i, KanComplex (F.obj i)) :
    HigherCat.IsWeakEquivalence (outConstants F z) :=
  @isWeakEquivalence_constantsOn_of_vertex _ _ _ _ _ _ _ (out_compat z) (selfVertex z) hF
    (leftAnodyne_selfVertex z) (inferInstanceAs (IsIso (F.map (𝟙 z))))

/-- Evaluation at the arrows out of an object is a weak equivalence if the evaluated constants
are one. -/
theorem isWeakEquivalence_sectionsEvaluation_out (hF : ∀ i, KanComplex (F.obj i))
    (hz : HigherCat.IsWeakEquivalence (imageConstants π e z)) :
    HigherCat.IsWeakEquivalence (sectionsEvaluation π e (outMap z)) := by
  let sq := isPullback_nerveMap_elements_precomp π (coyoneda.obj (op z))
  let i : imageNerve π z ≅ pullback (outMap z) (nerveMap π) := sq.isoPullback
  have hifst : i.hom ≫ pullback.fst (outMap z) (nerveMap π) =
      nerveMap (Functor.Elements.precomp π (coyoneda.obj (op z))) := sq.isoPullback_hom_fst
  have hisnd : i.hom ≫ pullback.snd (outMap z) (nerveMap π) = nerveMap (imageProjection π z) :=
    sq.isoPullback_hom_snd
  have hi : i.hom ≫ pullback.snd (outMap z) (nerveMap π) ≫ nerveMap π = imageMap π z :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap π) hisnd).trans rfl)
  let j := mapOver.precompIso i hi (Export.relativeNerve.proj G)
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso j.hom)
    ((isWeakEquivalence_outConstants z hF).of_comp_left ?_)
  let a : imageNerve π z ⊗ F.obj z ⟶ relativeNerve F :=
    (nerveMap (Functor.Elements.precomp π (coyoneda.obj (op z))) ▷ F.obj z) ≫
      (constantsFamily (outMap z) (fun _ x => F.map (lastObj (𝟙 (outNerve z)) x).2)
        (out_compat z)).toHom
  have hav : a ≫ Export.relativeNerve.proj F =
      (fst _ _ ≫ nerveMap (imageProjection π z)) ≫ nerveMap π := by
    simp only [a, Category.assoc, Family.toHom_proj]
    rfl
  have ha : ((i.hom ≫ pullback.fst (outMap z) (nerveMap π)) ▷ F.obj z) ≫
      (outNerve z ◁ outConstants F z) ≫ mapOver.ev _ _ = a := by
    rw [hifst]
    exact congrArg (_ ≫ ·) (whiskerLeft_constantsOn_ev _ _ _)
  have h := whiskerLeft_sectionsEvaluation_precomp π e (outMap z) (outConstants F z) i.hom hi a
    (nerveMap (imageProjection π z)) ha hisnd hav
  refine Eq.mp (congrArg HigherCat.IsWeakEquivalence (Eq.symm ?_)) hz
  refine eq_constantsOn (imageMap π z) _ (image_compat π e z) _ fun k p => ?_
  simp only [j, mapOver.precompIso, h]
  refine (Family.ofHom_congr _ (Family.toHom_proj _) _ k p).trans
    ((eq_of_heq (map_eqToHom_heq G _ _)).trans ?_)
  refine (congrArg (fun φ : Family _ G => φ.val k p) (Family.ofHom_toHom _)).trans ?_
  refine congrArg ((e.app _).app (op k)) ?_
  refine (Family.ofHom_congr _ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Family.toHom_proj _))) hav k p).trans
      ((eq_of_heq (map_eqToHom_heq F _ _)).trans ?_)
  refine (Family.ofHom_comp _ (Family.toHom_proj _) _ k p).trans ?_
  exact congrArg (fun φ : Family _ F => φ.val k _) (Family.ofHom_toHom _)

/-- **Sections of a pointwise right Kan extension** have the extension properties of the value at
an initial object. -/
theorem exists_comp_eq_sections (hF : ∀ i, KanComplex (F.obj i)) (hG : ∀ i, KanComplex (G.obj i))
    (hz : ∀ z, HigherCat.IsWeakEquivalence (imageConstants π e z)) {u₀ : U} (hu : IsInitial u₀)
    {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    (h : ∀ a : A ⟶ G.obj (π.obj u₀), ∃ b, j ≫ b = a)
    (a : A ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj F)) : ∃ b, j ≫ b = a := by
  have hq := leftFibrations_proj F hF
  have hq' := leftFibrations_proj G hG
  have hT : ∀ s : (nerve I) _⦋0⦌, ∃ (T : Over (nerve I)) (t : T.left _⦋0⦌),
      leftFibrations T.hom ∧ T.hom.app _ t = s ∧
        leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T.left) ∧
        HigherCat.IsWeakEquivalence (mappingFibration.evaluationMap
          (K := Over.mk (Export.relativeNerve.proj F)) (N := Over.mk (nerveMap π))
          (W := Over.mk (Export.relativeNerve.proj G)) (evaluation π e) (evaluation_proj π e)
          T) := fun s => by
    refine ⟨Over.mk (outMap (nerveEquiv s)), selfVertex (nerveEquiv s),
      (isDiscreteLeftFibration_nerveMap_π _).leftFibrations, ComposableArrows.ext₀ rfl, ?_,
      isWeakEquivalence_sectionsEvaluation_out π e _ hF (hz _)⟩
    exact (SSet.yonedaEquiv_symm_zero (selfVertex (nerveEquiv s))) ▸
      leftAnodyne_selfVertex (nerveEquiv s)
  have hid : leftFibrations (𝟙 (nerve I)) :=
    MorphismProperty.id_mem (W := leftHornInclusions.{u}.rlp) _
  have hev : HigherCat.IsWeakEquivalence (sectionsEvaluation π e (𝟙 (nerve I))) :=
    mappingFibration.isWeakEquivalence_evaluationMap
      (K := Over.mk (Export.relativeNerve.proj F)) (N := Over.mk (nerveMap π))
      (W := Over.mk (Export.relativeNerve.proj G)) (ε := evaluation π e) (evaluation_proj π e)
      hq hq' hT (Over.mk (𝟙 (nerve I))) hid
  let i := (asIso (pullback.snd (𝟙 (nerve I)) (nerveMap π))).symm
  have hi : i.hom ≫ pullback.snd (𝟙 (nerve I)) (nerveMap π) ≫ nerveMap π = nerveMap π := by
    rw [← Category.assoc, show i.hom ≫ pullback.snd _ _ = 𝟙 _ from IsIso.inv_hom_id _,
      Category.id_comp]
  let v₀ : (nerve U) _⦋0⦌ := ComposableArrows.mk₀ u₀
  have hv : leftAnodyne (SSet.yonedaEquiv.symm v₀) :=
    IsStronglyInitial.leftAnodyne fun n σ hσ =>
      nerve_boundary_extension_of_isInitial hu n σ hσ
  have : Mono (SSet.yonedaEquiv.symm v₀) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have : IsIso (pointConstants G (lastObj (nerveMap π : (nerve U : SSet.{u}) ⟶ nerve I) v₀)) := isIso_pointConstants G _
  have hw : HigherCat.IsWeakEquivalence
      (sectionsEvaluation π e (𝟙 (nerve I)) ≫
        (mapOver.precompIso i hi (Export.relativeNerve.proj G)).hom ≫
        mapOver.precomp (SSet.yonedaEquiv.symm v₀) (vertex_comp (nerveMap π : (nerve U : SSet.{u}) ⟶ nerve I) v₀)
          (Export.relativeNerve.proj G) ≫
        inv (pointConstants G (lastObj (nerveMap π : (nerve U : SSet.{u}) ⟶ nerve I) v₀))) :=
    hev.comp ((HigherCat.isWeakEquivalence_of_isIso _).comp
      ((hq'.isWeakEquivalence_precomp _ hv (vertex_comp (nerveMap π : (nerve U : SSet.{u}) ⟶ nerve I) v₀)).comp
        (HigherCat.isWeakEquivalence_of_isIso _)))
  have := hq.kanComplex_mapOver (𝟙 (nerve I))
  have := hG (lastObj (nerveMap π : (nerve U : SSet.{u}) ⟶ nerve I) v₀)
  exact (HigherCat.IsWeakEquivalence.exists_comp_eq_iff j hw).2 h a

end InfinityCat.RelativeNerve

end
