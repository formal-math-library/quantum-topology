import Canon.Lemmas.InfinityCat.CatColimits.ElementsRebase
import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.RelativeLocalization.CoherentIso

/-!
# The elements of naturally equivalent diagrams

The elements of a restricted diagram of infinity-categories are the pullback of the elements of
the diagram.  Naturally equivalent diagrams have elements that are equivalent over the shape: a
natural equivalence extends along the coherent isomorphism, whose two ends are equivalences, and
pullback along an equivalence does not change the total space.

## Main results

* `InfinityCat.isPullback_elementsPull`: elements of a restriction.
* `InfinityCat.exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent`: elements of
  naturally equivalent diagrams.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  SimplicialCategory CoherentNerve

namespace InfinityCat

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : EnrichedFunctor SSet.{v} C SSet.{v}) {K K' : SSet.{v}} (r : K' ⟶ K)
  (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)

/-- The elements of a restricted diagram are the pullback of the elements of the diagram. -/
theorem isPullback_elementsPull :
    IsPullback (elementsPull F r p)
      (elements.proj F (SSet.uliftFunctor.{u, v}.map r ≫ p)) (elements.proj F p) r :=
  IsPullback.of_forall_isPullback_app fun _ => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun _ _ h => elementsPull_ext F p r h.2 h.1,
      fun c s h => ⟨liftElement F p r s c h.symm, elementsPull_liftElement F p r s c h.symm, rfl⟩⟩

end General

section Categories

variable {K : SSet.{u}}

/-- The coherent isomorphism of one universe maps to that of the next. -/
noncomputable def coherentIsoUlift :
    SSet.uliftFunctor.{u + 1, u}.obj coherentIso.{u} ⟶ coherentIso.{u + 1} where
  app d := ↾fun x => (x.down ⋙ WalkingIso.fromIso.{u} (WalkingIso.iso.{u + 1}) :
    ComposableArrows WalkingIso.{u + 1} d.unop.len)
  naturality _ _ _ := rfl

/-- Two simplices of the coherent isomorphism with the same vertices are equal. -/
theorem coherentIso_ext {d : SimplexCategoryᵒᵖ} {y y' : coherentIso.{u}.obj d}
    (h : ∀ l, y.obj l = y'.obj l) : y = y' :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim (α := Unit) _ _

/-- Every edge of the coherent isomorphism is invertible. -/
theorem isInvertibleEdge_coherentIso (e : coherentIso.{u} _⦋1⦌) :
    coherentIso.{u}.IsInvertibleEdge e := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact ⟨{ inv := Edge.mk (ComposableArrows.mk₁ (Unit.unit : b ⟶ a))
             (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
           homInvId := Edge.CompStruct.mk (ComposableArrows.mk₂ f (Unit.unit : b ⟶ a))
             (coherentIso_ext fun l => by fin_cases l <;> rfl)
             (coherentIso_ext fun l => by fin_cases l <;> rfl)
             (coherentIso_ext fun l => by fin_cases l <;> rfl)
           invHomId := Edge.CompStruct.mk (ComposableArrows.mk₂ (Unit.unit : b ⟶ a) f)
             (coherentIso_ext fun l => by fin_cases l <;> rfl)
             (coherentIso_ext fun l => by fin_cases l <;> rfl)
             (coherentIso_ext fun l => by fin_cases l <;> rfl) }⟩

/-- The source end of a product with the coherent isomorphism is an equivalence, inverse to the
projection. -/
theorem isEquivalence_coherentIso_start [Quasicategory K] :
    IsEquivalence (lift (SSet.const coherentIso.x₀.{u}) (𝟙 K) : K ⟶ coherentIso.{u} ⊗ K) := by
  have := quasicategory_tensorObj coherentIso.{u} K
  refine ⟨inferInstance, inferInstance, snd _ _, ?_, ?_⟩
  · rw [lift_snd]
    exact areNaturallyEquivalent_refl _
  · refine ⟨lift ((β_ (coherentIso.{u} ⊗ K) Δ[1]).hom ≫ (Δ[1] : SSet.{u}) ◁ fst _ _ ≫
      contractToSource) (fst _ _ ≫ snd _ _), ?_, ?_, fun z => ?_⟩
    · refine SSet.hom_ext fun d => ?_
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      refine Prod.ext ?_ rfl
      refine coherentIso_ext fun l => ?_
      change (if (0 : Fin 2) = 0 then WalkingIso.zero else x.1.obj l) = WalkingIso.zero
      exact if_pos rfl
    · refine SSet.hom_ext fun d => ?_
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      refine Prod.ext ?_ rfl
      refine coherentIso_ext fun l => ?_
      change (if (1 : Fin 2) = 0 then WalkingIso.zero else x.1.obj l) = x.1.obj l
      exact if_neg (by decide)
    · refine (isInvertibleEdge_iff_edge _).2 ?_
      let w : (coherentIso.{u} ⊗ K) _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫
        lift ((β_ (coherentIso.{u} ⊗ K) Δ[1]).hom ≫ (Δ[1] : SSet.{u}) ◁ fst _ _ ≫
          contractToSource) (fst _ _ ≫ snd _ _))
      have hw : w = (w.1, K.σ 0 z.2) := Prod.ext rfl
        (congrArg (fun φ => K.map (Quiver.Hom.op φ) z.2)
          (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
      change (coherentIso.{u} ⊗ K).IsInvertibleEdge w
      rw [hw]
      exact isInvertibleEdge_mk (isInvertibleEdge_coherentIso _) (isInvertibleEdge_σ z.2)

/-- The inclusion of the product with the coherent isomorphism of one universe into that of the
next. -/
noncomputable def coherentIsoTensorUlift (K : SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj (coherentIso.{u} ⊗ K) ⟶
      coherentIso.{u + 1} ⊗ SSet.uliftFunctor.{u + 1, u}.obj K :=
  lift (SSet.uliftFunctor.{u + 1, u}.map (fst _ _) ≫ coherentIsoUlift)
    (SSet.uliftFunctor.{u + 1, u}.map (snd _ _))

/-- A vertex of the coherent isomorphism gives the vertex of the next universe. -/
theorem uliftMap_lift_const_comp (x : coherentIso.{u} _⦋0⦌) :
    SSet.uliftFunctor.{u + 1, u}.map (lift (SSet.const x) (𝟙 K)) ≫ coherentIsoTensorUlift K =
      lift (SSet.const (coherentIsoUlift.app _ ⟨x⟩)) (𝟙 _) := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  exact Prod.ext (coherentIso_ext fun l => rfl) rfl

/-- The ends of the forward edge are the two vertices. -/
theorem forwardEdge_app_vertex :
    forwardEdge.{u + 1}.app _ (stdSimplex.obj₀Equiv.symm 0) =
        coherentIsoUlift.{u}.app _ ⟨coherentIso.x₀⟩ ∧
      forwardEdge.{u + 1}.app _ (stdSimplex.obj₀Equiv.symm 1) =
        coherentIsoUlift.{u}.app _ ⟨coherentIso.x₁⟩ :=
  ⟨coherentIso_ext fun l => by fin_cases l; rfl, coherentIso_ext fun l => by fin_cases l; rfl⟩

/-- An end of a map extended along the forward edge is the end of the cylinder. -/
theorem lift_const_forwardEdge_comp {L E : SSet.{u + 1}} (i : Fin 2)
    (G : coherentIso.{u + 1} ⊗ L ⟶ E) (H : L ⊗ Δ[1] ⟶ E)
    (hG : forwardEdge ▷ L ≫ G = (β_ Δ[1] L).hom ≫ H) :
    lift (SSet.const (forwardEdge.app _ (stdSimplex.obj₀Equiv.symm i))) (𝟙 L) ≫ G =
      lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H := by
  have h := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 L) ≫ ·) hG
  simpa [lift_whiskerRight_assoc, SSet.const_comp] using h

/-- **Naturally equivalent diagrams have equivalent elements over the shape.** -/
theorem exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent [Quasicategory K]
    {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (h : AreNaturallyEquivalent p p') :
    ∃ f : catElements p' ⟶ catElements p,
      IsEquivalenceOver (catElements.proj p') (catElements.proj p) f := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  have := quasicategory_tensorObj coherentIso.{u} K
  let L := SSet.uliftFunctor.{u + 1, u}.obj K
  let V : Δ[1] ⊗ L ⟶ CatInfty.{u} := (β_ _ _).hom ≫ H
  obtain ⟨G, -, hG⟩ := exists_extension_coherentIso (⊥ : L.Subcomplex)
    { app := fun d => ↾fun x => x.2.2.elim
      naturality := fun d d' g => by ext x; exact x.2.2.elim } V
    (by ext d x; exact x.2.2.elim) fun k => by
      have hk := (isInvertibleEdge_iff_edge _).1 (hH k)
      refine (congrArg CatInfty.IsInvertibleEdge (congrArg SSet.yonedaEquiv ?_)).mp hk
      change _ = lift (𝟙 Δ[1]) (SSet.const k) ≫ (β_ _ _).hom ≫ H
      rw [lift_braiding_hom_assoc]
  let φ := coherentIsoTensorUlift K
  let e : coherentIso.{u} _⦋0⦌ → (K ⟶ coherentIso.{u} ⊗ K) := fun x => lift (SSet.const x) (𝟙 K)
  have hp : SSet.uliftFunctor.{u + 1, u}.map (e coherentIso.x₀) ≫ φ ≫ G = p := by
    rw [← Category.assoc, uliftMap_lift_const_comp, ← forwardEdge_app_vertex.1,
      lift_const_forwardEdge_comp 0 G H hG]
    exact h₀
  have hp' : SSet.uliftFunctor.{u + 1, u}.map (e coherentIso.x₁) ≫ φ ≫ G = p' := by
    rw [← Category.assoc, uliftMap_lift_const_comp, ← forwardEdge_app_vertex.2,
      lift_const_forwardEdge_comp 1 G H hG]
    exact h₁
  subst hp hp'
  have hJ := isCoCartesianFibration_catElementsProj (φ ≫ G)
  have he₀ : IsEquivalence (e coherentIso.x₀) := isEquivalence_coherentIso_start
  have hsnd : IsEquivalence (snd coherentIso.{u} K) := by
    obtain ⟨-, -, g, hg, hg'⟩ := he₀
    have hg'' : AreNaturallyEquivalent g (snd coherentIso.{u} K) := by
      have h := hg'.comp_right (snd coherentIso.{u} K)
      simpa [e] using h
    exact IsEquivalence.of_areNaturallyEquivalent
      ⟨inferInstance, inferInstance, e coherentIso.x₀, hg'.symm, hg.symm⟩ hg''
  have he₁ : IsEquivalence (e coherentIso.x₁) := hsnd.of_comp_right (by
    rw [show e coherentIso.x₁ ≫ snd coherentIso.{u} K = 𝟙 K from lift_snd _ _]
    exact ⟨inferInstance, inferInstance, 𝟙 K, by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _,
      by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _⟩)
  obtain ⟨-, -, g, -, hg⟩ := id he₁
  let P : ∀ x : coherentIso.{u} _⦋0⦌,
      catElements (SSet.uliftFunctor.{u + 1, u}.map (e x) ≫ φ ≫ G) ⟶ catElements (φ ≫ G) :=
    fun x => elementsPull CatObj.forget (e x) (φ ≫ G)
  have sq : ∀ x, IsPullback (P x) (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map (e x) ≫ φ ≫ G))
      (catElements.proj (φ ≫ G)) (e x) :=
    fun x => isPullback_elementsPull CatObj.forget (e x) (φ ≫ G)
  obtain ⟨ht₁, -⟩ := hJ.exists_isEquivalence_lift_of_isPullback (sq coherentIso.x₁) he₁ hg.symm
  obtain ⟨-, -, g', hg'₁, hg'⟩ := id he₀
  have hsnd' : AreNaturallyEquivalent (𝟙 (coherentIso.{u} ⊗ K : SSet.{u}))
      (snd coherentIso.{u} K ≫ e coherentIso.x₀) := by
    have h := (hg'.comp_right (snd coherentIso.{u} K)).symm
    have h' : AreNaturallyEquivalent (snd coherentIso.{u} K) g' := by simpa [e] using h
    exact hg'.symm.trans (h'.symm.comp_right (e coherentIso.x₀))
  obtain ⟨-, j, hj, hje⟩ :=
    hJ.exists_isEquivalence_lift_of_isPullback (sq coherentIso.x₀) he₀ hsnd'
  refine ⟨_, (ht₁.comp hje).isEquivalenceOver (isCoCartesianFibration_catElementsProj _)
    (isCoCartesianFibration_catElementsProj _) ?_⟩
  rw [Category.assoc, hj, reassoc_of% (sq coherentIso.x₁).w,
    show e coherentIso.x₁ ≫ snd coherentIso.{u} K = 𝟙 K from lift_snd _ _, Category.comp_id]

end Categories

end InfinityCat
