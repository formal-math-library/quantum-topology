import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.TraceFunctor.Cone

/-!
# Uniqueness of the functor of a cone

Equivalent cones of presentable infinity-categories are equivalent functors of two variables.

## Main results

* `InfinityCat.IsConeFunctor.unique`
* `InfinityCat.IsConeFunctor.exists_leg_of_areNaturallyEquivalent`: its values are the legs.
* `InfinityCat.IsConeFunctor.exists_isEquivalence`: its target is the value at the apex.
-/

universe w u

open CategoryTheory SSet Simplicial Limits Opposite

noncomputable section

namespace InfinityCat

variable {C C' : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}}
  {A M N T A' M' N' T' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  {P : pullback r l ⟶ T} {p' : A' ⟶ NDelta.{u} 1} {r' : M' ⟶ A'} {l' : N' ⟶ A'}
  {P' : pullback r' l' ⟶ T'}

/-- An equivalence over the base is an equivalence on the value at a vertex. -/
theorem isEquivalence_inclusion_comp {K T : SSet.{u}} [Quasicategory K] [Quasicategory T]
    {χ χ' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    {F : catElements χ ⟶ catElements χ'}
    (hF : IsEquivalenceOver (catElements.proj χ) (catElements.proj χ') F) {R : catElements χ' ⟶ T}
    (k : K _⦋0⦌) (hR : IsEquivalence (catElements.inclusion χ' k ≫ R)) :
    IsEquivalence (catElements.inclusion χ k ≫ F ≫ R) := by
  have := (isCoCartesianFibration_catElementsProj χ).1
  have := (isCoCartesianFibration_catElementsProj χ').1
  have h : IsEquivalence ((fibre (catElements.proj χ') k).ι ≫ R) :=
    (isEquivalence_fibreInclusion χ' k).of_comp_left hR
  have e : catElements.inclusion χ k ≫ F ≫ R = elements.fibreInclusion CatObj.forget χ k ≫
      fibreMap F hF.1 k ≫ (fibre (catElements.proj χ') k).ι ≫ R := rfl
  rw [e]
  exact (isEquivalence_fibreInclusion χ k).comp ((hF.isEquivalence_fibreMap k).comp h)

/-- An equivalence over the base preserves coCartesian edges. -/
theorem IsEquivalenceOver.isCoCartesianEdge_app {X Y S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    {q' : Y ⟶ S} {F : X ⟶ Y} (hF : IsEquivalenceOver q q' F) (hq : IsCoCartesianFibration q)
    {e : X _⦋1⦌} (he : IsCoCartesianEdge q e) : IsCoCartesianEdge q' (F.app _ e) := by
  have hq' := hF.isCoCartesianFibration hq
  have := hq.1
  have := hq'.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory Y := quasicategory_of_innerFibration q'
  have h := hF.isEquivalence
  obtain ⟨rfl, -⟩ := hF
  exact (FoundationalLemmas.isCoCartesianEdge_app_iff h e).2 he

/-- **Equivalent cones are equivalent functors.** -/
theorem IsConeFunctor.unique (hC : AreNaturallyEquivalent C C') (h : IsConeFunctor C p r l P)
    (h' : IsConeFunctor C' p' r' l' P') :
    ∃ (g : pullback r l ⟶ pullback r' l') (e : T ⟶ T'),
      IsEquivalenceOver (barToBase p r l) (barToBase p' r' l') g ∧ IsEquivalence e ∧
        AreNaturallyEquivalent (g ≫ P') (P ≫ e) := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  obtain ⟨f, R, ⟨hq, hf⟩, hR, hE, hP⟩ := h
  obtain ⟨f', R', ⟨hq', hf'⟩, hR', hE', hP'⟩ := h'
  have : Quasicategory T := hE.2.1
  have : Quasicategory T' := hE'.2.1
  have hχ : AreNaturallyEquivalent (coneCategory C) (coneCategory C') :=
    (hC.comp_right (PrLTensor.inclusion ≫ CatInftyTimes.product)).comp_left _
  have hp := isCoCartesianFibration_catElementsProj (coneCategory C)
  have hp' := isCoCartesianFibration_catElementsProj (coneCategory C')
  obtain ⟨F, hF⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent hχ.symm
  let i : catElements (barCategory C) ⟶ catElements (coneCategory C) :=
    elementsPull CatObj.forget (nerveMap (Join.inclLeft _ _)) (coneCategory C)
  let i' : catElements (barCategory C') ⟶ catElements (coneCategory C') :=
    elementsPull CatObj.forget (nerveMap (Join.inclLeft _ _)) (coneCategory C')
  obtain ⟨F₁, hF₁, hF₁'⟩ : ∃ F₁ : catElements (barCategory C) ⟶ catElements (barCategory C'),
      F₁ ≫ i' = i ≫ F ∧ IsEquivalenceOver (catElements.proj _) (catElements.proj _) F₁ :=
    hF.exists_baseChange hp hp' (isPullback_elementsPull _ _ _) (isPullback_elementsPull _ _ _)
  have hb := isCoCartesianFibration_catElementsProj (barCategory C)
  obtain ⟨g, hg, -, hgf⟩ := hf.exists_inverse hb
  have hFR := isEquivalence_inclusion_comp hF barConeApex hE'
  obtain ⟨h₁, h₂, G, hG, hG'⟩ := id hE
  have hG₀ : IsEquivalence G := ⟨h₂, h₁, _, hG'.symm, hG.symm⟩
  refine ⟨g ≫ F₁ ≫ f', G ≫ catElements.inclusion (coneCategory C) barConeApex ≫ F ≫ R',
    hg.comp (hF₁'.comp hf' hb) hq, hG₀.comp hFR, ?_⟩
  have key : AreNaturallyEquivalent (F ≫ R')
      (R ≫ G ≫ catElements.inclusion (coneCategory C) barConeApex ≫ F ≫ R') := by
    refine InvertsTransport.areNaturallyEquivalent_of_isTerminal
      (isTerminalRightZero (DeltaN.{u} 1)ᵒᵖ) (fun e he ↦ ?_) (fun e he ↦ ?_) ?_
    · exact hR' _ (hF.isCoCartesianEdge_app hp ((isCoCartesianEdge_iff_isTransportEdge _).2 he))
    · exact LocalizationExistence.isInvertibleEdge_app
        (G ≫ catElements.inclusion (coneCategory C) barConeApex ≫ F ≫ R')
        (hR _ ((isCoCartesianEdge_iff_isTransportEdge _).2 he))
    · have e := hG.comp_right (catElements.inclusion (coneCategory C) barConeApex ≫ F ≫ R')
      rw [Category.id_comp, Category.assoc, Category.assoc] at e
      exact e
  let e := G ≫ catElements.inclusion (coneCategory C) barConeApex ≫ F ≫ R'
  have h₁ : AreNaturallyEquivalent (g ≫ F₁ ≫ i' ≫ R') (g ≫ F₁ ≫ f' ≫ P') :=
    (hP'.comp_left F₁).comp_left g
  have h₂ : AreNaturallyEquivalent (g ≫ i ≫ F ≫ R') (g ≫ i ≫ R ≫ e) :=
    (key.comp_left i).comp_left g
  have h₃ := (hP.comp_left g).comp_right e
  have h₄ := (hgf.areNaturallyEquivalent.comp_right P).comp_right e
  rw [reassoc_of% hF₁] at h₁
  simp only [Category.assoc, Category.id_comp] at h₃ h₄ ⊢
  exact ((h₁.symm.trans h₂).trans h₃).trans h₄.symm

/-- **On the terms of the bar construction** the functor of a cone is the leg of every equivalent
cone. -/
theorem IsConeFunctor.exists_leg_of_areNaturallyEquivalent (h : IsConeFunctor C' p r l P)
    (hC : AreNaturallyEquivalent C C') :
    ∃ e : T ⟶ apexValue C, IsEquivalence e ∧ ∀ y a,
      ∃ j : barValue C y ⟶ (fibre (barToBase p r l) y : SSet.{u}), IsEquivalence j ∧
        AreNaturallyEquivalent (j ≫ (fibre _ _).ι ≫ P ≫ e) (barLeg C a) := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  obtain ⟨_, _, _, P₀, h₀⟩ := exists_isConeFunctor C
  obtain ⟨g, e, hg, he, hP⟩ := h₀.unique hC h
  obtain ⟨f, E, hf, hE, hl⟩ := h₀.exists_leg
  obtain ⟨h₂, h₃, G, hG, hG'⟩ := hE.comp he
  have hb := isCoCartesianFibration_catElementsProj (barCategory C)
  have hf' := hf.2.comp hg hb
  have := hb.1
  have := (hf'.isCoCartesianFibration hb).1
  refine ⟨G, ⟨h₃, h₂, _, hG'.symm, hG.symm⟩, fun y a ↦ ⟨elements.fibreInclusion CatObj.forget
    (barCategory C) y ≫ fibreMap (f ≫ g) hf'.1 y,
    (isEquivalence_fibreInclusion _ y).comp (hf'.isEquivalence_fibreMap y), ?_⟩⟩
  have h₄ := (hP.comp_left (catElements.inclusion (barCategory C) y ≫ f)).comp_right G
  have h₅ := ((hl y a).comp_right e).comp_right G
  have h₆ := hG.comp_left (barLeg C a)
  simp only [Category.assoc, Category.comp_id] at h₄ h₅ h₆
  exact (h₄.trans h₅).trans h₆.symm

variable {V : SSet.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}

variable (U) in
/-- The infinity-category that an object of `V` is, by `U`. -/
abbrev categoryOf (x : V _⦋0⦌) : SSet.{u} :=
  (CatInfty.obj ((U ≫ PrLTensor.inclusion ≫ CatInftyTimes.product).app _ x)).obj

/-- The target of the functor of a cone is the infinity-category of the apex. -/
theorem IsConeFunctor.exists_isEquivalence {c : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ V}
    (h : IsConeFunctor (c ≫ U) p r l P) :
    ∃ e : categoryOf U (c.app _ barConeApex) ⟶ T, IsEquivalence e := by
  obtain ⟨-, R, -, -, hE, -⟩ := h
  have e : (liftedNerveMap (Join.mapPair (DeltaN.changeUniverse.{u + 1, u} 1) (𝟭 (Fin 1)))).app
      (op ⦋0⦌) ⟨barConeApex⟩ = barConeApex := ComposableArrows.ext₀ rfl
  exact e.recOn (motive := fun v _ ↦ ∃ e : categoryOf U (c.app _ v) ⟶ T, IsEquivalence e) ⟨_, hE⟩

end InfinityCat
