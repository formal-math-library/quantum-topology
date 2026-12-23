import Canon.InfinityCat.EnvelopingAlgebra.TraceFunctor
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.TraceFunctor.Elements

/-!
# Cones on the bar construction as functors
-/

universe w u

open CategoryTheory SSet Simplicial Limits Opposite

noncomputable section

namespace InfinityCat

variable {C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}}
  {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {P : pullback r l ⟶ T}

/-- **The functor of a cone inverts coCartesian edges.** -/
theorem IsConeFunctor.isInvertibleEdge_app (h : IsConeFunctor C p r l P)
    {e : (pullback r l) _⦋1⦌} (he : IsCoCartesianEdge (barToBase p r l) e) :
    T.IsInvertibleEdge (P.app _ e) := by
  obtain ⟨f, R, ⟨hq, hf⟩, hR, hE, hP⟩ := h
  have : Quasicategory T := hE.2.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have := hq.1
  have : Quasicategory (pullback r l) := quasicategory_of_innerFibration (barToBase p r l)
  have hp := isCoCartesianFibration_catElementsProj (barCategory C)
  have := hp.1
  have : Quasicategory (catElements (barCategory C)) :=
    quasicategory_of_innerFibration (catElements.proj (barCategory C))
  obtain ⟨g, hg, -, hgf⟩ := hf.exists_inverse hp
  have hge : IsCoCartesianEdge (catElements.proj (barCategory C)) (g.app _ e) :=
    hf.isCoCartesianEdge_of_app hp ((hgf.isCoCartesianEdge_app_iff hq e).1 he)
  have hi : T.IsInvertibleEdge ((g ≫ elementsPull CatObj.forget _ (coneCategory C) ≫ R).app _ e) :=
    hR _ ((isCoCartesianEdge_iff_isTransportEdge _).2 ((isTransportEdge_elementsPull _ _ _ _).2
      ((isCoCartesianEdge_iff_isTransportEdge _).1 hge)))
  have key : AreNaturallyEquivalent P (g ≫ elementsPull CatObj.forget _ (coneCategory C) ≫ R) := by
    have h₁ := hgf.areNaturallyEquivalent.comp_right P
    have h₂ := (hP.comp_left g).symm
    rw [Category.id_comp, Category.assoc] at h₁
    exact h₁.trans h₂
  exact (isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent key
    (Edge.mk' e)).2 ((isInvertibleEdge_iff_edge _).2 hi))

/-- The inclusion of a value of a restricted diagram is that of the diagram. -/
theorem inclusion_comp_elementsPull {K L : SSet.{u}}
    (χ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (s : L ⟶ K) (x : L _⦋0⦌) :
    catElements.inclusion (SSet.uliftFunctor.{u + 1, u}.map s ≫ χ) x ≫
      elementsPull CatObj.forget s χ = catElements.inclusion χ (s.app _ x) := by
  ext d y
  refine elements.Simplex.ext CatObj.forget χ
    (show s.app d (L.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op x) = _ from
      NatTrans.naturality_apply s (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op x) ?_
  exact (eqRec_heq _ _).trans (eqRec_heq _ _).symm

/-- The diagram of a cone, in the cone. -/
abbrev barInclusion : NDelta.{u} 1 ⟶ nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) :=
  nerveMap (Join.inclLeft _ _)

/-- The leg of a cone at an object. -/
def barLegEdge (k : (DeltaN.{u} 1)ᵒᵖ) :
    Edge (barInclusion.{u}.app _ (nerveEquiv.symm k)) barConeApex :=
  Edge.mk (ComposableArrows.mk₁ (Join.edge k (0 : Fin 1))) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl)

variable (C) in
/-- The infinity-category at `x` of the diagram of a cone. -/
abbrev barValue (x : (NDelta.{u} 1) _⦋0⦌) : SSet.{u} :=
  (CatInfty.obj ((barCategory C).app _ ⟨x⟩)).obj

variable (C) in
/-- The infinity-category at the apex of a cone. -/
abbrev apexValue : SSet.{u} :=
  (CatInfty.obj ((coneCategory C).app _ ⟨barConeApex⟩)).obj

variable (C) in
/-- The functor that the leg of a cone at `x` is. -/
def barLeg {x : (NDelta.{u} 1) _⦋0⦌} (a : Edge (barInclusion.app _ x) barConeApex) :
    barValue C x ⟶ apexValue C :=
  (CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj _) (ULift.up a.edge)
    (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map (coneCategory C))).hom

/-- **On each term of the bar construction** the functor of a cone is the leg of the cone, followed
by an equivalence. -/
theorem IsConeFunctor.exists_leg (h : IsConeFunctor C p r l P) :
    ∃ f E, IsClassifyingEquivalence (barCategory C) (barToBase p r l) f ∧ IsEquivalence E ∧
      ∀ (x : (NDelta.{u} 1) _⦋0⦌) (a : Edge (barInclusion.app _ x) barConeApex),
        AreNaturallyEquivalent (catElements.inclusion (barCategory C) x ≫ f ≫ P)
          (barLeg C a ≫ E) := by
  obtain ⟨f, R, hf, hR, hE, hP⟩ := h
  have : Quasicategory T := hE.2.1
  refine ⟨f, _, hf, hE, fun x a ↦ ((hP.comp_left _).symm).trans ?_⟩
  have e := inclusion_comp_elementsPull (coneCategory C)
    (nerveMap (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1))) x
  refine cast (congrArg (AreNaturallyEquivalent · _) (congrArg (· ≫ R) e.symm)) ?_
  exact areNaturallyEquivalent_inclusion_comp_of_edge
    (fun e he ↦ hR e ((isCoCartesianEdge_iff_isTransportEdge _).2 he)) a

variable (C) in
/-- **Every cone is a functor** on the elements of its diagram. -/
theorem exists_isConeFunctor : ∃ (M T : SSet.{u}) (r : M ⟶ NDelta.{u} 1)
    (P : pullback r (𝟙 _) ⟶ T), IsConeFunctor C (𝟙 _) r (𝟙 _) P :=
  exists_coneElements (coneCategory C)

end InfinityCat
