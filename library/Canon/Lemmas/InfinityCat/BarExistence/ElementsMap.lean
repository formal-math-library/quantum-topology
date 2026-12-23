import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEndsUnique
import Canon.Lemmas.InfinityCat.TraceFunctor.Cone

/-!
# The map of elements of a transformation of diagrams

A transformation `T` between diagrams `φ` and `ψ` of infinity-categories on `K` gives a map from the
elements of `φ` to the elements of `ψ` over `K`, by transport along the cylinder `K × Δ¹`.

## Main results

* `InfinityCat.exists_map_of_transformation`: the map preserves coCartesian edges, and on values it
  is the component of `T`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace InfinityCat

variable {K : SSet.{u}} [Quasicategory K]

/-- The edge `{k} × Δ¹` of a cylinder. -/
def cylinderEdgeAt (k : K _⦋0⦌) :
    Edge ((ι₀ : K ⟶ K ⊗ Δ[1]).app _ k) ((ι₁ : K ⟶ K ⊗ Δ[1]).app _ k) :=
  MapEdge.component (𝟙 (K ⊗ Δ[1])) (Category.comp_id _) (Category.comp_id _) k

omit [Quasicategory K] in
theorem yonedaEquiv_symm_cylinderEdgeAt (k : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (cylinderEdgeAt k).edge = lift (SSet.const k) (𝟙 Δ[1]) :=
  (SSet.yonedaEquiv.symm_apply_apply _).trans (Category.comp_id _)

/-- A map between the parts of a coCartesian fibration over the ends of a cylinder that is the end
of a transport along the cylinder preserves coCartesian edges, and on fibres it is a functor
associated to the sides. -/
theorem isAssociatedFunctor_of_ends {E F Y : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]}
    (hP : IsCoCartesianFibration P) {a : F ⟶ E} {p : F ⟶ K} (sq : IsPullback a p P ι₀) {b : Y ⟶ E}
    {q : Y ⟶ K} (sq' : IsPullback b q P ι₁) {v : F ⊗ Δ[1] ⟶ E} (hv : v ≫ P = p ▷ Δ[1])
    (hv₀ : ι₀ ≫ v = a)
    (hvc : ∀ x, IsCoCartesianEdge P (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ v)))
    {θ : F ⟶ Y} (hθb : θ ≫ b = ι₁ ≫ v) (hθ : θ ≫ q = p) :
    (∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (θ.app _ e)) ∧
      ∀ k, IsAssociatedFunctor P (cylinderEdgeAt k) ((fibreIsoOfIsPullback sq k).inv ≫
        fibreMap θ hθ k ≫ (fibreIsoOfIsPullback sq' k).hom) := by
  have hm := FurtherTheory.isMapOfEnds_of_family hP sq sq' hv hv₀ hvc hθb hθ
  refine ⟨fun e he => (hm.isAssociatedMap hP sq).2.isCoCartesianEdge_app hP (hθ.symm ▸ he),
    fun k => ?_⟩
  refine ⟨((fibreIsoOfIsPullback sq k).inv ≫ (fibre p k).ι) ▷ Δ[1] ≫ v, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hv, ← comp_whiskerRight, Category.assoc, fibre_ι_comp, comp_const,
      yonedaEquiv_symm_cylinderEdgeAt, comp_lift, comp_const, Category.comp_id]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hvc _
  · rw [ι₀_comp_assoc, hv₀, Category.assoc, fibreIsoOfIsPullback_inv_ι]
  · rw [ι₁_comp_assoc, ← hθb, Category.assoc, Category.assoc, Category.assoc,
      fibreIsoOfIsPullback_hom_ι, Straightening.fibreMap_ι_assoc]

omit [Quasicategory K] in
/-- The parts of a coCartesian fibration over the ends of a cylinder are joined by transport. -/
theorem exists_transport_of_ends {E F Y : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]}
    (hP : IsCoCartesianFibration P) {a : F ⟶ E} {p : F ⟶ K} (sq : IsPullback a p P ι₀) {b : Y ⟶ E}
    {q : Y ⟶ K} (sq' : IsPullback b q P ι₁) :
    ∃ (v : F ⊗ Δ[1] ⟶ E) (θ : F ⟶ Y), v ≫ P = p ▷ Δ[1] ∧ ι₀ ≫ v = a ∧
      (∀ x, IsCoCartesianEdge P (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ v))) ∧
        θ ≫ b = ι₁ ≫ v ∧ θ ≫ q = p := by
  obtain ⟨v, hv, hv₀, hvc⟩ := hP.exists_coCartesian_homotopy a (p ▷ Δ[1])
    ((SSet.ι₀_comp _).trans sq.w.symm)
  exact ⟨v, sq'.lift (ι₁ ≫ v) p (by
      rw [Category.assoc, hv]
      exact SSet.ι₁_comp _), hv, hv₀, hvc, sq'.lift_fst _ _ _, sq'.lift_snd _ _ _⟩

variable (D : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u})

/-- **The elements of a diagram on a cylinder**: transport along the cylinder is a map between the
elements over its ends that preserves coCartesian edges, and on values it is the functor of the
diagram. -/
theorem areNaturallyEquivalent_of_transport
    {V : catElements (SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ D) ⊗ Δ[1] ⟶ catElements D}
    {θ : catElements (SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ D) ⟶
      catElements (SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ D)}
    (hV : V ≫ catElements.proj D = catElements.proj _ ▷ Δ[1])
    (hV₀ : ι₀ ≫ V = elementsPull CatObj.forget ι₀ D)
    (hVc : ∀ x, IsCoCartesianEdge (catElements.proj D)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ V)))
    (hV₁ : θ ≫ elementsPull CatObj.forget ι₁ D = ι₁ ≫ V)
    (hθ : θ ≫ catElements.proj _ = catElements.proj _) :
    (∀ e, IsCoCartesianEdge (catElements.proj _) e →
      IsCoCartesianEdge (catElements.proj _) (θ.app _ e)) ∧
      ∀ k : K _⦋0⦌, AreNaturallyEquivalent
        (elements.fibreInclusion CatObj.forget (SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ D) k ≫
          fibreMap θ hθ k)
        ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]))
          (ULift.up (cylinderEdgeAt k).edge) (congrArg ULift.up (cylinderEdgeAt k).src_eq)
            (congrArg ULift.up (cylinderEdgeAt k).tgt_eq)).map D)).hom ≫
          elements.fibreInclusion CatObj.forget (SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ D) k) := by
  obtain ⟨hc, hF⟩ := isAssociatedFunctor_of_ends (isCoCartesianFibration_catElementsProj D)
    (isPullback_elementsPull CatObj.forget ι₀ D) (isPullback_elementsPull CatObj.forget ι₁ D)
    hV hV₀ hVc hV₁ hθ
  refine ⟨hc, fun k => ?_⟩
  let i₀ := fibreIsoOfIsPullback (isPullback_elementsPull CatObj.forget ι₀ D) k
  let i₁ := fibreIsoOfIsPullback (isPullback_elementsPull CatObj.forget ι₁ D) k
  have e₀ : elements.fibreInclusion CatObj.forget (SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ D) k ≫
      i₀.hom = elements.fibreInclusion CatObj.forget D (ι₀.app _ k) := by
    refine (cancel_mono (fibre _ _).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (fibreIsoOfIsPullback_hom_ι _ k)).trans ?_))
    exact (Category.assoc _ _ _).symm.trans (inclusion_comp_elementsPull D ι₀ k)
  have e₁ : elements.fibreInclusion CatObj.forget (SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ D) k ≫
      i₁.hom = elements.fibreInclusion CatObj.forget D (ι₁.app _ k) := by
    refine (cancel_mono (fibre _ _).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (fibreIsoOfIsPullback_hom_ι _ k)).trans ?_))
    exact (Category.assoc _ _ _).symm.trans (inclusion_comp_elementsPull D ι₁ k)
  have h₀ : ∀ {A B B' C C' : SSet.{u}} (i : B ≅ B') (j : C ≅ C') (x : A ⟶ B) (f : B ⟶ C)
      {y : A ⟶ B'}, x ≫ i.hom = y → (y ≫ i.inv ≫ f ≫ j.hom) ≫ j.inv = x ≫ f := by
    rintro _ _ _ _ _ i j x f _ rfl
    simp
  have h₁ : ∀ {A B C C' : SSet.{u}} (j : C ≅ C') (x : B ⟶ C) (g : A ⟶ B) {y : B ⟶ C'},
      x ≫ j.hom = y → (g ≫ y) ≫ j.inv = g ≫ x := by
    rintro _ _ _ _ j x g _ rfl
    simp
  exact (congrArg₂ AreNaturallyEquivalent (h₀ i₀ i₁ _ _ e₀) (h₁ i₁ _ _ e₁)).mp
    ((areNaturallyEquivalent_fibreInclusion_comp_associated D (cylinderEdgeAt k) _
      (hF k)).comp_right i₁.inv)

/-- **The map of elements of a transformation** of diagrams of infinity-categories is over the shape
and preserves coCartesian edges, and on values it is the component of the transformation. -/
theorem exists_map_of_transformation {φ ψ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (T : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u}) (h₀ : ι₀ ≫ T = φ)
    (h₁ : ι₁ ≫ T = ψ) :
    ∃ (θ : catElements φ ⟶ catElements ψ) (hθ : θ ≫ catElements.proj _ = catElements.proj _),
      (∀ e, IsCoCartesianEdge (catElements.proj _) e →
        IsCoCartesianEdge (catElements.proj _) (θ.app _ e)) ∧
        ∀ k : K _⦋0⦌, AreNaturallyEquivalent
          (elements.fibreInclusion CatObj.forget φ k ≫ fibreMap θ hθ k)
          ((CatInfty.functor (MapEdge.component T h₀ h₁ ⟨k⟩)).hom ≫
            elements.fibreInclusion CatObj.forget ψ k) := by
  have e₀ : SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫
      (LeftStraighten.Family.uliftTensorIso K ⦋1⦌).inv ≫ T = φ := by
    subst h₀
    rfl
  have e₁ : SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫
      (LeftStraighten.Family.uliftTensorIso K ⦋1⦌).inv ≫ T = ψ := by
    subst h₁
    rfl
  subst e₀ e₁
  let D := (LeftStraighten.Family.uliftTensorIso K ⦋1⦌).inv ≫ T
  obtain ⟨V, θ, hV, hV₀, hVc, hV₁, hθ⟩ := exists_transport_of_ends
    (isCoCartesianFibration_catElementsProj D) (isPullback_elementsPull CatObj.forget ι₀ D)
    (isPullback_elementsPull CatObj.forget ι₁ D)
  exact ⟨θ, hθ, areNaturallyEquivalent_of_transport D hV hV₀ hVc hV₁ hθ⟩

end InfinityCat
