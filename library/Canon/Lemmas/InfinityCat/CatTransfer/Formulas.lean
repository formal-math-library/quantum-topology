import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CatTransfer.SectionsMap
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Formulas for the limits and colimits of a diagram of infinity-categories

Let `p` be a diagram of infinity-categories whose elements form a coCartesian fibration over the
shape.  If one limit of `p` is the infinity-category of coCartesian sections of the elements, then
every limit is that of every coCartesian fibration classified by `p`; if one colimit is the
localisation of the elements at the coCartesian edges, then every colimit is that of every
fibration classified by `p` (Lurie, *Higher topos theory*, Corollaries 3.3.3.2 and 3.3.4.3).

## Main results

* `InfinityCat.CatTransfer.isLocalization_comp_isEquivalence`: a localisation followed by an
  equivalence is a localisation.
* `InfinityCat.CatTransfer.exists_limit_formula`
* `InfinityCat.CatTransfer.exists_colimit_formula`
* `InfinityCat.CatTransfer.isClassifyingEquivalence_catElements`
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre pre_map)
open SSet (yonedaEquiv yonedaEquiv_comp)

namespace InfinityCat.CatTransfer

section Auxiliary

variable {C D D' S X Y : SSet.{u}}

/-- The projection of an infinity-category to the point is an inner fibration. -/
theorem innerFibration_from (N : SSet.{u}) [Quasicategory N] :
    InnerFibration (stdSimplex.isTerminalObj₀.from N) :=
  ⟨fun _ _ i hi => by
    obtain @⟨m, j, h0, hm⟩ := hi
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' f h0 hm
    exact ⟨⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩⟩

/-- Over the point natural equivalence is natural equivalence over the base. -/
theorem areNaturallyEquivalentOver_from [Quasicategory D] {F G : C ⟶ D}
    (h : AreNaturallyEquivalent F G) :
    AreNaturallyEquivalentOver (stdSimplex.isTerminalObj₀.from D) F G := by
  have := innerFibration_from D
  obtain ⟨H, h₀, h₁, hh⟩ := h
  exact areNaturallyEquivalentOver_of_transformation H h₀ h₁
    (stdSimplex.isTerminalObj₀.hom_ext _ _) hh

/-- A natural equivalence over a base is a natural equivalence. -/
theorem areNaturallyEquivalent_of_areNaturallyEquivalentOver {q : D ⟶ S} {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) : AreNaturallyEquivalent F G := by
  obtain ⟨H, h₀, h₁, -, hh⟩ := h.exists_invertibleTransformation
  exact ⟨H, h₀, h₁, hh⟩

/-- Naturally equivalent maps to a simplicial set over a vertex of the base are naturally
equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_const {q : Y ⟶ S} [InnerFibration q] {F G : C ⟶ D}
    (h : AreNaturallyEquivalent F G) (φ : D ⟶ Y) (s : S _⦋0⦌) (hφ : φ ≫ q = SSet.const s) :
    AreNaturallyEquivalentOver q (F ≫ φ) (G ≫ φ) := by
  obtain ⟨H, h₀, h₁, hh⟩ := h
  refine areNaturallyEquivalentOver_of_transformation (H ≫ φ) (by rw [reassoc_of% h₀])
    (by rw [reassoc_of% h₁]) ?_ fun k => ?_
  · rw [Category.assoc, Category.assoc, hφ, comp_const, comp_const, comp_const]
  · exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map φ) (yonedaEquiv_comp _ _).symm
      ((hh k).map φ)

/-- The lift of an equivalence to a larger universe is an equivalence. -/
theorem isEquivalence_uliftMap {a : C ⟶ D} (ha : IsEquivalence a) :
    IsEquivalence (SSet.uliftFunctor.{v, u}.map a) := by
  obtain ⟨hC, hD, b, ⟨H, h₀, h₁, hH⟩, ⟨H', h₀', h₁', hH'⟩⟩ := ha
  refine ⟨inferInstance, inferInstance, SSet.uliftFunctor.{v, u}.map b,
    ⟨uliftTransformation.{v} H, ?_, ?_, isInvertibleTransformation_uliftTransformation hH⟩,
    ⟨uliftTransformation.{v} H', ?_, ?_, isInvertibleTransformation_uliftTransformation hH'⟩⟩
  · rw [ι₀_uliftTransformation, h₀, CategoryTheory.Functor.map_id]
  · rw [ι₁_uliftTransformation, h₁, CategoryTheory.Functor.map_comp]
  · rw [ι₀_uliftTransformation, h₀', CategoryTheory.Functor.map_comp]
  · rw [ι₁_uliftTransformation, h₁', CategoryTheory.Functor.map_id]

/-- Restriction along an equivalence is an equivalence of infinity-categories of maps. -/
theorem isEquivalence_pre {a : D ⟶ D'} (ha : IsEquivalence a) (E : SSet.{u}) [Quasicategory E] :
    IsEquivalence ((pre a).app E) := by
  obtain ⟨-, -, b, ⟨H, h₀, h₁, hH⟩, ⟨H', h₀', h₁', hH'⟩⟩ := ha
  refine ⟨inferInstance, inferInstance, (pre b).app E, ?_, ?_⟩
  · have h := (areNaturallyEquivalent_pre (E := E) H' hH').symm
    rwa [h₀', h₁', MonoidalClosed.pre_id, NatTrans.id_app, pre_map, NatTrans.comp_app] at h
  · have h := (areNaturallyEquivalent_pre (E := E) H hH).symm
    rwa [h₀, h₁, MonoidalClosed.pre_id, NatTrans.id_app, pre_map, NatTrans.comp_app] at h

/-- A localisation followed by an equivalence is a localisation. -/
theorem isLocalization_comp_isEquivalence {W : Set (C _⦋1⦌)} {f : C ⟶ D} {a : D ⟶ D'}
    (hf : IsLocalization f W) (ha : IsEquivalence a) : IsLocalization (f ≫ a) W := by
  refine ⟨ha.2.1, fun E hE => ?_⟩
  obtain ⟨R, hR, hReq⟩ := hf.2 E hE
  refine ⟨(pre a).app E ≫ R, ?_, (isEquivalence_pre ha E).comp hReq⟩
  rw [Category.assoc, hR, pre_map, NatTrans.comp_app]

end Auxiliary

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  {X : SSet.{u}} {q : X ⟶ K} {e : catElements p ⟶ X}

/-- The comparison map from a value lies over its vertex. -/
theorem catElements_inclusion_proj (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    (k : K _⦋0⦌) : catElements.inclusion p k ≫ catElements.proj p = SSet.const k := by
  ext d x
  change K.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op k = K.map (d.unop.const _ 0).op k
  rfl

/-- **Every limit of a diagram of infinity-categories is the infinity-category of coCartesian
sections of every fibration it classifies**, as soon as one limit is that of its elements. -/
theorem exists_limit_formula (hp : IsCoCartesianFibration (catElements.proj p))
    {c₀ : DiagramLimit p} {θ₀ : (CatInfty.obj c₀.apex).obj ⟶ Sections (catElements.proj p)}
    (hθ₀ : IsEquivalence θ₀)
    (heval : ∀ k : K _⦋0⦌, AreNaturallyEquivalentOver (catElements.proj p)
      (θ₀ ≫ coCartesianSectionsEval (catElements.proj p) (fst K (Δ[0] : SSet.{u})) k)
      ((CatInfty.functor (c₀.leg ⟨k⟩)).hom ≫ catElements.inclusion p k))
    (he : IsClassifyingEquivalence p q e) (c : DiagramLimit p) :
    ∃ θ : (CatInfty.obj c.apex).obj ⟶
        (coCartesianSections q (fst K (Δ[0] : SSet.{u})) : SSet.{u}),
      IsEquivalence θ ∧ ∀ k : K _⦋0⦌,
        AreNaturallyEquivalentOver q
          (θ ≫ coCartesianSectionsEval q (fst K (Δ[0] : SSet.{u})) k)
          ((CatInfty.functor (c.leg ⟨k⟩)).hom ≫ catElements.inclusion p k ≫ e) := by
  obtain ⟨hq, he⟩ := he
  have := hq.1
  obtain ⟨a, ha, hleg⟩ := exists_isEquivalence_limit_legs c c₀
  obtain ⟨θ₁, hθ₁, heval₁⟩ := exists_isEquivalence_sectionsMap hp hq he
  refine ⟨a ≫ θ₀ ≫ θ₁, ha.comp (hθ₀.comp hθ₁), fun k => ?_⟩
  rw [Category.assoc, Category.assoc, heval₁]
  have h₁ := areNaturallyEquivalentOver_comp_left a
    (areNaturallyEquivalentOver_comp_right e he.1 (heval k))
  simp only [Category.assoc] at h₁
  refine areNaturallyEquivalentOver_trans hq h₁ ?_
  rw [← Category.assoc a]
  refine areNaturallyEquivalentOver_of_const (hleg ⟨k⟩) _ k ?_
  rw [Category.assoc, he.1, catElements_inclusion_proj]

/-- **Every colimit of a diagram of infinity-categories is the localisation of every fibration it
classifies at the coCartesian edges**, as soon as one colimit is that of its elements. -/
theorem exists_colimit_formula (hp : IsCoCartesianFibration (catElements.proj p))
    {c₀ : DiagramColimit p} {i₀ : catElements p ⟶ (CatInfty.obj c₀.apex).obj}
    (hi₀ : IsLocalization (SSet.uliftFunctor.{v, u}.map i₀)
      {f | IsCoCartesianEdge (catElements.proj p) f.down})
    (hleg₀ : ∀ k : K _⦋0⦌, AreNaturallyEquivalent (catElements.inclusion p k ≫ i₀)
      (CatInfty.functor (c₀.leg ⟨k⟩)).hom)
    (he : IsClassifyingEquivalence p q e) (c : DiagramColimit p) :
    ∃ i : X ⟶ (CatInfty.obj c.apex).obj,
      IsLocalization (SSet.uliftFunctor.{v, u}.map i) {f | IsCoCartesianEdge q f.down} ∧
      ∀ k : K _⦋0⦌,
        AreNaturallyEquivalentOver
          (stdSimplex.isTerminalObj₀.from (CatInfty.obj c.apex).obj)
          (catElements.inclusion p k ≫ e ≫ i) (CatInfty.functor (c.leg ⟨k⟩)).hom := by
  obtain ⟨hq, he⟩ := he
  have := hq.1
  have := hp.1
  obtain ⟨a, ha, hleg⟩ := exists_isEquivalence_colimit_legs c₀ c
  obtain ⟨-, hec, g, -, hgc, hX, hY⟩ := exists_inverse_preserving hp hq he
  obtain ⟨H, h₀, h₁, -, hH⟩ := hX.exists_invertibleTransformation
  obtain ⟨H', h₀', h₁', -, hH'⟩ := hY.exists_invertibleTransformation
  refine ⟨g ≫ i₀ ≫ a, ?_, fun k => ?_⟩
  · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← Category.assoc]
    refine isLocalization_comp_isEquivalence (isLocalization_comp_of_homotopyInverse
      (SSet.uliftFunctor.{v, u}.map e) (SSet.uliftFunctor.{v, u}.map g) (uliftTransformation.{v} H)
      ?_ ?_ (isInvertibleTransformation_uliftTransformation hH) (uliftTransformation.{v} H')
      ?_ ?_ (isInvertibleTransformation_uliftTransformation hH')
      (W := {f | IsCoCartesianEdge (catElements.proj p) f.down})
      (W' := {f | IsCoCartesianEdge q f.down}) (fun f hf => hec f.down hf)
      (fun f hf => hgc f.down hf) hi₀) (isEquivalence_uliftMap ha)
    · rw [ι₀_uliftTransformation, h₀, CategoryTheory.Functor.map_id]
    · rw [ι₁_uliftTransformation, h₁, CategoryTheory.Functor.map_comp]
    · rw [ι₀_uliftTransformation, h₀', CategoryTheory.Functor.map_comp]
    · rw [ι₁_uliftTransformation, h₁', CategoryTheory.Functor.map_id]
  · have hc : Quasicategory (CatInfty.obj c.apex).obj := (CatInfty.obj c.apex).property
    refine areNaturallyEquivalentOver_from (AreNaturallyEquivalent.trans ?_
      (((hleg₀ k).comp_right a).trans (hleg ⟨k⟩)))
    have h := ((areNaturallyEquivalent_of_areNaturallyEquivalentOver hX).comp_right
      (i₀ ≫ a)).comp_left (catElements.inclusion p k)
    simp only [Category.id_comp, Category.assoc] at h ⊢
    exact h.symm

/-- A diagram classifies the projection from its elements, by the identity. -/
theorem isClassifyingEquivalence_catElements (hp : IsCoCartesianFibration (catElements.proj p)) :
    IsClassifyingEquivalence p (catElements.proj p) (𝟙 (catElements p)) :=
  ⟨hp, have := hp.1; isEquivalenceOver_refl (catElements.proj p)⟩

end InfinityCat.CatTransfer
