import Canon.Lemmas.InfinityCat.BarExistence.ElementsMap
import Canon.Lemmas.InfinityCat.BarExistence.Proofs.ClassLift
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.BarFunctors

/-!
# Universal functors out of the fibres of a coCartesian fibration

Let the fibres of a coCartesian fibration carry classes of functors that transport carries to each
other. Functors out of the fibres that are universal in these classes are the fibres of one map over
the base, to the elements of a diagram of functors that preserve small colimits.

## Main results

* `InfinityCat.BarExistence.exists_universal_map`: the map to the elements.
-/

universe w v u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open MonoidalClosed (pre)

noncomputable section

namespace InfinityCat.BarExistence

open BarRealization

/-- Functors at equivalent vertices are naturally equivalent. -/
theorem areNaturallyEquivalent_homOfVertex_of_edge {X E : SSet.{u}} [Quasicategory E]
    {F G : ((ihom X).obj E) _⦋0⦌} (e : Edge F G) (he : IsInvertibleEdge e) :
    AreNaturallyEquivalent (homOfVertex F) (homOfVertex G) := by
  rw [areNaturallyEquivalent_iff_natEquiv, CobordismGeneral.Localisation.natEquiv_iff_vertexIso,
    diagramVertex_homOfVertex_eq, diagramVertex_homOfVertex_eq]
  exact nonempty_hoIso_of_edge e he

/-- Restriction along an equivalence is an equivalence between corresponding classes of functors. -/
theorem isEquivalenceBetween_pre {X Y E : SSet.{u}} [Quasicategory E] {f : X ⟶ Y}
    (hf : IsEquivalence f) {c : (Y ⟶ E) → Prop} {c' : (X ⟶ E) → Prop} (h : ∀ F, c F ↔ c' (f ≫ F))
    (hc : ∀ {F G : X ⟶ E}, AreNaturallyEquivalent F G → c' F → c' G) :
    IsEquivalenceBetween ((pre f).app E) {F | c (homOfVertex F)} {F | c' (homOfVertex F)} := by
  have := hf.1
  have := hf.2.1
  refine SatakeTheory.isEquivalenceBetween_preimage (CatTransfer.isEquivalence_pre hf E) (fun F => ?_)
    fun e he h => hc (areNaturallyEquivalent_homOfVertex_of_edge e he).symm h
  exact (h _).trans (iff_of_eq (congrArg c' (homOfVertex_pre f F).symm))

/-- Restrictions that are equivalences between classes of functors compose. -/
theorem isEquivalenceBetween_pre_comp {X Y Z E : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {S : Set (((ihom Z).obj E) _⦋0⦌)} {T : Set (((ihom Y).obj E) _⦋0⦌)}
    {U : Set (((ihom X).obj E) _⦋0⦌)} (hg : IsEquivalenceBetween ((pre g).app E) S T)
    (hf : IsEquivalenceBetween ((pre f).app E) T U) :
    IsEquivalenceBetween ((pre (f ≫ g)).app E) S U := by
  rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  exact SatakeTheory.isEquivalenceBetween_comp hg hf

/-- Functors that correspond along equivalences, after a functor. -/
theorem areNaturallyEquivalent_of_squares {V V' F F' W W' E : SSet.{u}} [Quasicategory W']
    [Quasicategory E] {i : V ⟶ F} {i' : V' ⟶ F'} {f : F ⟶ W} {f' : F' ⟶ W'} {s : W ⟶ V}
    {s' : W' ⟶ V'} {a : V ⟶ V'} {b : F ⟶ F'} {t : W ⟶ W'}
    (h₁ : AreNaturallyEquivalent (i ≫ b) (a ≫ i')) (h₂ : AreNaturallyEquivalent (f ≫ t) (b ≫ f'))
    (hs : AreNaturallyEquivalent (s ≫ i ≫ f) (𝟙 W))
    (hs' : AreNaturallyEquivalent (𝟙 V') ((i' ≫ f') ≫ s')) (G : V' ⟶ E) :
    AreNaturallyEquivalent (t ≫ s' ≫ G) (s ≫ a ≫ G) := by
  have h₃ := (h₂.comp_right (s' ≫ G)).comp_left (s ≫ i)
  have h₄ := (h₁.comp_right (f' ≫ s' ≫ G)).comp_left s
  have h₅ := hs.comp_right (t ≫ s' ≫ G)
  have h₆ := (hs'.comp_right G).comp_left (s ≫ a)
  simp only [Category.assoc, Category.id_comp] at h₃ h₄ h₅ h₆
  exact (h₅.symm.trans h₃).trans (h₄.trans h₆.symm)

variable {Q : SSet.{u} → Prop} {D : Type u} [Category.{0} D] {X : SSet.{u}} {x : X ⟶ nerve D}

/-- **Universal functors out of the fibres of a coCartesian fibration** are the fibres of one
functor over the base, to the elements of a diagram of functors that preserve small colimits, if
transport carries the classes of functors to each other. -/
theorem exists_universal_map (hx : IsCoCartesianFibration x)
    (hQ : ∀ E : SSet.{u}, Q E → Quasicategory E)
    (cls : ∀ (k : (nerve D) _⦋0⦌) (E : SSet.{u}), ((fibre x k : SSet.{u}) ⟶ E) → Prop)
    (hcls : ∀ k {E : SSet.{u}} {F G : (fibre x k : SSet.{u}) ⟶ E}, Q E →
      AreNaturallyEquivalent F G → cls k E F → cls k E G)
    (hcomp : ∀ k {E E' : SSet.{u}} (F : (fibre x k : SSet.{u}) ⟶ E) (G : E ⟶ E'), Q E → Q E' →
      cls k E F → PreservesSmallColimits.{w} G → cls k E' (F ≫ G))
    (hedge : ∀ {k k' : (nerve D) _⦋0⦌} (e : Edge k k') (t : (fibre x k : SSet.{u}) ⟶ fibre x k'),
      IsAssociatedFunctor x e t → ∀ {E : SSet.{u}} (G : (fibre x k' : SSet.{u}) ⟶ E), Q E →
        cls k' E G → cls k E (t ≫ G))
    (h : ∀ k, ∃ (Z : SSet.{u}) (g : (fibre x k : SSet.{u}) ⟶ Z), IsUniversalIn.{w} Q (cls k) g) :
    ∃ (B : SSet.uliftFunctor.{u + 1, u}.obj (nerve D) ⟶
        (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1}))
      (θ : X ⟶ catElements (B ≫ Subcomplex.ι _)) (hθ : θ ≫ catElements.proj _ = x),
      (∀ e, IsCoCartesianEdge x e →
        IsCoCartesianEdge (catElements.proj (B ≫ Subcomplex.ι _)) (θ.app _ e)) ∧
      ∀ k (E : SSet.{u}), Q E → IsEquivalenceBetween ((pre (fibreMap θ hθ k)).app E)
        (cocontinuousMaps.{w} (fibre (catElements.proj (B ≫ Subcomplex.ι _)) k : SSet.{u}) E)
        {F | cls k E (homOfVertex F)} := by
  obtain ⟨φ, f, hf⟩ := exists_isClassifyingEquivalence hx
  have hφ := isCoCartesianFibration_catElementsProj φ
  obtain ⟨hfx, hfc, g, hg, hgc, h₁, h₂⟩ := CatTransfer.exists_inverse_preserving hφ hx hf.2
  have := hx.1
  have := hφ.1
  -- the value at a vertex and the fibre of the fibration
  let i : ∀ k : (nerve D) _⦋0⦌, (CatInfty.obj (φ.app (op ⦋0⦌) ⟨k⟩)).obj ⟶
      (fibre (catElements.proj φ) k : SSet.{u}) :=
    fun k => elements.fibreInclusion CatObj.forget φ k
  have hi : ∀ k, IsEquivalence (i k ≫ fibreMap f hfx k) := fun k =>
    (isEquivalence_fibreInclusion φ k).comp (hf.2.isEquivalence_fibreMap k)
  have hi' : ∀ k, ∃ s : (fibre x k : SSet.{u}) ⟶ (CatInfty.obj (φ.app (op ⦋0⦌) ⟨k⟩)).obj,
      AreNaturallyEquivalent (𝟙 _) ((i k ≫ fibreMap f hfx k) ≫ s) ∧
        AreNaturallyEquivalent (s ≫ i k ≫ fibreMap f hfx k) (𝟙 _) := fun k => (hi k).2.2
  choose s hs hs' using hi'
  have hv : ∀ k {E : SSet.{u}} (F : (fibre x k : SSet.{u}) ⟶ E),
      AreNaturallyEquivalent (s k ≫ (i k ≫ fibreMap f hfx k) ≫ F) F := fun k E F => by
    have h := (hs' k).comp_right F
    rwa [Category.assoc, Category.id_comp] at h
  have hedge' : ∀ {v v' : (SSet.uliftFunctor.{u + 1, u}.obj (nerve D)) _⦋0⦌} (e : Edge v v')
      {E : SSet.{u}} (G : (CatInfty.obj (φ.app (op ⦋0⦌) v')).obj ⟶ E), Q E →
        cls v'.down E (s v'.down ≫ G) →
          cls v.down E (s v.down ≫ (CatInfty.functor (e.map φ)).hom ≫ G) := by
    intro v v' e E G hE hG
    let a : Edge v.down v'.down :=
      Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
    obtain ⟨t, ht⟩ := hx.exists_isAssociatedFunctor a
    obtain ⟨t', ht'⟩ := hφ.exists_isAssociatedFunctor a
    have e₁ : AreNaturallyEquivalent (i v.down ≫ t')
        ((CatInfty.functor (e.map φ)).hom ≫ i v'.down) :=
      areNaturallyEquivalent_fibreInclusion_comp_associated φ a t' ht'
    have e₂ : AreNaturallyEquivalent (fibreMap f hfx _ ≫ t) (t' ≫ fibreMap f hfx _) :=
      IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hx f hfx hfc ht' ht
    have := quasicategory_fibre x v'.down
    have := hQ E hE
    exact hcls _ hE (areNaturallyEquivalent_of_squares e₁ e₂ (hs' v.down) (hs v'.down) G)
      (hedge a t ht _ hE hG)
  have huniv : ∀ v : (SSet.uliftFunctor.{u + 1, u}.obj (nerve D)) _⦋0⦌, ∃ (Z : CatObj.{u})
      (g : (CatInfty.obj (φ.app (op ⦋0⦌) v)).obj ⟶ Z.carrier),
        IsUniversalIn.{w} Q (fun E F => cls v.down E (s v.down ≫ F)) g := by
    intro v
    obtain ⟨Z, g, hg⟩ := h v.down
    refine ⟨⟨Z, hQ Z hg.1⟩, (i v.down ≫ fibreMap f hfx _) ≫ g, hg.1, fun E hE => ?_⟩
    have := hQ E hE
    exact isEquivalenceBetween_pre_comp (hg.2 E hE) (isEquivalenceBetween_pre (hi v.down)
      (c' := fun F => cls v.down E (s v.down ≫ F))
      (fun F => ⟨fun h => hcls _ hE (hv _ F).symm h, fun h => hcls _ hE (hv _ F) h⟩)
      fun e h => hcls _ hE (e.comp_left _) h)
  obtain ⟨B, T, t₀, t₁, hT⟩ := exists_universal_transformation.{w} φ (Q := Q)
    (fun v E F => cls v.down E (s v.down ≫ F)) (fun v E F G hE e => hcls _ hE (e.comp_left _))
    (fun v E E' F G hE hE' hF hG => hcomp _ _ G hE hE' hF hG) hedge' huniv
  obtain ⟨θ, hθ, hθc, hθT⟩ := exists_map_of_transformation T t₀ t₁
  refine ⟨B, g ≫ θ, by rw [Category.assoc, hθ, hg], fun e he => hθc _ (hgc _ he), fun k E hE => ?_⟩
  have := hQ E hE
  have hψ := isCoCartesianFibration_catElementsProj (B ≫ Subcomplex.ι _)
  have := hψ.1
  have := quasicategory_fibre (catElements.proj (B ≫ Subcomplex.ι _)) k
  have := quasicategory_fibre (catElements.proj φ) k
  have := quasicategory_fibre x k
  let j : (CatInfty.obj ((B ≫ Subcomplex.ι _).app (op ⦋0⦌) ⟨k⟩)).obj ⟶
      (fibre (catElements.proj (B ≫ Subcomplex.ι _)) k : SSet.{u}) :=
    elements.fibreInclusion CatObj.forget (B ≫ Subcomplex.ι _) k
  have hj : IsEquivalence j := isEquivalence_fibreInclusion _ k
  let t := (CatInfty.functor (MapEdge.component T t₀ t₁ ⟨k⟩)).hom
  have e₁ : AreNaturallyEquivalent (i k ≫ fibreMap θ hθ k) (t ≫ j) := hθT k
  have e₂ : AreNaturallyEquivalent (s k ≫ i k) (fibreMap g hg k) := by
    have e₃ : AreNaturallyEquivalent (𝟙 _) (fibreMap f hfx k ≫ fibreMap g hg k) :=
      AreNaturallyEquivalentOver.fibreMap (hF := Category.id_comp _)
        (hG := (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hg).trans hfx)) h₁ k
    have e₄ := e₃.comp_left (s k ≫ i k)
    have e₅ := hv k (fibreMap g hg k)
    simp only [Category.assoc, Category.comp_id] at e₄ e₅
    exact e₄.trans e₅
  have e : AreNaturallyEquivalent (s k ≫ t ≫ j) (fibreMap g hg k ≫ fibreMap θ hθ k) := by
    have e₃ := e₁.comp_left (s k)
    have e₄ := e₂.comp_right (fibreMap θ hθ k)
    rw [Category.assoc] at e₄
    exact e₃.symm.trans e₄
  refine FurtherTheorems.SmallTensor.isEquivalenceBetween_of_areNaturallyEquivalent e.pre
    (fun a b hab ha => ?_) ?_
  · refine hcls k hE ?_ ha
    rw [areNaturallyEquivalent_iff_natEquiv, CobordismGeneral.Localisation.natEquiv_iff_vertexIso,
      diagramVertex_homOfVertex_eq, diagramVertex_homOfVertex_eq]
    exact hab
  · have h₃ := isEquivalenceBetween_pre (E := E) hj (c := fun F => PreservesSmallColimits.{w} F)
      (c' := fun F => PreservesSmallColimits.{w} F)
      (fun F => (preservesSmallColimits_isEquivalence_comp_iff hj F).symm) fun e h =>
        (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e).1 h
    have := (hi k).1
    exact isEquivalenceBetween_pre_comp (isEquivalenceBetween_pre_comp h₃ ((hT ⟨k⟩).2 E hE))
      (isEquivalenceBetween_pre ⟨inferInstance, (hi k).1, i k ≫ fibreMap f hfx k, (hs' k).symm,
        (hs k).symm⟩ (fun F => Iff.rfl) fun e h => hcls k hE e h)

end InfinityCat.BarExistence
