import Canon.Lemmas.InfinityCat.ObjectSubcomplex
import Canon.Lemmas.InfinityCat.Proofs.CoherentDiagramMaps
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# Maps from a point into a cospan with a cone

Let `G` be a functor from a thin category with an initial object `z` to the category underlying
a simplicial category with Kan mapping objects, and `F` a cospan in it.  If the maps out of a
vertex `x` into the cospan map by weak equivalences to a cospan of Kan complexes with one leg a
fibration, to whose fibre product the maps into `G z` map by a weak equivalence, then restriction
from the diagram to the cospan is a weak equivalence of maps into the arrows out of `x`.

## Main results

* `CoherentNerve.isWeakEquivalence_cospan_precomp`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits HomotopicalAlgebra InfinityCat InfinityCat.LeftLocalization
open SSet.modelCategoryQuillen
open SSet.coneSlice (point homSpace)

noncomputable section

namespace CoherentNerve

/-- A commuting square of Kan complexes mapping by weak equivalences on its three lower corners
to two fibre products with a fibration leg maps to the second by a weak equivalence if it does to
the first. -/
theorem isWeakEquivalence_fibreProduct_comparison {W X Y Z W' X' Y' Z' W'' X'' Y'' Z'' : SSet.{v}}
    [KanComplex X] [KanComplex Y] [KanComplex Z] [KanComplex X'] [KanComplex Y'] [KanComplex Z']
    [KanComplex X''] [KanComplex Y''] [KanComplex Z''] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : a ≫ f = b ≫ g) {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    [Fibration f'] (h' : IsPullback a' b' f' g') {a'' : W'' ⟶ X''} {b'' : W'' ⟶ Y''}
    {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''} [Fibration f''] (h'' : IsPullback a'' b'' f'' g'')
    {ω : W ⟶ W'} {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} {ω' : W ⟶ W''} {α' : X ⟶ X''}
    {β' : Y ⟶ Y''} {γ' : Z ⟶ Z''}
    (hα : HigherCat.IsWeakEquivalence α) (hβ : HigherCat.IsWeakEquivalence β)
    (hγ : HigherCat.IsWeakEquivalence γ) (hα' : HigherCat.IsWeakEquivalence α')
    (hβ' : HigherCat.IsWeakEquivalence β') (hγ' : HigherCat.IsWeakEquivalence γ')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') (ha : ω ≫ a' = a ≫ α) (hb : ω ≫ b' = b ≫ β)
    (hf' : f ≫ γ' = α' ≫ f'') (hg' : g ≫ γ' = β' ≫ g'') (ha' : ω' ≫ a'' = a ≫ α')
    (hb' : ω' ≫ b'' = b ≫ β') (hω : HigherCat.IsWeakEquivalence ω) :
    HigherCat.IsWeakEquivalence ω' := by
  have e : ω ≫ HigherCat.hoPullback.lift h'.w =
      HigherCat.hoPullback.lift w ≫ HigherCat.hoPullback.map α β γ hf hg := by
    rw [HigherCat.hoPullback.comp_lift, HigherCat.hoPullback.lift_map]
    exact HigherCat.hoPullback.lift_congr _ ha hb
  have e' : ω' ≫ HigherCat.hoPullback.lift h''.w =
      HigherCat.hoPullback.lift w ≫ HigherCat.hoPullback.map α' β' γ' hf' hg' := by
    rw [HigherCat.hoPullback.comp_lift, HigherCat.hoPullback.lift_map]
    exact HigherCat.hoPullback.lift_congr _ ha' hb'
  have hρ : HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift w) :=
    HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα hβ hγ hf hg)
      (e ▸ hω.comp (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst h'))
  exact HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst h'')
    (e' ▸ hρ.comp
      (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα' hβ' hγ' hf' hg'))

variable {I J : Type} [SmallCategory I] [SmallCategory J] [Quiver.IsThin J] (F : I ⥤ J)

/-- The nerve of a small category over that of another, in any universe. -/
abbrev shapeMap : nerve (AsSmall.{v} I) ⟶ nerve (AsSmall.{v} J) :=
  nerveMap (AsSmall.down ⋙ F ⋙ AsSmall.up)

/-- The subset of a set of objects in the universe of the nerve. -/
def objectUnlift (P : Set I) : (objectSubcomplex.{max u v} P : SSet.{max u v}) ⟶
    SSet.uliftFunctor.{max u v, v}.obj (objectSubcomplex.{v} P : SSet.{v}) where
  app d := ↾fun y => ULift.up
    (⟨(y.1 : ComposableArrows (AsSmall.{max u v} I) d.unop.len) ⋙ AsSmall.down ⋙ AsSmall.up,
      (mem_objectSubcomplex_iff _).2 ((mem_objectSubcomplex_iff y.1).1 y.2)⟩ :
      (objectSubcomplex.{v} P : SSet.{v}).obj d)
  naturality _ _ _ := rfl

omit [Quiver.IsThin J] in
/-- The subset over the nerve of the category, in the universe of the nerve. -/
theorem objectUnlift_comp (P : Set I) :
    objectUnlift.{v, u} P ≫ SSet.uliftFunctor.map ((objectSubcomplex.{v} P).ι ≫ shapeMap.{v} F) =
      ((objectSubcomplex.{max u v} P).ι ≫ shapeMap.{max u v} F) ≫ nerveUnlift.{v, u} := by
  ext d y
  exact ULift.ext _ _ (by rfl)

omit [Quiver.IsThin J] in
/-- An object mapping to the values on a set of objects is under its subset. -/
theorem isUnder_objects {P : Set I} {z : J} (h : ∀ p ∈ P, Nonempty (z ⟶ F.obj p)) :
    IsUnder ((objectSubcomplex.{v} P).ι ≫ shapeMap.{v} F) z := fun σ j =>
  h _ ((mem_objectSubcomplex_iff σ.1).1 σ.2 j)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (G : J ⥤ C) (x : (SimplicialNerve C) _⦋0⦌)

/-- The maps to the value at an object as maps from a subset below it. -/
abbrev objectMap (P : Set I) (z : J) (h : ∀ p ∈ P, Nonempty (z ⟶ F.obj p)) :
    homSpace x (diagramVertex G z) ⟶ mapOver ((objectSubcomplex.{max u v} P).ι ≫
      shapeMap F ≫ liftedDiagram G) (sliceEnd x) :=
  natMap G x (objectUnlift_comp F P) z (isUnder_objects F h)

/-- The maps are compatible with restriction and composition. -/
theorem objectMap_restrict {P P' : Set I} (hP : objectSubcomplex.{max u v} P ≤ objectSubcomplex P')
    (hPP : P ⊆ P') {z z' : J} (g : z ⟶ z') (h : ∀ p ∈ P', Nonempty (z ⟶ F.obj p))
    (h' : ∀ p ∈ P, Nonempty (z' ⟶ F.obj p)) :
    objectMap F G x P' z h ≫ sieveRes (shapeMap F ≫ liftedDiagram G) (sliceEnd x) hP =
      whiskerArrow G x g ≫ objectMap F G x P z' h' := by
  have hP₀ : objectSubcomplex.{v} P ≤ objectSubcomplex P' := fun _ y hy =>
    (mem_objectSubcomplex_iff y).2 fun i => hPP ((mem_objectSubcomplex_iff y).1 hy i)
  have hz : ∀ p ∈ P, Nonempty (z ⟶ F.obj p) := fun p hp => h p (hPP hp)
  refine Eq.trans ?_ (natMap_of_hom G x (objectUnlift_comp F P) g (isUnder_objects F hz)
    (isUnder_objects F h'))
  exact natMap_restrict G x (objectUnlift_comp F P') (isUnder_objects F h) (objectUnlift_comp F P)
    (isUnder_objects F hz) (Subcomplex.homOfLE hP₀) rfl (Subcomplex.homOfLE hP) (by rfl) rfl

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- From a subset with a first object the maps to the value there are all the maps. -/
theorem isWeakEquivalence_objectMap [Quiver.IsThin I] {P : Set I} {i : I} (hi : i ∈ P)
    (h : ∀ p ∈ P, Nonempty (i ⟶ p)) (hF : ∀ p ∈ P, Nonempty (F.obj i ⟶ F.obj p)) :
    HigherCat.IsWeakEquivalence (objectMap F G x P (F.obj i) hF) := by
  have := mono_objectVertex.{max u v} hi
  refine isWeakEquivalence_natMap_of_leftAnodyne G x (objectUnlift_comp F P) (isUnder_objects F hF)
    (SSet.yonedaEquiv.symm (objectVertex.{max u v} hi)) (leftAnodyne_objectSubcomplex hi h)
    (SSet.yonedaEquiv.symm (objectVertex.{v} hi)) ?_ ?_ ?_
  · exact SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
  · exact SSet.yonedaEquiv.injective (ULift.ext _ _ (Subtype.ext (ComposableArrows.ext₀ rfl)))
  · exact SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)

/-- **A cospan with a cone.** If the maps out of `x` into the cospan map by weak equivalences to a
cospan of Kan complexes with a fibration leg with the maps into `G z` weakly equivalent to its
fibre product, then restriction to the cospan is a weak equivalence of maps into the arrows out
of `x`. -/
theorem isWeakEquivalence_cospan_precomp (F : WalkingCospan ⥤ J) {z : J} (hz : IsInitial z)
    {W₁ X₁ Y₁ Z₁ : SSet.{v}} [KanComplex X₁] [KanComplex Y₁] [KanComplex Z₁]
    {a₁ : W₁ ⟶ X₁} {b₁ : W₁ ⟶ Y₁} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} (hsq : IsPullback a₁ b₁ f₁ g₁)
    [Fibration f₁]
    {α : sHom (point x) (G.obj (F.obj WalkingCospan.left)) ⟶ X₁}
    {β : sHom (point x) (G.obj (F.obj WalkingCospan.right)) ⟶ Y₁}
    {γ : sHom (point x) (G.obj (F.obj WalkingCospan.one)) ⟶ Z₁}
    {ω : sHom (point x) (G.obj z) ⟶ W₁} (hα : HigherCat.IsWeakEquivalence α)
    (hβ : HigherCat.IsWeakEquivalence β) (hγ : HigherCat.IsWeakEquivalence γ)
    (hω : HigherCat.IsWeakEquivalence ω)
    (hf : eHomWhiskerLeft SSet (point x) (G.map (F.map WalkingCospan.Hom.inl)) ≫ γ = α ≫ f₁)
    (hg : eHomWhiskerLeft SSet (point x) (G.map (F.map WalkingCospan.Hom.inr)) ≫ γ = β ≫ g₁)
    (ha : ω ≫ a₁ = eHomWhiskerLeft SSet (point x) (G.map (hz.to _)) ≫ α)
    (hb : ω ≫ b₁ = eHomWhiskerLeft SSet (point x) (G.map (hz.to _)) ≫ β)
    (g : nerve (AsSmall.{max u v} WalkingCospan) ⟶ SimplicialNerve C)
    (hg' : shapeMap F ≫ liftedDiagram G = g) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (shapeMap F) hg' (sliceEnd x) :
      mapOver (liftedDiagram G) (sliceEnd x) ⟶ mapOver g (sliceEnd x)) := by
  subst hg'
  have hW := leftFibrations_sliceEnd x
  have := kanComplex_homSpace x
  have := fun {A : SSet.{max u v}} (f : A ⟶ SimplicialNerve C) ↦ hW.kanComplex_mapOver f
  let L := SSet.uliftFunctor.{u, v}
  have hlift : ∀ {A A' : SSet.{v}} (f : A ⟶ A'), HigherCat.IsWeakEquivalence f →
      HigherCat.IsWeakEquivalence (L.map f) := fun f hf =>
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff f).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat f).2 hf))
  have : KanComplex (L.obj X₁) := (SSet.Ulift.kanComplex_iff.{u} X₁).2 inferInstance
  have : KanComplex (L.obj Y₁) := (SSet.Ulift.kanComplex_iff.{u} Y₁).2 inferInstance
  have : KanComplex (L.obj Z₁) := (SSet.Ulift.kanComplex_iff.{u} Z₁).2 inferInstance
  have : Fibration (L.map f₁) := SSet.Ulift.fibration_map f₁
  have : PreservesLimitsOfShape WalkingCospan L :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u, v}))
  -- the arms and their end
  let P₁ : Set WalkingCospan := {c | c ≠ WalkingCospan.right}
  let P₂ : Set WalkingCospan := {c | c ≠ WalkingCospan.left}
  let Q : Set WalkingCospan → Set ((nerve (AsSmall.{max u v} WalkingCospan)) _⦋0⦌) := fun P =>
    {v | AsSmall.down.obj ((v : ComposableArrows (AsSmall.{max u v} WalkingCospan) 0).obj 0) ∈ P}
  have hclosed : ∀ {c c' : WalkingCospan}, (c ⟶ c') → c = c' ∨ c' = WalkingCospan.one := by
    rintro c c' (_ | _)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have edge : ∀ {a b : (nerve (AsSmall.{max u v} WalkingCospan)) _⦋0⦌}, SSet.Edge a b →
      Nonempty (AsSmall.down.obj ((a : ComposableArrows (AsSmall.{max u v} WalkingCospan) 0).obj 0) ⟶
        AsSmall.down.obj ((b : ComposableArrows (AsSmall.{max u v} WalkingCospan) 0).obj 0)) :=
    fun {a b} e => ⟨AsSmall.down.map (nerve.homEquiv e)⟩
  have closed₁ : ∀ {a b : (nerve (AsSmall.{max u v} WalkingCospan)) _⦋0⦌}, SSet.Edge a b →
      a ∈ Q P₁ → b ∈ Q P₁ := fun {a b} e ha => by
    obtain ⟨f⟩ := edge e
    rcases hclosed f with h | h
    · exact show _ ≠ WalkingCospan.right from h ▸ ha
    · exact show _ ≠ WalkingCospan.right from h.symm ▸ nofun
  have closed₂ : ∀ {a b : (nerve (AsSmall.{max u v} WalkingCospan)) _⦋0⦌}, SSet.Edge a b →
      a ∈ Q P₂ → b ∈ Q P₂ := fun {a b} e ha => by
    obtain ⟨f⟩ := edge e
    rcases hclosed f with h | h
    · exact show _ ≠ WalkingCospan.left from h ▸ ha
    · exact show _ ≠ WalkingCospan.left from h.symm ▸ nofun
  have sq : SSet.Subcomplex.BicartSq (objectSubcomplex.{max u v} (P₁ ∩ P₂)) (objectSubcomplex P₁)
      (objectSubcomplex P₂) (objectSubcomplex (P₁ ∪ P₂)) :=
    bicartSq_fullSubcomplex closed₁ closed₂
  let p : nerve (AsSmall.{max u v} WalkingCospan) ⟶ SimplicialNerve C :=
    shapeMap F ≫ liftedDiagram G
  have hT := isPullback_precomp_union p (q := sliceEnd x) sq
  have : Fibration (sieveRes p (sliceEnd x) sq.le₁₂) := hW.fibration_precomp _ rfl
  -- the maps to the values
  have h₁ : ∀ c ∈ P₁, Nonempty (WalkingCospan.left ⟶ c) := by
    rintro (_ | _ | _) hc
    · exact ⟨WalkingCospan.Hom.inl⟩
    · exact ⟨𝟙 _⟩
    · exact (hc rfl).elim
  have h₂ : ∀ c ∈ P₂, Nonempty (WalkingCospan.right ⟶ c) := by
    rintro (_ | _ | _) hc
    · exact ⟨WalkingCospan.Hom.inr⟩
    · exact (hc rfl).elim
    · exact ⟨𝟙 _⟩
  have h₀ : ∀ c ∈ P₁ ∩ P₂, Nonempty (WalkingCospan.one ⟶ c) := by
    rintro (_ | _ | _) hc
    · exact ⟨𝟙 _⟩
    · exact (hc.2 rfl).elim
    · exact (hc.1 rfl).elim
  have toF : ∀ {P : Set WalkingCospan} {i}, (∀ c ∈ P, Nonempty (i ⟶ c)) →
      ∀ c ∈ P, Nonempty (F.obj i ⟶ F.obj c) := fun h c hc => (h c hc).map F.map
  have hall : ∀ c ∈ P₁ ∪ P₂, Nonempty (z ⟶ F.obj c) := fun c _ => ⟨hz.to _⟩
  let η₁ := objectMap F G x P₁ _ (toF h₁)
  let η₂ := objectMap F G x P₂ _ (toF h₂)
  let η₀ := objectMap F G x (P₁ ∩ P₂) _ (toF h₀)
  let δ : homSpace x (diagramVertex G z) ⟶ _ := objectMap F G x (P₁ ∪ P₂) z hall
  have hη₁ : HigherCat.IsWeakEquivalence η₁ :=
    isWeakEquivalence_objectMap F G x (P := P₁) (i := WalkingCospan.left) nofun h₁ _
  have hη₂ : HigherCat.IsWeakEquivalence η₂ :=
    isWeakEquivalence_objectMap F G x (P := P₂) (i := WalkingCospan.right) nofun h₂ _
  have hη₀ : HigherCat.IsWeakEquivalence η₀ :=
    isWeakEquivalence_objectMap F G x (P := P₁ ∩ P₂) (i := WalkingCospan.one) ⟨nofun, nofun⟩ h₀ _
  -- the square of maps out of the vertex
  let f₂ := whiskerArrow G x (F.map WalkingCospan.Hom.inl)
  let g₂ := whiskerArrow G x (F.map WalkingCospan.Hom.inr)
  have w : whiskerArrow G x (hz.to (F.obj WalkingCospan.left)) ≫ f₂ =
      whiskerArrow G x (hz.to (F.obj WalkingCospan.right)) ≫ g₂ := by
    rw [← whiskerArrow_comp, ← whiskerArrow_comp]
    exact congrArg _ (hz.hom_ext _ _)
  have hL : ∀ {A A' A'' : SSet.{v}} {f : A ⟶ A'} {f' : A' ⟶ A''} {g : A ⟶ A''},
      f ≫ f' = g → L.map f ≫ L.map f' = L.map g := fun h =>
    (L.map_comp _ _).symm.trans (congrArg L.map h)
  have hle₁ : P₁ ∩ P₂ ⊆ P₁ := Set.inter_subset_left
  have hle₂ : P₁ ∩ P₂ ⊆ P₂ := Set.inter_subset_right
  have hδ : HigherCat.IsWeakEquivalence δ :=
    isWeakEquivalence_fibreProduct_comparison w (hsq.map L) hT (hlift α hα) (hlift β hβ) (hlift γ hγ)
      hη₁ hη₂ hη₀ ((hL hf).trans (L.map_comp _ _)) ((hL hg).trans (L.map_comp _ _))
      ((hL ha).trans (L.map_comp _ _)) ((hL hb).trans (L.map_comp _ _))
      (objectMap_restrict F G x sq.le₁₂ hle₁ (F.map WalkingCospan.Hom.inl) (toF h₁) (toF h₀)).symm
      (objectMap_restrict F G x sq.le₁₃ hle₂ (F.map WalkingCospan.Hom.inr) (toF h₂) (toF h₀)).symm
      (objectMap_restrict F G x sq.le₂₄ Set.subset_union_left (hz.to _) hall (toF h₁))
      (objectMap_restrict F G x sq.le₃₄ Set.subset_union_right (hz.to _) hall (toF h₂))
      (hlift ω hω)
  -- all of the maps
  have htop : IsUnder (𝟙 (nerve (AsSmall.{v} J))) z := fun _ _ => ⟨hz.to _⟩
  have eid : nerveUnlift.{v, u} ≫ SSet.uliftFunctor.map (𝟙 (nerve (AsSmall.{v} J))) =
      𝟙 _ ≫ nerveUnlift.{v, u} := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  let κ : homSpace x (diagramVertex G z) ⟶ mapOver (liftedDiagram G) (sliceEnd x) :=
    natMap G x eid z htop
  have hκ : HigherCat.IsWeakEquivalence κ := by
    have : Mono (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z)) :
        (Δ[0] : SSet.{max u v}) ⟶ nerve (AsSmall.{max u v} J)) :=
      stdSimplex.isTerminalObj₀.mono_from _
    exact isWeakEquivalence_natMap_of_leftAnodyne G x eid htop
      (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z))) (leftAnodyne_const_asSmall hz)
      (shapeVertex z) (Category.comp_id _) (shapeUnlift_comp_vertex z).symm (Category.comp_id _)
  let U := objectSubcomplex.{max u v} (P₁ ∪ P₂)
  have : IsIso U.ι := by
    have hU : ∀ (d : SimplexCategoryᵒᵖ) (y : (nerve (AsSmall.{max u v} WalkingCospan)).obj d),
        y ∈ U.obj d := fun d y => (mem_objectSubcomplex_iff y).2 fun i => by
      rcases AsSmall.down.obj ((y : ComposableArrows _ d.unop.len).obj i) with _ | _ | _
      · exact Or.inl nofun
      · exact Or.inl nofun
      · exact Or.inr nofun
    have : ∀ d, IsIso (U.ι.app d) := fun d => (isIso_iff_bijective _).2
      ⟨fun a b hab => Subtype.ext hab, fun y => ⟨⟨y, hU d y⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  refine HigherCat.IsWeakEquivalence.of_comp_left hκ
    (HigherCat.IsWeakEquivalence.of_comp_right
      (g := mapOver.precomp U.ι (rfl : U.ι ≫ p = U.ι ≫ p) (sliceEnd x))
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso
        (mapOver.precompIso (asIso U.ι) (rfl : U.ι ≫ p = U.ι ≫ p) (sliceEnd x)).hom)) ?_)
  rw [Category.assoc, SSet.ArrowRetraction.precomp_comp]
  have e := natMap_restrict G x eid htop (objectUnlift_comp F (P₁ ∪ P₂)) (isUnder_objects F hall)
    ((objectSubcomplex.{v} (P₁ ∪ P₂)).ι ≫ shapeMap.{v} F) (Category.comp_id _)
    (U.ι ≫ shapeMap.{max u v} F) (objectUnlift_comp F (P₁ ∪ P₂)).symm (Category.comp_id _)
  exact e ▸ hδ

end CoherentNerve

end
