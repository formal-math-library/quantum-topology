import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.IntegralTransform.Surface.Proofs.MappingStacks

/-!
# Mapping stacks out of a space glued from two contractible ones along two points

For a map of prestacks `f : X ⟶ S` the mapping stack over `S` out of a contractible space is `X`,
and out of a space glued from two contractible spaces along the union of two contractible ones it
is the loop stack of `X` over `S`, the self-intersection of the diagonal.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions

* `IntegralTransform.Surface.constMap f K`: the constant families.

## Main results

* `IntegralTransform.Surface.isWeakEquivalence_constMap_fibre`: contractible spaces.
* `IntegralTransform.Surface.exists_isEquivalenceOver_loopStackOver`: gluing along two points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite HigherCat InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V X' U' V' T T' : Over B} {f : X ⟶ V} {g : U ⟶ V} {f' : X' ⟶ V'}
  {g' : U' ⟶ V'}

/-- The map of a strict cone, restricted. -/
theorem comp_lift_eq (t : T' ⟶ T) (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) :
    t ≫ lift a b h =
      lift (t ≫ a) (t ≫ b) (by rw [Category.assoc, h, Category.assoc]) := by
  obtain ⟨h₁, h₂, h₃⟩ := lift_projections a b h
  obtain ⟨h₁', h₂', h₃'⟩ := lift_projections (f := f) (g := g) (t ≫ a) (t ≫ b)
    (by rw [Category.assoc, h, Category.assoc])
  ext1
  refine hom_ext (f := f) (g := g) ?_ ?_ ?_
  · rw [Over.comp_left, Category.assoc, h₁, h₁', Over.comp_left]
  · rw [Over.comp_left, Category.assoc, h₂, h₂', Over.comp_left]
  · rw [Over.comp_left, comp_whiskerRight_assoc, h₃, h₃', whiskerRight_fst_assoc, Over.comp_left,
      Category.assoc]

/-- The map of a strict cone followed by a map of cospans. -/
theorem lift_mapTerms (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) (α : X ⟶ X') (β : U ⟶ U')
    (γ : V ⟶ V') (hα : f ≫ γ = α ≫ f') (hβ : g ≫ γ = β ≫ g') :
    lift a b h ≫ mapTerms α β γ hα hβ =
      lift (a ≫ α) (b ≫ β)
        (by rw [Category.assoc, Category.assoc, ← hα, ← hβ, reassoc_of% h]) := by
  obtain ⟨h₁, h₂, h₃⟩ := lift_projections a b h
  obtain ⟨h₁', h₂', h₃'⟩ := lift_projections (f := f') (g := g') (a ≫ α) (b ≫ β)
    (by rw [Category.assoc, Category.assoc, ← hα, ← hβ, reassoc_of% h])
  ext1
  refine hom_ext (f := f') (g := g') ?_ ?_ ?_
  · rw [h₁', Over.comp_left, Category.assoc, ← Over.comp_left, mapTerms_fst, Over.comp_left,
      ← Category.assoc, h₁, Over.comp_left]
  · rw [h₂', Over.comp_left, Category.assoc, ← Over.comp_left, mapTerms_snd, Over.comp_left,
      ← Category.assoc, h₂, Over.comp_left]
  · have hα' : f.left ≫ γ.left = α.left ≫ f'.left := congrArg CommaMorphism.left hα
    rw [h₃', Over.comp_left, comp_whiskerRight_assoc, mapTerms_homotopy, reassoc_of% h₃, hα',
      Over.comp_left, Category.assoc]

/-- Equivalences of cospans of left fibrations give equivalences on the fibres of the fibre
products by paths. -/
theorem isWeakEquivalence_mapTerms_fibre (hX : SSet.leftFibrations X.hom)
    (hU : SSet.leftFibrations U.hom) (hV : SSet.leftFibrations V.hom)
    (hX' : SSet.leftFibrations X'.hom) (hU' : SSet.leftFibrations U'.hom)
    (hV' : SSet.leftFibrations V'.hom) (α : X ⟶ X') (β : U ⟶ U') (γ : V ⟶ V')
    (hα : f ≫ γ = α ≫ f') (hβ : g ≫ γ = β ≫ g') (s : B _⦋0⦌)
    (wα : IsWeakEquivalence (SSet.pullbackFibreMap α.left (Over.w α) (SSet.const (X := Δ[0]) s)))
    (wβ : IsWeakEquivalence (SSet.pullbackFibreMap β.left (Over.w β) (SSet.const (X := Δ[0]) s)))
    (wγ : IsWeakEquivalence (SSet.pullbackFibreMap γ.left (Over.w γ) (SSet.const (X := Δ[0]) s))) :
    IsWeakEquivalence (SSet.pullbackFibreMap (mapTerms α β γ hα hβ).left
      (Over.w (mapTerms α β γ hα hβ)) (SSet.const (X := Δ[0]) s)) := by
  have := kanComplex_fibre_of_leftFibration hX s
  have := kanComplex_fibre_of_leftFibration hU s
  have := kanComplex_fibre_of_leftFibration hV s
  have := kanComplex_fibre_of_leftFibration hX' s
  have := kanComplex_fibre_of_leftFibration hU' s
  have := kanComplex_fibre_of_leftFibration hV' s
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence wα wβ wγ
    (fibreMap_comm hα s) (fibreMap_comm hβ s)
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (toFibreHoPullback f' g' s)) ?_
  rw [toFibreHoPullback_map (mapTerms α β γ hα hβ) (mapTerms_fst ..) (mapTerms_snd ..)
    (mapTerms_homotopy ..) hα hβ s]
  exact (isWeakEquivalence_of_isIso _).comp hm

end InfinityCat.pathFibreProduct

namespace IntegralTransform.Surface

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S) {K K' : SSet.{u + 1}}

/-- Constant families are natural. -/
theorem const_map (K : SSet.{u + 1}) :
    mappingStack.const K X ≫ mappingStack.map K f = f ≫ mappingStack.const K S := by
  refine ObjectProperty.hom_ext _ ?_
  ext1
  refine fibrewisePower.left_hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
  change ((fibrewisePower.const K X.obj).left ≫ (fibrewisePower.map K f.hom).left) ≫ _ =
    (f.hom.left ≫ (fibrewisePower.const K S.obj).left) ≫ _
  rw [Category.assoc, fibrewisePower.map_maps, fibrewisePower.const_maps_assoc, Category.assoc,
    fibrewisePower.const_maps, ← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]

/-- **The constant families**: the map of `X` to the mapping stack over `S`. -/
def constMap (K : SSet.{u + 1}) : X ⟶ mappingStackOver K f :=
  fibreProduct.lift (mappingStack.const K X) f (const_map f K)

/-- Constant families are over the base. -/
theorem constMap_proj (K : SSet.{u + 1}) : constMap f K ≫ mappingStackOver.proj K f = f :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _
    (congrArg InducedCategory.Hom.hom (const_map f K))).2.1)

/-- Constant families restrict to constant families. -/
theorem constMap_mappingMap (g : K ⟶ K') : constMap f K' ≫ mappingMap f g = constMap f K := by
  refine ObjectProperty.hom_ext _ ?_
  refine (pathFibreProduct.lift_mapTerms (mappingStack.const K' X).hom f.hom
    (congrArg InducedCategory.Hom.hom (const_map f K')) (fibrewisePower.precomp g X.obj)
    (𝟙 S.obj) (fibrewisePower.precomp g S.obj) (fibrewisePower.map_precomp g f.hom)
    ((fibrewisePower.const_precomp g S.obj).trans (Category.id_comp _).symm)).trans ?_
  congr 1
  exact fibrewisePower.const_precomp g X.obj

variable (s : (animatedAlgebras k) _⦋0⦌)

/-- The constant families at a point form the identity. -/
theorem isIso_curry_snd_point (V : SSet.{u + 1}) :
    IsIso (curry (snd (Δ[0] : SSet.{u + 1}) V)) := by
  have h : ∀ W : SSet.{u + 1},
      snd (Δ[0] : SSet.{u + 1}) W ≫ lift (SSet.stdSimplex.isTerminalObj₀.from W) (𝟙 W) = 𝟙 _ :=
    fun W => CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp)
  refine ⟨lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app V, ?_, ?_⟩
  · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]
    have e : lift (curry (snd (Δ[0] : SSet.{u + 1}) V) ≫ SSet.stdSimplex.isTerminalObj₀.from _)
        (curry (snd (Δ[0] : SSet.{u + 1}) V)) =
          lift (SSet.stdSimplex.isTerminalObj₀.from V) (𝟙 V) ≫ Δ[0] ◁ curry (snd _ V) :=
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [e, Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, ← Category.assoc, h,
      Category.id_comp, uncurry_id_eq_ev]

/-- **Contractible spaces.** The mapping stack over the base out of a contractible space is the
source, on the fibres. -/
theorem isWeakEquivalence_constMap_fibre
    (hK : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from K)) :
    IsWeakEquivalence (fibreOverMap (constMap f K).hom s) := by
  have := kanComplex_fibre_of_leftFibration X.property s
  have := kanComplex_fibre_of_leftFibration S.property s
  suffices h : IsWeakEquivalence (fibreOverMap (constMap f Δ[0]).hom s) by
    have e := pathFibreProduct.fibreMap_comp (constMap f Δ[0]).hom
      (mappingMap f (SSet.stdSimplex.isTerminalObj₀.from K)).hom s
    rw [← constMap_mappingMap f (SSet.stdSimplex.isTerminalObj₀.from K)]
    exact (congrArg IsWeakEquivalence e).mpr (h.comp (isWeakEquivalence_mappingMap_fibre f s hK))
  have := isIso_curry_snd_point (fibreOver X.obj s)
  have := isIso_curry_snd_point (fibreOver S.obj s)
  have hw : curry (snd (Δ[0] : SSet.{u + 1}) (fibreOver X.obj s)) ≫
      (ihom Δ[0]).map (fibreOverMap f.hom s) =
        fibreOverMap f.hom s ≫ curry (snd (Δ[0] : SSet.{u + 1}) (fibreOver S.obj s)) := by
    rw [← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]
  have e : hoPullback.lift hw ≫ modelToFibre f s Δ[0] = fibreOverMap (constMap f Δ[0]).hom s := by
    have hT := pathFibreProduct.isIso_toFibreHoPullback (mappingStack.map Δ[0] f).hom
      (mappingStack.const Δ[0] S).hom s
    apply (@cancel_mono _ _ _ _ _ (pathFibreProduct.toFibreHoPullback (mappingStack.map Δ[0] f).hom
      (mappingStack.const Δ[0] S).hom s) inferInstance _ _).1
    refine Eq.trans ?_ (pathFibreProduct.toFibreHoPullback_lift _ _
      (congrArg InducedCategory.Hom.hom (const_map f Δ[0])) s).symm
    unfold modelToFibre
    erw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine (hoPullback.lift_map hw _ _ _ _ _).trans ?_
    exact hoPullback.lift_congr _ (fibrePower_const Δ[0] X.obj s).symm (Category.comp_id _)
  rw [← e]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_modelToFibre f s Δ[0])
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_fst_of_isIso _ _) ?_
  rw [hoPullback.lift_fst]
  exact isWeakEquivalence_of_isIso _

variable {A₀ A₁ A₂ P D E B B' P₀ : SSet.{u + 1}} {i : A₀ ⟶ A₁} {j : A₀ ⟶ A₂} {p : A₁ ⟶ P}
  {q : A₂ ⟶ P} {i₀ : E ⟶ B} {j₀ : E ⟶ B'} {p₀ : B ⟶ P₀} {q₀ : B' ⟶ P₀}

/-- **Gluing along two points.** If a space is glued by a homotopy pushout from two contractible
ones along a homotopy coproduct of two contractible ones, the mapping stack over `S` out of it and
the loop stack of `X` over `S` are equivalent, by maps over `S` to one prestack over `S`. -/
theorem exists_isEquivalenceOver_loopStackOver [Mono i] [Mono i₀] (sq : IsPushout i j p q)
    (r : P ⟶ D) (hr : IsWeakEquivalence r) (hE : ∀ c, IsEmpty (E.obj c))
    (sq₀ : IsPushout i₀ j₀ p₀ q₀) (r₀ : P₀ ⟶ A₀) (hr₀ : IsWeakEquivalence r₀)
    (h₁ : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from A₁))
    (h₂ : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from A₂))
    (hB : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from B))
    (hB' : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from B')) :
    ∃ (G : Prestack k) (g : G ⟶ S) (a : mappingStackOver D f ⟶ G) (b : loopStackOver f ⟶ G),
      a ≫ g = mappingStackOver.proj D f ∧ b ≫ g = loopStackOver.proj f ∧
        IsEquivalenceOver (mappingStackOver D f).obj.hom G.obj.hom a.hom.left ∧
        IsEquivalenceOver (loopStackOver f).obj.hom G.obj.hom b.hom.left := by
  have := animatedAlgebras.quasicategory k
  let a := p ≫ r
  let b := q ≫ r
  have hab : mappingMap f a ≫ mappingMap f i = mappingMap f b ≫ mappingMap f j := by
    rw [← mappingMap_comp, ← mappingMap_comp, sq.w_assoc]
  let u₀ := p₀ ≫ r₀
  let v₀ := q₀ ≫ r₀
  let L₀ : mappingStackOver A₀ f ⟶
      fibreProduct (mappingStackOver.proj B f) (mappingStackOver.proj B' f) :=
    fibreProduct.lift (mappingMap f u₀) (mappingMap f v₀)
      ((mappingMap_proj f u₀).trans (mappingMap_proj f v₀).symm)
  let G : Prestack k := fibreProduct (mappingMap f i ≫ L₀) (mappingMap f j ≫ L₀)
  let T₁ := pathFibreProduct.mapTerms (f := f.hom) (g := f.hom)
    (f' := (mappingStackOver.proj B f).hom) (g' := (mappingStackOver.proj B' f).hom)
    (constMap f B).hom (constMap f B').hom (𝟙 S.obj)
    ((Category.comp_id _).trans (congrArg InducedCategory.Hom.hom (constMap_proj f B)).symm)
    ((Category.comp_id _).trans (congrArg InducedCategory.Hom.hom (constMap_proj f B')).symm)
  have key : ∀ {A : SSet.{u + 1}} (w : A₀ ⟶ A),
      (diagonalOver f).hom ≫ T₁ = (constMap f A).hom ≫ (mappingMap f w ≫ L₀).hom := by
    intro A w
    refine (pathFibreProduct.lift_mapTerms (f := f.hom) (g := f.hom)
      (f' := (mappingStackOver.proj B f).hom) (g' := (mappingStackOver.proj B' f).hom)
      (𝟙 X.obj) (𝟙 X.obj) rfl (constMap f B).hom (constMap f B').hom (𝟙 S.obj)
      ((Category.comp_id _).trans (congrArg InducedCategory.Hom.hom (constMap_proj f B)).symm)
      ((Category.comp_id _).trans
        (congrArg InducedCategory.Hom.hom (constMap_proj f B')).symm)).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ L₀.hom)
      (congrArg InducedCategory.Hom.hom (constMap_mappingMap f w))).symm.trans
        (Category.assoc _ _ _))
    refine Eq.trans ?_ (pathFibreProduct.comp_lift_eq (constMap f A₀).hom (mappingMap f u₀).hom
      (mappingMap f v₀).hom (congrArg InducedCategory.Hom.hom
        ((mappingMap_proj f u₀).trans (mappingMap_proj f v₀).symm))).symm
    congr 1
    · exact ((Category.id_comp _).trans
        (congrArg InducedCategory.Hom.hom (constMap_mappingMap f u₀)).symm)
    · exact ((Category.id_comp _).trans
        (congrArg InducedCategory.Hom.hom (constMap_mappingMap f v₀)).symm)
  let α : (mappingStackOver D f).obj ⟶ G.obj :=
    (fibreProduct.lift (mappingMap f a) (mappingMap f b) hab).hom ≫
      pathFibreProduct.mapTerms (f := (mappingMap f i).hom) (g := (mappingMap f j).hom)
        (f' := (mappingMap f i ≫ L₀).hom) (g' := (mappingMap f j ≫ L₀).hom)
        (𝟙 _) (𝟙 _) L₀.hom (Category.id_comp _).symm (Category.id_comp _).symm
  let β : (loopStackOver f).obj ⟶ G.obj :=
    pathFibreProduct.mapTerms (f := (diagonalOver f).hom) (g := (diagonalOver f).hom)
      (f' := (mappingMap f i ≫ L₀).hom) (g' := (mappingMap f j ≫ L₀).hom)
      (constMap f A₁).hom (constMap f A₂).hom T₁ (key i) (key j)
  have hP : ∀ K, SSet.leftFibrations (mappingStackOver K f).obj.hom := fun K =>
    (mappingStackOver K f).property
  have hid : ∀ (Y : Over (animatedAlgebras k)) (s : (animatedAlgebras k) _⦋0⦌),
      IsWeakEquivalence (fibreOverMap (𝟙 Y) s) := fun Y s => by
    simpa [fibreOverMap, SSet.pullbackFibreMap] using isWeakEquivalence_id (fibreOver Y s)
  have hL : ∀ s, IsWeakEquivalence (fibreOverMap L₀.hom s) := fun s =>
    (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (hP B) (hP B') S.property
      (mappingMap f u₀).hom (mappingMap f v₀).hom (congrArg InducedCategory.Hom.hom
        ((mappingMap_proj f u₀).trans (mappingMap_proj f v₀).symm)) s).2
      (isHomotopyPullback_proj_fibre_of_isEmpty f s hE sq₀ r₀ hr₀ rfl rfl)
  have hα : ∀ s, IsWeakEquivalence (fibreOverMap α s) := fun s => by
    refine (congrArg IsWeakEquivalence (pathFibreProduct.fibreMap_comp _ _ s)).mpr ?_
    exact ((pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (hP A₁) (hP A₂) (hP A₀)
        (mappingMap f a).hom (mappingMap f b).hom (congrArg InducedCategory.Hom.hom hab) s).2 (isHomotopyPullback_mappingMap_fibre f s sq r hr rfl rfl)).comp
      (pathFibreProduct.isWeakEquivalence_mapTerms_fibre (hP A₁) (hP A₂) (hP A₀) (hP A₁) (hP A₂)
        (fibreProduct (mappingStackOver.proj B f) (mappingStackOver.proj B' f)).property
        _ _ _ _ _ s (hid _ s) (hid _ s) (hL s))
  have hβ : ∀ s, IsWeakEquivalence (fibreOverMap β s) := fun s =>
    pathFibreProduct.isWeakEquivalence_mapTerms_fibre X.property X.property
      (fibreProduct f f).property (hP A₁) (hP A₂)
      (fibreProduct (mappingStackOver.proj B f) (mappingStackOver.proj B' f)).property
      _ _ _ _ _ s (isWeakEquivalence_constMap_fibre f s h₁)
      (isWeakEquivalence_constMap_fibre f s h₂)
      (pathFibreProduct.isWeakEquivalence_mapTerms_fibre X.property X.property S.property
        (hP B) (hP B') S.property _ _ _ _ _ s (isWeakEquivalence_constMap_fibre f s hB)
        (isWeakEquivalence_constMap_fibre f s hB') (hid _ s))
  refine ⟨G, fibreProduct.fst (mappingMap f i ≫ L₀) (mappingMap f j ≫ L₀) ≫
    mappingStackOver.proj A₁ f, ObjectProperty.homMk α, ObjectProperty.homMk β, ?_, ?_,
    isEquivalenceOver_of_isWeakEquivalence_fibres (hP D) G.property α hα,
    isEquivalenceOver_of_isWeakEquivalence_fibres (loopStackOver f).property G.property β hβ⟩
  · refine Eq.trans ?_ (mappingMap_proj f a)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ mappingStackOver.proj A₁ f) ?_)
    refine ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) ((pathFibreProduct.mapTerms_fst _ _ _ _ _).trans
      (Category.comp_id _))).trans ?_
    exact Over.OverMorphism.ext
      (pathFibreProduct.lift_projections _ _ (congrArg InducedCategory.Hom.hom hab)).1
  · refine Eq.trans ?_ (congrArg (fibreProduct.fst _ _ ≫ ·) (constMap_proj f A₁))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ mappingStackOver.proj A₁ f) ?_)).trans
      (Category.assoc _ _ _)
    exact ObjectProperty.hom_ext _ (pathFibreProduct.mapTerms_fst _ _ _ (key i) (key j))

end IntegralTransform.Surface
