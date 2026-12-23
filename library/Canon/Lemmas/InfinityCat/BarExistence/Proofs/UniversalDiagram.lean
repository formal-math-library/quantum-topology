import Canon.Lemmas.InfinityCat.BarExistence.Proofs.FunctorClasses
import Canon.Lemmas.InfinityCat.BarExistence.Proofs.UniversalHomotopy
import Canon.Lemmas.InfinityCat.BarRealization.CocontinuousEdges
import Canon.Lemmas.InfinityCat.CoherentNerveInclusion
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.FullEmbeddings

/-!
# Universal functors out of the values of a diagram

Let a diagram of infinity-categories carry classes of functors out of its values. Functors out of
the values that are universal in these classes are the components of a transformation to a diagram
of functors that preserve small colimits.

## Main definitions

* `InfinityCat.BarExistence.IsUniversalIn`: functors that are universal in a class.

## Main results

* `InfinityCat.BarExistence.exists_homotopy_of_isUniversalIn`: the transformation.
-/

universe w v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The morphism of the ambient category that a morphism of a simplicial subcategory is. -/
theorem underlying_subcategory_inclusion {O : Type*} (P : InfinityCat.SimplicialSubcategory C O)
    {x y : P.Obj} (f : x ⟶ y) : (underlying P.inclusion).map f = f.1 :=
  (underlying_map P.inclusion f).trans ((homEquiv' _ _).symm_apply_eq.2
    (congrArg Subtype.val ((SSet.unitHomEquiv (P.hom x y : SSet.{v})).apply_symm_apply
      ⟨homEquiv' _ _ f.1, f.2⟩)))

end CoherentNerve

namespace InfinityCat.BarExistence

variable (Q : SSet.{u} → Prop)

/-- A functor out of `X` to an infinity-category in `Q` is *universal* in a class of functors if
composition with it is an equivalence from the functors that preserve small colimits to the functors
in the class, for all targets in `Q`. -/
def IsUniversalIn {X : SSet.{u}} (cls : ∀ E : SSet.{u}, (X ⟶ E) → Prop) {Z : SSet.{u}} (g : X ⟶ Z) :
    Prop :=
  Q Z ∧ ∀ E : SSet.{u}, Q E → IsEquivalenceBetween ((MonoidalClosed.pre g).app E)
    (cocontinuousMaps.{w} Z E) {F | cls E (SSet.homOfVertex F)}

variable {Q} in
/-- A universal functor lies in the class. -/
theorem IsUniversalIn.mem {X : SSet.{u}} {cls : ∀ E : SSet.{u}, (X ⟶ E) → Prop} {Z : SSet.{u}}
    {g : X ⟶ Z} (h : IsUniversalIn.{w} Q cls g) : cls Z g := by
  have h' := SatakeTheory.app_mem_of_isEquivalenceBetween (h.2 Z h.1)
    (show SSet.diagramVertex (𝟙 Z) ∈ cocontinuousMaps.{w} Z Z from
      (congrArg PreservesSmallColimits.{w} (SSet.homOfVertex_diagramVertex_eq (𝟙 Z))).mpr
        (PresentableObj.preservesSmallColimits_id _))
  rw [SSet.pre_app_diagramVertex, Category.comp_id] at h'
  exact (congrArg (cls Z) (SSet.homOfVertex_diagramVertex_eq g)).mp h'

/-- The infinity-categories in `Q`, with the class of functors that preserve small colimits. -/
def cocontinuousObjects : ObjectProperty (classCategory Q).Obj :=
  fun x : ClassedCat.{u} => Q x.obj.carrier ∧ x.cls = fun _ G => PreservesSmallColimits.{w} G

variable {Q}

/-- A functor to an infinity-category with the class of functors that preserve small colimits
carries this class to one that is closed under composition with such functors if it is a member. -/
theorem carriesClass_iff {x y : ClassedCat.{u}} (hy : cocontinuousObjects.{w} Q y)
    (hx : ∀ {E E' : SSet.{u}} (F : x.obj.carrier ⟶ E) (G : E ⟶ E'), Q E → Q E' → x.cls E F →
      PreservesSmallColimits.{w} G → x.cls E' (F ≫ G)) (F : x.obj ⟶ y.obj) :
    CarriesClass Q F ↔ x.cls _ F := by
  refine ⟨fun h => ?_, fun h E G hE hG => hx _ _ hy.1 hE h ?_⟩
  · have h' := h _ (𝟙 _) hy.1 (by
      rw [hy.2]
      exact PresentableObj.preservesSmallColimits_id _)
    rwa [Category.comp_id] at h'
  · rw [hy.2] at hG
    exact hG

/-- A functor is a morphism of infinity-categories with classes if it carries the classes to each
other. -/
theorem homEquiv'_mem_hom_iff {x y : ClassedCat.{u}} (F : x.obj ⟶ y.obj) :
    homEquiv' x.obj y.obj F ∈ ((classCategory Q).hom x y).obj (op ⦋0⦌) ↔ CarriesClass Q F :=
  (vertex_mem_fullSubcomplex_iff _).trans (iff_of_eq (congrArg (CarriesClass Q (x := x) (y := y))
    ((homEquiv' x.obj y.obj).symm_apply_apply F)))

/-- The morphism of infinity-categories with classes that a functor is. -/
def homMk {x y : (classCategory Q).Obj} (F : (classCategory Q).obj x ⟶ (classCategory Q).obj y)
    (hF : CarriesClass Q (x := x) (y := y) F) : x ⟶ y :=
  ⟨F, (homEquiv'_mem_hom_iff (x := x) (y := y) F).2 hF⟩

instance (X Y : (cocontinuousObjects.{w} Q).FullSubcategory) : KanComplex (sHom X Y) :=
  inferInstanceAs (KanComplex (sHom X.obj Y.obj))

/-- Composition with a universal functor is a weak equivalence of mapping spaces. -/
theorem isWeakEquivalence_sPrecomp_homMk {x : (classCategory Q).Obj}
    {z : (cocontinuousObjects.{w} Q).FullSubcategory}
    (hx : ∀ {E E' : SSet.{u}} (F : ((classCategory Q).obj x).carrier ⟶ E) (G : E ⟶ E'), Q E → Q E' →
      ClassedCat.cls x E F → PreservesSmallColimits.{w} G → ClassedCat.cls x E' (F ≫ G))
    (g : (classCategory Q).obj x ⟶ (classCategory Q).obj z.obj)
    (hG : CarriesClass Q (x := x) (y := z.obj) g)
    (hg : IsUniversalIn.{w} Q (ClassedCat.cls x) (Z := ((classCategory Q).obj z.obj).carrier) g)
    (S : (cocontinuousObjects.{w} Q).FullSubcategory) :
    HigherCat.IsWeakEquivalence ((fullInclusion (cocontinuousObjects.{w} Q)).map z S ≫
      sPrecomp (homMk g hG) ((fullInclusion (cocontinuousObjects.{w} Q)).obj S)) := by
  refine (congrArg HigherCat.IsWeakEquivalence (Category.id_comp _)).mpr
    (isWeakEquivalence_sPrecomp Q (homMk g hG) ?_)
  have h₁ : carryingFunctors Q z.obj S.obj = cocontinuousMaps.{w}
      ((classCategory Q).obj z.obj).carrier ((classCategory Q).obj S.obj).carrier :=
    Set.ext fun F => (carriesClass_iff (x := z.obj) S.property (fun F G _ _ hF hG => by
      rw [z.property.2] at hF ⊢
      exact PresentableObj.preservesSmallColimits_comp hF hG) _).trans
        (iff_of_eq (by rw [z.property.2]; rfl))
  have h₂ : carryingFunctors Q x S.obj = {F | ClassedCat.cls x _ (SSet.homOfVertex F)} :=
    Set.ext fun F => carriesClass_iff (x := x) S.property hx _
  exact (congrArg₂ (IsEquivalenceBetween ((MonoidalClosed.pre (C := SSet.{u})
    (g : ((classCategory Q).obj x).carrier ⟶
      ((classCategory Q).obj z.obj).carrier)).app _)) h₁ h₂).mpr (hg.2 _ S.property.1)

/-- A morphism between infinity-categories with the classes of functors that preserve small colimits
preserves them. -/
theorem preservesSmallColimits_of_hom {X Y : (cocontinuousObjects.{w} Q).FullSubcategory}
    (f : X ⟶ Y) : PreservesSmallColimits.{w} (show ((classCategory Q).obj X.obj).carrier ⟶
      ((classCategory Q).obj Y.obj).carrier from f.hom.1) := by
  have h := (carriesClass_iff (x := X.obj) Y.property (fun F G _ _ hF hG => by
      rw [X.property.2] at hF ⊢
      exact PresentableObj.preservesSmallColimits_comp hF hG) f.hom.1).1
    ((homEquiv'_mem_hom_iff (x := X.obj) (y := Y.obj) f.hom.1).1 f.hom.2)
  rw [X.property.2] at h
  exact h

/-- The functor of an edge of infinity-categories with the classes of functors that preserve small
colimits preserves them. -/
theorem mapOfEnriched_mem_cocontinuousEdges
    (s : (SimplicialNerve (cocontinuousObjects.{w} Q).FullSubcategory) _⦋1⦌) :
    (mapOfEnriched (fullInclusion (cocontinuousObjects.{w} Q)) ≫ mapOfEnriched
      (classCategory Q).inclusion).app _ s ∈ BarRealization.cocontinuousEdges.{w} Q := by
  let N := SimplicialNerve (cocontinuousObjects.{w} Q).FullSubcategory
  have hobj : ∀ x : N _⦋0⦌, Q (CatInfty.obj ((mapOfEnriched (fullInclusion
        (cocontinuousObjects.{w} Q)) ≫ mapOfEnriched (classCategory Q).inclusion).app _ x)).obj :=
      fun x =>
    (EnrichedFunctor.obj x ⟨⟨0⟩⟩ : (cocontinuousObjects.{w} Q).FullSubcategory).property.1
  refine ⟨hobj (N.δ 1 s), hobj (N.δ 0 s), ?_⟩
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (cocontinuousObjects.{w} Q).FullSubcategory := s
  let f := (CoherentNerve.underlying S).map
    (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  have e : (CoherentNerve.underlying (S.comp SSet (fullInclusion (cocontinuousObjects.{w} Q)))).map
      (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) = f.hom :=
    (underlying_comp_map S _ _).trans (underlying_fullInclusion _ f)
  have e' := (underlying_comp_map (S.comp SSet (fullInclusion (cocontinuousObjects.{w} Q)))
    (classCategory Q).inclusion
      (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).trans
        ((congrArg (CoherentNerve.underlying (classCategory Q).inclusion).map e).trans
          (underlying_subcategory_inclusion _ f.hom))
  let A : CatObj.{u} := (classCategory Q).obj (S.obj ⟨⟨0⟩⟩).obj
  let B : CatObj.{u} := (classCategory Q).obj (S.obj ⟨⟨1⟩⟩).obj
  exact (congrArg (fun g : A ⟶ B => PreservesSmallColimits.{w} (show A.carrier ⟶ B.carrier from g))
    e').mpr (preservesSmallColimits_of_hom f)

/-- Universality depends on the arrow of a functor only. -/
theorem IsUniversalIn.of_arrow_eq {X Y Y' : CatObj.{u}} {g : X ⟶ Y} {g' : X ⟶ Y'}
    {cls : ∀ E : SSet.{u}, (X.carrier ⟶ E) → Prop} (h : Arrow.mk g = Arrow.mk g')
    (hg : IsUniversalIn.{w} Q cls (Z := Y.carrier) g) :
    IsUniversalIn.{w} Q cls (Z := Y'.carrier) g' := by
  obtain rfl : Y = Y' := congrArg Comma.right h
  obtain rfl := Arrow.mk_injective _ _ h
  exact hg

/-- The infinity-category with a class of functors at a vertex of a diagram of these. -/
abbrev classAt {L : SSet.{u + 1}} (χ : L ⟶ SimplicialNerve (classCategory Q).Obj) (v : L _⦋0⦌) :
    ClassedCat.{u} :=
  (EnrichedFunctor.obj (χ.app (op ⦋0⦌) v) ⟨⟨0⟩⟩ : (classCategory Q).Obj)

/-- **Universal functors out of the values of a diagram** are the components of a transformation to
a diagram of functors that preserve small colimits. -/
theorem exists_homotopy_of_isUniversalIn {L : SSet.{u + 1}}
    (χ : L ⟶ SimplicialNerve (classCategory Q).Obj)
    (hχ : ∀ (v : L _⦋0⦌) {E E' : SSet.{u}} (F : (classAt χ v).obj.carrier ⟶ E) (G : E ⟶ E'),
      Q E → Q E' → (classAt χ v).cls E F → PreservesSmallColimits.{w} G →
        (classAt χ v).cls E' (F ≫ G))
    (h : ∀ v, ∃ (Z : CatObj.{u}) (g : (classAt χ v).obj.carrier ⟶ Z.carrier),
      IsUniversalIn.{w} Q (classAt χ v).cls g) :
    ∃ (B : L ⟶ (edgeSubcomplex CatInfty.{u}
        (BarRealization.cocontinuousEdges.{w} Q) : SSet.{u + 1}))
      (T : L ⊗ Δ[1] ⟶ CatInfty.{u}) (h₀ : ι₀ ≫ T = χ ≫ mapOfEnriched (classCategory Q).inclusion)
      (h₁ : ι₁ ≫ T = B ≫ Subcomplex.ι _), ∀ v, IsUniversalIn.{w} Q (classAt χ v).cls
        (show (classAt χ v).obj.carrier ⟶ _ from
          (CatInfty.functor (MapEdge.component T h₀ h₁ v)).hom) := by
  choose Z g hg using h
  let z : L _⦋0⦌ → (cocontinuousObjects.{w} Q).FullSubcategory := fun v =>
    ⟨(⟨Z v, fun _ G => PreservesSmallColimits.{w} G⟩ : ClassedCat.{u}), (hg v).1, rfl⟩
  have hG : ∀ v, CarriesClass Q (x := classAt χ v) (y := (z v).obj) (g v) := fun v =>
    (carriesClass_iff (z v).property (hχ v) (g v)).2 (hg v).mem
  let ξ : ∀ v, (show (classCategory Q).Obj from classAt χ v) ⟶ (z v).obj := fun v =>
    homMk (g v) (hG v)
  obtain ⟨B, T, h₀, h₁, -, hT⟩ := exists_homotopy_of_universal
    (fullInclusion (cocontinuousObjects.{w} Q)) χ z ξ fun v S =>
      isWeakEquivalence_sPrecomp_homMk (z := z v) (hχ v) (g v) (hG v) (hg v) S
  let U := mapOfEnriched (classCategory Q).inclusion
  have hU : Subcomplex.range (B ≫ mapOfEnriched (fullInclusion (cocontinuousObjects.{w} Q)) ≫ U) ≤
      edgeSubcomplex CatInfty.{u} (BarRealization.cocontinuousEdges.{w} Q) :=
    range_le_edgeSubcomplex _ _ fun w => mapOfEnriched_mem_cocontinuousEdges (B.app _ w)
  have h₁' : ι₁ ≫ T ≫ U = Subcomplex.lift _ hU ≫ Subcomplex.ι _ :=
    (congrArg (· ≫ U) h₁).trans (Subcomplex.lift_ι _ hU).symm
  refine ⟨Subcomplex.lift _ hU, T ≫ U, congrArg (· ≫ U) h₀, h₁', fun v => ?_⟩
  refine (hg v).of_arrow_eq (Eq.trans ?_ (CatTransfer.arrowOfEdge_edge _))
  have e : (MapEdge.component (T ≫ U) (congrArg (· ≫ U) h₀) h₁' v).edge =
      U.app _ (precomposedEdge (ξ v)) :=
    (MapEdge.component_edge _ _ _ v).trans
      (congrArg (U.app _) ((MapEdge.component_edge T h₀ h₁ v).symm.trans (hT v)))
  refine ((congrArg Straightening.arrowOfEdge e).trans
    ((arrowOfEdge_mapOfEnriched _ _).trans ?_)).symm
  refine (congrArg (fun a : Arrow (classCategory Q).Obj => Arrow.mk ((CoherentNerve.underlying
    (classCategory Q).inclusion).map a.hom)) (arrowOfEdge_precomposedEdge _)).trans ?_
  exact congrArg Arrow.mk (underlying_subcategory_inclusion _ (ξ v))

end InfinityCat.BarExistence
