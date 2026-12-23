import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.ExtensionHom
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.NerveComposition
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Canon.Lemmas.HigherFusion.Condensation.CompletenessModels
import Canon.Lemmas.HigherFusion.Condensation.ModelExistence
import Canon.Lemmas.HigherFusion.Condensation.ShapeNerve
import Canon.Lemmas.HigherFusion.Condensation.ShapeObjects
import Canon.Lemmas.HigherFusion.Condensation.SuspensionComplete
import Canon.Lemmas.HigherFusion.Condensation.SuspensionMonads

/-!
# Categories seen as 2-categories with identity 2-arrows

The extension of the nerve of a category with discrete levels by a constant second direction is
the category seen as a 2-category with identity 2-arrows only. Its categories of arrows are sets,
so it is locally condensation complete, and it is a complete 2-fold Segal space when the category
has no isomorphisms but identities. The endomorphisms of the big object of the walking retract
form such a category, seen so it is not condensation complete: the condensation monad of its
idempotent does not split.

## Main results

* `HigherFusion.Condensation.isCondensationComplete_discrete_of_bijective`: a constant diagram
  of sets is a condensation complete category.
* `HigherFusion.Condensation.isLocallyCondensationComplete_extension_discreteSpace`
* `HigherFusion.Condensation.isCompleteNFoldSegal_extension_nerve`
* `HigherFusion.Condensation.exists_not_splits_extension`
* `HigherFusion.Condensation.not_isCondensationComplete_extension`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

section Monad

variable {n : ℕ} {R : NUpleSimplicialSpace.{u} n} (i : condensationPresentation.{u} n ⟶ R)

/-- An object in the component of the image of `X` is an object of the walking condensation
monad. -/
def monadObj (x : R.Obj)
    (hx : SSet.π₀.mk x = SSet.π₀.mk (objMap i (condensationPresentationX n))) :
    (modelMonad i).Obj :=
  ⟨x, fun v => mem_componentsSubcomplex_zero.2 (by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, R.map_id]
    exact hx)⟩

/-- A map to a set takes one value on all objects of the walking condensation monad. -/
theorem app_obj_eq_of_monad [SSet.KanComplex (R.obj (op (zeroIndex n)))] {S : Type u}
    (f : (modelMonad i).obj (op (zeroIndex n)) ⟶ discrete.obj S)
    (x y : (modelMonad i).Obj) :
    f.app (op ⦋0⦌) x = f.app (op ⦋0⦌) y :=
  app_obj_eq_of_fullSub_singleton f x y

end Monad

/-- A diagram of sets all of whose maps are bijections, seen as a category with discrete levels,
is condensation complete: a condensation monad in it is constant at an object. -/
theorem isCondensationComplete_discrete_of_bijective
    {V : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hV : ∀ (K K' : (Fin 1 → SimplexCategory)ᵒᵖ) (f : K ⟶ K'), Function.Bijective (V.map f)) :
    IsCondensationComplete (V ⋙ discrete : NUpleSimplicialSpace.{u} 1) := by
  refine isCondensationComplete_succ_of_models (fun _ _ => trivial) fun R i hi φ => ?_
  obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete φ
  have := hi.1.2.1 (zeroIndex 1)
  let c : NUpleSimplicialSpace.Obj (V ⋙ discrete) :=
    (α.app _).app (op ⦋0⦌) (monadObj i _ rfl)
  refine ⟨coherentNat.ofNatTrans (constMap c R), congrArg SSet.π₀.mk
    ((coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_))⟩
  ext1
  funext K
  refine discrete_hom_ext fun s => ?_
  let v : zeroIndex 1 ⟶ K.unop := fun l => SimplexCategory.const ⦋0⦌ (K.unop l) 0
  refine (hV _ _ v.op).1 ?_
  have h₁ : V.map v.op ((α.app K).app (op ⦋0⦌) s) = c :=
    (congrArg (fun f => f.app (op ⦋0⦌) s) (α.naturality v.op)).symm.trans
      (app_obj_eq_of_monad i (α.app (op (zeroIndex 1))) _ _)
  refine Eq.trans ?_ h₁.symm
  change V.map v.op (V.map (toZero K.unop).op c) = c
  rw [← Functor.map_comp_apply, ← op_comp, hom_zeroIndex_ext (v ≫ toZero K.unop) (𝟙 _), op_id,
    Functor.map_id_apply]

/-- The space of arrows of a simplicial set with discrete levels is the set of edges between its
ends. -/
noncomputable def homSpaceIsoConst (N : SSet.{u}) (x y : N _⦋0⦌) :
    (discreteSpace.obj N).homSpace x y ≅
      (Functor.const _).obj (discreteFibre (discreteSpace.endsMap N)
        (discreteSpace.endsPoint N x y)) ⋙ discrete :=
  NatIso.ofComponents
    (fun k => eqToIso (congrArg ((discreteSpace.obj N).homSpace x y).obj
      (eq_op_zeroIndex_zero k)) ≪≫
      discreteFibreIso (discreteSpace.hasConstantPaths₂ _ _) _ _)
    fun {k k'} f => by
      obtain rfl : k = k' := (eq_op_zeroIndex_zero k).trans (eq_op_zeroIndex_zero k').symm
      obtain rfl : f = 𝟙 k := hom_fin_zero_ext _ _
      simp

/-- A simplicial set with discrete levels, extended by a constant second direction, is locally
condensation complete: its categories of arrows are sets. -/
theorem isLocallyCondensationComplete_extension_discreteSpace (N : SSet.{u}) :
    IsLocallyCondensationComplete (discreteSpace.obj N).extension := by
  intro x y
  have e := homSpace_extension (discreteSpace.obj N) x y
  refine isCondensationComplete_of_spaceIso
    ((extensionFunctor 0).mapIso (homSpaceIsoConst N x y).symm ≪≫ eqToIso e.symm) ?_
  exact isCondensationComplete_discrete_of_bijective
    (V := (initFunctor 0).op ⋙ (Functor.const _).obj (discreteFibre (discreteSpace.endsMap N)
      (discreteSpace.endsPoint N x y))) fun _ _ _ => Function.bijective_id

/-- A category without isomorphisms but identities, seen as a 2-category with identity 2-arrows
only, is a complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_extension_nerve {D : Type u} [Category.{u} D]
    (hD : ∀ (a b : D) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) :
    IsCompleteNFoldSegal (discreteSpace.obj (nerve D)).extension :=
  isCompleteNFoldSegal_extension_ofSimplicial
    ((isCompleteSegalSpace_nerve_comp_discrete_iff D).2 hD)

/-- Two composable arrows of a Segal space are, up to homotopy, the short edges of a triangle. -/
theorem exists_segalTriangle {Y : SimplicialObject SSet.{u}} (h : IsSegalSpace Y)
    (f g : (Y _⦋1⦌) _⦋0⦌)
    (hfg : (Y.δ (0 : Fin 2)).app (op ⦋0⦌) f = (Y.δ (1 : Fin 2)).app (op ⦋0⦌) g) :
    ∃ t : (Y _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((Y.δ (2 : Fin 3)).app (op ⦋0⦌) t) = SSet.π₀.mk f ∧
      SSet.π₀.mk ((Y.δ (0 : Fin 3)).app (op ⦋0⦌) t) = SSet.π₀.mk g := by
  have := h.1 0
  have := h.1 1
  have hp := SegalComposition.isHomotopyPullback_face h
  have w₀ : (SSet.const f : Δ[0] ⟶ Y _⦋1⦌) ≫ Y.δ (0 : Fin 2) =
      SSet.const g ≫ Y.δ (1 : Fin 2) := by
    rw [SSet.const_comp, SSet.const_comp, hfg]
  let p := (hoPullback.lift w₀).app (op ⦋0⦌) pointVertex
  obtain ⟨τ, hτ⟩ := hp.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk p)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective τ
  refine ⟨t, ?_, ?_⟩
  · have e := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) hτ
    rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_fst, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
      ← NatTrans.comp_app_apply, hoPullback.lift_fst] at e
    exact e.trans (congrArg SSet.π₀.mk (const_app_vertex f pointVertex))
  · have e := congrArg (SSet.mapπ₀ (hoPullback.snd _ _)) hτ
    rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_snd, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
      ← NatTrans.comp_app_apply, hoPullback.lift_snd] at e
    exact e.trans (congrArg SSet.π₀.mk (const_app_vertex g pointVertex))

/-- The nerve of the inclusion of a full subcategory is injective on chains. -/
theorem injective_nerveMap_app {C : Type u} [Category.{u} C] (P : ObjectProperty C)
    (k : SimplexCategoryᵒᵖ) : Function.Injective ((nerveMap P.ι).app k) := by
  intro a b h
  have hobj : ∀ j, a.obj j = b.obj j := fun j =>
    ObjectProperty.FullSubcategory.ext (Functor.congr_obj h j)
  refine CategoryTheory.Functor.ext hobj fun j l g => P.ι.map_injective ?_
  have := Functor.congr_hom h g
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact this

/-- A map into sets whose values lie in the image of an injective map of diagrams of sets factors
through it. -/
theorem exists_factor_discrete {D : Type} [SmallCategory D] {W : D ⥤ SSet.{u}}
    {V V' : D ⥤ Type u} (η : V' ⟶ V) (hη : ∀ k, Function.Injective (η.app k))
    (G : W ⟶ V ⋙ discrete)
    (hG : ∀ (k : D) (x : (W.obj k) _⦋0⦌), (G.app k).app (op ⦋0⦌) x ∈ Set.range (η.app k)) :
    ∃ H : W ⟶ V' ⋙ discrete, H ≫ Functor.whiskerRight η discrete = G := by
  have hG' : ∀ (k : D) L (x : (W.obj k).obj L), (G.app k).app L x ∈ Set.range (η.app k) :=
    fun k L x => by
      rw [← discrete_app_map (S := V.obj k) (G.app k) (SimplexCategory.const ⦋0⦌ L.unop 0).op x]
      exact hG k _
  choose f hf using hG'
  refine ⟨{
    app := fun k =>
      { app := fun L => ↾(f k L)
        naturality := fun L L' θ => ConcreteCategory.hom_ext _ _ fun x => hη k
          ((hf k L' _).trans ((discrete_app_map (S := V.obj k) (G.app k) θ x).trans
            (hf k L x).symm)) }
    naturality := fun k k' g => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x =>
      hη k' ((hf k' L _).trans ?_) }, ?_⟩
  · refine (congrArg (fun t => t.app L x) (G.naturality g)).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply η g (f k L x)).symm
    exact congrArg (V.map g) (hf k L x).symm
  · ext k L x
    exact hf k L x

section Extension

variable {S : SSet.{u}} {W : NUpleSimplicialSpace.{u} 2}

/-- The value at a point of the level `(m, 0)` of a map into a simplicial set with discrete
levels, extended by a constant second direction. -/
abbrev levelValue (G : W ⟶ (discreteSpace.obj S).extension) {m : SimplexCategory}
    (x : (W.obj (op (firstIndex 1 m))) _⦋0⦌) : S.obj (op m) :=
  (G.app (op (firstIndex 1 m))).app (op ⦋0⦌) x

/-- The values of a map commute with the structure maps of the first direction. -/
theorem levelValue_map (G : W ⟶ (discreteSpace.obj S).extension) {m m' : SimplexCategory}
    (θ : m' ⟶ m) (x : (W.obj (op (firstIndex 1 m))) _⦋0⦌) :
    levelValue G ((W.map (firstHom 1 θ).op).app (op ⦋0⦌) x) = S.map θ.op (levelValue G x) :=
  congrArg (fun f => f.app (op ⦋0⦌) x) (G.naturality (firstHom 1 θ).op)

/-- Points of one path component have the same value. -/
theorem levelValue_eq_of_π₀_mk_eq (G : W ⟶ (discreteSpace.obj S).extension) {m : SimplexCategory}
    {x y : (W.obj (op (firstIndex 1 m))) _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    levelValue G x = levelValue G y := by
  have h' := congrArg (discreteHomEquiv (S := S.obj (op m)) (G.app (op (firstIndex 1 m)))) h
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
  exact h'

/-- Restricting to the vertex `v` in the first direction is restricting to the object `v`. -/
theorem firstHom_const (m : SimplexCategory) (v : Fin 3) :
    firstHom 1 (SimplexCategory.const m ⦋2⦌ v) =
      toZero (firstIndex 1 m) ≫ firstVertex 1 (a := ⦋2⦌) v := by
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j
  · ext k
    rfl
  · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- In a category seen as a 2-category with identity 2-arrows the composite of the two arrows of
a 2-condensation is an identity: the long edge of the value of the triangle is degenerate. -/
theorem map_shapeTriangle_eq (φ : condensationPresentation.{u} 2 ⟶ (discreteSpace.obj S).extension)
    :
    S.map (SimplexCategory.δ (1 : Fin 3)).op (levelValue φ (shapeTriangle 1)) =
      S.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 0).op (levelValue φ (shapeTriangle 1)) := by
  let P : NUpleSimplicialSpace.{u} 1 := condensationPresentation.{u} 1
  let r : suspension.obj P ⟶ (discreteSpace.obj S).extension := shapeInner 1 ≫ φ
  let val : ∀ K, (P.obj K) _⦋0⦌ → S.obj (op ⦋1⦌) := fun K z =>
    (r.app (op ((consFunctor 1).obj (⦋1⦌, K.unop)))).app (op ⦋0⦌)
      (((suspensionEdge P).app K).app (op ⦋0⦌) z)
  have hval : ∀ {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} (f : K ⟶ K') (z : (P.obj K) _⦋0⦌),
      val K' ((P.map f).app (op ⦋0⦌) z) = val K z := by
    intro K K' f z
    refine (congrArg ((r.app _).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌) z) ((suspensionEdge P).naturality f))).trans ?_
    refine (congrArg (fun t => t.app (op ⦋0⦌) (((suspensionEdge P).app K).app (op ⦋0⦌) z))
      (r.naturality ((consFunctor 1).map ((𝟙 ⦋1⦌, f.unop) :
        (⦋1⦌, K'.unop) ⟶ (⦋1⦌, K.unop))).op)).trans ?_
    change S.map (𝟙 (op ⦋1⦌)) _ = _
    exact Functor.map_id_apply S _ _
  -- the suspended objects `X` and `Y` have equal values
  have e : val _ (condensationPresentationX 1) = val _ (condensationPresentationY 1) :=
    (congrArg (val _) (map_firstVertex_one_shapeTriangle 0).symm).trans ((hval _ _).trans
      ((hval _ _).symm.trans (congrArg (val _) (map_firstVertex_zero_shapeTriangle 0))))
  refine (levelValue_map φ _ _).symm.trans ?_
  refine (congrArg ((φ.app _).app (op ⦋0⦌)) (shapeInner_suspendedPoint_X 1).symm).trans ?_
  refine e.trans ?_
  refine (congrArg ((φ.app _).app (op ⦋0⦌)) (shapeInner_suspendedPoint_Y 1)).trans ?_
  rw [← map_firstVertex_zero_shapeTriangle 1]
  refine Eq.trans ?_ (levelValue_map φ _ _)
  refine congrArg ((φ.app _).app (op ⦋0⦌)) ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) (shapeTriangle 1))
    (((condensationPresentation.{u} 2).map_comp (firstVertex 1 (a := ⦋2⦌) 0).op
      (toZero (firstIndex 1 ⦋1⦌)).op).symm.trans
      (congrArg (fun m => (condensationPresentation.{u} 2).map (Quiver.Hom.op m))
        (firstHom_const ⦋1⦌ 0).symm))

end Extension

/-- The short edges of a chain of two arrows determine it. -/
theorem composableArrows_two_ext {C : Type u} [Category.{u} C] {a b : ComposableArrows C 2}
    (h₂ : (nerve C).map (SimplexCategory.δ (2 : Fin 3)).op a =
      (nerve C).map (SimplexCategory.δ (2 : Fin 3)).op b)
    (h₀ : (nerve C).map (SimplexCategory.δ (0 : Fin 3)).op a =
      (nerve C).map (SimplexCategory.δ (0 : Fin 3)).op b) : a = b :=
  ComposableArrows.ext₂_of_arrow
    (congrArg (fun s : ComposableArrows C 1 => Arrow.mk (s.map' 0 1)) h₂)
    (congrArg (fun s : ComposableArrows C 1 => Arrow.mk (s.map' 0 1)) h₀)

open WalkingRetract in
/-- In the walking retract let `a` be a chain through `big` alone whose composite is an identity.
Then the chain of its two arrows in the reverse order has not the idempotent as composite. -/
theorem map_δ_one_ne_of_big {a c : ComposableArrows WalkingRetract.{u} 2}
    (ha : ∀ i, a.obj i = big)
    (h₂ : (nerve WalkingRetract.{u}).map (SimplexCategory.δ (2 : Fin 3)).op c =
      (nerve WalkingRetract.{u}).map (SimplexCategory.δ (0 : Fin 3)).op a)
    (h₀ : (nerve WalkingRetract.{u}).map (SimplexCategory.δ (0 : Fin 3)).op c =
      (nerve WalkingRetract.{u}).map (SimplexCategory.δ (2 : Fin 3)).op a)
    (h₁ : (nerve WalkingRetract.{u}).map (SimplexCategory.δ (1 : Fin 3)).op a =
      (nerve WalkingRetract.{u}).map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 0).op a) :
    (nerve WalkingRetract.{u}).map (SimplexCategory.δ (1 : Fin 3)).op c ≠
      (nerve WalkingRetract.{u}).map (SimplexCategory.δ (1 : Fin 3)).op
        (ComposableArrows.mk₂ proj incl) := by
  obtain ⟨x, y, z, p, q, rfl⟩ := ComposableArrows.mk₂_surjective a
  obtain rfl : x = big := ha 0
  obtain rfl : y = big := ha 1
  obtain rfl : z = big := ha 2
  obtain rfl : c = ComposableArrows.mk₂ q p := composableArrows_two_ext
    (h₂.trans (ComposableArrows.ext₁ rfl rfl (by change q = 𝟙 _ ≫ q ≫ 𝟙 _; simp)))
    (h₀.trans (ComposableArrows.ext₁ rfl rfl (by change p = 𝟙 _ ≫ p ≫ 𝟙 _; simp)))
  have hpq : p ≫ q = 𝟙 big := by
    have h := Functor.congr_hom h₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    refine h.trans ?_
    change 𝟙 big ≫ 𝟙 big ≫ 𝟙 big = 𝟙 big
    simp
  intro h
  have hqp : q ≫ p = idem := by
    have h' := Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    refine h'.trans ?_
    change 𝟙 big ≫ (proj ≫ incl) ≫ 𝟙 big = idem
    simp [proj_incl]
  change Hom big big at p q
  cases p <;> cases q <;>
    first
      | exact idem_ne_id hpq
      | exact idem_ne_id hqp.symm

section NotComplete

open WalkingRetract

/-- The category of endomorphisms of `big`, seen as a 2-category with identity 2-arrows only. -/
abbrev endExtension : NUpleSimplicialSpace.{u} 2 :=
  (discreteSpace.obj (nerve IsEndOnly.{u}.FullSubcategory)).extension

/-- Some map of the presentation of the walking 2-condensation into the walking retract, seen as
a 2-category, sends the triangle to the chain `small ⟶ big ⟶ small`. -/
theorem exists_shape_map :
    ∃ φ : condensationPresentation.{u} 2 ⟶ (discreteSpace.obj (nerve WalkingRetract.{u})).extension,
      levelValue φ (shapeTriangle 1) = retractChain := by
  refine ⟨pushout.desc
    (pushout.desc (representable.desc (show (((discreteSpace.obj
        (nerve WalkingRetract.{u})).extension).obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌ from retractChain))
      (representable.desc (nerveEquiv.symm WalkingRetract.small)) (by
        refine coprod.hom_ext ?_ ?_ <;>
          simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp] <;>
          erw [representableMap_desc] <;>
          exact congrArg representable.desc (ComposableArrows.ext₀ rfl)))
    (constMap (nerveEquiv.symm WalkingRetract.small) _) (by
      refine pushout.hom_ext ?_ ?_ <;>
        simp only [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc,
          pushout.inr_desc_assoc, Category.assoc, pushout.inl_desc, loopTriangleY,
          pushout.inr_desc]
      all_goals refine representable_hom_ext ?_
      all_goals erw [generatorValue_representableMap_comp, generatorValue_desc]
      all_goals exact ComposableArrows.ext₁ rfl rfl rfl), ?_⟩
  change generatorValue ((pushout.inl _ _ ≫ pushout.inl _ _) ≫ pushout.desc _ _ _) = _
  erw [Category.assoc, pushout.inl_desc, pushout.inl_desc, generatorValue_desc]

/-- **A monad without splitting.** The monad of the idempotent, in the endomorphisms of `big`
seen as a 2-category, does not split, whatever the model of the walking 2-condensation. -/
theorem exists_not_splits_extension {R : NUpleSimplicialSpace.{u} 2}
    (i : condensationPresentation.{u} 2 ⟶ R) (hi : IsFreeOn i) :
    ∃ φ : (coherentNat (modelMonad i) endExtension.{u}) _⦋0⦌, ¬ SplitsIn i φ := by
  let V : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u :=
    (initFunctor 1).op ⋙ (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
      nerve WalkingRetract.{u}
  let V' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u :=
    (initFunctor 1).op ⋙ (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
      nerve IsEndOnly.{u}.FullSubcategory
  let η : V' ⟶ V := Functor.whiskerLeft _ (Functor.whiskerLeft _ (nerveMap IsEndOnly.ι))
  obtain ⟨φ₀, hφ₀⟩ := exists_shape_map.{u}
  have hW : IsCompleteNFoldSegal (V ⋙ discrete : NUpleSimplicialSpace.{u} 2) :=
    isCompleteNFoldSegal_extension_nerve fun _ _ h _ => eq_eqToHom_of_isIso h
  obtain ⟨q, hq⟩ := (hi.2 (V ⋙ discrete) hW).bijective_mapπ₀.2
    (SSet.π₀.mk (coherentNat.ofNatTrans (G := V ⋙ discrete) φ₀))
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective q
  obtain ⟨G, rfl⟩ := exists_natTrans_eq_of_discrete (V := V) y
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hq
  obtain rfl : i ≫ G = φ₀ := natTrans_eq_of_π₀_mk_eq (V := V) hq
  have := hi.1.2.1 (zeroIndex 2)
  let M := modelMonad i
  let u₀ : (R.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌ :=
    (i.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) (shapeTriangle 1)
  have hu : ∀ v : Fin 3, (R.map (firstVertex 1 (a := ⦋2⦌) v).op).app (op ⦋0⦌) u₀ =
      objMap i (((condensationPresentation.{u} 2).map (firstVertex 1 (a := ⦋2⦌) v).op).app (op ⦋0⦌)
        (shapeTriangle 1)) := fun v =>
    (congrArg (fun t => t.app (op ⦋0⦌) (shapeTriangle 1))
      (i.naturality (firstVertex 1 (a := ⦋2⦌) v).op)).symm
  have hRX := (hu 1).trans (congrArg (objMap i) (map_firstVertex_one_shapeTriangle 1))
  have hR : ∀ {A B C : Fin 2 → SimplexCategory} (f : A ⟶ B) (g : B ⟶ C)
      (x : (R.obj (op C)) _⦋0⦌), (R.map f.op).app (op ⦋0⦌) ((R.map g.op).app (op ⦋0⦌) x) =
        (R.map (f ≫ g).op).app (op ⦋0⦌) x := fun f g x => by
    rw [op_comp, R.map_comp]
    rfl
  -- the monad factors through the endomorphisms of `big`
  obtain ⟨H, hH⟩ := exists_factor_discrete η (fun k => injective_nerveMap_app IsEndOnly _)
      (modelMonadι i ≫ G) fun k x => by
    let c : ComposableArrows WalkingRetract.{u} (((initFunctor 1).obj k.unop) 0).len :=
      (G.app k).app (op ⦋0⦌) x.1
    have hc : ∀ j, c.obj j = big := fun j => by
      let v : zeroIndex 2 ⟶ k.unop := fun l => SimplexCategory.const ⦋0⦌ (k.unop l)
        (Fin.cases (motive := fun l => Fin ((k.unop l).len + 1)) j (fun _ => 0) l)
      let G₀ : M.obj (op (zeroIndex 2)) ⟶ discrete.obj (V.obj (op (zeroIndex 2))) :=
        (modelMonadι i ≫ G).app (op (zeroIndex 2))
      have e := app_obj_eq_of_monad i G₀ ((M.map v.op).app (op ⦋0⦌) x) (monadObj i _ rfl)
      have e₁ : V.map v.op c = G₀.app (op ⦋0⦌) ((M.map v.op).app (op ⦋0⦌) x) :=
        (congrArg (fun f => f.app (op ⦋0⦌) x.1) (G.naturality v.op)).symm
      have e₂ : G₀.app (op ⦋0⦌) (monadObj i _ rfl) =
          V.map (firstVertex 1 (a := ⦋2⦌) 1).op retractChain := by
        refine Eq.trans ?_ (congrArg (V.map (firstVertex 1 (a := ⦋2⦌) 1).op) hφ₀)
        refine (congrArg ((G.app _).app (op ⦋0⦌)) hRX.symm).trans ?_
        exact congrArg (fun f => f.app (op ⦋0⦌) u₀)
          (G.naturality (firstVertex 1 (a := ⦋2⦌) 1).op)
      exact congrArg (fun s : ComposableArrows WalkingRetract.{u} 0 => s.obj 0)
        (e₁.trans (e.trans e₂))
    exact ⟨IsEndOnly.lift c hc, rfl⟩
  refine ⟨coherentNat.ofNatTrans (G := V' ⋙ discrete) H, fun ⟨ψ, hψ⟩ => ?_⟩
  obtain ⟨Ψ, rfl⟩ := exists_natTrans_eq_of_discrete (V := V') ψ
  obtain rfl : modelMonadι i ≫ Ψ = H := natTrans_eq_of_π₀_mk_eq (V := V')
    ((congrArg SSet.π₀.mk (coherentNat.precomp_ofNatTrans _ _)).symm.trans hψ)
  -- the reverse of the two arrows of the condensation
  let f := (R.map (firstHom 1 (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) u₀
  let g := (R.map (firstHom 1 (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) u₀
  have hseg : IsSegalSpace R.zeroSlice := slice_first_eq_zeroSlice R ▸ hi.1.1.1 0 (zeroIndex 2)
  have hends : ∀ v : Fin 3, v = 0 ∨ v = 2 →
      (R.map (firstHom 1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ v)).op).app (op ⦋0⦌) u₀ =
        (R.map (toZero (firstIndex 1 ⦋0⦌)).op).app (op ⦋0⦌)
          (objMap i (condensationPresentationY 2)) := by
    intro v hv
    rw [firstHom_const, ← hR, hu]
    rcases hv with rfl | rfl
    · exact congrArg _ (congrArg _ (map_firstVertex_zero_shapeTriangle 1))
    · exact congrArg _ (congrArg _ (map_firstVertex_two_shapeTriangle 1))
  obtain ⟨t, ht₂, ht₀⟩ := exists_segalTriangle hseg f g (by
    refine (hR _ _ _).trans (Eq.trans ?_ (hR _ _ _).symm)
    refine Eq.trans ?_ ((hends 2 (Or.inr rfl)).trans ((hends 0 (Or.inl rfl)).symm.trans ?_))
    all_goals refine congrArg (fun m => (R.map (Quiver.Hom.op m)).app (op ⦋0⦌) u₀) ?_
    all_goals funext j
    all_goals refine Fin.cases ?_ (fun _ => ?_) j
    all_goals first
      | exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
      | (ext k; fin_cases k; rfl))
  change (R.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌ at t
  let z := (R.map (firstHom 1 (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) t
  -- its long edge lies in the monad
  have hz : ∀ j : Fin 2, SSet.π₀.mk ((R.map (firstVertex 1 (a := ⦋1⦌) j).op).app (op ⦋0⦌) z) =
      SSet.π₀.mk (objMap i (condensationPresentationX 2)) := by
    have key : ∀ (a b : ⦋1⦌ ⟶ ⦋2⦌) (j : Fin 2), b.toOrderHom j = 1 →
        SSet.π₀.mk ((R.map (firstHom 1 a).op).app (op ⦋0⦌) t) =
          SSet.π₀.mk ((R.map (firstHom 1 b).op).app (op ⦋0⦌) u₀) →
        SSet.π₀.mk ((R.map (firstVertex 1 (a := ⦋2⦌) (a.toOrderHom j)).op).app (op ⦋0⦌) t) =
          SSet.π₀.mk (objMap i (condensationPresentationX 2)) := fun a b j hb h => by
      have h' := congrArg (SSet.mapπ₀ (R.map (firstVertex 1 (a := ⦋1⦌) j).op)) h
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hR, hR, firstVertex_comp_firstHom,
        firstVertex_comp_firstHom, hb, hRX] at h'
      exact h'
    intro j
    refine Eq.trans (congrArg SSet.π₀.mk ((hR _ _ _).trans (congrArg
      (fun m => (R.map (Quiver.Hom.op m)).app (op ⦋0⦌) t) (firstVertex_comp_firstHom 1 _ j)))) ?_
    fin_cases j
    · exact key (SimplexCategory.δ 2) (SimplexCategory.δ 0) 0 rfl ht₂
    · exact key (SimplexCategory.δ 0) (SimplexCategory.δ 2) 1 rfl ht₀
  have hmem : ∀ v : zeroIndex 2 ⟶ firstIndex 1 ⦋1⦌,
      SSet.π₀.mk ((R.map v.op).app (op ⦋0⦌) z) ∈ monadComponent i := fun v => by
    have hv : v = firstVertex 1 (a := ⦋1⦌) ((v 0).toOrderHom 0) := by
      funext l
      refine Fin.cases ?_ (fun _ => ?_) l
      · exact SimplexCategory.eq_const_of_zero _
      · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    rw [hv]
    exact hz _
  let zM : (M.obj (op (firstIndex 1 ⦋1⦌))) _⦋0⦌ :=
    ⟨z, fun v => mem_componentsSubcomplex_zero.2 (hmem v)⟩
  -- the two sets of values
  let Ψ' : R ⟶ (discreteSpace.obj (nerve WalkingRetract.{u})).extension :=
    Ψ ≫ Functor.whiskerRight η discrete
  have hzv : levelValue Ψ' z = levelValue (S := nerve WalkingRetract.{u}) G z :=
    congrArg (fun f => (f.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) zM)
      ((Category.assoc (modelMonadι i) Ψ _).symm.trans hH)
  have hd : levelValue (S := nerve WalkingRetract.{u}) G t =
      ComposableArrows.mk₂ proj incl := by
    refine composableArrows_two_ext ?_ ?_
    · refine ((levelValue_map _ _ _).symm.trans ((levelValue_eq_of_π₀_mk_eq _ ht₂).trans
        ((levelValue_map _ _ _).trans (congrArg _ hφ₀)))).trans ?_
      exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
    · refine ((levelValue_map _ _ _).symm.trans ((levelValue_eq_of_π₀_mk_eq _ ht₀).trans
        ((levelValue_map _ _ _).trans (congrArg _ hφ₀)))).trans ?_
      exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  refine map_δ_one_ne_of_big (a := levelValue Ψ' u₀) (c := levelValue Ψ' t) (fun l => ?_) ?_ ?_
    (map_shapeTriangle_eq (i ≫ Ψ')) ?_
  · exact ((show ComposableArrows IsEndOnly.{u}.FullSubcategory 2 from
      (Ψ.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) u₀).obj l).property
  · exact (levelValue_map _ _ _).symm.trans ((levelValue_eq_of_π₀_mk_eq _ ht₂).trans
      (levelValue_map _ _ _))
  · exact (levelValue_map _ _ _).symm.trans ((levelValue_eq_of_π₀_mk_eq _ ht₀).trans
      (levelValue_map _ _ _))
  · exact (levelValue_map _ _ _).symm.trans (hzv.trans ((levelValue_map _ _ _).trans
      (congrArg _ hd)))

/-- The endomorphisms of `big`, seen as a 2-category with identity 2-arrows only, are not
condensation complete. -/
theorem not_isCondensationComplete_extension : ¬ IsCondensationComplete endExtension.{u} := by
  intro h
  obtain ⟨φ, hφ⟩ :=
    exists_not_splits_extension _ (isFreeOn_condensationShapeUnit.{u} 2)
  exact hφ (h.2 φ)

end NotComplete

end HigherFusion.Condensation
