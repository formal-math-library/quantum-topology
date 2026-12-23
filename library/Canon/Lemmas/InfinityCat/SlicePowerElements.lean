import Canon.Lemmas.HigherCat.DeltaPowerElements
import Canon.Lemmas.HigherCat.SlicePowerMap
import Canon.Lemmas.HigherCat.TruthValuesPower
import Canon.Lemmas.HigherCat.AlgUpleElements

/-!
# The slice powers of the nerve of a category of elements

Let `G` be a functor from the opposite of `Δⁿ⁺ᵐ` to sets and `J` an object of `Δᵐ`.  All edges
of the nerve of the category of elements of `G` are coCartesian, so a family in its `J`-th power
is determined by its member at the identity of `J`: the power is the nerve of the category of
elements of the functor `I ↦ G(I, J)` on the opposite of `Δⁿ`, naturally in `J`.

## Main definitions and results

* `InfinityCat.sliceElementsFunctor G J`: the functor `I ↦ G(I, J)`.
* `InfinityCat.slicePowerElementsIso`: the isomorphism with the `J`-th power, over the base.
* `InfinityCat.toSlicePower_slicePowerMap`: its naturality in `J`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n m : ℕ} (G : (DeltaN.{u} (n + m))ᵒᵖ ⥤ Type u) (J : Fin m → SimplexCategory)

/-- The identity of `J`, as an object of the opposite of `Δᵐ_{/J}`: the initial object. -/
abbrev overId : (Over (DeltaN.of.{u} J))ᵒᵖ := op (Over.mk (𝟙 (DeltaN.of.{u} J)))

/-- The morphism from the identity of `J` to an object over `J`. -/
def overIdTo (a : (Over (DeltaN.of.{u} J))ᵒᵖ) : overId.{u} J ⟶ a :=
  (Over.homMk a.unop.hom : a.unop ⟶ Over.mk (𝟙 (DeltaN.of.{u} J))).op

/-- The morphisms out of the identity of `J` are compatible with every morphism. -/
theorem overIdTo_comp {a b : (Over (DeltaN.of.{u} J))ᵒᵖ} (f : a ⟶ b) :
    overIdTo J a ≫ f = overIdTo J b :=
  Quiver.Hom.unop_inj (Over.OverMorphism.ext (Over.w f.unop))

/-- The morphism from the identity of `J` to itself is the identity. -/
theorem overIdTo_self : overIdTo J (overId.{u} J) = 𝟙 _ :=
  Quiver.Hom.unop_inj (Over.OverMorphism.ext rfl)

/-- The functor `I ↦ (I, J)` from the opposite of `Δⁿ` to the opposite of `Δⁿ⁺ᵐ`. -/
abbrev sliceAppend (n : ℕ) {m : ℕ} (J : Fin m → SimplexCategory) :
    (DeltaN.{u} n)ᵒᵖ ⥤ (DeltaN.{u} (n + m))ᵒᵖ :=
  Functor.prod' ((Functor.const _).obj (overId.{u} J)) (𝟭 _) ⋙ sliceFunctor n J

/-- The functor `I ↦ G(I, J)` on the opposite of `Δⁿ`. -/
abbrev sliceElementsFunctor : (DeltaN.{u} n)ᵒᵖ ⥤ Type u := sliceAppend n J ⋙ G

/-- The functor sending an object `a : J' ⟶ J` and an element of `G(I, J)` to its image in
`G(I, J')`. -/
def sliceEval : (Over (DeltaN.of.{u} J))ᵒᵖ × (sliceElementsFunctor G J).Elements ⥤ G.Elements where
  obj ax := ⟨(sliceFunctor n J).obj (ax.1, ax.2.1),
    G.map ((sliceFunctor n J).map (Prod.mkHom (overIdTo J ax.1) (𝟙 ax.2.1))) ax.2.2⟩
  map {ax by'} f := ⟨(sliceFunctor n J).map (Prod.mkHom f.1 f.2.1), by
    have h1 : G.map ((sliceFunctor n J).map (Prod.mkHom (𝟙 (overId J)) f.2.1)) ax.2.2 = by'.2.2 :=
      f.2.2
    conv_rhs => rw [← h1]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    refine congrArg (fun φ => G.map ((sliceFunctor n J).map φ) ax.2.2) ?_
    exact Prod.ext ((overIdTo_comp J f.1).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)⟩
  map_id ax := CategoryOfElements.ext _ _ _ ((sliceFunctor n J).map_id _)
  map_comp f g := CategoryOfElements.ext _ _ _
    ((sliceFunctor n J).map_comp (Prod.mkHom f.1 f.2.1) (Prod.mkHom g.1 g.2.1))

/-- The map of two variables sending an object `J' ⟶ J` and an element of `G(I, J)` to its
image in `G(I, J')`. -/
def sliceEvalMap :
    NDelta.over.{u} J ⊗ nerve (sliceElementsFunctor G J).Elements ⟶ nerve G.Elements :=
  nerveProd (Over (DeltaN.of.{u} J))ᵒᵖ (sliceElementsFunctor G J).Elements ≫
    nerveMap (sliceEval G J)

/-- The images of an element lie over the base map of the power. -/
theorem sliceEvalMap_comp :
    sliceEvalMap G J ≫ elementsDeltaProj G =
      (NDelta.over.{u} J ◁ elementsDeltaProj (sliceElementsFunctor G J)) ≫
        sliceBase.{u} n J := by
  rfl

/-- An element of `G(I, J)` goes to the family of its images, with its object of `Δⁿ`. -/
noncomputable def toSlicePowerAmbient :
    nerve (sliceElementsFunctor G J).Elements ⟶
      (ihom (NDelta.over.{u} J)).obj (nerve G.Elements) ⊗ NDelta.{u} n :=
  lift (MonoidalClosed.curry (sliceEvalMap G J)) (elementsDeltaProj (sliceElementsFunctor G J))

/-- The family of the images of an element is in the power. -/
theorem range_toSlicePowerAmbient_le :
    Subcomplex.range (toSlicePowerAmbient G J) ≤ slicePower n (elementsDeltaProj G) J := by
  rintro Δ _ ⟨s, rfl⟩
  refine ⟨?_, fun v e => isCoCartesianEdge_nerveMap_π G _⟩
  have h : toSlicePowerAmbient G J ≫ fst _ _ ≫
      (ihom (NDelta.over.{u} J)).map (elementsDeltaProj G) =
      toSlicePowerAmbient G J ≫ snd _ _ ≫ MonoidalClosed.curry (sliceBase.{u} n J) := by
    rw [toSlicePowerAmbient, lift_fst_assoc, lift_snd_assoc,
      ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
      sliceEvalMap_comp]
  exact congrArg (fun φ : _ ⟶ (ihom (NDelta.over.{u} J)).obj (NDelta.{u} (n + m)) => φ.app Δ s) h

/-- The map from the nerve of the category of elements of `I ↦ G(I, J)` to the `J`-th power. -/
noncomputable def toSlicePower :
    nerve (sliceElementsFunctor G J).Elements ⟶
      (slicePower n (elementsDeltaProj G) J : SSet.{u}) :=
  Subcomplex.lift (toSlicePowerAmbient G J) (range_toSlicePowerAmbient_le G J)

/-- The map to the power, followed by the inclusion. -/
@[reassoc]
theorem toSlicePower_ι :
    toSlicePower G J ≫ (slicePower n (elementsDeltaProj G) J).ι = toSlicePowerAmbient G J :=
  Subcomplex.lift_ι _ _

/-- The map to the power lies over the base. -/
theorem toSlicePower_proj :
    toSlicePower G J ≫ slicePower.proj n (elementsDeltaProj G) J =
      elementsDeltaProj (sliceElementsFunctor G J) := by
  rw [slicePower.proj, toSlicePower_ι_assoc, toSlicePowerAmbient, lift_snd]

/-- The vertex of the identity of `J`, as a map from the unit. -/
noncomputable def overIdPt : 𝟙_ SSet.{u} ⟶ NDelta.over.{u} J :=
  (unitHomEquiv _).symm (nerveEquiv.symm (overId.{u} J))

/-- At the identity of `J` the base map is the nerve of `I ↦ (I, J)`. -/
theorem overIdPt_sliceBase :
    (λ_ (NDelta.{u} n)).inv ≫ overIdPt.{u} J ▷ NDelta.{u} n ≫ sliceBase.{u} n J =
      nerveMap (sliceAppend n J) := by
  ext Δ t
  rfl

/-- The value of the vertex of the identity of `J`. -/
theorem overIdPt_app :
    (overIdPt.{u} J).app (op ⦋0⦌) PUnit.unit = nerveEquiv.symm (overId.{u} J) :=
  (unitHomEquiv (NDelta.over.{u} J)).apply_symm_apply _

/-- The member of a family at the identity of `J`. -/
noncomputable def sliceAtId :
    (slicePower n (elementsDeltaProj G) J : SSet.{u}) ⟶ nerve G.Elements :=
  (slicePower n (elementsDeltaProj G) J).ι ≫ fst _ _ ≫
    evAt (overIdPt.{u} J) (nerve G.Elements)

/-- The member at the identity of `J` lies over `(I, J)`. -/
theorem sliceAtId_comp :
    sliceAtId G J ≫ elementsDeltaProj G =
      slicePower.proj n (elementsDeltaProj G) J ≫ nerveMap (sliceAppend n J) := by
  have h1 : sliceAtId G J ≫ elementsDeltaProj G =
      ((slicePower n (elementsDeltaProj G) J).ι ≫ fst _ _ ≫
          (ihom (NDelta.over.{u} J)).map (elementsDeltaProj G)) ≫
            evAt (overIdPt.{u} J) (NDelta.{u} (n + m)) := by
    rw [sliceAtId]
    simp only [Category.assoc]
    rw [ihom_map_comp_evAt]
  rw [h1, slicePower_ι_fst_comp, Category.assoc, Category.assoc, curry_comp_evAt,
    overIdPt_sliceBase]
  rfl

/-- A family goes to its member at the identity of `J`. -/
noncomputable def fromSlicePower :
    (slicePower n (elementsDeltaProj G) J : SSet.{u}) ⟶
      nerve (sliceElementsFunctor G J).Elements :=
  (isPullback_nerveMap_elements_precomp (sliceAppend n J) G).lift
    (sliceAtId G J) (slicePower.proj n (elementsDeltaProj G) J) (sliceAtId_comp G J)

/-- The member at the identity of `J` of a family, as an element of `G`. -/
@[reassoc]
theorem fromSlicePower_precomp :
    fromSlicePower G J ≫ nerveMap (Functor.Elements.precomp (sliceAppend n J) G) =
      sliceAtId G J :=
  IsPullback.lift_fst _ _ _ _

/-- The map from the power lies over the base. -/
@[reassoc]
theorem fromSlicePower_proj :
    fromSlicePower G J ≫ elementsDeltaProj (sliceElementsFunctor G J) =
      slicePower.proj n (elementsDeltaProj G) J :=
  IsPullback.lift_snd _ _ _ _

/-- The image of an element at the identity of `J` is the element. -/
theorem overIdPt_sliceEvalMap :
    (λ_ _).inv ≫ overIdPt.{u} J ▷ _ ≫ sliceEvalMap G J =
      nerveMap (Functor.Elements.precomp (sliceAppend n J) G) := by
  ext Δ s
  induction Δ using Opposite.rec with | _ Δ =>
  induction Δ using SimplexCategory.rec with | _ d =>
  refine elements_simplex_ext G _ _ rfl ?_
  change (sliceEval G J).obj (overId J, s.obj 0) =
    (Functor.Elements.precomp (sliceAppend n J) G).obj (s.obj 0)
  refine Sigma.ext rfl (heq_of_eq ?_)
  have h := overIdTo_self.{u} J
  change G.map ((sliceFunctor n J).map (Prod.mkHom (overIdTo J (overId J)) (𝟙 (s.obj 0).1)))
    (s.obj 0).2 = (s.obj 0).2
  rw [h]
  exact (congrArg (fun φ => G.map φ (s.obj 0).2) ((sliceFunctor n J).map_id _)).trans
    (Functor.map_id_apply G _ _)

/-- The member at the identity of the family of an element is the element. -/
theorem toSlicePower_sliceAtId :
    toSlicePower G J ≫ sliceAtId G J =
      nerveMap (Functor.Elements.precomp (sliceAppend n J) G) := by
  rw [sliceAtId, toSlicePower_ι_assoc, toSlicePowerAmbient, lift_fst_assoc, curry_comp_evAt,
    overIdPt_sliceEvalMap]

/-- An element is the member at the identity of the family of its images. -/
theorem toSlicePower_fromSlicePower : toSlicePower G J ≫ fromSlicePower G J = 𝟙 _ := by
  apply (isPullback_nerveMap_elements_precomp (sliceAppend n J) G).hom_ext
  · rw [Category.assoc, fromSlicePower_precomp, toSlicePower_sliceAtId, Category.id_comp]
  · rw [Category.assoc]
    exact (congrArg (toSlicePower G J ≫ ·) (fromSlicePower_proj G J)).trans
      ((toSlicePower_proj G J).trans (Category.id_comp _).symm)

/-- Two maps of two variables to the nerve of a category of elements over the same map that
agree at the identity of `J` are equal. -/
theorem over_tensor_hom_ext {S : SSet.{u}} {f g : NDelta.over.{u} J ⊗ S ⟶ nerve G.Elements}
    (h : f ≫ elementsDeltaProj G = g ≫ elementsDeltaProj G)
    (h0 : (λ_ S).inv ≫ overIdPt.{u} J ▷ S ≫ f = (λ_ S).inv ≫ overIdPt.{u} J ▷ S ≫ g) :
    f = g := by
  refine elements_hom_ext G h fun w => ?_
  obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective w.1
  let E := nerve.edgeMk (overIdTo J a)
  let e : (NDelta.over.{u} J ⊗ S) _⦋1⦌ := (E.edge, S.σ 0 w.2)
  have h1 : (NDelta.over.{u} J ⊗ S).δ 1 e = ((overIdPt.{u} J).app (op ⦋0⦌) PUnit.unit, w.2) :=
    Prod.ext (E.src_eq.trans (overIdPt_app J).symm) (δ_comp_σ_succ_apply (i := 0) w.2)
  have h2 : (NDelta.over.{u} J ⊗ S).δ 0 e = w :=
    Prod.ext (E.tgt_eq.trans ha) (δ_comp_σ_self_apply (i := 0) w.2)
  have key := elements_app_eq_of_edge G h e (by
    rw [h1]
    exact congrArg (fun φ : S ⟶ nerve G.Elements => φ.app (op ⦋0⦌) w.2) h0)
  rw [h2] at key
  exact key

/-- A family is the family of the images of its member at the identity of `J`. -/
theorem fromSlicePower_toSlicePower : fromSlicePower G J ≫ toSlicePower G J = 𝟙 _ := by
  rw [← cancel_mono (slicePower n (elementsDeltaProj G) J).ι, Category.assoc, toSlicePower_ι,
    Category.id_comp]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, toSlicePowerAmbient, lift_fst]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    refine over_tensor_hom_ext G J ?_ ?_
    · rw [Category.assoc, sliceEvalMap_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
        fromSlicePower_proj, ← MonoidalClosed.uncurry_natural_right, Category.assoc,
        slicePower_ι_fst_comp, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
      rfl
    · rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, overIdPt_sliceEvalMap,
        fromSlicePower_precomp, ← curry_comp_evAt, MonoidalClosed.curry_uncurry, sliceAtId,
        Category.assoc]
  · rw [Category.assoc, toSlicePowerAmbient, lift_snd, fromSlicePower_proj]
    rfl

/-- The `J`-th power of the nerve of the category of elements of `G` is the nerve of the
category of elements of `I ↦ G(I, J)`. -/
noncomputable def slicePowerElementsIso :
    nerve (sliceElementsFunctor G J).Elements ≅
      (slicePower n (elementsDeltaProj G) J : SSet.{u}) where
  hom := toSlicePower G J
  inv := fromSlicePower G J
  hom_inv_id := toSlicePower_fromSlicePower G J
  inv_hom_id := fromSlicePower_toSlicePower G J

variable {J} {J' : Fin m → SimplexCategory} (g : J ⟶ J')

omit G in
/-- The maps `(I, J') ⟶ (I, J)` of the opposite of `Δⁿ⁺ᵐ` induced by `g` are natural in `I`. -/
theorem sliceElementsMap_naturality {I I' : (DeltaN.{u} n)ᵒᵖ} (f : I ⟶ I') :
    (sliceAppend n J').map f ≫ (sliceFunctor n J').map (X := (overId J', I'))
        (Y := (op (Over.mk ((DeltaN.lift.{u} m).map g)), I'))
        (Prod.mkHom (overIdTo J' (op (Over.mk ((DeltaN.lift.{u} m).map g)))) (𝟙 I')) =
      (sliceFunctor n J').map (X := (overId J', I))
        (Y := (op (Over.mk ((DeltaN.lift.{u} m).map g)), I))
        (Prod.mkHom (overIdTo J' (op (Over.mk ((DeltaN.lift.{u} m).map g)))) (𝟙 I)) ≫
        (sliceAppend n J).map f := by
  refine ((sliceFunctor n J').map_comp (Prod.mkHom (𝟙 _) f) _).symm.trans
    (Eq.trans ?_ ((sliceFunctor n J').map_comp _
      (Prod.mkHom (𝟙 (op (Over.mk ((DeltaN.lift.{u} m).map g)))) f)))
  refine congrArg _ ?_
  exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

omit G in
/-- The map from `(I, J')` to an object over `J`, regarded over `J'`, factors through `(I, J)`. -/
theorem sliceFunctor_map_overIdTo (a : (Over (DeltaN.of.{u} J))ᵒᵖ) (I : (DeltaN.{u} n)ᵒᵖ) :
    (sliceFunctor n J').map (X := (overId J', I))
        (Y := ((Over.map ((DeltaN.lift.{u} m).map g)).op.obj a, I))
        (Prod.mkHom (overIdTo J' ((Over.map ((DeltaN.lift.{u} m).map g)).op.obj a)) (𝟙 I)) =
      (sliceFunctor n J').map (X := (overId J', I))
          (Y := (op (Over.mk ((DeltaN.lift.{u} m).map g)), I))
          (Prod.mkHom (overIdTo J' (op (Over.mk ((DeltaN.lift.{u} m).map g)))) (𝟙 I)) ≫
        (sliceFunctor n J).map (X := (overId J, I)) (Y := (a, I))
          (Prod.mkHom (overIdTo J a) (𝟙 I)) := by
  refine Quiver.Hom.unop_inj ?_
  refine Eq.trans ?_ ((DeltaN.append.{u} n m).map_comp
    (Prod.mkHom (𝟙 I.unop) (overIdTo J a).unop.left)
    (Prod.mkHom (𝟙 I.unop) (overIdTo J' (op (Over.mk ((DeltaN.lift.{u} m).map g)))).unop.left))
  change (DeltaN.append.{u} n m).map (Prod.mkHom (𝟙 I.unop)
    (a.unop.hom ≫ (DeltaN.lift.{u} m).map g)) = _
  exact congrArg _ (Prod.ext (Category.comp_id _).symm rfl)

/-- The map `G(I, J') ⟶ G(I, J)` induced by `g : J ⟶ J'`. -/
def sliceElementsMap : sliceElementsFunctor G J' ⟶ sliceElementsFunctor G J :=
  Functor.whiskerRight
    { app := fun I => (sliceFunctor n J').map (X := (overId J', I))
        (Y := (op (Over.mk ((DeltaN.lift.{u} m).map g)), I))
        (Prod.mkHom (overIdTo J' (op (Over.mk ((DeltaN.lift.{u} m).map g)))) (𝟙 I))
      naturality := fun _ _ f => sliceElementsMap_naturality g f } G

/-- The isomorphisms with the powers are natural in `J`. -/
theorem toSlicePower_slicePowerMap :
    toSlicePower G J' ≫ slicePowerMap (elementsDeltaProj G) g =
      nerveMap (NatTrans.mapElements (sliceElementsMap G g)) ≫ toSlicePower G J := by
  have key : (NDelta.overMap.{u} g ▷ nerve (sliceElementsFunctor G J').Elements) ≫
      sliceEvalMap G J' =
      (NDelta.over.{u} J ◁ nerveMap (NatTrans.mapElements (sliceElementsMap G g))) ≫
        sliceEvalMap G J := by
    refine elements_hom_ext G ?_ fun w => ?_
    · rfl
    · refine ComposableArrows.ext₀ ?_
      obtain ⟨σ, τ⟩ := w
      refine Sigma.ext rfl (heq_of_eq ?_)
      change G.map ((sliceFunctor n J').map (Prod.mkHom
          (overIdTo J' ((Over.map ((DeltaN.lift.{u} m).map g)).op.obj (σ.obj 0)))
          (𝟙 (τ.obj 0).1))) (τ.obj 0).2 =
        G.map ((sliceFunctor n J).map (Prod.mkHom (overIdTo J (σ.obj 0)) (𝟙 (τ.obj 0).1)))
          (G.map ((sliceFunctor n J').map (Prod.mkHom
            (overIdTo J' (op (Over.mk ((DeltaN.lift.{u} m).map g)))) (𝟙 (τ.obj 0).1)))
              (τ.obj 0).2)
      refine Eq.trans ?_ (Functor.map_comp_apply G _ _ _)
      exact congrArg (fun φ => G.map φ (τ.obj 0).2)
        (sliceFunctor_map_overIdTo g (σ.obj 0) (τ.obj 0).1)
  rw [← cancel_mono (slicePower n (elementsDeltaProj G) J).ι, Category.assoc, slicePowerMap_ι,
    ← Category.assoc, toSlicePower_ι, Category.assoc, toSlicePower_ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, toSlicePowerAmbient, lift_fst_assoc,
      toSlicePowerAmbient, Category.assoc, lift_fst, MonoidalClosed.curry_pre_app,
      ← MonoidalClosed.curry_natural_left, key]
  · rw [Category.assoc, whiskerRight_snd, toSlicePowerAmbient, lift_snd, toSlicePowerAmbient,
      Category.assoc, lift_snd]
    rfl

end InfinityCat
