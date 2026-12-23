import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.FurtherTheory.IntegralTransform.RightTranslation
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.OrderedActionBar
import Canon.Lemmas.InfinityCat.OrderedActionEdges
import Canon.Lemmas.InfinityCat.OrderedActionFunctor
import Canon.Lemmas.InfinityCat.OrderedElementsPullback

/-!
# The action of an ordered monoid on itself

An ordered monoid gives a monoidal infinity-category whose action on itself from the left is the
nerve of the ordered families with a marked last element.  A monotone homomorphism gives a monoidal
functor, and multiplying the marked element by a kernel is monotone in both.

## Main definitions

* `FurtherTheory.IntegralTransform.Ordered.familiesIso`: the action as ordered families.
* `FurtherTheory.IntegralTransform.Ordered.homMap`: the monoidal functor of a homomorphism.
* `FurtherTheory.IntegralTransform.Ordered.kernelFunctor`: the image of a family with the marked
  element multiplied by a kernel.
-/

noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open MonoidalClosed

open InfinityCat InfinityCat.MonoidBar

namespace FurtherTheory.IntegralTransform.Ordered

variable (M : Type) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The monoidal infinity-category of an ordered monoid. -/
abbrev Total : SSet.{0} := nerve (OrderedElements (orderedBarFunctor M))

/-- Ordered families with a marked last element. -/
abbrev markedBar : (DeltaN.{0} 1)ᵒᵖ ⥤ PartOrd.{0} :=
  DeltaN.addMarked.op ⋙ orderedBarFunctor M

/-- The infinity-category of ordered families with a marked element. -/
abbrev families : SSet.{0} := nerve (OrderedElements (markedBar M))

/-- The projection of the families to the base. -/
abbrev familiesBase : families M ⟶ NDelta.{0} 1 :=
  nerveMap (OrderedElements.π (markedBar M))

/-- A family with a marked element, as a family. -/
abbrev markedSource : OrderedElements (markedBar M) ⥤ OrderedElements (orderedBarFunctor M) :=
  OrderedElements.precomp DeltaN.addMarked.op (orderedBarFunctor M)

/-- Leaving out the marked element. -/
def markedTarget : OrderedElements (markedBar M) ⥤ OrderedElements (orderedBarFunctor M) :=
  OrderedElements.lift (orderedBarFunctor M) (OrderedElements.π (markedBar M))
    (fun x => (orderedBarFunctor M).map
      ((NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _).app x.base) x.val)
    (fun {x y} g => by
      refine le_of_eq_of_le ?_ (((orderedBarFunctor M).map
        ((NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _).app y.base)).hom.monotone
          g.2)
      refine (OrderedElements.map_map_apply _ _ _ _).trans
        (Eq.trans ?_ (OrderedElements.map_map_apply _ _ _ _).symm)
      exact congrArg (fun ψ => (orderedBarFunctor M).map ψ x.val)
        ((NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _).naturality g.1).symm)

/-- The edge that forgets the marked element. -/
def markedForget : markedSource M ⟶ markedTarget M where
  app x := ⟨(NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _).app x.base,
    le_of_eq rfl⟩
  naturality _ _ g := Subtype.ext
    ((NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _).naturality g.1)

/-- The edges of the families that forget the marked element. -/
def familiesArrow : families M ⟶ (ihom (Δ[1] : SSet.{0})).obj (Total M) :=
  curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy (markedForget M))

/-- The edge of a family starts at the family. -/
theorem familiesArrow_arrowEnd_zero :
    familiesArrow M ≫ arrowEnd _ 0 = nerveMap (markedSource M) := by
  rw [familiesArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₀_nerveHomotopy (markedForget M)

/-- The edge of a family lies over the marked edge of the base. -/
theorem familiesArrow_map : familiesArrow M ≫ (ihom (Δ[1] : SSet.{0})).map (orderedBarProj M) =
    familiesBase M ≫ NDelta.markedArrow := by
  rw [familiesArrow, ← curry_natural_right, NDelta.markedArrow, ← curry_natural_left,
    Category.assoc]
  have hN : nerveHomotopy (markedForget M) ≫ orderedBarProj M = familiesBase M ▷ Δ[1] ≫
      nerveHomotopy (NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _) :=
    (nerveHomotopy_whiskerRight (markedForget M) (OrderedElements.π (orderedBarFunctor M))).trans
      ((nerveHomotopy_congr (β := Functor.whiskerLeft (OrderedElements.π (markedBar M))
        (NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _))
        rfl rfl fun _ => HEq.rfl).trans
      (nerveMap_whiskerRight_nerveHomotopy _ _).symm)
  refine congrArg curry ((congrArg (_ ≫ ·) hN).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- The edge of a family ends over the base of the family. -/
theorem familiesArrow_arrowEnd_one_proj :
    familiesArrow M ≫ arrowEnd _ 1 ≫ orderedBarProj M = familiesBase M :=
  (congrArg (familiesArrow M ≫ ·) (map_arrowEnd (orderedBarProj M) 1).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (familiesArrow_map M)).trans
      ((Category.assoc _ _ _).trans ((congrArg (familiesBase M ≫ ·)
        NDelta.markedArrow_arrowEnd_one).trans (Category.comp_id _)))))

/-- The edges of the families are coCartesian. -/
theorem isCoCartesianEdge_familiesArrow (y : (families M) _⦋0⦌) :
    IsCoCartesianEdge (orderedBarProj M) (ihomEdge ((familiesArrow M).app _ y)) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective y
  refine (congrArg (IsCoCartesianEdge (orderedBarProj M))
    (ihomEdge_curry_nerveHomotopy (markedForget M) x)).mpr ?_
  exact (OrderedElements.isCoCartesianEdge_iff _ _).2 rfl

/-- The families as objects of the action of the monoid on itself from the left. -/
def ofFamilies : families M ⟶ (selfTensored (orderedBarProj M) : SSet.{0}) :=
  Subcomplex.lift (familiesArrow M) (selfTensored.range_le _
    ((familiesArrow_map M).trans
      (congrArg (· ≫ NDelta.markedArrow) (familiesArrow_arrowEnd_one_proj M)).symm)
    (isCoCartesianEdge_familiesArrow M))

/-- The identification keeps the base. -/
theorem ofFamilies_toBase :
    ofFamilies M ≫ selfTensored.toBase (orderedBarProj M) = familiesBase M :=
  familiesArrow_arrowEnd_one_proj M

/-- The identification keeps the families. -/
theorem ofFamilies_source :
    ofFamilies M ≫ selfTensored.source (orderedBarProj M) = nerveMap (markedSource M) :=
  familiesArrow_arrowEnd_zero M

/-- The identification forgets as the families do. -/
theorem ofFamilies_toOperad :
    ofFamilies M ≫ selfTensored.toOperad (orderedBarProj M) = nerveMap (markedTarget M) := by
  change familiesArrow M ≫ arrowEnd _ 1 = _
  rw [familiesArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₁_nerveHomotopy (markedForget M)

variable {M}

/-- A coCartesian edge of ordered elements is determined by its start and its image. -/
theorem coCartesianEdge_ext {B : Type} [Category.{0} B] {F : B ⥤ PartOrd.{0}}
    {e e' : (nerve (OrderedElements F)) _⦋1⦌}
    (he : IsCoCartesianEdge (nerveMap (OrderedElements.π F)) e)
    (he' : IsCoCartesianEdge (nerveMap (OrderedElements.π F)) e')
    (h₀ : (nerve (OrderedElements F)).δ 1 e = (nerve (OrderedElements F)).δ 1 e')
    (h : (nerveMap (OrderedElements.π F)).app _ e = (nerveMap (OrderedElements.π F)).app _ e') :
    e = e' := by
  obtain ⟨⟨X, a⟩, ⟨Y, b⟩, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨⟨X', a'⟩, ⟨Y', b'⟩, g', rfl⟩ := ComposableArrows.mk₁_surjective e'
  have h₁ : (⟨X, a⟩ : OrderedElements F) = ⟨X', a'⟩ := congrArg nerveEquiv h₀
  injection h₁ with hX ha
  subst hX
  obtain rfl : a = a' := eq_of_heq ha
  obtain ⟨_, hY, hg⟩ := (mk₁_eq_mk₁_iff _ _).1
    (((nerveMap_app_mk₁ _ g).symm.trans h).trans (nerveMap_app_mk₁ _ g'))
  change Y = Y' at hY
  subst hY
  obtain ⟨g, hle⟩ := g
  obtain ⟨g', hle'⟩ := g'
  obtain rfl : g = g' := hg.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl : b = b' := ((OrderedElements.isCoCartesianEdge_iff F _).1 he).symm.trans
    ((OrderedElements.isCoCartesianEdge_iff F _).1 he')
  rfl

/-- Maps of ordered elements given by transformations lie over the base. -/
theorem nerveMap_mapFunctor_π {B : Type} [Category.{0} B] {F G : B ⥤ PartOrd.{0}} (α : F ⟶ G) :
    nerveMap (OrderedElements.mapFunctor α) ≫ nerveMap (OrderedElements.π G) =
      nerveMap (OrderedElements.π F) :=
  rfl

/-- Maps into the edges of ordered elements that agree in the base and at all vertices are
equal. -/
theorem arrows_ext {B : Type} [Category.{0} B] {F : B ⥤ PartOrd.{0}} {K : SSet.{0}}
    (f g : K ⟶ (ihom (Δ[1] : SSet.{0})).obj (nerve (OrderedElements F)))
    (h : f ≫ (ihom (Δ[1] : SSet.{0})).map (nerveMap (OrderedElements.π F)) =
      g ≫ (ihom (Δ[1] : SSet.{0})).map (nerveMap (OrderedElements.π F)))
    (hk : ∀ k : K _⦋0⦌, f.app _ k = g.app _ k) : f = g := by
  refine uncurry_injective (OrderedElements.nerve_hom_ext F ?_ fun x => ?_)
  · exact (uncurry_natural_right _ _).symm.trans
      ((congrArg uncurry h).trans (uncurry_natural_right _ _))
  · obtain ⟨a, k⟩ := x
    refine (uncurry_app_vertex f k a).trans (Eq.trans ?_ (uncurry_app_vertex g k a).symm)
    exact congrArg (fun v => (SSet.yonedaEquiv.symm (ihomEdge v)).app (op ⦋0⦌) a) (hk k)

/-- Maps into the coCartesian edges of ordered elements that agree in the base and at the starts
of all vertices are equal. -/
theorem coCartesianArrows_ext {B : Type} [Category.{0} B] {F : B ⥤ PartOrd.{0}} {K : SSet.{0}}
    (f g : K ⟶ (ihom (Δ[1] : SSet.{0})).obj (nerve (OrderedElements F)))
    (hf : ∀ k, IsCoCartesianEdge (nerveMap (OrderedElements.π F)) (ihomEdge (f.app _ k)))
    (hg : ∀ k, IsCoCartesianEdge (nerveMap (OrderedElements.π F)) (ihomEdge (g.app _ k)))
    (h : f ≫ (ihom (Δ[1] : SSet.{0})).map (nerveMap (OrderedElements.π F)) =
      g ≫ (ihom (Δ[1] : SSet.{0})).map (nerveMap (OrderedElements.π F)))
    (h₀ : ∀ k : K _⦋0⦌, (arrowEnd _ 0).app _ (f.app _ k) = (arrowEnd _ 0).app _ (g.app _ k)) :
    f = g := by
  have hb : ∀ k : K _⦋0⦌, (nerveMap (OrderedElements.π F)).app _ (ihomEdge (f.app _ k)) =
      (nerveMap (OrderedElements.π F)).app _ (ihomEdge (g.app _ k)) := fun k => by
    rw [← ihomEdge_map_app, ← ihomEdge_map_app]
    refine congrArg ihomEdge ?_
    exact congrArg (fun φ : K ⟶ (ihom (Δ[1] : SSet.{0})).obj (nerve B) => φ.app (op ⦋0⦌) k) h
  exact arrows_ext f g h fun k => ihomEdge_injective (coCartesianEdge_ext (hf k) (hg k)
    (((ihomEdge_δ_one_eq _).trans (h₀ k)).trans (ihomEdge_δ_one_eq _).symm) (hb k))

/-- Maps to the action agree if they agree in the base and at the families of all vertices. -/
theorem selfTensored_hom_ext {K : SSet.{0}}
    {f g : K ⟶ (selfTensored (orderedBarProj M) : SSet.{0})}
    (h : f ≫ selfTensored.toBase (orderedBarProj M) = g ≫ selfTensored.toBase (orderedBarProj M))
    (h₀ : ∀ k : K _⦋0⦌, (selfTensored.source (orderedBarProj M)).app _ (f.app _ k) =
      (selfTensored.source (orderedBarProj M)).app _ (g.app _ k)) : f = g := by
  refine (cancel_mono (selfTensored (orderedBarProj M)).ι).1
    (coCartesianArrows_ext (F := orderedBarFunctor M) _ _
      (fun k => selfTensored.isCoCartesianEdge_vertex (f.app _ k))
      (fun k => selfTensored.isCoCartesianEdge_vertex (g.app _ k)) ?_ h₀)
  exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) selfTensored.ι_map).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
        ((congrArg (g ≫ ·) selfTensored.ι_map).symm.trans (Category.assoc _ _ _).symm)))))

variable (M)

/-- An object of the action, as a family. -/
def toFamilies : (selfTensored (orderedBarProj M) : SSet.{0}) ⟶ families M :=
  (OrderedElements.isPullback_nerveMap_precomp DeltaN.addMarked.op (orderedBarFunctor M)).lift
    (selfTensored.source (orderedBarProj M)) (selfTensored.toBase (orderedBarProj M))
    selfTensored.source_comp

/-- The action is the infinity-category of families. -/
def familiesIso : (selfTensored (orderedBarProj M) : SSet.{0}) ≅ families M where
  hom := toFamilies M
  inv := ofFamilies M
  hom_inv_id := by
    refine selfTensored_hom_ext ?_ fun k => ?_
    · rw [Category.assoc, ofFamilies_toBase, Category.id_comp, toFamilies]
      exact IsPullback.lift_snd _ _ _ _
    · have h : (toFamilies M ≫ ofFamilies M) ≫ selfTensored.source (orderedBarProj M) =
          selfTensored.source (orderedBarProj M) := by
        rw [Category.assoc, ofFamilies_source, toFamilies]
        exact IsPullback.lift_fst _ _ _ _
      exact congrArg (fun φ => φ.app (op ⦋0⦌) k) h
  inv_hom_id := by
    refine (OrderedElements.isPullback_nerveMap_precomp _ _).hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans
        ((ofFamilies_source M).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_snd _ _ _ _)).trans
        ((ofFamilies_toBase M).trans (Category.id_comp _).symm))

/-! ### Multiplying the marked element -/

variable {M}

/-- Multiplying the marked element is monotone in both variables. -/
theorem mulLast_le {n : ℕ} {a b : M} (hab : a ≤ b) {z w : Fin (n + 1) → M} (hzw : z ≤ w) :
    mulLast a z ≤ mulLast b w := fun i => by
  simp only [mulLast]
  split
  · exact mul_le_mul' (hzw i) hab
  · exact hzw i

/-- Multiplying the marked element commutes with the maps of the families. -/
theorem map_mulLast {X Y : (DeltaN.{0} 1)ᵒᵖ} (g : X ⟶ Y) (a : M)
    (z : Fin ((X.unop.shape 0).len + 1) → M) :
    (markedBar M).map g (mulLast a z) =
      mulLast (n := (Y.unop.shape 0).len) a ((markedBar M).map g z) :=
  barMap_mulLast (g.unop 0) a z

variable {N : Type} [Monoid N] [PartialOrder N] [MulLeftMono N] [MulRightMono N]
  (φ : M →* N) (hφ : Monotone φ)

/-- The bar constructions of a monotone homomorphism. -/
def barHom : orderedBarFunctor M ⟶ orderedBarFunctor N where
  app X := PartOrd.ofHom ⟨fun z i => φ (z i), fun _ _ h i => hφ (h i)⟩
  naturality X Y g := by
    ext z
    funext i
    change φ (MonoidBar.segProd z _ _) = MonoidBar.segProd (fun i => φ (z i)) _ _
    unfold MonoidBar.segProd
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp_apply]
    split <;> simp_all

/-- The monoidal functor of a monotone homomorphism. -/
def homMap : Total M ⟶ Total N :=
  nerveMap (OrderedElements.mapFunctor (barHom φ hφ))

/-- It lies over the base. -/
theorem homMap_proj : homMap φ hφ ≫ orderedBarProj N = orderedBarProj M := rfl

/-- It is a monoidal functor. -/
theorem isMonoidalFunctor_homMap :
    IsMonoidalFunctor (orderedBarProj M) (orderedBarProj N) (homMap φ hφ) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf := (OrderedElements.isCoCartesianEdge_iff _ f).1 he
  refine (congrArg (IsCoCartesianEdge (orderedBarProj N)) (nerveMap_app_mk₁ _ f)).mpr ?_
  refine (OrderedElements.isCoCartesianEdge_iff _ _).2 ?_
  exact (congrArg (fun ψ => ψ x.val) ((barHom φ hφ).naturality f.1)).symm.trans
    (congrArg ((barHom φ hφ).app y.base) hf)

/-- Pairs of a family and a kernel. -/
abbrev Pairs (M N : Type) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]
    [PartialOrder N] : Type := OrderedElements (markedBar M) × N

/-- The image of a family with the marked element multiplied by the kernel. -/
def kernelFunctor : Pairs M N ⥤ OrderedElements (markedBar N) :=
  OrderedElements.lift (markedBar N) (CategoryTheory.Prod.fst _ _ ⋙ OrderedElements.π _)
    (fun x => mulLast (n := (x.1.base.unop.shape 0).len) x.2 fun i => φ (x.1.val i))
    (fun {x y} g => by
      refine (map_mulLast g.1.1 x.2 _).le.trans (mulLast_le (leOfHom g.2) ?_)
      refine le_of_eq_of_le
        (congrArg (fun ψ => ψ x.1.val) ((barHom φ hφ).naturality
          (DeltaN.addMarked.op.map g.1.1))).symm ?_
      exact fun i => hφ (g.1.2 i))

/-- The edges of the families commute with the homomorphism. -/
theorem familiesArrow_homMap :
    familiesArrow M ≫ (ihom (Δ[1] : SSet.{0})).map (homMap φ hφ) =
      nerveMap (OrderedElements.mapFunctor
        (Functor.whiskerLeft DeltaN.addMarked.op (barHom φ hφ))) ≫ familiesArrow N := by
  refine coCartesianArrows_ext (F := orderedBarFunctor N) _ _ (fun y => ?_)
    (fun y => isCoCartesianEdge_familiesArrow N _) ?_ fun y => ?_
  · rw [NatTrans.comp_app_apply, ihomEdge_map_app]
    exact (isMonoidalFunctor_homMap φ hφ).2 _ (isCoCartesianEdge_familiesArrow M y)
  · rw [Category.assoc, Category.assoc, ← Functor.map_comp]
    have hbase : nerveMap (OrderedElements.mapFunctor
        (Functor.whiskerLeft DeltaN.addMarked.op (barHom φ hφ))) ≫ familiesBase N =
          familiesBase M := nerveMap_mapFunctor_π _
    refine ((congrArg (fun a => familiesArrow M ≫ (ihom (Δ[1] : SSet.{0})).map a)
      (homMap_proj φ hφ)).trans (familiesArrow_map M)).trans (Eq.trans ?_
        (congrArg (nerveMap _ ≫ ·) (familiesArrow_map N)).symm)
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ NDelta.markedArrow.{0}) hbase)).symm
  · have h : (familiesArrow M ≫ (ihom (Δ[1] : SSet.{0})).map (homMap φ hφ)) ≫ arrowEnd _ 0 =
        (nerveMap (OrderedElements.mapFunctor
          (Functor.whiskerLeft DeltaN.addMarked.op (barHom φ hφ))) ≫ familiesArrow N) ≫
            arrowEnd _ 0 := by
      rw [Category.assoc, map_arrowEnd, ← Category.assoc, familiesArrow_arrowEnd_zero,
        Category.assoc, familiesArrow_arrowEnd_zero]
      rfl
    exact congrArg (fun ψ : families M ⟶ Total N => ψ.app (op ⦋0⦌) y) h

end FurtherTheory.IntegralTransform.Ordered
