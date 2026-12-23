import Canon.Lemmas.InfinityCat.KanExtension.BelowMap
import Canon.Lemmas.InfinityCat.KanExtension.Iterated
import Canon.Lemmas.InfinityCat.KanExtension.RightUnique
import Canon.Lemmas.InfinityCat.KanExtension.SplitLegs
import Canon.Lemmas.InfinityCat.NerveBijective
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Right Kan extensions along legs in a wide subcategory

Let `W` be a wide subcategory of `Q` and `P` a class of objects such that every arrow to an object
of `P` factors universally through an arrow of `W` to one of `P`, as every arrow of the opposite of
`Δ` factors into an inert and an active one.  Let `p` be a coCartesian fibration whose fibres are
split by finitely many arrows of `W`, to the cells, and let the cells lie in `P`.  Then maps over
the base that send these arrows to coCartesian edges extend from the chains in `P`, in families:
their values at other objects are limits of those at objects of `P`, and these are given by the
arrows of `W`, hence by the cells (Lurie, *Higher topos theory*, Propositions 4.3.2.8 and 4.3.2.15).

## Main definitions and results

* `InfinityCat.Reflective.exists_isColimitOver_extension_of_embedding`
* `InfinityCat.KanExtension.HasPieces`
* `InfinityCat.KanExtension.HasPieces.isStablyExtendable`
-/

universe u

open CategoryTheory Simplicial SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Reflective InfinityCat.NerveCone InfinityCat.JoinChains

noncomputable section

namespace InfinityCat.Reflective

variable {K K' : Type u} [Category.{0} K] [Category.{0} K'] (S : K' ⥤ K) [S.Full] [S.Faithful]

/-- The cone on a category isomorphic to another. -/
theorem isIso_nerveMap_mapPair (h : Function.Bijective S.obj) :
    IsIso (nerveMap (Join.mapPair S (𝟭 (Fin 1)))) :=
  isIso_nerveMap_of_bijective _
    ⟨JoinChains.mapPair_obj_injective _ _ h.1 fun _ _ h => h, by
      rintro (a | a)
      · obtain ⟨b, rfl⟩ := h.2 a
        exact ⟨.left b, rfl⟩
      · exact ⟨.right a, rfl⟩⟩
    fun _ _ => ⟨Functor.map_injective _, Functor.map_surjective _⟩

variable {S} {X T : SSet.{u}} {p : X ⟶ T} [InnerFibration p]

/-- **A colimit cone extends along an embedding with reflective image**, over any given image in
the base and any given diagram. -/
theorem exists_isColimitOver_extension_of_embedding (hinj : Function.Injective S.obj)
    (hS : HasReflections (inImage S)) (F' : nerve (Join K' (Fin 1)) ⟶ X) (D : nerve K ⟶ X)
    (w : nerve (Join K (Fin 1)) ⟶ T) (hF' : F' ≫ p = nerveMap (Join.mapPair S (𝟭 (Fin 1))) ≫ w)
    (hD : D ≫ p = nerveMap (Join.inclLeft K (Fin 1)) ≫ w)
    (hagree : nerveMap S ≫ D = nerveMap (Join.inclLeft K' (Fin 1)) ≫ F')
    (hcol : IsColimitOver p F') :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.mapPair S (𝟭 (Fin 1))) ≫ F = F' ∧
      nerveMap (Join.inclLeft K (Fin 1)) ≫ F = D ∧ F ≫ p = w ∧ IsColimitOver p F := by
  let e := (inImage S).lift S fun b => ⟨b, rfl⟩
  have he : Function.Bijective e.obj := lift_inImage_bijective S hinj
  have hj := isIso_nerveMap_mapPair e he
  have h0 : IsIso (nerveMap e) := isIso_nerveMap_of_bijective _ he fun _ _ =>
    ⟨Functor.map_injective _, Functor.map_surjective _⟩
  have hS' : nerveMap (Join.mapPair e (𝟭 (Fin 1))) ≫ nerveMap (inclFull (inImage S) 0) =
      nerveMap (Join.mapPair S (𝟭 (Fin 1))) :=
    congrArg (fun Φ => nerveMap Φ) (mapPair_lift_comp_inclFull S)
  let G := inv (nerveMap (Join.mapPair e (𝟭 (Fin 1)))) ≫ F'
  have hG : nerveMap (Join.mapPair e (𝟭 (Fin 1))) ≫ G = F' := IsIso.hom_inv_id_assoc _ _
  obtain ⟨F, hFG, hFD, hFw, hF⟩ := exists_isColimitOver_extension hS G D w
    ((cancel_epi (nerveMap (Join.mapPair e (𝟭 (Fin 1))))).1 (by
      rw [reassoc_of% hG, reassoc_of% hS', hF'])) hD
    ((cancel_epi (nerveMap e)).1 (hagree.trans (by rw [← hG]; rfl)))
    ((NerveCone.isColimitOver_comp_iff.{0, u} e he).1 (by rwa [hG]))
  exact ⟨F, by rw [← hS', Category.assoc, hFG, hG], hFD, hFw, hF⟩

end InfinityCat.Reflective

namespace InfinityCat.KanExtension

variable {Q : Type u} [Category.{0} Q]

/-- Every arrow to an object of the class `P` factors through an arrow of `W` to an object of `P`,
universally: the arrows of `W` are epimorphisms and cancel on the left, and every arrow of `W` that
the given arrow factors through is further from it. -/
structure HasPieces (W : MorphismProperty Q) (P : Q → Prop) : Prop where
  /-- The arrows of `W` are epimorphisms. -/
  epi {b y : Q} {f : b ⟶ y} (hf : W f) : Epi f
  /-- The arrows of `W` cancel on the left. -/
  of_comp {a b c : Q} {f : a ⟶ b} {g : b ⟶ c} (hf : W f) (hfg : W (f ≫ g)) : W g
  /-- The factorisation. -/
  exists_factor {b y : Q} (f : b ⟶ y) (hy : P y) : ∃ z, P z ∧ ∃ (u : b ⟶ z) (k : z ⟶ y), W u ∧
    u ≫ k = f ∧ ∀ {z' : Q} (u' : b ⟶ z') (k' : z' ⟶ y), W u' → u' ≫ k' = f →
      ∃ h : z' ⟶ z, u' ≫ h = u

variable {W : MorphismProperty Q} [W.IsMultiplicative] {P Y : Q → Prop}

instance : (wideSubcategoryInclusion W).op.Faithful where
  map_injective h := Quiver.Hom.unop_inj (WideSubcategory.hom_ext _ (congrArg Quiver.Hom.unop h))

variable (W P) in
/-- The objects of the class `P` under `b` through arrows of `W`, among all those under `b`. -/
def belowWide (b : WideSubcategory W) :
    Below (opClass fun a : WideSubcategory W => P a.obj) (op b) ⥤ Below (opClass P) (op b.obj) :=
  belowMap (P := opClass P) (P' := opClass fun a : WideSubcategory W => P a.obj)
    (wideSubcategoryInclusion W).op (op b) fun _ h _ => h

instance (b : WideSubcategory W) : (belowWide W P b).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    ((wideSubcategoryInclusion W).op.map_injective (congrArg (fun φ => φ.left.hom) h)))

variable (W P) in
/-- Objects under `b` are told apart in the larger category. -/
theorem belowWide_injective (b : WideSubcategory W) :
    Function.Injective (belowWide W P b).obj :=
  belowMap_obj_injective _ _ _ fun a a' h => by
    exact Opposite.unop_injective (WideSubcategory.ext (congrArg Opposite.unop h))

namespace HasPieces

variable (hW : HasPieces W P) (b : WideSubcategory W)

include hW

/-- All arrows between the objects under `b` through arrows of `W` lie in `W`. -/
theorem full : (belowWide W P b).Full where
  map_surjective {a a'} f := by
    have hf : a'.hom.unop.hom ≫ f.left.hom.unop = a.hom.unop.hom :=
      congrArg Quiver.Hom.unop (CostructuredArrow.w f)
    have h : W f.left.hom.unop :=
      hW.of_comp a'.hom.unop.property ((congrArg (W ·) hf).mpr a.hom.unop.property)
    refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk (Quiver.Hom.op ⟨f.left.hom.unop, h⟩))
      (Quiver.Hom.unop_inj (WideSubcategory.hom_ext _ hf)), rfl⟩

/-- The objects under `b` through arrows of `W` are a reflective part of those under `b`. -/
theorem hasReflections : HasReflections (inImage (belowWide W P b)) := by
  intro e he
  obtain ⟨z, hz, u, k, hu, huk, huniv⟩ := hW.exists_factor e.hom.unop e.left.property
  let z' : Below (opClass fun a : WideSubcategory W => P a.obj) (op b) :=
    CostructuredArrow.mk (Y := (⟨op ⟨z⟩, hz⟩ : ObjectProperty.FullSubcategory
      (opClass fun a : WideSubcategory W => P a.obj))) (show (op ⟨z⟩ : (WideSubcategory W)ᵒᵖ) ⟶ op b
        from Quiver.Hom.op ⟨u, hu⟩)
  refine ⟨(belowWide W P b).obj z', CostructuredArrow.homMk (ObjectProperty.homMk k.op)
    (Quiver.Hom.unop_inj huk), ⟨z', rfl⟩, ?_⟩
  rintro _ ⟨a, rfl⟩ g
  have hg : a.hom.unop.hom ≫ g.left.hom.unop = e.hom.unop :=
    congrArg Quiver.Hom.unop (CostructuredArrow.w g)
  obtain ⟨h, hh⟩ := huniv a.hom.unop.hom g.left.hom.unop a.hom.unop.property hg
  have := hW.epi a.hom.unop.property
  refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk h.op) (Quiver.Hom.unop_inj hh), ?_, ?_⟩
  · refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj ?_))
    refine (cancel_epi a.hom.unop.hom).1 ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) hh).trans (huk.trans hg.symm))
  · intro m hm
    refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj ?_))
    refine (cancel_epi a.hom.unop.hom).1 ?_
    exact (congrArg Quiver.Hom.unop (CostructuredArrow.w m)).trans hh.symm

end HasPieces

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} (hp : IsCoCartesianFibration p)
  {v : nerve Q ⟶ S} (hW : HasPieces W P) (hYP : ∀ a, Y a → P a) {I : WideSubcategory W → Type}
  {c : ∀ b, I b → WideSubcategory W} {a : ∀ b i, b ⟶ c b i}
  (ha : ∀ b, AreLegs (fun e : WideSubcategory W => Y e.obj) (a b))
  (hs : ∀ b, SplitFibre p (nerveMap (wideSubcategoryInclusion W) ≫ v) (a b))

/-- The cone of the objects of a class under an object, on nerves. -/
theorem nerveMap_outsideCone_comp {D : Type u} [Category.{0} D] (R : D → Prop) (b : Dᵒᵖ)
    {Z : SSet.{u}} (H : nerve Dᵒᵖ ⟶ Z) : nerveMap (outsideCone (opClass R) b) ≫ H =
      nerveMap (cone (opClass R) (ComposableArrows.mk₀ b)) ≫ H :=
  congrArg (fun Φ => nerveMap Φ ≫ H) (outsideCone_eq_cone b)

/-- A cone read backwards on the objects under `b` through arrows of `W`. -/
theorem nerveMap_belowWide_comp (b : WideSubcategory W) {Z : SSet.{u}} (G : nerve Q ⟶ Z) :
    nerveMap (Join.mapPair (belowWide W P b) (𝟭 (Fin 1))) ≫
        nerveMap (outsideCone (opClass P) (op b.obj)) ≫ dual (𝟭 Qᵒᵖ) G =
      nerveMap (outsideCone (opClass fun e : WideSubcategory W => P e.obj) (op b)) ≫
        dual (𝟭 (WideSubcategory W)ᵒᵖ) (nerveMap (wideSubcategoryInclusion W) ≫ G) := by
  refine (congrArg (nerveMap (Join.mapPair (belowWide W P b) (𝟭 (Fin 1))) ≫ ·)
    (nerveMap_outsideCone_comp P _ _)).trans (Eq.trans ?_ (nerveMap_outsideCone_comp _ _ _).symm)
  exact nerveMap_belowMap_comp_cone (P := opClass P)
    (P' := opClass fun a : WideSubcategory W => P a.obj) (wideSubcategoryInclusion W).op (op b) _ _

include hp ha hs in
/-- The cone on the cells under `b`. -/
theorem isColimitOver_cells {G : nerve Q ⟶ X} (hGv : G ≫ p = v)
    (hG : ∀ b i, IsCoCartesianEdge p (G.app (op ⦋1⦌) (ComposableArrows.mk₁ (a b i).hom)))
    (b : (WideSubcategory W)ᵒᵖ) :
    NerveCone.IsColimitOver (opFunctor.map p)
      (nerveMap (cone (opClass fun e : WideSubcategory W => Y e.obj) (ComposableArrows.mk₀ b)) ≫
        dual (𝟭 (WideSubcategory W)ᵒᵖ) (nerveMap (wideSubcategoryInclusion W) ≫ G)) := by
  refine (congrArg (IsColimitOver (opFunctor.map p)) (nerveMap_outsideCone_comp _ b _)).mp ?_
  refine AreLegs.isColimitOver hp (ha b.unop) (hs _) _ ?_ fun i => ?_
  · rw [Category.assoc, dual_comp_opFunctor_map, Category.assoc, hGv]
  · refine (congrArg (fun z => IsCoCartesianEdge p (opObjEquiv z))
      (app_outsideCone_edge _ b ((ha b.unop).below i))).mpr ?_
    exact (congrArg (fun z => IsCoCartesianEdge p (G.app (op ⦋1⦌) z))
      (nerveMap_app_mk₁ _ _)).mpr (hG b.unop i)

include hp hW hYP ha hs in
/-- The cone on the objects of `P` under `b`. -/
theorem HasPieces.isColimitOver {G : nerve Q ⟶ X} (hGv : G ≫ p = v)
    (hG : ∀ b i, IsCoCartesianEdge p (G.app (op ⦋1⦌) (ComposableArrows.mk₁ (a b i).hom)))
    (b : WideSubcategory W) :
    NerveCone.IsColimitOver (opFunctor.map p)
      (nerveMap (outsideCone (opClass P) (op b.obj)) ≫ dual (𝟭 Qᵒᵖ) G) := by
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := p)
  have : Quasicategory S.op := JoyalHorn.quasicategory_op
  have := hW.full b
  refine isColimitOver_of_comp_embedding (belowWide_injective W P b) (hW.hasReflections b) ?_
  refine (congrArg (IsColimitOver (opFunctor.map p))
    ((nerveMap_belowWide_comp (P := P) b G).trans (nerveMap_outsideCone_comp _ _ _))).mpr ?_
  exact (isColimitOver_cone_iff (Y := opClass fun e : WideSubcategory W => Y e.obj)
    (P := opClass fun e : WideSubcategory W => P e.obj) (fun e => hYP _) _
    (fun w _ _ => isColimitOver_cells hp ha hs hGv hG w) _).1
      (isColimitOver_cells hp ha hs hGv hG _)

variable {g : (chainsIn (opClass P) : SSet.{u}) ⟶ X}

/-- The cone of the cells under an object of `P` over `b`, in the cone over `b`. -/
theorem nerveMap_belowOverBelow_comp (b : WideSubcategory W)
    (w : Below (opClass fun e : WideSubcategory W => P e.obj) (op b)) {Z : SSet.{u}}
    (G : nerve Q ⟶ Z) :
    nerveMap (Join.mapPair (belowOverBelow (opClass fun e : WideSubcategory W => Y e.obj) w)
        (𝟭 (Fin 1))) ≫
        nerveMap (outsideCone (opClass fun e : WideSubcategory W => Y e.obj) w.left.obj) ≫
          dual (𝟭 (WideSubcategory W)ᵒᵖ) (nerveMap (wideSubcategoryInclusion W) ≫ G) =
      nerveMap (cone (fun x : Below (opClass fun e : WideSubcategory W => P e.obj) (op b) =>
          Y x.left.obj.unop.obj) (ComposableArrows.mk₀ w)) ≫ nerveMap (belowWide W P b) ≫
        nerveMap (Join.inclLeft (Below (opClass P) (op b.obj)) (Fin 1) ⋙
          outsideCone (opClass P) (op b.obj)) ≫ dual (𝟭 Qᵒᵖ) G := by
  refine (congrArg (nerveMap (Join.mapPair (belowOverBelow _ w) (𝟭 (Fin 1))) ≫ ·)
    (nerveMap_outsideCone_comp (fun e : WideSubcategory W => Y e.obj) _ _)).trans ?_
  exact congrArg (fun Φ => nerveMap Φ ≫
    dual (𝟭 (WideSubcategory W)ᵒᵖ) (nerveMap (wideSubcategoryInclusion W) ≫ G))
      (mapPair_belowOverBelow_comp_cone (opClass fun e : WideSubcategory W => Y e.obj) w)

include hp ha hs hYP in
/-- The given map has limit cones on the cells under the objects of `P`. -/
theorem isColimitOver_given (hg : g ≫ p = (chainsIn (opClass P)).ι ≫ v)
    (hgM : ∀ e : (chainsIn (opClass P) : SSet.{u}) _⦋1⦌,
      (∃ b i, e.1 = ComposableArrows.mk₁ (a b i).hom) → IsCoCartesianEdge p (g.app _ e))
    (b : WideSubcategory W)
    (w : Below (opClass fun e : WideSubcategory W => P e.obj) (op b)) :
    NerveCone.IsColimitOver (opFunctor.map p)
      (nerveMap (cone (fun x : Below (opClass fun e : WideSubcategory W => P e.obj) (op b) =>
          Y x.left.obj.unop.obj) (ComposableArrows.mk₀ w)) ≫ nerveMap (belowWide W P b) ≫
        belowGiven (op b.obj) g) := by
  let j := belowOverBelow (opClass fun e : WideSubcategory W => Y e.obj) w
  have hj : Function.Bijective j.obj := belowOverBelow_bijective _ w fun e h => hYP _ h
  have := isIso_nerveMap_mapPair j hj
  let C := nerveMap (cone (fun x : Below (opClass fun e : WideSubcategory W => P e.obj) (op b) =>
      Y x.left.obj.unop.obj) (ComposableArrows.mk₀ w)) ≫ nerveMap (belowWide W P b) ≫
    belowGiven (op b.obj) g
  let F := inv (nerveMap (Join.mapPair j (𝟭 (Fin 1)))) ≫ C
  have hF : nerveMap (Join.mapPair j (𝟭 (Fin 1))) ≫ F = C := IsIso.hom_inv_id_assoc _ _
  have hw : P w.left.obj.unop.obj := w.left.property
  refine (congrArg (IsColimitOver (opFunctor.map p)) hF).mp
    ((NerveCone.isColimitOver_comp_iff.{0, u} j hj).2
      (AreLegs.isColimitOver hp (ha w.left.obj.unop) (hs _) F ?_ fun i => ?_))
  · refine (cancel_epi (nerveMap (Join.mapPair j (𝟭 (Fin 1))))).1 ?_
    refine Eq.trans ?_ (nerveMap_belowOverBelow_comp b w v).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ opFunctor.map p) hF).trans ?_)
    exact congrArg (fun z => nerveMap (cone (fun x : Below (opClass fun e : WideSubcategory W =>
      P e.obj) (op b) => Y x.left.obj.unop.obj) (ComposableArrows.mk₀ w)) ≫
        nerveMap (belowWide W P b) ≫ z) (belowGiven_comp (op b.obj) hg)
  · let m := (ha w.left.obj.unop).mem i
    let d : Below (opClass fun e : WideSubcategory W => P e.obj) (op b) :=
      CostructuredArrow.mk (Y := (⟨op (c _ i), hYP _ m⟩ : ObjectProperty.FullSubcategory
        (opClass fun e : WideSubcategory W => P e.obj))) ((a _ i).op ≫ w.hom)
    let x : Below (fun x : Below (opClass fun e : WideSubcategory W => P e.obj) (op b) =>
        Y x.left.obj.unop.obj) w :=
      CostructuredArrow.mk (Y := (⟨d, m⟩ : ObjectProperty.FullSubcategory
        fun x : Below (opClass fun e : WideSubcategory W => P e.obj) (op b) =>
          Y x.left.obj.unop.obj))
        (CostructuredArrow.homMk (ObjectProperty.homMk (a _ i).op) rfl : d ⟶ w)
    have hx : j.obj x = (ha w.left.obj.unop).below i := rfl
    have hFx : F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge (j.obj x) (0 : Fin 1))) =
        C.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge x (0 : Fin 1))) := by
      rw [← hF]
      refine congrArg (F.app (op ⦋1⦌)) ?_
      exact (nerveMap_app_mk₁ (Join.mapPair j (𝟭 (Fin 1))) (Join.edge x (0 : Fin 1))).symm
    rw [hx] at hFx
    refine (congrArg (fun z => IsCoCartesianEdge p (opObjEquiv z)) hFx).mpr ?_
    have he : (ComposableArrows.mk₁ (a w.left.obj.unop i).hom : (nerve Q) _⦋1⦌) ∈
        (chainsIn (opClass P)).obj (op ⦋1⦌) :=
      Fin.forall_fin_two.2 ⟨hw, hYP _ m⟩
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (hgM ⟨_, he⟩ ⟨_, i, rfl⟩)
    refine congrArg (g.app (op ⦋1⦌)) (Subtype.ext (ComposableArrows.ext₁ rfl rfl ?_))
    change (a w.left.obj.unop i).hom = 𝟙 _ ≫ (𝟙 _ ≫ (a w.left.obj.unop i).hom) ≫ 𝟙 _
    simp

include hp hW ha hs hYP in
/-- The given map has a limit cone at `b` whose legs at the cells are coCartesian. -/
theorem HasPieces.exists_cone (hg : g ≫ p = (chainsIn (opClass P)).ι ≫ v)
    (hgM : ∀ e : (chainsIn (opClass P) : SSet.{u}) _⦋1⦌,
      (∃ b i, e.1 = ComposableArrows.mk₁ (a b i).hom) → IsCoCartesianEdge p (g.app _ e))
    (b : WideSubcategory W) :
    ∃ F : nerve (Join (Below (opClass P) (op b.obj)) (Fin 1)) ⟶ X.op,
      nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = belowGiven (op b.obj) g ∧
        F ≫ opFunctor.map p =
          nerveMap (outsideCone (opClass P) (op b.obj)) ≫ dual (𝟭 Qᵒᵖ) v ∧
        NerveCone.IsColimitOver (opFunctor.map p) F ∧ ∀ G : nerve Q ⟶ X,
          nerveMap (outsideCone (opClass P) (op b.obj)) ≫ dual (𝟭 Qᵒᵖ) G = F →
            ∀ i, IsCoCartesianEdge p (G.app (op ⦋1⦌) (ComposableArrows.mk₁ (a b i).hom)) := by
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := p)
  have := hW.full b
  let YE : (WideSubcategory W)ᵒᵖ → Prop := opClass fun e : WideSubcategory W => Y e.obj
  let PE : (WideSubcategory W)ᵒᵖ → Prop := opClass fun e : WideSubcategory W => P e.obj
  let Z : Below PE (op b) → Prop := fun x => YE x.left.obj
  let k : Below YE (op b) ⥤ ObjectProperty.FullSubcategory Z :=
    belowPart (Y := YE) (P := PE) (fun e h => hYP _ h) (op b)
  have hk : Function.Bijective k.obj := belowPart_bijective _ _
  have : k.Full := inferInstanceAs (belowPart _ _).Full
  have : k.Faithful := inferInstanceAs (belowPart _ _).Faithful
  have := isIso_nerveMap_mapPair k hk
  let D₁ := nerveMap (belowWide W P b) ≫ belowGiven (op b.obj) g
  let w := nerveMap (Join.mapPair (belowWide W P b) (𝟭 (Fin 1))) ≫
    nerveMap (outsideCone (opClass P) (op b.obj)) ≫ dual (𝟭 Qᵒᵖ) v
  have hD₁ : D₁ ≫ opFunctor.map p = nerveMap (Join.inclLeft _ (Fin 1)) ≫ w := by
    rw [Category.assoc, belowGiven_comp _ hg]
    rfl
  have hw : w = nerveMap (outsideCone PE (op b)) ≫ dual (𝟭 (WideSubcategory W)ᵒᵖ)
      (nerveMap (wideSubcategoryInclusion W) ≫ v) := nerveMap_belowWide_comp b v
  have hb : nerveMap (Join.mapPair k (𝟭 (Fin 1))) ≫ nerveMap (part 0 Z) ≫ w =
      coneBase (fun e : WideSubcategory W => Y e.obj) b
        (nerveMap (wideSubcategoryInclusion W) ≫ v) := by
    have e : Join.mapPair k (𝟭 (Fin 1)) ⋙ part 0 Z ⋙ outsideCone PE (op b) =
        outsideCone YE (op b) := by
      refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' φ ↦ ?_
      · cases z <;> rfl
      · cases φ <;> rfl
    rw [hw]
    exact congrArg (fun Φ => nerveMap Φ ≫ dual (𝟭 (WideSubcategory W)ᵒᵖ)
      (nerveMap (wideSubcategoryInclusion W) ≫ v)) e
  obtain ⟨F₂, hF₂D, hF₂p, hF₂l⟩ := AreLegs.exists_cone hp (ha b) (hs b)
    (nerveMap k ≫ nerveMap (ObjectProperty.ι Z) ≫ D₁) (by
      rw [Category.assoc, Category.assoc, hD₁, ← hb]
      rfl)
  have hF₂ := AreLegs.isColimitOver hp (ha b) (hs b) F₂ hF₂p hF₂l
  let F₀ := inv (nerveMap (Join.mapPair k (𝟭 (Fin 1)))) ≫ F₂
  have hF₀ : nerveMap (Join.mapPair k (𝟭 (Fin 1))) ≫ F₀ = F₂ := IsIso.hom_inv_id_assoc _ _
  have h0 : IsIso (nerveMap k) := isIso_nerveMap_of_bijective _ hk fun _ _ =>
    ⟨Functor.map_injective _, Functor.map_surjective _⟩
  obtain ⟨F₁, hF₁D, hF₁₀, hF₁w, hF₁⟩ := InfinityCat.KanExtension.exists_cone_extension (P := Z)
    (q := opFunctor.map p) D₁ F₀ w
    ((cancel_epi (nerveMap k)).1 (by rw [← hF₂D, ← hF₀]; rfl)) hD₁
    ((cancel_epi (nerveMap (Join.mapPair k (𝟭 (Fin 1))))).1
      (by rw [hb, ← hF₂p, ← hF₀]; rfl))
    (fun x _ => isColimitOver_given hp hYP ha hs hg hgM b x)
  obtain ⟨F, hFF₁, hFD, hFp, hF⟩ := exists_isColimitOver_extension_of_embedding
    (p := opFunctor.map p) (belowWide_injective W P b) (hW.hasReflections b) F₁
    (belowGiven (op b.obj) g) (nerveMap (outsideCone (opClass P) (op b.obj)) ≫ dual (𝟭 Qᵒᵖ) v)
    hF₁w (belowGiven_comp _ hg) hF₁D.symm
    (hF₁ ((NerveCone.isColimitOver_comp_iff.{0, u} k hk).1 (by rwa [hF₀])))
  refine ⟨F, hFD, hFp, hF, fun G hG i => ?_⟩
  have hF₂F : nerveMap (Join.mapPair k (𝟭 (Fin 1)) ⋙ part 0 Z ⋙
      Join.mapPair (belowWide W P b) (𝟭 (Fin 1))) ≫ F = F₂ := by
    rw [← hF₀, ← hF₁₀, ← hFF₁]
    rfl
  have hl := hF₂l i
  rw [← hF₂F, ← hG] at hl
  refine (congrArg (fun z => IsCoCartesianEdge p (opObjEquiv z)) ?_).mp hl
  refine Eq.trans (congrArg ((nerveMap (outsideCone (opClass P) (op b.obj)) ≫
    dual (𝟭 Qᵒᵖ) G).app (op ⦋1⦌)) (nerveMap_app_mk₁ _ _)) ?_
  exact app_outsideCone_edge G (op b.obj) ((belowWide W P b).obj (k.obj ((ha b).below i)).obj)

include hp hW ha hs hYP in
/-- **Right Kan extensions from a class of objects with pieces.**  Marked maps extend stably from
the chains in the class, the legs to the cells being marked. -/
theorem HasPieces.isStablyExtendable :
    IsStablyExtendable p (chainsIn (opClass P))
      {e | ∃ b i, e = ComposableArrows.mk₁ (a b i).hom} v := by
  intro T T' f hf hfM
  have := hp.1
  let C := chainsIn (opClass P)
  let M : Set ((nerve Q) _⦋1⦌) := {e | ∃ b i, e = ComposableArrows.mk₁ (a b i).hom}
  have hdeg : ∀ (t : T _⦋0⦌) (h : ⦋1⦌ ⟶ ⦋0⦌), T.map h.op t = T.σ 0 t := fun t h =>
    congrArg (fun h : ⦋1⦌ ⟶ ⦋0⦌ => T.map h.op t) (Subsingleton.elim _ _)
  let Good : Set (nerve Q ⟶ X) := {G | ∀ e ∈ M, IsCoCartesianEdge p (G.app (op ⦋1⦌) e)}
  let Given : Set ((C : SSet.{u}) ⟶ X) :=
    {g | ∀ e : (C : SSet.{u}) _⦋1⦌, e.1 ∈ M → IsCoCartesianEdge p (g.app (op ⦋1⦌) e)}
  have hlim : ∀ G ∈ Good, G ≫ p = v → ∀ b : Qᵒᵖ, ¬ opClass P b →
      NerveCone.IsColimitOver (opFunctor.map p)
        (nerveMap (outsideCone (opClass P) b) ≫ dual (𝟭 Qᵒᵖ) G) := fun G hG hGv b _ =>
    hW.isColimitOver hp hYP ha hs hGv (fun b i => hG _ ⟨b, i, rfl⟩) ⟨b.unop⟩
  have hex : ∀ g : (C : SSet.{u}) ⟶ X, g ≫ p = C.ι ≫ v → g ∈ Given →
      ∃ G, C.ι ≫ G = g ∧ G ≫ p = v ∧ G ∈ Good := fun g hg hgM => by
    have h := fun (b : Qᵒᵖ) => hW.exists_cone hp hYP ha hs hg hgM ⟨b.unop⟩
    choose F hFD hFp hF hFl using h
    obtain ⟨G, hGg, hGv, hGF⟩ := exists_chainsIn_extension g v hg (fun b _ => F b)
      (fun b _ => hFp b) (fun b _ => hF b) fun b _ => hFD b
    refine ⟨G, hGg, hGv, ?_⟩
    rintro _ ⟨b, i, rfl⟩
    by_cases hb : P b.obj
    · have he : (ComposableArrows.mk₁ (a b i).hom : (nerve Q) _⦋1⦌) ∈ C.obj (op ⦋1⦌) :=
        Fin.forall_fin_two.2 ⟨hb, hYP _ ((ha b).mem i)⟩
      exact (congrArg (fun φ => IsCoCartesianEdge p (φ.app (op ⦋1⦌) ⟨_, he⟩)) hGg).mpr
        (hgM ⟨_, he⟩ ⟨b, i, rfl⟩)
    · exact hFl (op b.obj) G (hGF (op b.obj) hb) i
  have hg : (Subcomplex.unionProd.ι₂ C T' ≫ f) ≫ p = fst _ _ ≫ C.ι ≫ v := by
    rw [Category.assoc, hf]
    rfl
  have hG₀ : C.ι ▷ _ ≫ Subcomplex.unionProd.ι₁ C T' ≫ f =
      (C : SSet.{u}) ◁ T'.ι ≫ Subcomplex.unionProd.ι₂ C T' ≫ f := rfl
  have hG₀q : (Subcomplex.unionProd.ι₁ C T' ≫ f) ≫ p = fst _ _ ≫ v := by
    rw [Category.assoc, hf]
    rfl
  have hG₀g : ∀ t : (T' : SSet.{u}) _⦋0⦌,
      lift (𝟙 _) (const t) ≫ Subcomplex.unionProd.ι₁ C T' ≫ f ∈ Good := fun t e he =>
    hfM _ (Or.inl ⟨he, t.1, hdeg _ _⟩)
  have hgiven : ∀ t : T _⦋0⦌,
      lift (𝟙 _) (const t) ≫ Subcomplex.unionProd.ι₂ C T' ≫ f ∈ Given := fun t e he =>
    hfM _ (Or.inl ⟨he, t, hdeg _ _⟩)
  obtain ⟨G, hGg, hGp, hGm, hGG⟩ := exists_family_extension_of_mono Given hlim hex T'.ι
    (Subcomplex.unionProd.ι₂ C T' ≫ f) hg hgiven
    (Subcomplex.unionProd.ι₁ C T' ≫ f) hG₀ hG₀q hG₀g
  refine ⟨G, (Subcomplex.unionProd.isPushout C T').hom_ext hGG hGg, hGp, ?_⟩
  rintro ⟨e, t⟩ (⟨he, t, rfl⟩ | ⟨h, -⟩)
  · exact (congrArg (fun s => IsCoCartesianEdge p (G.app (op ⦋1⦌) (e, s))) (hdeg t _)).mp
      (hGm t e he)
  · exact absurd h (Set.notMem_empty _)

end InfinityCat.KanExtension
