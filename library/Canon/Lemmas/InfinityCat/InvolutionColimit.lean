import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.FunctorEvaluation
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.MonoidAction
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign

/-!
# Objects on which an involution acts by minus one are closed under colimits

Let a monoid act on a cocomplete stable quasicategory in which twice an identity is invertible.
A natural involution that is minus one at the vertices of a diagram is minus one on the diagram,
and so on its colimit.

## Main results

* `InfinityCat.additive_hoFunctor_map`: maps preserving colimits are additive on homotopy
  categories, for any preadditive structures.
* `InfinityCat.eq_neg_id_of_detects_isIso`: an involution that detecting additive functors take
  to minus one is minus one.
* `InfinityCat.MonoidAction.edgeHoClass_actEdge_eq_neg_of_isColimitCocone`: closure under
  colimits.
-/

universe w u v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SSet InfinityFoundations

noncomputable section

namespace InfinityCat

open MapEdge (cls mapVertex component)

/-- A map of stable quasicategories that preserves small colimits is additive on homotopy
categories, whatever their preadditive structures. -/
theorem additive_hoFunctor_map [UnivLE.{w, u}] {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    [Preadditive (hoFunctor.obj C)] [Preadditive (hoFunctor.obj D)] (hC : IsStableCategory C)
    (hD : IsStableCategory D) (hCc : SSet.IsCocomplete.{w} C) {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) : (hoFunctor.map F).toFunctor.Additive := by
  have hF' : ∀ S : Type u, Small.{w} S →
      InfinityCat.PreservesColimitsOfShape (DiscreteDiagram.sset S) F :=
    fun S hS => (preservesSmallColimits_iff F).1 hF _ fun _ => hS
  have : HasBinaryBiproducts (hoFunctor.obj C) := hasBinaryBiproducts_hoFunctor hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : HasZeroObject (hoFunctor.obj D) := hasZeroObject_hoFunctor hD.exists_zero
  have (J : Type w) : Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map F).toFunctor :=
    DiscreteDiagram.preservesCoproducts F hCc hF' J
  have : Limits.PreservesColimitsOfShape (Discrete WalkingPair) (hoFunctor.map F).toFunctor :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence
      (Equiv.ulift.{w} : ULift.{w} WalkingPair ≃ WalkingPair)) _
  have : Limits.PreservesColimitsOfShape (Discrete.{0} PEmpty) (hoFunctor.map F).toFunctor :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence
      (Equiv.ulift.{w} : ULift.{w} PEmpty.{1} ≃ PEmpty.{1})) _
  have : (hoFunctor.map F).toFunctor.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_initial_object
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (hoFunctor.map F).toFunctor
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- An involution is minus the identity as soon as additive functors that jointly detect
invertible endomorphisms take it there and make twice the identity invertible. -/
theorem eq_neg_id_of_detects_isIso {A : Type u₁} [Category.{v₁} A] [Preadditive A] {ι : Type*}
    {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)] (F : ∀ i, A ⥤ B i)
    [∀ i, (F i).Additive] {x : A} (hdet : ∀ f : x ⟶ x, (∀ i, IsIso ((F i).map f)) → IsIso f)
    (t : x ⟶ x) (ht : t ≫ t = 𝟙 x) (hF : ∀ i, (F i).map t = -𝟙 _)
    (h2 : ∀ i, IsIso (𝟙 ((F i).obj x) + 𝟙 ((F i).obj x))) : t = -𝟙 x := by
  have : IsIso (𝟙 x - t) := hdet _ fun i => by
    rw [(F i).map_sub, (F i).map_id, hF i, sub_neg_eq_add]
    exact h2 i
  have h : (𝟙 x + t) ≫ (𝟙 x - t) = 0 ≫ (𝟙 x - t) := by
    rw [Preadditive.add_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, ht, zero_comp]
    abel
  exact eq_neg_of_add_eq_zero_right ((cancel_mono _).1 h)

/-- An edge whose image has an isomorphism as class does too, read between equal objects. -/
theorem isIso_edgeHoClass_of_map {X C : SSet.{u}} (F : X ⟶ C) {a b : X _⦋0⦌} (k : Edge a b)
    {x y : C _⦋0⦌} (e : Edge x y) (h : F.app _ k.edge = e.edge)
    (hi : IsIso ((hoFunctor.map F).toFunctor.map (edgeHoClass k))) : IsIso (edgeHoClass e) := by
  obtain rfl : x = F.app _ a :=
    e.src_eq.symm.trans ((congrArg (C.δ 1) h.symm).trans (k.map F).src_eq)
  obtain rfl : y = F.app _ b :=
    e.tgt_eq.symm.trans ((congrArg (C.δ 0) h.symm).trans (k.map F).tgt_eq)
  obtain rfl : e = k.map F := Edge.ext h.symm
  exact hi

namespace MonoidAction

variable {C : SSet.{u}} {M : Type u} [Monoid M] (W : C ⊗ nerve (SingleObj M) ⟶ C)
  (hW : CartesianMonoidalCategory.lift (𝟙 C) (SSet.const (basePoint M)) ≫ W = 𝟙 C) (K : SSet.{u})

/-- The action on diagrams. -/
def diagramAction : (ihom K).obj C ⊗ nerve (SingleObj M) ⟶ (ihom K).obj C :=
  MonoidalClosed.curry ((α_ K ((ihom K).obj C) _).inv ≫ (ihom.ev K).app C ▷ _ ≫ W)

include hW in
/-- The action on diagrams is the identity at the base point. -/
theorem lift_basePoint_diagramAction :
    CartesianMonoidalCategory.lift (𝟙 ((ihom K).obj C)) (SSet.const (basePoint M)) ≫
      diagramAction W K = 𝟙 _ := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, diagramAction, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_id_eq_ev]
  ext d ⟨a, s⟩
  exact app_basePoint hW _

variable {K}

/-- The value at a vertex of the action on diagrams. -/
theorem evalAt_actEdge (m : M) (v : ((ihom K).obj C) _⦋0⦌) (k : K _⦋0⦌) :
    (SSet.evalAt C k).app _ (actEdge (diagramAction W K) (lift_basePoint_diagramAction W hW K) m v).edge =
      (actEdge W hW m ((SSet.evalAt C k).app _ v)).edge := by
  change W.app (op ⦋1⦌) ((SSet.evalAt C k).app _ (((ihom K).obj C).σ 0 v), (elementEdge m).edge) =
    W.app (op ⦋1⦌) (C.σ 0 ((SSet.evalAt C k).app _ v), (elementEdge m).edge)
  rw [SSet.σ_naturality_apply]

/-- On a constant diagram the action is the constant homotopy. -/
theorem edgeHoClass_diagramAction_const (m : M) (x : C _⦋0⦌) :
    edgeHoClass (actEdge (diagramAction W K) (lift_basePoint_diagramAction W hW K) m
        (mapVertex (SSet.const x : K ⟶ C))) = constCls K (actEdge W hW m x) := by
  refine congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.ext ?_)
  apply Functor.functorHom_ext
  intro d f
  ext a
  refine Eq.trans ?_ (NatTrans.naturality_apply W (Y := d) f
    (((C.σ 0 x : C _⦋1⦌), (elementEdge m).edge) : (C ⊗ nerve (SingleObj M)) _⦋1⦌))
  refine congrArg (W.app d) (Prod.ext ?_ rfl)
  change C.map _ x = C.map f (C.map _ x)
  rw [← Functor.map_comp_apply]
  exact congrArg (fun g => C.map g x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

include hW in
/-- **Colimits of objects on which an involution acts by minus one.** -/
theorem edgeHoClass_actEdge_eq_neg_of_isColimitCocone [UnivLE.{w, u}] [Quasicategory C]
    [Preadditive (hoFunctor.obj C)] (hC : IsStableCategory C) (hCc : SSet.IsCocomplete.{w} C)
    (h2 : ∀ X : hoFunctor.obj C, IsIso (𝟙 X + 𝟙 X)) (m : M) (hm : m * m = 1)
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x)
    (hk : ∀ k, edgeHoClass (actEdge W hW m ((ι₀ ≫ h).app _ k)) = -𝟙 _) :
    edgeHoClass (actEdge W hW m x) = -𝟙 _ := by
  have hF := isStableCategory_ihom K hC
  let _ : Preadditive (hoFunctor.obj ((ihom K).obj C)) := hoPreadditive hF
  have hadd (k : K _⦋0⦌) : (hoFunctor.map (SSet.evalAt C k)).toFunctor.Additive :=
    additive_hoFunctor_map.{w} hF hC
      (fun L hL p => exists_isColimitCocone_functors hCc L hL p)
      (preservesSmallColimits_evalAt hCc k)
  let τ : CatCenter (hoFunctor.obj ((ihom K).obj C)) :=
    toCatCenter (diagramAction W K) (lift_basePoint_diagramAction W hW K) m
  let obj (f : K ⟶ C) : hoFunctor.obj ((ihom K).obj C) := SSet.hoObj (mapVertex f)
  have hτ : ∀ v : hoFunctor.obj ((ihom K).obj C), τ.app v ≫ τ.app v = 𝟙 v := fun v => by
    have e : τ * τ = 1 := by
      exact ((toCatCenter (diagramAction W K) (lift_basePoint_diagramAction W hW K)).map_mul m
        m).symm.trans ((congrArg _ hm).trans (map_one _))
    rw [← CatCenter.mul_app, e]
    rfl
  -- an involution of a diagram that is minus one at each vertex
  have key : ∀ (f : K ⟶ C) (t : obj f ⟶ obj f), t ≫ t = 𝟙 _ →
      (∀ k, (hoFunctor.map (SSet.evalAt C k)).toFunctor.map t = -𝟙 _) → t = -𝟙 _ := by
    intro f t ht hev
    refine eq_neg_id_of_detects_isIso
      (fun k => (hoFunctor.map (SSet.evalAt C k)).toFunctor) (fun a ha => ?_) t ht hev
      fun _ => h2 _
    obtain ⟨H, H₀, H₁, rfl⟩ := MapEdge.exists_cls_eq a
    refine MapEdge.isIso_cls H H₀ H₁ ((MapEdge.isInvertibleTransformation_iff H H₀ H₁).2 fun k => ?_)
    exact isIso_edgeHoClass_of_map (SSet.evalAt C k) (MapEdge.mapEdge H H₀ H₁)
      (component H H₀ H₁ k) (evalAt_app_mapEdge H H₀ H₁ k) (ha k)
  -- values of the action
  have hval : ∀ (f : K ⟶ C) k, edgeHoClass (actEdge W hW m (f.app _ k)) =
      -𝟙 (SSet.hoObj (f.app _ k) : hoFunctor.obj C) →
      (hoFunctor.map (SSet.evalAt C k)).toFunctor.map (τ.app (obj f)) = -𝟙 _ := by
    intro f k hfk
    have e : (SSet.evalAt C k).app _ (mapVertex f) = f.app _ k := evalAt_mapVertex f k
    refine (hoFunctor_map_edgeHoClass (SSet.evalAt C k)
      (actEdge (diagramAction W K) (lift_basePoint_diagramAction W hW K) m (mapVertex f))
      (actEdge W hW m (f.app _ k)) ((evalAt_actEdge W hW m _ k).trans (by rw [e]))).trans ?_
    rw [hfk, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, eqToHom_trans]
    rfl
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq (x := x) (y := x)
    (-𝟙 (SSet.hoObj x : hoFunctor.obj C))
  let c : obj (SSet.const x) ⟶ obj (SSet.const x) := constCls K v
  let c' : obj (SSet.const x) ⟶ obj (SSet.const x) := constCls K (actEdge W hW m x)
  have hconst : c = -𝟙 _ := by
    refine key (SSet.const x) _ ?_ fun k => ?_
    · obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff v v (Edge.id x)).2 (by
        refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id _).symm
        rw [hv]
        change (-𝟙 (SSet.hoObj x : hoFunctor.obj C)) ≫ (-𝟙 (SSet.hoObj x : hoFunctor.obj C)) =
          𝟙 (SSet.hoObj x : hoFunctor.obj C)
        rw [Preadditive.neg_comp_neg, Category.id_comp])
      exact (constCls_comp s).trans (constCls_id K x)
    · have e : (SSet.evalAt C k).app _
          (MapEdge.mapEdge _ (ι₀_constEdge v) (ι₁_constEdge (K := K) v)).edge = v.edge :=
        (evalAt_app_mapEdge _ _ _ k).trans (SSet.yonedaEquiv.apply_symm_apply v.edge)
      refine (hoFunctor_map_edgeHoClass (SSet.evalAt C k) (MapEdge.mapEdge _ (ι₀_constEdge v)
        (ι₁_constEdge v)) v e).trans ?_
      rw [show edgeHoClass v = -𝟙 (SSet.hoObj x : hoFunctor.obj C) from hv,
        Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, eqToHom_trans]
      rfl
  have hp := key (ι₀ ≫ h) _ (hτ _) fun k => hval _ k (hk k)
  let η : obj (ι₀ ≫ h) ⟶ obj (SSet.const x) := cls h rfl hx
  have hnat : η ≫ τ.app (obj (SSet.const x)) = τ.app (obj (ι₀ ≫ h)) ≫ η := τ.naturality η
  rw [hp, show τ.app (obj (SSet.const x)) = c'
    from edgeHoClass_diagramAction_const W hW m x] at hnat
  refine (hh.homMk_eq_of_cls_comp_eq rfl hx _ v ?_).trans hv
  change η ≫ c' = η ≫ c
  rw [hnat, hconst, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, Category.comp_id]

end MonoidAction

end InfinityCat

end
