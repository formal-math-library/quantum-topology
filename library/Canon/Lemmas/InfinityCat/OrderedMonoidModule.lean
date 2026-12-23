import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.ElementsModule
import Canon.Lemmas.InfinityCat.FiniteChainPresentable
import Canon.Lemmas.InfinityCat.OrderedAction
import Canon.Lemmas.InfinityCat.OrderedElementsModule
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.WithZero

/-!
# An ordered commutative monoid as a module over itself

An ordered commutative monoid `G`, seen as a monoidal poset, is a symmetric monoidal
infinity-category and a module over itself.  It is a module in presentable infinity-categories
when the nerve of `G` is presentable and the product preserves all least upper bounds.

## Main results

* `InfinityCat.OrderedMonoidModule.isCommutativeModule`
* `InfinityCat.OrderedMonoidModule.isPresentableCommutativeModule`
* `InfinityCat.OrderedMonoidModule.isPresentableCommutativeModule_truthValues`: the two truth
  values with conjunction.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace OrderedMonoidModule

variable (G : Type u) [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- The functor of families of elements of an ordered commutative monoid: a pointed map
multiplies the elements over each point. -/
def monoidFunctor : FinPtd.{u} ⥤ PartOrd.{u} where
  obj n := PartOrd.of (Fin n.card → G)
  map {m n} f := PartOrd.ofHom ⟨fun x j => ∏ i with f i = some j, x i,
    fun _ _ h j => Finset.prod_le_prod' fun i _ => h i⟩
  map_id n := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x => funext fun j => by
    change ∏ i with some i = some j, x i = x j
    simp [Finset.filter_eq']))
  map_comp {l m n} f g := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x => funext fun k => by
    change ∏ i with (f i).bind g = some k, x i = ∏ j with g j = some k, ∏ i with f i = some j, x i
    rw [← Finset.prod_biUnion]
    · refine Finset.prod_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Option.bind_eq_some_iff]
      exact ⟨fun ⟨j, hj, hk⟩ => ⟨j, hk, hj⟩, fun ⟨j, hk, hj⟩ => ⟨j, hj, hk⟩⟩
    · intro j _ j' _ hne
      exact Finset.disjoint_left.2 fun i hi hi' => hne (Option.some.inj
        ((Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hi').2))))

/-- The families with a marked element. -/
abbrev actionFunctor : MarkedFin.{u} Unit ⥤ PartOrd.{u} :=
  MarkedFin.withMarked ⋙ monoidFunctor G

/-- Forgetting the marked element. -/
abbrev forgetMap : actionFunctor G ⟶ MarkedFin.collapse ⋙ monoidFunctor G :=
  Functor.whiskerRight MarkedFin.forgetMarked (monoidFunctor G)

/-- The symmetric monoidal infinity-category of the ordered monoid. -/
abbrev proj : nerve (OrderedElements (monoidFunctor G)) ⟶ NFin.{u} :=
  nerveMap (OrderedElements.π (monoidFunctor G))

/-- The map to the sets with a marked point. -/
abbrev toBase : nerve (OrderedElements (actionFunctor G)) ⟶ NMarked.{u} Unit :=
  nerveMap (OrderedElements.π (actionFunctor G))

/-- The map to the ordered monoid. -/
abbrev toAlgebra :
    nerve (OrderedElements (actionFunctor G)) ⟶ nerve (OrderedElements (monoidFunctor G)) :=
  nerveMap (OrderedElementsModule.toOrdered (forgetMap G))


/-- The value of `ρ^i`. -/
theorem map_rho (n : ℕ) (i : Fin n) (x : Fin n → G) :
    (monoidFunctor G).map (FinPtd.rho.{u} n i) x (0 : Fin 1) = x i := by
  change ∏ k with (if k = i then some (0 : Fin 1) else none) = some 0, x k = x i
  rw [Finset.prod_eq_single_of_mem i (by simp) (fun k hk hki => by simp [hki] at hk)]

/-- The value of forgetting the last element of a family. -/
theorem map_forgetMarked (n : ℕ) (a : Fin (n + 1) → G) (j : Fin n) :
    (monoidFunctor G).map (MarkedFin.forgetMarked.app (MarkedFin.of.{u} n)) a j =
      a j.castSucc := by
  change ∏ i with MarkedPos.forgetKept n i = some j, a i = a j.castSucc
  have hfilter : ∀ i, MarkedPos.forgetKept n i = some j ↔ i = j.castSucc := fun i => by
    induction i using Fin.lastCases with
    | last => simp [MarkedPos.forgetKept, (Fin.castSucc_lt_last j).ne']
    | cast i => simp [MarkedPos.forgetKept]
  simp only [hfilter, Finset.filter_eq', Finset.mem_univ, if_true, Finset.prod_singleton]

/-- The value of forgetting all elements but the last. -/
theorem map_keepLast (n : ℕ) (a : Fin (n + 1) → G) :
    (actionFunctor G).map
        (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) a
      (0 : Fin 1) = a (Fin.last n) := by
  change ∏ i with MarkedPos.keepMap (fun _ : Fin n => (MarkedPos.base : MarkedPos Unit 0)) i =
    some (0 : Fin 1), a i = a (Fin.last n)
  rw [Finset.prod_eq_single_of_mem (Fin.last n)]
  · simp [MarkedPos.keepMap]
  · intro i hi hne
    induction i using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast i => simp [MarkedPos.keepMap, MarkedPos.keep] at hi

/-- An ordered commutative monoid, as a monoidal poset, is a module over itself. -/
theorem isCommutativeModule :
    IsCommutativeModule (proj G) (toBase G) (toAlgebra G) where
  isSymmetricMonoidal := OrderedElementsModule.isSymmetricMonoidal _
    (fun n a a' h i => by
      have h' := h i (0 : Fin 1)
      exact (map_rho G n i a).symm.le.trans
        (h'.trans (map_rho G n i a').le))
    fun n y => ⟨fun i => y i (0 : Fin 1), fun i => funext fun j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact map_rho G n i _⟩
  comp_eq := OrderedElementsModule.nerveMap_toOrdered_comp _
  isIsofibration := OrderedElementsModule.isIsofibration_lift _
  isCoCartesianFibration := OrderedElements.isCoCartesianFibration_nerveMap_π _
  isCoCartesianEdge_map e he := by
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hf := (OrderedElements.isCoCartesianEdge_iff _ f).1 he
    rw [nerveMap_app_mk₁]
    exact (OrderedElements.isCoCartesianEdge_iff _ _).2
      ((ConcreteCategory.congr_hom ((forgetMap G).naturality f.1) x.val).symm.trans
        (congrArg ((forgetMap G).app y.base) hf))
  segal n := by
    refine ⟨_, OrderedElements.isAssociatedFunctor_pushMap (actionFunctor G)
      (OrderedElementsModule.forgetAll.{u} n), ?_⟩
    refine @isEquivalence_of_isIso _ _ _
      (OrderedElementsModule.isIso_lift_fibres (forgetMap G) n _ (Subcomplex.lift_ι _ _)
        (fun a a' h₁ h₂ i => ?_) fun c y => ?_)
      (@quasicategory_fibre _ _ (toBase G)
        (OrderedElements.isCoCartesianFibration_nerveMap_π _).1 _)
    · induction i using Fin.lastCases with
      | last =>
        exact (map_keepLast G n a).symm.le.trans ((h₂ (0 : Fin 1)).trans (map_keepLast G n a').le)
      | cast i =>
        exact (map_forgetMarked G n a i).symm.le.trans
          ((h₁ i).trans (map_forgetMarked G n a' i).le)
    · refine ⟨Fin.lastCases (y (0 : Fin 1)) c, funext fun i => ?_, funext fun i => ?_⟩
      · exact (map_forgetMarked G n _ i).trans (Fin.lastCases_castSucc (motive := fun _ => G) i)
      · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact (map_keepLast G n _).trans (Fin.lastCases_last (motive := fun _ => G))

/-- The nerve of the elements at an object is that of a partial order with the same elements. -/
noncomputable def pointIso {B : Type u} [Category.{0} B] (E : B ⥤ PartOrd.{u}) (b : B)
    (o : G ≃o E.obj b) :
    nerve G ≅ (fibre (nerveMap (OrderedElements.π E)) (nerveEquiv.symm b) : SSet.{u}) :=
  { hom := OrderedAction.chainMap
      { obj := fun g => (⟨o g⟩ : OrderedElements.Fibre E b)
        map := fun h => (PLift.up (o.monotone h.le) : PLift _) }
    inv := OrderedAction.chainMap'
      { obj := fun v : OrderedElements.Fibre E b => o.symm v.val
        map := fun h => homOfLE (o.symm.monotone (PLift.down h)) }
    hom_inv_id := nerve_hom_ext_of_isThin fun v => ComposableArrows.ext₀ (o.symm_apply_apply _)
    inv_hom_id := nerve_hom_ext_of_isThin fun v =>
      ComposableArrows.ext₀ (OrderedElements.Fibre.ext (o.apply_symm_apply _)) } ≪≫
    OrderedElements.fibreIso E b

omit [CommMonoid G] [MulLeftMono G] in
/-- The vertices of the nerve of the elements at an object. -/
theorem pointIso_app {B : Type u} [Category.{0} B] (E : B ⥤ PartOrd.{u}) (b : B)
    (o : G ≃o E.obj b) (g : G) :
    (pointIso G E b o).hom.app (op ⦋0⦌) (nerveEquiv.symm g : (nerve G) _⦋0⦌) =
      OrderedAction.fibrePt E b (o g) :=
  congrArg ((OrderedElements.fibreIso E b).hom.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The edge of `0 ↦ 0` into `[1]` sends the point to the marked one. -/
theorem map_cut_edge_zero :
    NMarked.cut.{u}.app _ (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge =
      (nerve.edgeMk (fun _ => MarkedPos.marked () :
        MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)).edge := by
  let f : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌ :=
    fun _ => SimplexCategory.δ (1 : Fin 2)
  refine (nerveMap_app_mk₁ MarkedFin.cut f.op).trans (congrArg ComposableArrows.mk₁ ?_)
  funext i
  change MarkedFin.cutPos f _ = MarkedPos.marked ()
  rw [MarkedFin.cutPos]
  split
  · rename_i d _
    exact (d 0).elim0
  · exact if_pos (by simp [f, SimplexCategory.δ])

/-- The edge of `0 ↦ 1` into `[1]` sends the point to the base point. -/
theorem map_cut_edge_one :
    NMarked.cut.{u}.app _ (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge =
      (nerve.edgeMk (OrderedElementsModule.forgetAll.{u} 1)).edge := by
  have h : (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) : ⦋0⦌ ⟶ ⦋1⦌) =
      SimplexCategory.δ (0 : Fin 2) := by
    ext i
    fin_cases i
    rfl
  rw [← h]
  exact map_cut_lastVertexEdge 1

/-- The restriction along the cut functor of the ordered module. -/
noncomputable abbrev restriction : commutativeModuleRestriction (toBase G) ⟶
    associativeMonoidalTotal (proj G) :=
  commutativeModuleRestrictionToMonoidal _ _ _ (isCommutativeModule G).comp_eq

/-- The restriction lies over the cut functor. -/
theorem isPullback_restriction :
    IsPullback (pullback.fst (toBase G) NMarked.cut.{u})
      (restriction G ≫ associativeMonoidal (proj G)) (toBase G)
      NMarked.cut := by
  have e : restriction G ≫ associativeMonoidal (proj G) =
      pullback.snd (toBase G) NMarked.cut.{u} := pullback.lift_snd _ _ _
  rw [e]
  exact IsPullback.of_hasPullback _ _

/-- The action functors of the restriction multiply: through identifications of the two fibres,
`g` and `x` go to `g * x`. -/
theorem app_of_isActionFunctor
    (e₀ : (tensoredUnderlying (associativeMonoidal (proj G)) (restriction G) :
      SSet.{u}) ≅ fibre (toBase G) (NMarked.pt 0))
    (he₀ : e₀.hom ≫ (fibre (toBase G) (NMarked.pt 0)).ι =
      (tensoredUnderlying (associativeMonoidal (proj G)) (restriction G)).ι ≫
        pullback.fst (toBase G) NMarked.cut.{u})
    (d₁ : (deltaUnderlying 1 (associativeMonoidal (proj G)) : SSet.{u}) ≅
      fibre (proj G) (NFin.pt 1))
    (hd₁ : d₁.hom ≫ (fibre (proj G) (NFin.pt 1)).ι =
      (deltaUnderlying 1 (associativeMonoidal (proj G))).ι ≫ pullback.fst _ _)
    {T : (deltaUnderlying 1 (associativeMonoidal (proj G)) : SSet.{u}) ⊗
      (tensoredUnderlying (associativeMonoidal (proj G)) (restriction G) :
        SSet.{u}) ⟶ tensoredUnderlying (associativeMonoidal (proj G)) (restriction G)}
    (hT : IsActionFunctor (associativeMonoidal (proj G)) (restriction G) T)
    (g x : G) :
    T.app (op ⦋0⦌)
      (d₁.inv.app _ (OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => g),
        e₀.inv.app _ (OrderedAction.fibrePt (actionFunctor G) (MarkedFin.of 0) fun _ => x)) =
      e₀.inv.app _ (OrderedAction.fibrePt (actionFunctor G) (MarkedFin.of 0) fun _ => g * x) := by
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback (isPullback_restriction G)
    (s := NDelta.pt fun _ : Fin 1 => ⦋1⦌) (v := NMarked.pt 1) (ComposableArrows.ext₀ rfl)
  obtain ⟨F, D, hF, hD, hDT⟩ := hT
  have hF' := exists_isAssociatedFunctor_app_of_isPullback (isPullback_restriction G)
    (OrderedElements.isCoCartesianFibration_nerveMap_π _) _ _ map_cut_edge_one e₁ he₁ e₀ he₀
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) hF
  have hD' := exists_isAssociatedFunctor_app_of_isPullback (isPullback_restriction G)
    (OrderedElements.isCoCartesianFibration_nerveMap_π _) _ _ map_cut_edge_zero e₁ he₁ e₀ he₀
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) hD
  let a : (actionFunctor G).obj (MarkedFin.of 1) := (![g, x] : Fin 2 → G)
  let v := e₁.inv.app (op ⦋0⦌) (OrderedAction.fibrePt (actionFunctor G) (MarkedFin.of 1) a)
  have hFv : F.app (op ⦋0⦌) v = e₀.inv.app _
      (OrderedAction.fibrePt (actionFunctor G) (MarkedFin.of 0) fun _ => x) := by
    refine (e₀.hom_inv_id_app_apply (op ⦋0⦌) _).symm.trans (congrArg (e₀.inv.app _) ?_)
    refine (OrderedAction.app_fibrePt hF' a).trans
      (congrArg (OrderedAction.fibrePt _ _) (funext fun i => ?_))
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact map_keepLast G 1 a
  have hDv : D.app (op ⦋0⦌) v = e₀.inv.app _
      (OrderedAction.fibrePt (actionFunctor G) (MarkedFin.of 0) fun _ => g * x) := by
    refine (e₀.hom_inv_id_app_apply (op ⦋0⦌) _).symm.trans (congrArg (e₀.inv.app _) ?_)
    refine (OrderedAction.app_fibrePt hD' a).trans
      (congrArg (OrderedAction.fibrePt _ _) (funext fun i => ?_))
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change ∏ j with MarkedPos.keepMap (fun _ : Fin 1 => (MarkedPos.marked () : MarkedPos Unit 0))
      j = some (0 : Fin 1), (![g, x] : Fin 2 → G) j = g * x
    rw [Finset.filter_true_of_mem fun j _ => ?_, Fin.prod_univ_two]
    · rfl
    · fin_cases j <;> rfl
  have hrv : (fibreMap (restriction G) rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).app
      (op ⦋0⦌) v = d₁.inv.app _
        (OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => g) := by
    refine (d₁.hom_inv_id_app_apply (op ⦋0⦌) _).symm.trans
      (congrArg (d₁.inv.app (op ⦋0⦌)) (Subtype.ext ?_))
    refine (ElementsModule.app_eq_of_comp hd₁ _).trans ?_
    refine (ElementsModule.app_eq_of_comp (pullback.lift_fst (pullback.fst (toBase G)
      NMarked.cut.{u} ≫ toAlgebra G) (pullback.snd _ _) _) v.1).trans ?_
    refine (congrArg ((toAlgebra G).app (op ⦋0⦌))
      ((ElementsModule.app_eq_of_comp he₁ v).symm.trans
        (congrArg Subtype.val (e₁.inv_hom_id_app_apply (op ⦋0⦌) _)))).trans ?_
    rw [OrderedAction.fibrePt_val]
    refine Eq.trans ?_
      (OrderedAction.fibrePt_val (F := monoidFunctor G) (b := FinPtd.of 1) fun _ => g).symm
    refine ComposableArrows.ext₀ ?_
    refine congrArg (OrderedElements.mk _) (funext fun i => ?_)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact map_forgetMarked G 1 a (0 : Fin 1)
  have key := ConcreteCategory.congr_hom (NatTrans.congr_app
    (OrderedAction.eq_of_areNaturallyEquivalent (hDT.comp_right e₀.hom)) (op ⦋0⦌)) v
  refine Eq.trans ?_ hDv
  rw [← hFv, ← hrv]
  exact ((isIso_iff_bijective (e₀.hom.app (op ⦋0⦌))).1 inferInstance).1 key.symm

/-- A monotone map that preserves all least upper bounds preserves small colimits of nerves. -/
theorem preservesSmallColimits_nerveMap {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} (hf : Monotone f) (h : ∀ S b, IsLUB S b → IsLUB (f '' S) (f b)) :
    SSet.PreservesSmallColimits.{w} (nerveMap hf.functor) := by
  intro K _ p c hc
  rw [mapsToColimit_nerve_iff_isLUB]
  have h' := h _ _ ((isColimitCocone_nerve_iff_isLUB p c).1 hc)
  rw [← Set.range_comp] at h'
  exact h'

omit [MulLeftMono G] in
/-- A map of two variables between copies of the nerve of `G` that multiplies vertices preserves
small colimits in each variable when the product preserves least upper bounds. -/
theorem preservesColimitsInEachVariable_of_app_eq_mul {X Y : SSet.{u}} (eX : nerve G ≅ X)
    (eY : nerve G ≅ Y) (T : X ⊗ Y ⟶ Y)
    (hT : ∀ g x : G, T.app (op ⦋0⦌)
      (eX.hom.app (op ⦋0⦌) (nerveEquiv.symm g : (nerve G) _⦋0⦌),
        eY.hom.app (op ⦋0⦌) (nerveEquiv.symm x : (nerve G) _⦋0⦌)) =
          eY.hom.app (op ⦋0⦌) (nerveEquiv.symm (g * x) : (nerve G) _⦋0⦌))
    (hm : ∀ x : G, Monotone fun g : G => g * x)
    (hmul : ∀ (g : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((g * ·) '' S) (g * b)) :
    PreservesColimitsInEachVariable.{w} T := by
  have hvert : ∀ {Z : SSet.{u}} (e : nerve G ≅ Z) (v : Z _⦋0⦌),
      ∃ g, e.hom.app (op ⦋0⦌) (nerveEquiv.symm g : (nerve G) _⦋0⦌) = v := fun e v =>
    ⟨nerveEquiv (e.inv.app _ v), (congrArg _ (nerveEquiv.symm_apply_apply _)).trans
      (e.inv_hom_id_app_apply (op ⦋0⦌) v)⟩
  have hm' : ∀ g : G, Monotone fun x : G => g * x := fun g x y h => by
    simpa only [mul_comm g] using hm g h
  constructor
  · intro v
    obtain ⟨x, rfl⟩ := hvert eY v
    rw [show lift (𝟙 X) (SSet.const (eY.hom.app (op ⦋0⦌)
      (nerveEquiv.symm x : (nerve G) _⦋0⦌))) ≫ T = eX.inv ≫ nerveMap (hm x).functor ≫ eY.hom
        from ?_]
    · refine (OrderedAction.preservesSmallColimits_conj_iff eX eY _).2
        (preservesSmallColimits_nerveMap (hm x) fun S b hb => ?_)
      simpa only [mul_comm _ x] using hmul x S b hb
    refine (cancel_mono eY.inv).1 (nerve_hom_ext_of_isThin fun w => ?_)
    obtain ⟨g, rfl⟩ := hvert eX w
    refine congrArg (eY.inv.app (op ⦋0⦌)) ?_
    refine ((congrArg (fun c => T.app (op ⦋0⦌) (_, c)) (const_app_vertex _ _)).trans
      (hT g x)).trans ?_
    exact congrArg (eY.hom.app (op ⦋0⦌)) ((show (nerveEquiv.symm (g * x) : (nerve G) _⦋0⦌) =
      (nerveMap (hm x).functor).app (op ⦋0⦌) (nerveEquiv.symm g : (nerve G) _⦋0⦌) from
        ComposableArrows.ext₀ rfl).trans (congrArg ((nerveMap (hm x).functor).app (op ⦋0⦌))
          (eX.hom_inv_id_app_apply (op ⦋0⦌) (nerveEquiv.symm g : (nerve G) _⦋0⦌)).symm))
  · intro v
    obtain ⟨g, rfl⟩ := hvert eX v
    rw [show lift (SSet.const (eX.hom.app (op ⦋0⦌)
      (nerveEquiv.symm g : (nerve G) _⦋0⦌))) (𝟙 Y) ≫ T = eY.inv ≫ nerveMap (hm' g).functor ≫
        eY.hom from ?_]
    · exact (OrderedAction.preservesSmallColimits_conj_iff eY eY _).2
        (preservesSmallColimits_nerveMap (hm' g) (hmul g))
    refine (cancel_mono eY.inv).1 (nerve_hom_ext_of_isThin fun w => ?_)
    obtain ⟨x, rfl⟩ := hvert eY w
    refine congrArg (eY.inv.app (op ⦋0⦌)) ?_
    refine ((congrArg (fun c => T.app (op ⦋0⦌) (c, _)) (const_app_vertex _ _)).trans
      (hT g x)).trans ?_
    exact congrArg (eY.hom.app (op ⦋0⦌)) ((show (nerveEquiv.symm (g * x) : (nerve G) _⦋0⦌) =
      (nerveMap (hm' g).functor).app (op ⦋0⦌) (nerveEquiv.symm x : (nerve G) _⦋0⦌) from
        ComposableArrows.ext₀ rfl).trans (congrArg ((nerveMap (hm' g).functor).app (op ⦋0⦌))
          (eY.hom_inv_id_app_apply (op ⦋0⦌) (nerveEquiv.symm x : (nerve G) _⦋0⦌)).symm))

/-- An ordered commutative monoid in which the product preserves all least upper bounds, and
whose nerve is presentable, is a module over itself in presentable infinity-categories. -/
theorem isPresentableCommutativeModule (hX : IsPresentable.{w} (nerve G))
    (hmul : ∀ (g : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((g * ·) '' S) (g * b)) :
    IsPresentableCommutativeModule.{w} (proj G) (toBase G) (toAlgebra G) := by
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback (isPullback_restriction G)
    (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌) (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  obtain ⟨d₁, hd₁⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (proj G) (NDelta.cut.{u} 1)) (s := NDelta.corolla 1)
    (v := NFin.pt 1) (ComposableArrows.ext₀ rfl)
  have hL := (isCommutativeModule G).isLeftTensored
  refine ⟨isCommutativeModule G, hL,
    ⟨@quasicategory_fibre _ _ _ hL.isCoCartesianFibration.1 _, ?_⟩, fun T hT => ?_⟩
  · obtain ⟨hc, hl, κ, S, hκ, hS, hcomp, hgen⟩ := hX
    let eM := pointIso G (actionFunctor G) (MarkedFin.of 0) (OrderIso.funUnique (Fin 1) G).symm ≪≫
      e₀.symm
    obtain ⟨S', hS', hcomp', hgen'⟩ := exists_generators_of_iso eM ⟨S, hS, hcomp, hgen⟩
    exact ⟨exists_isColimitCocone_of_iso eM hc,
      exists_small_isWeakEquivalence_homSpace_of_iso eM hl, κ, S', hκ, hS', hcomp', hgen'⟩
  refine preservesColimitsInEachVariable_of_app_eq_mul G
    (pointIso G (monoidFunctor G) (FinPtd.of 1) (OrderIso.funUnique (Fin 1) G).symm ≪≫ d₁.symm)
    (pointIso G (actionFunctor G) (MarkedFin.of 0) (OrderIso.funUnique (Fin 1) G).symm ≪≫ e₀.symm)
    T (fun g x => ?_) (fun x _ _ h => mul_le_mul_left h x) hmul
  exact app_of_isActionFunctor G e₀ he₀ d₁ hd₁ hT g x

local instance : MulLeftMono PUnit.{u + 1} := ⟨fun _ _ _ _ => le_rfl⟩

/-- The two truth values with conjunction are a module over themselves in presentable
infinity-categories, in every universe. -/
theorem isPresentableCommutativeModule_truthValues :
    IsPresentableCommutativeModule.{w} (proj (WithZero PUnit.{u + 1}))
      (toBase (WithZero PUnit.{u + 1})) (toAlgebra (WithZero PUnit.{u + 1})) := by
  have hle : ∀ (S : Set (WithZero PUnit.{u + 1})), 1 ∉ S → ∀ x ∈ S, x = 0 := fun S h x hx => by
    rcases x with _ | ⟨⟨⟩⟩
    · rfl
    · exact absurd hx h
  have : Finite (WithZero PUnit.{u + 1}) := inferInstanceAs (Finite (Option PUnit.{u + 1}))
  have : Small.{w} (WithZero PUnit.{u + 1}) := Countable.toSmall _
  have hlub : ∀ S : Set (WithZero PUnit.{u + 1}), ∃ b, IsLUB S b := fun S => by
    by_cases h : (1 : WithZero PUnit.{u + 1}) ∈ S
    · refine ⟨1, fun x _ => ?_, fun c hc => hc h⟩
      rcases x with _ | ⟨⟨⟩⟩
      · exact bot_le
      · exact le_rfl
    · exact ⟨0, fun x hx => (hle S h x hx).le, fun c _ => bot_le⟩
  refine isPresentableCommutativeModule _ (isPresentable_nerve_of_forall_exists_le hlub
    fun x S b hne hb hxb => ?_) fun g S b hb => ?_
  · by_cases h : (1 : WithZero PUnit.{u + 1}) ∈ S
    · refine ⟨1, h, ?_⟩
      rcases x with _ | ⟨⟨⟩⟩
      · exact bot_le
      · exact le_rfl
    · obtain ⟨y, hy⟩ := hne
      refine ⟨y, hy, hxb.trans (hb.2 fun z hz => ?_)⟩
      rw [hle S h z hz]
      exact bot_le
  · rcases g with _ | ⟨⟨⟩⟩
    · refine ⟨?_, fun c _ => ?_⟩
      · rintro _ ⟨y, _, rfl⟩
        exact le_rfl
      · exact bot_le
    · change IsLUB ((fun x => (1 : WithZero PUnit.{u + 1}) * x) '' S) (1 * b)
      simpa using hb

end OrderedMonoidModule

end InfinityCat
