import Canon.Lemmas.FurtherTheory.StableRelativeTensor.OrderedBar
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# The ends of the regular bar construction of an ordered monoid

Over `[0]` the bar construction of the two regular actions of an ordered monoid `G` is `G × G`.
A monotone function of two variables that preserves all least upper bounds in each gives a
balanced cocontinuous functor when it is balanced for the actions, and otherwise one that
preserves colimits over `[0]` and inverts not every coCartesian edge.

## Main results

* `FurtherTheory.StableRelativeTensor.OrderedBar.isEquivalence_barEnds`
* `FurtherTheory.StableRelativeTensor.OrderedBar.isBalancedCocontinuous_cutMap`
* `FurtherTheory.StableRelativeTensor.OrderedBar.not_inverts_cutMap`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.StableRelativeTensor.OrderedBar

open InfinityCat InfinityCat.MonoidBar
open InfinityCat.OrderedAction (actFunctor proj level fibrePt fibreVal fibrePt_fibreVal fibrePt_val
  elementIso elementPt exists_elementPt elementIso_inv_app chainMap chainMap')

variable (G : Type u) [Monoid G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

attribute [local instance] isOrderedSMul_self

/-- An element as an object of the right action over `[0]`. -/
def firstFunctor : G ⥤ OrderedElements.Fibre (rightFunctor G) (level.{u} 0) where
  obj x := ⟨(fun i => i.elim0, x)⟩
  map h := ⟨⟨fun i => i.elim0, h.le⟩⟩

/-- The element of an object of the right action over `[0]`. -/
def firstValue : OrderedElements.Fibre (rightFunctor G) (level.{u} 0) ⥤ G where
  obj v := v.val.2
  map h := homOfLE h.down.2

/-- The underlying infinity-category of the right action is the nerve of `G`. -/
noncomputable def firstIso :
    nerve G ≅ (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u}) :=
  { hom := chainMap (firstFunctor G)
    inv := chainMap' (firstValue G)
    hom_inv_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ rfl
    inv_hom_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀
      (OrderedElements.Fibre.ext (Prod.ext (funext fun i => i.elim0) rfl)) } ≪≫
    OrderedElements.fibreIso (rightFunctor G) (level.{u} 0)

/-- The object of the right action at `x`. -/
noncomputable def firstPt (x : G) :
    (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u}) _⦋0⦌ :=
  fibrePt (rightFunctor G) (level.{u} 0) (fun i => i.elim0, x)

/-- Every object of the right action over `[0]` is that of an element. -/
theorem exists_firstPt (v : (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u}) _⦋0⦌) :
    ∃ x, firstPt G x = v := by
  obtain ⟨a, rfl⟩ : ∃ a, fibrePt (rightFunctor G) (level.{u} 0) a = v :=
    ⟨_, fibrePt_fibreVal v⟩
  exact ⟨a.2, congrArg (fibrePt _ _) (Prod.ext (funext fun i => i.elim0) rfl)⟩

/-- The element of the object at `x` is `x`. -/
theorem firstIso_inv_app (x : G) :
    (firstIso G).inv.app _ (firstPt G x) = nerveEquiv.symm x := by
  have h : (firstIso G).hom.app (op ⦋0⦌) (nerveEquiv.symm x : (nerve G) _⦋0⦌) = firstPt G x :=
    congrArg ((OrderedElements.fibreIso (rightFunctor G) (level.{u} 0)).hom.app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  rw [← h]
  exact (firstIso G).hom_inv_id_app_apply (op ⦋0⦌) _

/-- Two maps into the fibre of the monoidal category over `[0]` are equal. -/
theorem hom_ext_fibre_zero {K : SSet.{u}}
    (f g : K ⟶ (fibre (orderedBarProj G) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u})) : f = g :=
  (cancel_mono (OrderedElements.fibreIso (orderedBarFunctor G) (level.{u} 0)).inv).1
    (nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀
      (OrderedElements.Fibre.ext (funext fun i => i.elim0)))

/-- **Over `[0]` the bar construction is the product of the two copies of `G`.** -/
theorem isEquivalence_barEnds :
    InfinityCat.IsEquivalence (barEnds (orderedBarProj G) (rightProj G) (proj G G)) := by
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋0⦌
  let r₀ : (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u}) ⟶
      fibre (orderedBarProj G) s := fibreMap (rightProj G) rfl s
  let l₀ : (tensoredUnderlying (orderedBarProj G) (proj G G) : SSet.{u}) ⟶
      fibre (orderedBarProj G) s := fibreMap (proj G G) rfl s
  let a := fst (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u})
    (tensoredUnderlying (orderedBarProj G) (proj G G) : SSet.{u})
  let b := snd (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u})
    (tensoredUnderlying (orderedBarProj G) (proj G G) : SSet.{u})
  have hab : (a ≫ (tensoredUnderlying (orderedBarProj G) (rightProj G)).ι) ≫ rightProj G =
      (b ≫ (tensoredUnderlying (orderedBarProj G) (proj G G)).ι) ≫ proj G G := by
    have h := congrArg (· ≫ (fibre (orderedBarProj G) s).ι)
      (hom_ext_fibre_zero G (a ≫ r₀) (b ≫ l₀))
    simpa only [r₀, l₀, fibreMap, Category.assoc, Subcomplex.lift_ι] using h
  let i := pullback.lift _ _ hab
  have hi : i ≫ barToBase (orderedBarProj G) (rightProj G) (proj G G) = SSet.const s := by
    rw [barToBase, ← Category.assoc, pullback.lift_fst, Category.assoc]
    exact (congrArg (a ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)
  let j := Subcomplex.lift i (range_le_fibre _ s _ hi)
  have hj : j ≫ (fibre (barToBase (orderedBarProj G) (rightProj G) (proj G G)) s).ι = i :=
    Subcomplex.lift_ι _ _
  let β := barEnds (orderedBarProj G) (rightProj G) (proj G G)
  have hfst : (β ≫ a) ≫ (tensoredUnderlying (orderedBarProj G) (rightProj G)).ι =
      (fibre (barToBase (orderedBarProj G) (rightProj G) (proj G G)) s).ι ≫ pullback.fst _ _ :=
    (congrArg (· ≫ _) (lift_fst _ _)).trans (Subcomplex.lift_ι _ _)
  have hsnd : (β ≫ b) ≫ (tensoredUnderlying (orderedBarProj G) (proj G G)).ι =
      (fibre (barToBase (orderedBarProj G) (rightProj G) (proj G G)) s).ι ≫ pullback.snd _ _ :=
    (congrArg (· ≫ _) (lift_snd _ _)).trans (Subcomplex.lift_ι _ _)
  have : IsIso β := by
    refine ⟨j, ?_, ?_⟩
    · refine (cancel_mono (fibre (barToBase (orderedBarProj G) (rightProj G) (proj G G)) s).ι).1 ?_
      rw [Category.assoc, hj, Category.id_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hfst]
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hsnd]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> rw [Category.assoc, Category.id_comp]
      · refine (cancel_mono (Subcomplex.ι _)).1 ?_
        rw [Category.assoc, hfst, ← Category.assoc, hj, pullback.lift_fst]
      · refine (cancel_mono (Subcomplex.ι _)).1 ?_
        rw [Category.assoc, hsnd, ← Category.assoc, hj, pullback.lift_snd]
  have hq := regularBar_setting (G := G)
  exact @isEquivalence_of_isIso _ _ _ this
    (@InfinityCat.quasicategory_fibre _ _ _ hq.1.1 _)

variable {G} {H : G → G → G} (hH : ∀ x x' y y', x ≤ x' → y ≤ y' → H x y ≤ H x' y')

omit [Monoid G] [MulLeftMono G] [MulRightMono G] in
/-- The values of an edge of the nerve of an order are in order. -/
theorem le_of_edge (e : (nerve G) _⦋1⦌) :
    nerveEquiv ((nerve G).δ 1 e) ≤ nerveEquiv ((nerve G).δ 0 e) :=
  leOfHom (nerve.homEquiv (Edge.mk' e))

/-- The functor of two variables of a monotone function. -/
noncomputable def pairFunction : nerve G ⊗ nerve G ⟶ nerve G :=
  toNerve (fun v => H (nerveEquiv v.1) (nerveEquiv v.2))
    fun e => hH _ _ _ _ (le_of_edge e.1) (le_of_edge e.2)

/-- The functor of the two underlying infinity-categories of a monotone function. -/
noncomputable def pairMap :
    (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u}) ⊗
      (tensoredUnderlying (orderedBarProj G) (proj G G) : SSet.{u}) ⟶ nerve G :=
  ((firstIso G).inv ⊗ₘ (elementIso G G).inv) ≫ pairFunction hH

/-- The value of the functor of two variables at two elements. -/
theorem pairMap_app (x y : G) :
    nerveEquiv ((pairMap hH).app _ (firstPt G x, elementPt G G y)) = H x y := by
  refine (toNerve_app_vertex (fun v : (nerve G ⊗ nerve G : SSet.{u}) _⦋0⦌ =>
    H (nerveEquiv v.1) (nerveEquiv v.2)) (fun e => hH _ _ _ _ (le_of_edge e.1) (le_of_edge e.2))
    _).trans ?_
  change H (nerveEquiv ((firstIso G).inv.app _ (firstPt G x)))
    (nerveEquiv ((elementIso G G).inv.app _ (elementPt G G y))) = H x y
  rw [firstIso_inv_app, elementIso_inv_app, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Over `[0]` the functor of the least cut is the function of the two ends. -/
theorem fibre_ι_cutMap :
    (fibre (barToBase (orderedBarProj G) (rightProj G) (proj G G))
        (NDelta.pt fun _ : Fin 1 => ⦋0⦌)).ι ≫ cutMap hH =
      barEnds (orderedBarProj G) (rightProj G) (proj G G) ≫ pairMap hH := by
  refine nerve_hom_ext_of_isThin fun v => nerveEquiv.injective ?_
  obtain ⟨x, hx⟩ := exists_firstPt G
    ((barEnds (orderedBarProj G) (rightProj G) (proj G G)).app _ v).1
  obtain ⟨y, hy⟩ := exists_elementPt G G
    ((barEnds (orderedBarProj G) (rightProj G) (proj G G)).app _ v).2
  refine (toNerve_app_vertex (cutVal H) (cutVal_le hH) v.1).trans ?_
  change cutVal H v.1 = nerveEquiv ((pairMap hH).app _
    ((barEnds (orderedBarProj G) (rightProj G) (proj G G)).app _ v))
  rw [show (barEnds (orderedBarProj G) (rightProj G) (proj G G)).app _ v =
    (firstPt G x, elementPt G G y) from Prod.ext hx.symm hy.symm, pairMap_app]
  have hr : rightVal G v.1 = ⟨level.{u} 0, fun i => i.elim0, x⟩ :=
    (congrArg (fun w => nerveEquiv w.1) hx.symm).trans
      (congrArg nerveEquiv (fibrePt_val (F := rightFunctor G) _))
  have hl : leftVal G v.1 = ⟨level.{u} 0, fun i => i.elim0, y⟩ :=
    (congrArg (fun w => nerveEquiv w.1) hy.symm).trans
      (congrArg nerveEquiv (fibrePt_val (F := actFunctor G G) _))
  rw [cutVal, hr, hl]
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans (le_of_eq ?_))
    (Finset.le_inf' _ _ fun i _ => le_of_eq ?_) <;>
    simp [cutAt, segProd]

omit [Monoid G] [MulLeftMono G] [MulRightMono G] in
/-- A monotone function that preserves all least upper bounds gives a functor that preserves
small colimits, of any size. -/
theorem preservesSmallColimits_nerveMap {f : G → G} (hf : Monotone f)
    (h : ∀ S b, IsLUB S b → IsLUB (f '' S) (f b)) :
    SSet.PreservesSmallColimits.{w} (nerveMap hf.functor) := by
  intro K _ p c hc
  rw [mapsToColimit_nerve_iff_isLUB]
  have h' := h _ _ ((isColimitCocone_nerve_iff_isLUB p c).1 hc)
  rw [← Set.range_comp] at h'
  exact h'

/-- The functor of two variables preserves colimits in each variable when the function preserves
all least upper bounds in each. -/
theorem preservesColimitsInEachVariable_pairMap
    (h₁ : ∀ y S b, IsLUB S b → IsLUB ((fun x => H x y) '' S) (H b y))
    (h₂ : ∀ x S b, IsLUB S b → IsLUB ((fun y => H x y) '' S) (H x b)) :
    PreservesColimitsInEachVariable.{w} (pairMap hH) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨y, rfl⟩ := exists_elementPt G G v
    have hm : Monotone fun x => H x y := fun a b h => hH _ _ _ _ h le_rfl
    rw [show lift (𝟙 _) (SSet.const (elementPt G G y)) ≫ pairMap hH =
        (firstIso G).inv ≫ nerveMap hm.functor from nerve_hom_ext_of_isThin fun z => by
      obtain ⟨x, rfl⟩ := exists_firstPt G z
      refine nerveEquiv.injective (Eq.trans ?_ ((congrArg (fun w => nerveEquiv
        ((nerveMap hm.functor).app (op ⦋0⦌) w)) (firstIso_inv_app G x)).trans rfl).symm)
      refine Eq.trans ?_ (pairMap_app hH x y)
      exact congrArg (fun w => nerveEquiv ((pairMap hH).app (op ⦋0⦌) (firstPt G x, w)))
        (SSet.const_app_vertex (elementPt G G y) (firstPt G x))]
    exact PresentableObj.preservesSmallColimits_comp
      (fun K _ p c hc => mapsToColimit_of_isIso (firstIso G).inv hc)
      (preservesSmallColimits_nerveMap hm (h₁ y))
  · obtain ⟨x, rfl⟩ := exists_firstPt G v
    have hm : Monotone fun y => H x y := fun a b h => hH _ _ _ _ le_rfl h
    rw [show lift (SSet.const (firstPt G x)) (𝟙 _) ≫ pairMap hH =
        (elementIso G G).inv ≫ nerveMap hm.functor from nerve_hom_ext_of_isThin fun z => by
      obtain ⟨y, rfl⟩ := exists_elementPt G G z
      refine nerveEquiv.injective (Eq.trans ?_ ((congrArg (fun w => nerveEquiv
        ((nerveMap hm.functor).app (op ⦋0⦌) w)) (elementIso_inv_app G G y)).trans rfl).symm)
      refine Eq.trans ?_ (pairMap_app hH x y)
      exact congrArg (fun w => nerveEquiv ((pairMap hH).app (op ⦋0⦌) (w, elementPt G G y)))
        (SSet.const_app_vertex (firstPt G x) (elementPt G G y))]
    exact PresentableObj.preservesSmallColimits_comp
      (fun K _ p c hc => mapsToColimit_of_isIso (elementIso G G).inv hc)
      (preservesSmallColimits_nerveMap hm (h₂ x))

/-- **Balancing over the two regular actions.**  A function that is balanced and preserves least
upper bounds in each variable gives a balanced cocontinuous functor on the bar construction. -/
theorem isBalancedCocontinuous_cutMap (hbal : ∀ x a y, H (x * a) y = H x (a * y))
    (h₁ : ∀ y S b, IsLUB S b → IsLUB ((fun x => H x y) '' S) (H b y))
    (h₂ : ∀ x S b, IsLUB S b → IsLUB ((fun y => H x y) '' S) (H x b)) :
    IsBalancedCocontinuous.{w} (orderedBarProj G) (rightProj G) (proj G G) (cutMap hH) :=
  ⟨fun _ he => isInvertibleEdge_cutMap hH hbal he, pairMap hH,
    preservesColimitsInEachVariable_pairMap hH h₁ h₂,
    (fibre_ι_cutMap hH) ▸ areNaturallyEquivalent_refl _⟩

/-- An unbalanced function gives a functor that inverts not every coCartesian edge. -/
theorem not_inverts_cutMap {x a y : G} (hne : H (x * a) y ≠ H x (a * y)) :
    ¬ ∀ e, IsCoCartesianEdge (barToBase (orderedBarProj G) (rightProj G) (proj G G)) e →
      InfinityCat.IsInvertibleEdge (Edge.mk' ((cutMap hH).app _ e)) := by
  intro hinv
  let b : (DeltaN.{u} 1)ᵒᵖ := level.{u} 1
  obtain ⟨v, hv₁, hv₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (rightProj G)
    (proj G G)) (Δ := op ⦋0⦌)
    (ComposableArrows.mk₀ (⟨b, fun _ => a, x⟩ : OrderedElements (rightFunctor G)))
    (ComposableArrows.mk₀ (⟨b, fun _ => a, y⟩ : OrderedElements (actFunctor G G)))
    (ComposableArrows.ext₀ rfl)
  have hval : ∀ i : Fin 2, H (x * segProd (fun _ : Fin 1 => a) 0 (SimplexCategory.δ i
      |>.toOrderHom (0 : Fin 1))) (segProd (fun _ : Fin 1 => a) (SimplexCategory.δ i
      |>.toOrderHom (0 : Fin 1)) 1 * y) ≤ leastCut H (fun _ : Fin 1 => a) x y := by
    intro i
    have hb : (barToBase (orderedBarProj G) (rightProj G) (proj G G)).app _ v =
        nerveEquiv.symm b :=
      (congrArg ((rightProj G ≫ orderedBarProj G).app _) hv₁).trans (ComposableArrows.ext₀ rfl)
    obtain ⟨e, he₁, he₂, he⟩ := regularBar_setting.1.2 v
      (ComposableArrows.mk₁ (InfinityCat.OrderedAction.endHom.{u} i))
      ((show (NDelta.{u} 1).δ 1 (ComposableArrows.mk₁
        (InfinityCat.OrderedAction.endHom.{u} i)) = nerveEquiv.symm b from
          ComposableArrows.ext₀ rfl).trans hb.symm)
    obtain ⟨c, c', a', x', y', g, r₁, l₁, r₀, l₀, hg⟩ := exists_coCartesian_morphism he
    obtain rfl : c = b := congrArg (fun s : ComposableArrows _ 1 => s.obj 0) (hg.symm.trans he₂)
    obtain rfl : c' = level.{u} 0 :=
      congrArg (fun s : ComposableArrows _ 1 => s.obj 1) (hg.symm.trans he₂)
    obtain rfl : g = InfinityCat.OrderedAction.endHom.{u} i := eq_of_heq
      (@congr_arg_heq (ComposableArrows ((DeltaN.{u} 1)ᵒᵖ) 1)
        (fun s => s.obj ⟨0, by omega⟩ ⟶ s.obj ⟨1, by omega⟩) (fun s => ComposableArrows.hom s) _ _
        (hg.symm.trans he₂))
    rw [he₁] at r₁ l₁
    have hR : (⟨b, fun _ => a, x⟩ : OrderedElements (rightFunctor G)) = ⟨b, a', x'⟩ :=
      (congrArg nerveEquiv hv₁).symm.trans r₁
    have hL : (⟨b, fun _ => a, y⟩ : OrderedElements (actFunctor G G)) = ⟨b, a', y'⟩ :=
      (congrArg nerveEquiv hv₂).symm.trans l₁
    obtain ⟨rfl, rfl⟩ : (fun _ => a) = a' ∧ x = x' := by
      injection hR with _ h; exact Prod.ext_iff.1 h
    obtain rfl : y = y' := by
      injection hL with _ h; exact (Prod.ext_iff.1 h).2
    obtain ⟨k, -, -⟩ := hinv e he
    have hle := le_of_edge k.edge
    rw [k.src_eq, k.tgt_eq, ← δ_naturality_apply, ← δ_naturality_apply, he₁] at hle
    erw [toNerve_app_vertex, toNerve_app_vertex] at hle
    refine le_trans (le_trans ?_ hle) ?_
    · rw [cutVal, r₀, l₀]
      refine Finset.le_inf' _ _ fun j _ => ?_
      refine le_of_eq (Eq.trans ?_ (cutAt_map H (SimplexCategory.δ i).toOrderHom
        (fun _ : Fin 1 => a) x y j).symm)
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · rw [cutVal, show rightVal G v = ⟨b, fun _ => a, x⟩ from congrArg nerveEquiv hv₁,
        show leftVal G v = ⟨b, fun _ => a, y⟩ from congrArg nerveEquiv hv₂]
  have h0 : H x (a * y) ≤ leastCut H (fun _ : Fin 1 => a) x y := by
    simpa [segProd, SimplexCategory.δ, SimplexCategory.mkHom] using hval 1
  have h1 : H (x * a) y ≤ leastCut H (fun _ : Fin 1 => a) x y := by
    simpa [segProd, SimplexCategory.δ, SimplexCategory.mkHom] using hval 0
  refine hne (le_antisymm (h1.trans ?_) (h0.trans ?_))
  · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans
      (le_of_eq (by simp [cutAt, segProd]))
  · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans
      (le_of_eq (by simp [cutAt, segProd]))

end FurtherTheory.StableRelativeTensor.OrderedBar
