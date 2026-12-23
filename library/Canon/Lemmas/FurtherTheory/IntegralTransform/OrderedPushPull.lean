import Canon.Lemmas.FurtherTheory.IntegralTransform.OrderedModules
import Canon.Lemmas.FoundationalLemmas.PrL.Automorphisms

/-!
# Pull, multiply and push for ordered monoids

Let `f : A → B`, `g : A → C`, `hB : B → E` and `hC : C → E` be monotone homomorphisms of ordered
monoids with `hB ∘ f = hC ∘ g`, let `C` be a group and let `R` be right adjoint to `hC`.  A kernel
`k` in `E` gives the map `b ↦ R (hB b * k)` from `B` to `C`, which is linear over `A`.

## Main definitions

* `FurtherTheory.IntegralTransform.Ordered.push`: the map of a kernel.
* `FurtherTheory.IntegralTransform.Ordered.pushPull`: the maps of all kernels on the tensored
  infinity-categories.
-/

noncomputable section

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open MonoidalClosed

open InfinityCat InfinityCat.MonoidBar

namespace FurtherTheory.IntegralTransform.Ordered

variable {A B C E : Type} [Monoid A] [PartialOrder A] [MulLeftMono A] [MulRightMono A]
  [Monoid B] [PartialOrder B] [MulLeftMono B] [MulRightMono B]
  [Group C] [PartialOrder C] [MulLeftMono C] [MulRightMono C]
  [Monoid E] [PartialOrder E] [MulLeftMono E] [MulRightMono E]
  (f : A →*o B) (g : A →*o C) (hB : B →*o E) (hC : C →*o E)
  {R : E → C} (hR : GaloisConnection hC R)

omit [MulRightMono C] in
include hR in
/-- The right adjoint is linear over the group. -/
theorem right_mul (c : C) (x : E) : R (hC c * x) = c * R x := by
  refine le_antisymm ?_ (hR.le_u ?_)
  · rw [← inv_mul_le_iff_le_mul]
    refine hR.le_u ?_
    rw [map_mul]
    refine (mul_le_mul' le_rfl (hR.l_u_le _)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  · rw [map_mul]
    exact mul_le_mul' le_rfl (hR.l_u_le x)

include hR in
/-- Pull `b` to `E`, multiply by the kernel `k` and push to `C`. -/
def push (k : E) : Along f →o Along g where
  toFun := fun b : B => R (hB b * k)
  monotone' _ _ h := hR.monotone_u (mul_le_mul' (hB.monotone' h) le_rfl)

omit [MulLeftMono A] [MulRightMono A] [MulLeftMono B] [MulRightMono B] [MulRightMono C] in
/-- The map of a kernel is linear over `A`. -/
theorem push_smul (comm : ∀ a, hB (f a) = hC (g a)) (k : E) (a : A) (b : Along f) :
    push f g hB hC hR k (a • b) = a • push f g hB hC hR k b := by
  let b' : B := b
  change R (hB (f a * b') * k) = g a * R (hB b' * k)
  rw [map_mul, comm, mul_assoc, right_mul hC hR]

/-- An element of `B`, with a family of `A` that acts on it, and a kernel. -/
abbrev ModulePairs (f : A →*o B) (E : Type) [PartialOrder E] : Type :=
  OrderedElements (ActionBar.functor A (Along f)) × E

/-- The maps of all kernels. -/
def pushFunctor (comm : ∀ a, hB (f a) = hC (g a)) :
    ModulePairs f E ⥤ OrderedElements (ActionBar.functor A (Along g)) :=
  OrderedElements.lift _ (CategoryTheory.Prod.fst _ _ ⋙ OrderedElements.π _)
    (fun x => (x.1.val.1, push f g hB hC hR x.2 x.1.val.2))
    (fun {x y} φ => by
      refine le_of_eq_of_le (DFunLike.congr_fun (congrArg PartOrd.Hom.hom
        ((ActionBar.map (push f g hB hC hR x.2)
          (push_smul f g hB hC hR comm x.2)).naturality φ.1.1)) x.1.val).symm ?_
      refine ⟨φ.1.2.1, ((push f g hB hC hR x.2).monotone φ.1.2.2).trans ?_⟩
      exact hR.monotone_u (mul_le_mul' le_rfl (leOfHom φ.2)))

/-- The images in `E` of the elements with their families, multiplied by the kernels. -/
abbrev pulledFunctor : ModulePairs f E ⥤ OrderedElements (markedBar E) :=
  (OrderedElements.mapFunctor (join f)).prod (𝟭 E) ⋙ kernelFunctor hB.toMonoidHom hB.monotone'

/-- The images in `E` of the values. -/
abbrev pushedFunctor (comm : ∀ a, hB (f a) = hC (g a)) :
    ModulePairs f E ⥤ OrderedElements (markedBar E) :=
  pushFunctor f g hB hC hR comm ⋙ OrderedElements.mapFunctor (join g) ⋙
    OrderedElements.mapFunctor
      (Functor.whiskerLeft DeltaN.addMarked.op (barHom hC.toMonoidHom hC.monotone'))

omit [MulLeftMono A] [MulRightMono A] [MulLeftMono B] [MulRightMono B] [MulLeftMono C]
  [MulRightMono C] in
include hR in
/-- The families agree before the marked element. -/
theorem pushed_castSucc (comm : ∀ a, hB (f a) = hC (g a)) {n : ℕ} (x : (Fin n → A) × Along f)
    (k : E) (i : Fin n) :
    hC (joinFamily g (x.1, push f g hB hC hR k x.2) i.castSucc) =
      mulLast k (fun i => hB (joinFamily f x i)) i.castSucc := by
  rw [joinFamily_castSucc, mulLast, if_neg (by simp only [Fin.val_castSucc]; omega),
    joinFamily_castSucc]
  exact (comm _).symm

omit [MulLeftMono A] [MulRightMono A] [MulLeftMono B] [MulRightMono B] [MulLeftMono C]
  [MulRightMono C] in
include hR in
/-- The inequalities of the families. -/
theorem pushed_le_pulled (comm : ∀ a, hB (f a) = hC (g a)) {n : ℕ} (x : (Fin n → A) × Along f)
    (k : E) (i : Fin (n + 1)) :
    hC (joinFamily g (x.1, push f g hB hC hR k x.2) i) ≤
      mulLast k (fun i => hB (joinFamily f x i)) i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [joinFamily_last, mulLast, if_pos (Fin.val_last n), joinFamily_last]
    exact hR.l_u_le _
  · exact (pushed_castSucc f g hB hC hR comm x k i).le

/-- The inequalities `hC (R (hB b * k)) ≤ hB b * k`. -/
def pushComparison (comm : ∀ a, hB (f a) = hC (g a)) :
    pushedFunctor f g hB hC hR comm ⟶ pulledFunctor f hB where
  app x := ⟨𝟙 _, le_of_eq_of_le
    (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((markedBar E).map_id _)) _)
    (pushed_le_pulled f g hB hC hR comm x.1.val x.2)⟩
  naturality _ _ _ := Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-! ### The maps of tensored infinity-categories -/

variable (E) in
/-- An object of `B`, as tensored over `A`, with a kernel. -/
def toModulePairs :
    Tensored f ⊗ (deltaUnderlying 1 (orderedBarProj E) : SSet.{0}) ⟶ nerve (ModulePairs f E) :=
  ((tensoredIso f).hom ⊗ₘ (OrderedAction.scalarIso E).inv) ≫ (InfinityCat.nerveProdIso _ _).inv

theorem toModulePairs_fst : toModulePairs E f ≫ nerveMap (CategoryTheory.Prod.fst _ _) =
    fst _ _ ≫ (tensoredIso f).hom := by
  rw [toModulePairs, Category.assoc]
  refine (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 (lift_fst _ _).symm)).trans ?_
  exact tensorHom_fst _ _

/-- The maps of all kernels. -/
def pushPull (comm : ∀ a, hB (f a) = hC (g a)) :
    Tensored f ⊗ (deltaUnderlying 1 (orderedBarProj E) : SSet.{0}) ⟶ Tensored g :=
  toModulePairs E f ≫ nerveMap (pushFunctor f g hB hC hR comm) ≫ (tensoredIso g).inv

/-- They lie over `A`. -/
theorem pushPull_toAlgebra (comm : ∀ a, hB (f a) = hC (g a)) :
    pushPull f g hB hC hR comm ≫ Tensored.toAlgebra g = fst _ _ ≫ Tensored.toAlgebra f := by
  have e : nerveMap (pushFunctor f g hB hC hR comm) ≫ ActionBar.toMonoid A (Along g) =
      nerveMap (CategoryTheory.Prod.fst _ _) ≫ ActionBar.toMonoid A (Along f) := rfl
  rw [pushPull, Category.assoc, Category.assoc, tensoredIso_inv_toAlgebra, e, ← Category.assoc,
    toModulePairs_fst, Category.assoc, tensoredIso_hom_toMonoid]

/-- The pairs with one kernel. -/
theorem lift_const_toModulePairs (k : E) :
    lift (𝟙 _) (SSet.const (OrderedAction.scalar E k)) ≫ toModulePairs E f =
      (tensoredIso f).hom ≫ nerveMap (Functor.prod' (𝟭 _) ((Functor.const _).obj k)) := by
  rw [toModulePairs, lift_map_assoc, Category.id_comp, const_comp, OrderedAction.scalarIso_inv_app,
    ← cancel_mono (InfinityCat.nerveProdIso _ _).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst]
    exact (Category.comp_id _).symm
  · simp only [Category.assoc, lift_snd]
    refine nerve_hom_ext_of_isThin fun v => ?_
    refine (InfinityCat.const_app_vertex _ v).trans ?_
    exact ComposableArrows.ext₀ rfl

/-- At one kernel they are the map of that kernel. -/
theorem lift_const_pushPull (comm : ∀ a, hB (f a) = hC (g a)) (k : E) :
    lift (𝟙 _) (SSet.const (OrderedAction.scalar E k)) ≫ pushPull f g hB hC hR comm =
      (tensoredIso f).hom ≫ ActionBar.linearMap (push f g hB hC hR k)
        (push_smul f g hB hC hR comm k) ≫ (tensoredIso g).inv := by
  have e : Functor.prod' (𝟭 _) ((Functor.const _).obj k) ⋙ pushFunctor f g hB hC hR comm =
      OrderedElements.mapFunctor (ActionBar.map (push f g hB hC hR k)
        (push_smul f g hB hC hR comm k)) :=
    OrderedElements.functor_ext _ rfl fun _ => rfl
  rw [pushPull, ← Category.assoc, lift_const_toModulePairs]
  exact congrArg (fun F => (tensoredIso f).hom ≫ nerveMap F ≫ (tensoredIso g).inv) e

/-- The map of a kernel, on the tensored infinity-categories. -/
def pushAt (comm : ∀ a, hB (f a) = hC (g a)) (k : E) : Tensored f ⟶ Tensored g :=
  (tensoredIso f).hom ≫ ActionBar.linearMap (push f g hB hC hR k)
    (push_smul f g hB hC hR comm k) ≫ (tensoredIso g).inv

/-- It is linear. -/
theorem isLinearFunctor_pushAt (comm : ∀ a, hB (f a) = hC (g a)) (k : E) :
    IsLinearFunctor (orderedBarProj A) (Tensored.toAlgebra f) (Tensored.toAlgebra g)
      (pushAt f g hB hC hR comm k) := by
  have h := ActionBar.isLinearFunctor_linearMap (push f g hB hC hR k)
    (push_smul f g hB hC hR comm k)
  refine ⟨?_, fun e he => ?_⟩
  · rw [pushAt, Category.assoc, Category.assoc, tensoredIso_inv_toAlgebra, h.1,
      tensoredIso_hom_toMonoid]
  · refine IsCoCartesianEdge.map_iso_over (tensoredIso g).symm
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (tensoredIso_inv_toAlgebra g)))
      (h.2 _ (IsCoCartesianEdge.map_iso_over (tensoredIso f)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (tensoredIso_hom_toMonoid f))) he))

/-- It is the map of the kernel on underlying infinity-categories. -/
theorem underlying_linearMap {P Q : Type} [PartialOrder P] [MulAction A P]
    [ActionBar.MonotoneAction A P] [PartialOrder Q] [MulAction A Q] [ActionBar.MonotoneAction A Q]
    (v : P →o Q) (hv : ∀ (a : A) (x : P), v (a • x) = a • v x) :
    (ActionBar.isLinearFunctor_linearMap v hv).underlying = ActionBar.monotoneUnderlying v := by
  refine (cancel_mono (OrderedElements.fibreIso (ActionBar.functor A Q) ActionBar.zero).inv).1
    (nerve_hom_ext_of_isThin fun x => ?_)
  rw [ActionBar.eq_point x]
  exact congrArg ((OrderedElements.fibreIso (ActionBar.functor A Q) ActionBar.zero).inv.app _)
    ((ActionBar.underlying_point hv _).trans (ActionBar.monotoneUnderlying_point v _).symm)

/-- Isomorphisms preserve colimits. -/
theorem preservesSmallColimits_iso_hom {X Y : SSet.{0}} (e : X ≅ Y) :
    SSet.PreservesSmallColimits.{w} e.hom := fun _ _ _ _ hc => mapsToColimit_of_isIso e.hom hc

/-- A monotone map with a right adjoint preserves colimits. -/
theorem preservesSmallColimits_monotoneUnderlying {P Q : Type} [PartialOrder P] [MulAction A P]
    [ActionBar.MonotoneAction A P] [PartialOrder Q] [MulAction A Q] [ActionBar.MonotoneAction A Q]
    {v : P →o Q} {u : Q → P} (h : GaloisConnection v u) :
    SSet.PreservesSmallColimits.{w} (ActionBar.monotoneUnderlying (M := A) v) := by
  let adj : ActionBar.monotoneFibre (M := A) v ⊣ ActionBar.monotoneFibre ⟨u, h.monotone_u⟩ :=
    { unit := { app := fun x => ⟨le_rfl, h.le_u_l x.val.2⟩, naturality := fun _ _ _ => rfl }
      counit := { app := fun x => ⟨le_rfl, h.l_u_le x.val.2⟩, naturality := fun _ _ _ => rfl }
      left_triangle_components := fun _ => rfl
      right_triangle_components := fun _ => rfl }
  exact PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_iso_hom (OrderedElements.fibreIso _ ActionBar.zero).symm)
    (PresentableObj.preservesSmallColimits_comp
      (FoundationalLemmas.PrL.preservesSmallColimits_nerveMap_of_leftAdjoint adj)
      (preservesSmallColimits_iso_hom (OrderedElements.fibreIso _ ActionBar.zero)))

/-- It preserves colimits when the map of the kernel has a right adjoint. -/
theorem preservesSmallColimits_pushAt (comm : ∀ a, hB (f a) = hC (g a)) (k : E)
    {u : Along g → Along f} (hu : GaloisConnection (push f g hB hC hR k) u) :
    SSet.PreservesSmallColimits.{w} (isLinearFunctor_pushAt f g hB hC hR comm k).underlying := by
  have hb : ∀ {B : Type} [Monoid B] [PartialOrder B] [MulLeftMono B] [MulRightMono B]
      (f : A →*o B), (tensoredIso f).hom ≫ ActionBar.toMonoid A (Along f) ≫ orderedBarProj A =
        Tensored.toAlgebra f ≫ orderedBarProj A := fun f =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (tensoredIso_hom_toMonoid f))
  let i : ∀ {B : Type} [Monoid B] [PartialOrder B] [MulLeftMono B] [MulRightMono B]
      (f : A →*o B), (tensoredUnderlying (orderedBarProj A) (Tensored.toAlgebra f) : SSet.{0}) ≅
        tensoredUnderlying (orderedBarProj A) (ActionBar.toMonoid A (Along f)) := fun f =>
    { hom := fibreMap (tensoredIso f).hom (hb f) _
      inv := fibreMap (tensoredIso f).inv ((Iso.inv_comp_eq _).2 (hb f).symm) _
      hom_inv_id := by
        rw [← cancel_mono (Subcomplex.ι _)]
        simp [fibreMap]
      inv_hom_id := by
        rw [← cancel_mono (Subcomplex.ι _)]
        simp [fibreMap] }
  have e : (isLinearFunctor_pushAt f g hB hC hR comm k).underlying = (i f).hom ≫
      ActionBar.monotoneUnderlying (M := A) (push f g hB hC hR k) ≫ (i g).inv := by
    rw [← underlying_linearMap _ (push_smul f g hB hC hR comm k), ← cancel_mono (Subcomplex.ι _)]
    simp [fibreMap, IsLinearFunctor.underlying, pushAt, i]
  rw [e]
  exact PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_iso_hom (i f))
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_monotoneUnderlying hu)
      (preservesSmallColimits_iso_hom (i g).symm))

variable (comm : ∀ a, hB (f a) = hC (g a))
  (hu : ∀ k, ∃ u : Along g → Along f, GaloisConnection (push f g hB hC hR k) u)

include hu in
/-- The maps of the kernels are linear and preserve colimits. -/
theorem range_pushPull_le : Subcomplex.range (curry (pushPull f g hB hC hR comm)) ≤
    cocontinuousLinearFunctors.{w} (orderedBarProj A) (Tensored.toAlgebra f)
      (Tensored.toAlgebra g) := by
  have hmem : ∀ y, (curry (pushPull f g hB hC hR comm)).app (op ⦋0⦌) y ∈
      (cocontinuousLinearFunctors.{w} (orderedBarProj A) (Tensored.toAlgebra f)
        (Tensored.toAlgebra g)).obj (op ⦋0⦌) := by
    intro y
    obtain ⟨k, rfl⟩ := OrderedAction.exists_scalar E y
    obtain ⟨u, hu⟩ := hu k
    have hl := isLinearFunctor_pushAt f g hB hC hR comm k
    have hc := preservesSmallColimits_pushAt.{w} f g hB hC hR comm k hu
    have h₁ : (curry (pushPull f g hB hC hR comm)).app (op ⦋0⦌) (OrderedAction.scalar E k) =
        homVertexEquiv _ _ (pushAt f g hB hC hR comm k) :=
      (homVertexEquiv _ _).symm_apply_eq.1 ((OrderedAction.homVertexEquiv_symm_curry _ _).trans
        (lift_const_pushPull f g hB hC hR comm k))
    rw [h₁]
    refine ⟨⟨(vertex_mem_fibre_iff _ _ _).2 ?_, ?_⟩, ?_⟩
    · have := congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        ((curry_natural_right (fst _ (Δ[0] : SSet.{0}) ≫ pushAt f g hB hC hR comm k)
          (Tensored.toAlgebra g)).symm.trans
            ((congrArg curry (by rw [Category.assoc, hl.1])).trans (curry_fst_comp _)))
      rw [NatTrans.comp_app_apply, curry_fst_comp] at this
      exact (congrArg _ (InfinityCat.const_app_vertex _ _).symm).trans
        (this.trans (InfinityCat.const_app_vertex _ _))
    · refine (vertex_mem_fullSubcomplex_iff _).2 ?_
      simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hl
    · refine (vertex_mem_fullSubcomplex_iff _).2 ?_
      simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      exact ⟨hl, hc⟩
  refine le_inf (le_inf ?_ (range_le_fullSubcomplex _ fun y =>
    (vertex_mem_fullSubcomplex_iff _).1 (hmem y).1.2))
    (range_le_fullSubcomplex _ fun y => (vertex_mem_fullSubcomplex_iff _).1 (hmem y).2)
  refine range_le_fibre _ _ _ ((curry_natural_right _ _).symm.trans ?_)
  rw [pushPull_toAlgebra]
  exact curry_fst_comp _

/-- The maps of the kernels, as a map to the colimit-preserving linear functors. -/
def pushes : (deltaUnderlying 1 (orderedBarProj E) : SSet.{0}) ⟶
    cocontinuousLinearFunctors.{w} (orderedBarProj A) (Tensored.toAlgebra f)
      (Tensored.toAlgebra g) :=
  Subcomplex.lift (curry (pushPull f g hB hC hR comm)) (range_pushPull_le f g hB hC hR comm hu)

theorem uncurry_pushes : uncurry (pushes.{w} f g hB hC hR comm hu ≫ Subcomplex.ι _) =
    pushPull f g hB hC hR comm := by
  rw [pushes, Subcomplex.lift_ι, uncurry_curry]

/-- An element of the tensored infinity-category with a kernel, as a pair. -/
theorem toModulePairs_app {l : (Tensored f) _⦋0⦌}
    {a : OrderedElements (ActionBar.functor A (Along f))} {k : E}
    (ha : (tensoredIso f).hom.app _ l = nerveEquiv.symm a) :
    (toModulePairs E f).app _ (l, OrderedAction.scalar E k) =
      nerveEquiv.symm ((a, k) : ModulePairs f E) := by
  refine (congrArg ((InfinityCat.nerveProdIso _ _).inv.app _)
    (Prod.ext (x := (_, _)) (y := (nerveEquiv.symm a, nerveEquiv.symm k))
      ha (OrderedAction.scalarIso_inv_app E k))).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- An object of the underlying infinity-category, as a family of one element. -/
theorem scalar_eq {M : Type} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]
    (z : Fin 1 → M) : nerveEquiv.symm (⟨op (DeltaN.corolla 1), z⟩ :
      OrderedElements (orderedBarFunctor M)) = (OrderedAction.scalar M (z (Fin.last 0))).1 := by
  rw [scalar_val]
  refine congrArg (fun z => nerveEquiv.symm (OrderedElements.mk _ z)) (funext fun i => ?_)
  exact congrArg z (Subsingleton.elim i 0)

/-- The objects of the values. -/
theorem pushPull_source : pushPull f g hB hC hR comm ≫
      leftModuleOfFunctor.source (orderedBarProj C) (monoidalMap g) =
    toModulePairs E f ≫ nerveMap (pushFunctor f g hB hC hR comm ⋙
      OrderedElements.mapFunctor (join g) ⋙ markedSource C) := by
  rw [pushPull, leftModuleOfFunctor.source, Category.assoc, Category.assoc,
    reassoc_of% (tensoredIso_inv_snd g), ofFamilies_source]
  rfl

/-- The map of the kernel `k` sends the object `b` of `B` to `R (hB b * k)`. -/
theorem pushPull_app {l : (Tensored f) _⦋0⦌} {b : B}
    (hl : (leftModuleOfFunctor.source (orderedBarProj B) (monoidalMap f)).app _ l =
      (OrderedAction.scalar B b).1) (k : E) :
    (leftModuleOfFunctor.source (orderedBarProj C) (monoidalMap g)).app _
        ((pushPull f g hB hC hR comm).app _ (l, OrderedAction.scalar E k)) =
      (OrderedAction.scalar C (R (hB b * k))).1 := by
  obtain ⟨⟨Y, a, b'⟩, ha⟩ := nerveEquiv.symm.surjective ((tensoredIso f).hom.app _ l)
  have hs : (leftModuleOfFunctor.source (orderedBarProj B) (monoidalMap f)).app _ l =
      nerveEquiv.symm ((markedSource B).obj ⟨Y, (join f).app Y (a, b')⟩) := by
    have h : leftModuleOfFunctor.source (orderedBarProj B) (monoidalMap f) =
        (tensoredIso f).hom ≫ nerveMap (OrderedElements.mapFunctor (join f) ⋙ markedSource B) := by
      rw [leftModuleOfFunctor.source, ← toFamilies_markedSource, ← Category.assoc,
        ← tensoredIso_hom_join]
      rfl
    refine (congrArg (fun ψ => ψ.app (op ⦋0⦌) l) h).trans ?_
    rw [NatTrans.comp_app_apply, ← ha]
    exact ComposableArrows.ext₀ rfl
  have hb := nerveEquiv.symm.injective (hs.symm.trans (hl.trans (scalar_val B b)))
  obtain ⟨n, rfl⟩ := exists_eq_of Y
  obtain rfl : n = 0 := Nat.succ.inj (congrArg (fun x : OrderedElements (orderedBarFunctor B) =>
    (x.base.unop.shape 0).len) hb)
  obtain rfl : b' = b := (joinFamily_last (n := 0) f (a, b')).symm.trans
    (congrFun (OrderedElements.val_injective _ hb) (Fin.last 0))
  refine (congrArg (fun ψ => ψ.app (op ⦋0⦌) (l, OrderedAction.scalar E k))
    (pushPull_source f g hB hC hR comm)).trans ?_
  refine (congrArg ((nerveMap _).app (op ⦋0⦌)) (toModulePairs_app f ha.symm)).trans
    ((nerveMap_app_mk₀ _ _).trans ((scalar_eq _).trans ?_))
  exact congrArg (fun c => (OrderedAction.scalar C c).1)
    (joinFamily_last (n := 0) g (a, push f g hB hC hR k b'))

/-! ### The data of the transform -/

/-- The data of the transform: an object of `B`, as tensored over `A`, a kernel and a square on
their images. -/
abbrev Data (f : A →*o B) (hB : B →*o E) : SSet.{0} :=
  transformData (orderedBarProj B) (monoidalMap f) (monoidalMap hB) (orderedBarProj E)

/-- The object and the kernel, as a pair. -/
def Data.toPairs : Data f hB ⟶ nerve (ModulePairs f E) := pullback.fst _ _ ≫ toModulePairs E f

/-- The object of the data and the square lie over the same vertices. -/
theorem Data.base : (pullback.fst _ _ : Data f hB ⟶ _) ≫ fst _ _ ≫ pullback.snd _ _ ≫
      selfTensored.toBase (orderedBarProj B) =
    (pullback.snd _ _ : Data f hB ⟶ _) ≫ pullback.snd _ _ ≫
      selfTensored.toBase (selfTensored.toBase (orderedBarProj E)) := by
  have h₀ : transformSquares.inputs (orderedBarProj E) ≫ fst _ _ ≫
      (ihom (Δ[1] : SSet.{0})).map (orderedBarProj E) =
      pullback.snd _ _ ≫ selfTensored.toBase (selfTensored.toBase (orderedBarProj E)) ≫
        NDelta.markedArrow := by
    rw [transformSquares.inputs, lift_fst_assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp]
    exact congrArg (pullback.snd _ _ ≫ ·) selfTensored.ι_map
  have h₁ : (pullback.snd _ _ : Data f hB ⟶ _) ≫
      transformSquares.inputs (orderedBarProj E) ≫ fst _ _ ≫
      (ihom (Δ[1] : SSet.{0})).map (orderedBarProj E) =
      (pullback.fst _ _ : Data f hB ⟶ _) ≫ fst _ _ ≫
        (leftModuleOfFunctor.arrow (orderedBarProj B) (monoidalMap f) ≫
          (ihom (Δ[1] : SSet.{0})).map (monoidalMap hB)) ≫
          (ihom (Δ[1] : SSet.{0})).map (orderedBarProj E) := by
    rw [← pullback.condition_assoc]
    erw [tensorHom_fst_assoc]
  have hm : (ihom (Δ[1] : SSet.{0})).map (monoidalMap hB) ≫
      (ihom (Δ[1] : SSet.{0})).map (orderedBarProj E) =
      (ihom (Δ[1] : SSet.{0})).map (orderedBarProj B) :=
    ((ihom (Δ[1] : SSet.{0})).map_comp _ _).symm.trans (congrArg _ (homMap_proj _ _))
  have h₂ : (pullback.snd _ _ : Data f hB ⟶ _) ≫ pullback.snd _ _ ≫
      selfTensored.toBase (selfTensored.toBase (orderedBarProj E)) ≫ NDelta.markedArrow =
      (pullback.fst _ _ : Data f hB ⟶ _) ≫ fst _ _ ≫ pullback.snd _ _ ≫
        selfTensored.toBase (orderedBarProj B) ≫ NDelta.markedArrow :=
    ((congrArg (_ ≫ ·) h₀).symm.trans h₁).trans
      (congrArg (fun ψ => (pullback.fst _ _ : Data f hB ⟶ _) ≫ fst _ _ ≫ ψ)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) selfTensored.ι_map)))))
  have h₃ := congrArg (· ≫ arrowEnd (NDelta.{0} 1) 1) h₂.symm
  simpa only [Category.assoc, NDelta.markedArrow_arrowEnd_one, Category.comp_id] using h₃

/-- An object of the data is a pair of an object and a kernel, and its square ends at the image of
the object multiplied by the kernel. -/
theorem Data.exists_eq (z : (Data f hB) _⦋0⦌) :
    ∃ x : ModulePairs f E, (Data.toPairs f hB).app _ z = nerveEquiv.symm x ∧
      (selfTensored.toBase (selfTensored.toBase (orderedBarProj E))).app _
          ((pullback.snd _ _ : transformSquares (orderedBarProj E) ⟶ _).app _
            ((pullback.snd _ _ : Data f hB ⟶ _).app _ z)) = nerveEquiv.symm x.1.base ∧
      (toFamilies E).app _ ((transformSquares.output (orderedBarProj E)).app _
          ((pullback.snd _ _ : Data f hB ⟶ _).app _ z)) =
        nerveEquiv.symm ((pulledFunctor f hB).obj x) := by
  obtain ⟨l, y, hly⟩ : ∃ l y, (pullback.fst _ _ : Data f hB ⟶ _).app _ z = (l, y) :=
    ⟨_, _, rfl⟩
  obtain ⟨κ, rfl⟩ := OrderedAction.exists_scalar E y
  obtain ⟨⟨Y, a⟩, ha⟩ := nerveEquiv.symm.surjective ((tensoredIso f).hom.app _ l)
  have hfam : (toFamilies B).app _ ((pullback.snd _ _ : Tensored f ⟶ _).app _ l) =
      nerveEquiv.symm (⟨Y, (join f).app Y a⟩ : OrderedElements (markedBar B)) := by
    refine (congrArg (fun ψ => ψ.app (op ⦋0⦌) l) (tensoredIso_hom_join f)).symm.trans ?_
    rw [NatTrans.comp_app_apply, ← ha]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨X, w, hX, hw₁, hw₂, hw₃⟩ :=
    ends_of_orderedSquare E ((pullback.snd _ _ : Data f hB ⟶ _).app _ z)
  have hb := congrArg (fun ψ => ψ.app (op ⦋0⦌) z) (Data.base f hB)
  simp only [NatTrans.comp_app_apply, hly] at hb
  obtain rfl : Y = X := by
    refine nerveEquiv.symm.injective (Eq.trans ?_ (hb.trans hX))
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.app (op ⦋0⦌)
      ((pullback.snd _ _ : Tensored f ⟶ _).app _ l)) (toFamilies_familiesBase B))
    rw [NatTrans.comp_app_apply, hfam]
    exact ComposableArrows.ext₀ rfl
  have hc := congrArg (fun ψ => ψ.app (op ⦋0⦌) z) (pullback.condition :
    (pullback.fst _ _ : Data f hB ⟶ _) ≫ _ = pullback.snd _ _ ≫ _)
  simp only [NatTrans.comp_app_apply, hly] at hc
  have e₁ : (fun i : Fin ((Y.unop.shape 0).len + 1) => w i.castSucc) =
      fun i => hB (joinFamily (n := (Y.unop.shape 0).len) f a i) := by
    refine OrderedElements.val_injective (orderedBarFunctor E)
      (b := DeltaN.addMarked.op.obj Y) (nerveEquiv.symm.injective ?_)
    refine hw₁.symm.trans ((congrArg ((arrowEnd _ 0).app _) (congrArg Prod.fst hc).symm).trans ?_)
    refine (congrArg (fun ψ => ψ.app (op ⦋0⦌) ((leftModuleOfFunctor.arrow (orderedBarProj B)
      (monoidalMap f)).app _ l)) (map_arrowEnd (monoidalMap hB) 0)).trans ?_
    refine (congrArg ((monoidalMap hB).app (op ⦋0⦌)) ((congrArg (fun ψ => ψ.app (op ⦋0⦌)
      ((pullback.snd _ _ : Tensored f ⟶ _).app _ l)) (toFamilies_markedSource B)).symm.trans
        (congrArg ((nerveMap (markedSource B)).app _) hfam))).trans ?_
    exact ComposableArrows.ext₀ rfl
  have e₂ : w (Fin.last _) = κ :=
    congrFun (OrderedElements.val_injective _ (nerveEquiv.symm.injective
      (((scalar_val E κ).symm.trans (congrArg Prod.snd hc)).trans hw₂))).symm (0 : Fin 1)
  refine ⟨(⟨Y, a⟩, κ), ?_, hX, ?_⟩
  · refine (congrArg ((toModulePairs E f).app _) hly).trans ?_
    exact toModulePairs_app f ha.symm
  · rw [hw₃, e₁, e₂]
    rfl

/-- The squares end at the images multiplied by the kernels. -/
theorem Data.output_eq :
    Data.toPairs f hB ≫ nerveMap (pulledFunctor f hB) ≫ ofFamilies E =
      (pullback.snd _ _ : Data f hB ⟶ _) ≫ transformSquares.output (orderedBarProj E) := by
  refine (cancel_mono (familiesIso E).hom).1 ?_
  simp only [Category.assoc]
  erw [(familiesIso E).inv_hom_id, Category.comp_id]
  refine OrderedElements.nerve_hom_ext _ ?_ fun z => ?_
  · simp only [Category.assoc]
    erw [toFamilies_familiesBase]
    refine Eq.trans ?_ (Data.base f hB)
    rw [← toFamilies_familiesBase B, ← reassoc_of% (tensoredIso_hom_join f),
      ← reassoc_of% (toModulePairs_fst (E := E) f)]
    rfl
  · obtain ⟨x, hx, -, hx'⟩ := Data.exists_eq f hB z
    simp only [NatTrans.comp_app_apply]
    rw [hx]
    exact (nerveMap_app_mk₀ _ _).trans hx'.symm

include hR comm in
/-- The inequalities do not move what is left after forgetting the marked element. -/
theorem pushComparison_markedTarget :
    nerveHomotopy (pushComparison f g hB hC hR comm) ≫ nerveMap (markedTarget E) =
      fst _ _ ≫ nerveMap (pulledFunctor f hB ⋙ markedTarget E) := by
  have hobj : ∀ x, (pushedFunctor f g hB hC hR comm ⋙ markedTarget E).obj x =
      (pulledFunctor f hB ⋙ markedTarget E).obj x := fun x => by
    refine congrArg (OrderedElements.mk _) ((MonoidNerve.barMap_δ_last E _).trans
      (Eq.trans (funext fun i => ?_) (MonoidNerve.barMap_δ_last E _).symm))
    exact pushed_castSucc f g hB hC hR comm x.1.val x.2 i
  have e : pushedFunctor f g hB hC hR comm ⋙ markedTarget E =
      pulledFunctor f hB ⋙ markedTarget E := OrderedElements.functor_ext _ rfl hobj
  rw [nerveHomotopy_whiskerRight]
  refine OrderedElements.nerve_hom_ext _ ?_ fun ⟨p, t⟩ => ?_
  · rw [nerveHomotopy_whiskerRight, Category.assoc]
    exact (nerveHomotopy_congr (β := 𝟙 (pulledFunctor f hB ⋙ markedTarget E ⋙ OrderedElements.π _))
      rfl rfl fun _ => HEq.rfl).trans (nerveHomotopy_id _)
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective p
    fin_cases i
    · exact ((congrArg (fun ψ : nerve (ModulePairs f E) ⟶ Total E =>
        ψ.app (op ⦋0⦌) (nerveEquiv.symm x)) (ι₀_nerveHomotopy (Functor.whiskerRight
          (pushComparison f g hB hC hR comm) (markedTarget E)))).trans
            (congrArg (fun F => (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm x)) e))
    · exact congrArg (fun ψ : nerve (ModulePairs f E) ⟶ Total E =>
        ψ.app (op ⦋0⦌) (nerveEquiv.symm x)) (ι₁_nerveHomotopy (Functor.whiskerRight
          (pushComparison f g hB hC hR comm) (markedTarget E)))

/-- The inequalities `hC (R (hB b * k)) ≤ hB b * k` on the data of the transform. -/
def pushTransformation : Data f hB ⊗ Δ[1] ⟶ (selfTensored (orderedBarProj E) : SSet.{0}) :=
  Data.toPairs f hB ▷ Δ[1] ≫ nerveHomotopy (pushComparison f g hB hC hR comm) ≫ ofFamilies E

theorem ι₀_pushTransformation :
    ι₀ ≫ pushTransformation f g hB hC hR comm ≫ (selfTensored (orderedBarProj E)).ι =
      pullback.fst _ _ ≫ pushPull f g hB hC hR comm ≫
        leftModuleOfFunctor.arrow (orderedBarProj C) (monoidalMap g) ≫
          (ihom (Δ[1] : SSet.{0})).map (monoidalMap hC) := by
  have h₁ : (tensoredIso g).inv ≫ leftModuleOfFunctor.arrow (orderedBarProj C) (monoidalMap g) =
      nerveMap (OrderedElements.mapFunctor (join g)) ≫ familiesArrow C := by
    rw [leftModuleOfFunctor.arrow, reassoc_of% (tensoredIso_inv_snd g), ofFamilies,
      Subcomplex.lift_ι]
  rw [pushTransformation, Category.assoc, Category.assoc, ι₀_comp_assoc,
    reassoc_of% (ι₀_nerveHomotopy _), ofFamilies, Subcomplex.lift_ι, pushPull]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, familiesArrow_homMap]
  rfl

theorem ι₁_pushTransformation :
    ι₁ ≫ pushTransformation f g hB hC hR comm =
      pullback.snd _ _ ≫ transformSquares.output (orderedBarProj E) := by
  rw [pushTransformation, ι₁_comp_assoc, reassoc_of% (ι₁_nerveHomotopy _), Data.output_eq]

theorem pushTransformation_toOperad :
    pushTransformation f g hB hC hR comm ≫ selfTensored.toOperad (orderedBarProj E) =
      fst _ _ ≫ pullback.snd _ _ ≫ transformSquares.output (orderedBarProj E) ≫
        selfTensored.toOperad (orderedBarProj E) := by
  rw [pushTransformation]
  simp only [Category.assoc]
  rw [ofFamilies_toOperad, pushComparison_markedTarget, whiskerRight_fst_assoc,
    ← reassoc_of% (Data.output_eq f hB), ofFamilies_toOperad]
  rfl

include hR comm in
/-- The components of the inequalities: over `[0]` they go from the image of `R (hB b * k)` to
`hB b * k`. -/
theorem exists_component {z : (Data f hB) _⦋0⦌}
    (hz : (selfTensored.toBase (orderedBarProj E)).app _
      ((transformSquares.output (orderedBarProj E)).app _
        ((pullback.snd _ _ : Data f hB ⟶ _).app _ z)) = NDelta.pt (fun _ => ⦋0⦌)) :
    ∃ (b : B) (k : E), (leftModuleOfFunctor.source (orderedBarProj C) (monoidalMap g)).app _
          ((pushPull f g hB hC hR comm).app _ ((pullback.fst _ _ : Data f hB ⟶ _).app _ z)) =
        (OrderedAction.scalar C (R (hB b * k))).1 ∧
      ∃ e : (Total E) _⦋1⦌, SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫
          pushTransformation f g hB hC hR comm ≫ selfTensored.source (orderedBarProj E)) = e ∧
        (Total E).δ 0 e = (OrderedAction.scalar E (hB b * k)).1 ∧
        (Total E).δ 1 e = (monoidalMap hC).app _ (OrderedAction.scalar C (R (hB b * k))).1 ∧
        (orderedBarProj E).app _ e = (NDelta.{0} 1).σ 0 (NDelta.corolla 1) := by
  obtain ⟨⟨⟨X, a, b⟩, k⟩, hx, hX, -⟩ := Data.exists_eq f hB z
  obtain rfl : X = op (DeltaN.of fun _ => ⦋0⦌) := nerveEquiv.symm.injective (hX.symm.trans hz)
  change Fin 0 → A at a
  have he : SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫
      pushTransformation f g hB hC hR comm ≫ selfTensored.source (orderedBarProj E)) =
      ComposableArrows.mk₁ ((markedSource E).map ((pushComparison f g hB hC hR comm).app
        ((⟨op (DeltaN.of fun _ => ⦋0⦌), a, b⟩, k) : ModulePairs f E))) := by
    rw [pushTransformation, Category.assoc, Category.assoc, ofFamilies_source,
      lift_whiskerRight_assoc, const_comp, hx, ← Category.assoc, SSet.yonedaEquiv_comp,
      component_nerveHomotopy]
    exact nerveMap_app_mk₁ _ _
  refine ⟨b, k, ?_, _, rfl, ?_, ?_, ?_⟩
  · refine (congrArg (fun ψ => ψ.app (op ⦋0⦌) ((pullback.fst _ _ : Data f hB ⟶ _).app _ z))
      (pushPull_source f g hB hC hR comm)).trans ?_
    refine (congrArg ((nerveMap _).app (op ⦋0⦌)) hx).trans
      ((nerveMap_app_mk₀ _ _).trans ((scalar_eq _).trans ?_))
    exact congrArg (fun c => (OrderedAction.scalar C c).1)
      (joinFamily_last (n := 0) g (a, push f g hB hC hR k b))
  · rw [he]
    refine Eq.trans (b := nerveEquiv.symm (⟨op (DeltaN.corolla 1), mulLast (n := 0) k
      fun i => hB (joinFamily (n := 0) f (a, b) i)⟩ : OrderedElements (orderedBarFunctor E)))
      (ComposableArrows.ext₀ rfl) ((scalar_eq _).trans ?_)
    refine congrArg (fun x => (OrderedAction.scalar E x).1) ((if_pos rfl).trans ?_)
    exact congrArg (fun c => hB c * k) (joinFamily_last (n := 0) f (a, b))
  · rw [he]
    refine Eq.trans ?_ (congrArg ((monoidalMap hC).app (op ⦋0⦌)) ((scalar_eq _).trans
      (congrArg (fun c => (OrderedAction.scalar C c).1)
        (joinFamily_last (n := 0) g (a, push f g hB hC hR k b)))))
    exact ComposableArrows.ext₀ rfl
  · rw [he]
    exact (nerveMap_app_mk₁ _ _).trans (ComposableArrows.ext₁ rfl rfl (by
      change DeltaN.addMarked.op.map (𝟙 _) = _
      simp; rfl))

end FurtherTheory.IntegralTransform.Ordered
