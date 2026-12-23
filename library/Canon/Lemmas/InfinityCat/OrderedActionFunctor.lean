import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.OperadFibration
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.OrderedMonoidBar
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.CoconeSpaceMap
import Mathlib.Algebra.Order.AddTorsor

/-!
# The action of an ordered monoid on a partial order over the bar construction

For a monoid `G` with a monotone product, acting monotonically on a partial order `X`, the action
functor sends `[k]` to `G^k × X` and a monotone map `φ` from `[m]` to `[k]` to the bar map on the
first factor and `x ↦ (g (φ m) * ⋯ * g (k - 1)) • x` on the second.  The nerve of its ordered
elements projects to the bar construction of `G`; its fibres over `[0]` and `[1]` are the nerves
of `X` and, in the bar construction, of `G`.

## Main results

* `InfinityCat.OrderedAction.proj G X`: the projection to the monoidal infinity-category of `G`.
* `InfinityCat.OrderedAction.smulMap G X`: the map `g • x` of the fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace OrderedAction

open MonoidBar

variable (G X : Type u) [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

variable {G X}

/-- The map of the action functor of a monotone map. -/
def actMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (x : (Fin k → G) × X) :
    (Fin m → G) × X :=
  (barMap φ x.1, segProd x.1 (φ (Fin.last m)) k • x.2)

omit [PartialOrder G] [MulLeftMono G] [MulRightMono G] [PartialOrder X] [IsOrderedSMul G X] in
theorem actMap_id {k : ℕ} (x : (Fin k → G) × X) : actMap OrderHom.id x = x := by
  refine Prod.ext (barMap_id x.1) ?_
  change segProd x.1 k k • x.2 = x.2
  rw [segProd_self, one_smul]

omit [PartialOrder G] [MulLeftMono G] [MulRightMono G] [PartialOrder X] [IsOrderedSMul G X] in
theorem actMap_comp {l m k : ℕ} (ψ : Fin (l + 1) →o Fin (m + 1))
    (φ : Fin (m + 1) →o Fin (k + 1)) (x : (Fin k → G) × X) :
    actMap (φ.comp ψ) x = actMap ψ (actMap φ x) := by
  refine Prod.ext (barMap_comp ψ φ x.1) ?_
  change segProd x.1 (φ (ψ (Fin.last l))) k • x.2 =
    segProd (barMap φ x.1) (ψ (Fin.last l)) m • segProd x.1 (φ (Fin.last m)) k • x.2
  rw [segProd_barMap φ x.1 _ m (Fin.is_le _) le_rfl, ← mul_smul]
  congr 1
  exact (segProd_mul x.1 (Fin.le_def.1 (φ.monotone (Fin.le_last _))) (Fin.is_le _)).symm

theorem monotone_actMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) :
    Monotone (actMap φ : (Fin k → G) × X → (Fin m → G) × X) :=
  fun _ _ h => ⟨monotone_barMap φ h.1,
    (IsOrderedSMul.smul_le_smul_left _ _ h.2 _).trans
      (IsOrderedSMul.smul_le_smul_right _ _ (segProd_le_segProd h.1 _ _) _)⟩

variable (G X)

/-- The action functor, with values in partial orders. -/
def actFunctor : (DeltaN.{u} 1)ᵒᵖ ⥤ PartOrd.{u} where
  obj Y := PartOrd.of ((Fin (Y.unop.shape 0).len → G) × X)
  map f := PartOrd.ofHom ⟨actMap (f.unop 0).toOrderHom, monotone_actMap _⟩
  map_id _ := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x => actMap_id x))
  map_comp f g := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x =>
    actMap_comp (g.unop 0).toOrderHom (f.unop 0).toOrderHom x))

/-- Forgetting the element of `X`. -/
def forgetElement : OrderedElements (actFunctor G X) ⥤ OrderedElements (orderedBarFunctor G) where
  obj x := ⟨x.base, x.val.1⟩
  map f := ⟨f.1, f.2.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The left action of the monoidal category `G` on `X`. -/
abbrev proj : nerve (OrderedElements (actFunctor G X)) ⟶
    nerve (OrderedElements (orderedBarFunctor G)) :=
  nerveMap (forgetElement G X)

theorem proj_comp : proj G X ≫ orderedBarProj G =
    nerveMap (OrderedElements.π (actFunctor G X)) :=
  rfl

/-- The object `[k]` of the base. -/
abbrev level (k : ℕ) : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋k⦌)

/-- Isomorphisms of ordered elements carry the one element to the other. -/
theorem map_eq_of_isIso {B : Type u} [Category.{0} B] {F : B ⥤ PartOrd.{u}}
    {x y : OrderedElements F} (f : x ⟶ y) [IsIso f] : F.map f.1 x.val = y.val := by
  refine le_antisymm f.2 ?_
  have h := (F.map f.1).hom.monotone (inv f).2
  refine le_trans (le_of_eq ?_) h
  rw [OrderedElements.map_map_apply]
  have h' : (inv f).1 ≫ f.1 = 𝟙 y.base := congrArg Subtype.val (IsIso.inv_hom_id f)
  rw [h', F.map_id]
  rfl

/-- The projection to the monoidal category is an isofibration. -/
theorem isIsofibration_proj : IsIsofibration (proj G X) := by
  refine ⟨inferInstance, inferInstance, innerFibration_nerveMap _, fun x y f hf => ?_⟩
  obtain ⟨⟨b, g, m⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨⟨b', g'⟩, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨w, hfw⟩ : ∃ w : (⟨b, g⟩ : OrderedElements (orderedBarFunctor G)) ⟶ ⟨b', g'⟩,
      f.edge = ComposableArrows.mk₁ w := by
    refine ⟨nerve.homEquiv (Edge.mk f.edge (f.src_eq.trans (ComposableArrows.ext₀ rfl))
      f.tgt_eq : (nerve _).Edge (nerveEquiv.symm _) (nerveEquiv.symm _)), ?_⟩
    exact (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply _)).symm
  have : IsIso w := by
    have := (nerve.nonempty_invStruct_iff f).1 hf
    rwa [hfw] at this
  obtain ⟨⟨w', hw'⟩, hid, hid'⟩ := this
  have hg : (orderedBarFunctor G).map w.1 g = g' := by
    have : IsIso w := ⟨⟨w', hw'⟩, hid, hid'⟩
    exact map_eq_of_isIso w
  have h1 : w.1 ≫ w' = 𝟙 b := congrArg Subtype.val hid
  have h2 : w' ≫ w.1 = 𝟙 b' := congrArg Subtype.val hid'
  let z : OrderedElements (actFunctor G X) := ⟨b', (actFunctor G X).map w.1 (g, m)⟩
  let e : (⟨b, g, m⟩ : OrderedElements (actFunctor G X)) ⟶ z := ⟨w.1, le_rfl⟩
  have hback : (actFunctor G X).map w' z.val ≤ (g, m) := by
    refine le_of_eq ((OrderedElements.map_map_apply _ _ _ _).trans ?_)
    rw [h1, CategoryTheory.Functor.map_id]
    rfl
  have : IsIso e := ⟨⟨w', hback⟩, Subtype.ext h1, Subtype.ext h2⟩
  refine ⟨nerveEquiv.symm z, nerve.edgeMk e, nerve.nonempty_invStruct_edgeMk e, ?_⟩
  rw [hfw]
  refine (nerveMap_app_mk₁ _ _).trans ?_
  have key : ∀ (c : (orderedBarFunctor G).obj b') (_ : c = g')
      (v : (⟨b, g⟩ : OrderedElements (orderedBarFunctor G)) ⟶ ⟨b', c⟩),
      v.1 = w.1 → ComposableArrows.mk₁ v = ComposableArrows.mk₁ w := by
    rintro _ rfl v hv
    rw [Subtype.ext hv]
  exact key _ hg _ rfl

/-- The coCartesian edges go to coCartesian edges. -/
theorem isCoCartesianEdge_proj (e : (nerve (OrderedElements (actFunctor G X))) _⦋1⦌)
    (he : IsCoCartesianEdge (proj G X ≫ orderedBarProj G) e) :
    IsCoCartesianEdge (orderedBarProj G) ((proj G X).app _ e) := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [nerveMap_app_mk₁]
  exact (OrderedElements.isCoCartesianEdge_iff _ _).2
    (congrArg Prod.fst ((OrderedElements.isCoCartesianEdge_iff _ f).1 he))

/-- The functor of the inclusion of the last vertex forgets the family. -/
theorem map_lastVertex (k : ℕ) (x : (Fin k → G) × X) :
    ((actFunctor G X).map (Y := level 0)
      (Quiver.Hom.op (X := DeltaN.of fun _ => ⦋0⦌) (Y := DeltaN.of fun _ => ⦋k⦌)
        fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)) x).2 = x.2 := by
  change segProd x.1 k k • x.2 = x.2
  rw [segProd_self, one_smul]

/-! ### Vertices of fibres -/

section Vertices

variable {B : Type u} [Category.{0} B] {F : B ⥤ PartOrd.{u}} {b : B}

/-- The element of a vertex of the fibre over `b`. -/
noncomputable def fibreVal
    (v : (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌) :
    F.obj b :=
  (nerveEquiv ((OrderedElements.fibreIso F b).inv.app _ v)).val

variable (F b) in
/-- The vertex of the fibre over `b` of an element. -/
noncomputable def fibrePt (a : F.obj b) :
    (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌ :=
  (OrderedElements.fibreIso F b).hom.app _ (nerveEquiv.symm ⟨a⟩)

theorem fibrePt_val (a : F.obj b) :
    (fibrePt F b a).1 = ComposableArrows.mk₀ (⟨b, a⟩ : OrderedElements F) :=
  ComposableArrows.ext₀ rfl

theorem fibreVal_fibrePt (a : F.obj b) : fibreVal (fibrePt F b a) = a := by
  have h : (OrderedElements.fibreIso F b).inv.app _ (fibrePt F b a) = nerveEquiv.symm ⟨a⟩ :=
    congrFun (congrArg (fun φ : nerve (OrderedElements.Fibre F b) ⟶ _ => ⇑(φ.app (op ⦋0⦌)))
      (OrderedElements.fibreIso F b).hom_inv_id) (nerveEquiv.symm ⟨a⟩)
  exact (congrArg (fun s => (nerveEquiv s).val) h).trans rfl

theorem fibrePt_fibreVal
    (v : (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) : SSet.{u}) _⦋0⦌) :
    fibrePt F b (fibreVal v) = v :=
  (congrArg ((OrderedElements.fibreIso F b).hom.app (op ⦋0⦌))
    (nerveEquiv.symm_apply_apply ((OrderedElements.fibreIso F b).inv.app _ v))).trans
      (congrFun (congrArg (fun φ : (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) :
          SSet.{u}) ⟶ _ => ⇑(φ.app (op ⦋0⦌))) (OrderedElements.fibreIso F b).inv_hom_id) v)

theorem pushMap_fibrePt {b' : B} (f : b ⟶ b') (a : F.obj b) :
    (OrderedElements.pushMap F f).app _ (fibrePt F b a) = fibrePt F b' (F.map f a) := by
  have h : (OrderedElements.fibreIso F b).inv.app _ (fibrePt F b a) = nerveEquiv.symm ⟨a⟩ :=
    congrFun (congrArg (fun φ : nerve (OrderedElements.Fibre F b) ⟶ _ => ⇑(φ.app (op ⦋0⦌)))
      (OrderedElements.fibreIso F b).hom_inv_id) (nerveEquiv.symm ⟨a⟩)
  refine congrArg ((OrderedElements.fibreIso F b').hom.app (op ⦋0⦌)) ?_
  refine (congrArg ((nerveMap (OrderedElements.pushFunctor F f)).app (op ⦋0⦌)) h).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- An associated functor carries an element to its image. -/
theorem app_fibrePt {b' : B} {f : b ⟶ b'}
    {Φ : (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) : SSet.{u}) ⟶
      fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b')}
    (hΦ : IsAssociatedFunctor (nerveMap (OrderedElements.π F)) (nerve.edgeMk f) Φ)
    (a : F.obj b) : Φ.app _ (fibrePt F b a) = fibrePt F b' (F.map f a) := by
  obtain ⟨e, he₁, he₀, hp, hco⟩ := hΦ.exists_isCoCartesianEdge (fibrePt F b a)
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨y', hy'⟩ : ∃ y', Φ.app _ (fibrePt F b a) = fibrePt F b' y' :=
    ⟨_, (fibrePt_fibreVal _).symm⟩
  rw [hy'] at he₀ ⊢
  rw [fibrePt_val] at he₀ he₁
  obtain rfl : x = ⟨b, a⟩ := congrArg (fun s : ComposableArrows _ 0 => s.obj 0) he₁
  obtain rfl : y = ⟨b', y'⟩ := congrArg (fun s : ComposableArrows _ 0 => s.obj 0) he₀
  rw [nerveMap_app_mk₁] at hp
  obtain rfl : g.1 = f := eq_of_heq (congr_arg_heq (fun s => ComposableArrows.hom s) hp)
  rw [(OrderedElements.isCoCartesianEdge_iff F g).1 hco]

/-- An associated functor is the map of fibres of the morphism. -/
theorem eq_pushMap {b' : B} {f : b ⟶ b'}
    {Φ : (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) : SSet.{u}) ⟶
      fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b')}
    (hΦ : IsAssociatedFunctor (nerveMap (OrderedElements.π F)) (nerve.edgeMk f) Φ) :
    Φ = OrderedElements.pushMap F f := by
  refine (cancel_mono (OrderedElements.fibreIso F b').inv).1
    (nerve_hom_ext_of_isThin fun v => ?_)
  obtain ⟨a, rfl⟩ : ∃ a, fibrePt F b a = v := ⟨_, fibrePt_fibreVal v⟩
  exact congrArg (fun w => (OrderedElements.fibreIso F b').inv.app _ w)
    ((app_fibrePt hΦ a).trans (pushMap_fibrePt f a).symm)

/-- Naturally equivalent maps into a fibre are equal. -/
theorem eq_of_areNaturallyEquivalent {K : SSet.{u}}
    {f g : K ⟶ (fibre (nerveMap (OrderedElements.π F)) (nerveEquiv.symm b) : SSet.{u})}
    (h : AreNaturallyEquivalent f g) : f = g :=
  (cancel_mono (OrderedElements.fibreIso F b).inv).1 (eq_of_areNaturallyEquivalent_nerve
    (fun _ _ e => OrderedElements.Fibre.ext (le_antisymm e.hom.down e.inv.down))
    (h.comp_right _))

end Vertices

/-! ### The Segal condition -/

/-- The inclusion of the last vertex of `[k]`. -/
abbrev lastHom (k : ℕ) : level.{u} k ⟶ level 0 :=
  Quiver.Hom.op (X := DeltaN.of fun _ => ⦋0⦌) (Y := DeltaN.of fun _ => ⦋k⦌)
    fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)

/-- A family and a marked element. -/
def splitFunctor (k : ℕ) : OrderedElements.Fibre (actFunctor G X) (level.{u} k) ⥤
    OrderedElements.Fibre (orderedBarFunctor G) (level.{u} k) ×
      OrderedElements.Fibre (actFunctor G X) (level.{u} 0) :=
  Functor.prod' { obj := fun x => ⟨x.val.1⟩, map := fun h => ⟨h.down.1⟩ }
    (OrderedElements.pushFunctor (actFunctor G X) (lastHom.{u} k))

/-- A family with a marked element. -/
def pairFunctor (k : ℕ) : OrderedElements.Fibre (orderedBarFunctor G) (level.{u} k) ×
      OrderedElements.Fibre (actFunctor G X) (level.{u} 0) ⥤
    OrderedElements.Fibre (actFunctor G X) (level.{u} k) where
  obj x := ⟨(x.1.val, x.2.val.2)⟩
  map h := ⟨⟨h.1.down, h.2.down.2⟩⟩

/-- The fibre of the action over `[k]`. -/
abbrev actFibre (k : ℕ) : SSet.{u} :=
  fibre (nerveMap (OrderedElements.π (actFunctor G X))) (nerveEquiv.symm (level.{u} k))

/-- The fibre of the monoidal category over `[k]`. -/
abbrev barFibre (k : ℕ) : SSet.{u} :=
  fibre (orderedBarProj G) (nerveEquiv.symm (level.{u} k))

/-- The family of an object over `[k]`. -/
noncomputable def familyMap (k : ℕ) : actFibre G X k ⟶ barFibre G k :=
  fibreMap (p := nerveMap (OrderedElements.π (actFunctor G X))) (q := orderedBarProj G)
    (proj G X) rfl _

theorem segal_isIso (k : ℕ) :
    IsIso (lift (familyMap G X k)
      (OrderedElements.pushMap (actFunctor G X) (lastHom.{u} k))) := by
  have : Quiver.IsThin (OrderedElements.Fibre (orderedBarFunctor G) (level.{u} k) ×
      OrderedElements.Fibre (actFunctor G X) (level.{u} 0)) := fun _ _ =>
    ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have h1 : IsIso (nerveMap (splitFunctor G X k)) := by
    refine ⟨nerveMap (pairFunctor G X k), nerve_hom_ext_of_isThin fun v => ?_,
      nerve_hom_ext_of_isThin fun v => ?_⟩
    · refine ComposableArrows.ext₀ (OrderedElements.Fibre.ext ?_)
      exact Prod.ext rfl (map_lastVertex G X k _)
    · refine ComposableArrows.ext₀ (Prod.ext rfl (OrderedElements.Fibre.ext ?_))
      exact Prod.ext (funext fun i => i.elim0) (map_lastVertex G X k _)
  have key : (OrderedElements.fibreIso (actFunctor G X) (level.{u} k)).hom ≫
      lift (familyMap G X k) (OrderedElements.pushMap (actFunctor G X) (lastHom.{u} k)) =
      nerveMap (splitFunctor G X k) ≫ (nerveProdIso _ _).hom ≫
        ((OrderedElements.fibreIso (orderedBarFunctor G) (level.{u} k)).hom ⊗ₘ
          (OrderedElements.fibreIso (actFunctor G X) (level.{u} 0)).hom) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono (Subcomplex.ι _)).1 ?_
      simp only [Category.assoc, lift_fst]
      rfl
    · simp only [Category.assoc, lift_snd, OrderedElements.pushMap,
        Iso.hom_inv_id_assoc]
      rfl
  have h3 : IsIso ((OrderedElements.fibreIso (actFunctor G X) (level.{u} k)).hom ≫
      lift (familyMap G X k) (OrderedElements.pushMap (actFunctor G X) (lastHom.{u} k))) :=
    key ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      ((tensorIso (OrderedElements.fibreIso (orderedBarFunctor G) (level.{u} k))
        (OrderedElements.fibreIso (actFunctor G X) (level.{u} 0))).isIso_hom))
  exact IsIso.of_isIso_comp_left (OrderedElements.fibreIso (actFunctor G X) (level.{u} k)).hom _

/-! ### The action functor -/

/-- The morphism of `0 ↦ i`. -/
abbrev endHom (i : Fin 2) : level.{u} 1 ⟶ level 0 :=
  Quiver.Hom.op (X := DeltaN.of fun _ => ⦋0⦌) (Y := DeltaN.of fun _ => ⦋1⦌)
    fun _ => SimplexCategory.δ i

theorem lastHom_one : lastHom.{u} 1 = endHom 0 := by
  refine congrArg Quiver.Hom.op (funext fun _ => ?_)
  ext i
  fin_cases i
  rfl

/-- The object of the monoidal category at `g`. -/
noncomputable def scalar (g : G) : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) _⦋0⦌ :=
  fibrePt (orderedBarFunctor G) (level.{u} 1) fun _ => g

/-- The object of the tensored category at `x`. -/
noncomputable def elementPt (x : X) :
    (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) _⦋0⦌ :=
  fibrePt (actFunctor G X) (level.{u} 0) (fun i => i.elim0, x)

theorem exists_scalar (v : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) _⦋0⦌) :
    ∃ g, scalar G g = v := by
  obtain ⟨a, rfl⟩ : ∃ a, fibrePt (orderedBarFunctor G) (level.{u} 1) a = v :=
    ⟨_, fibrePt_fibreVal v⟩
  exact ⟨a (0 : Fin 1), congrArg (fibrePt _ _)
    (funext fun i => congrArg a (Subsingleton.elim (0 : Fin 1) i))⟩

theorem exists_elementPt
    (v : (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) _⦋0⦌) :
    ∃ x, elementPt G X x = v := by
  obtain ⟨a, rfl⟩ : ∃ a, fibrePt (actFunctor G X) (level.{u} 0) a = v := ⟨_, fibrePt_fibreVal v⟩
  exact ⟨a.2, congrArg (fibrePt _ _) (Prod.ext (funext fun i => i.elim0) rfl)⟩

theorem scalar_injective : Function.Injective (scalar G) := fun g g' h => by
  have := ((fibreVal_fibrePt (F := orderedBarFunctor G) (b := level.{u} 1) _).symm.trans
    (congrArg fibreVal h)).trans (fibreVal_fibrePt _)
  exact congrFun this (0 : Fin 1)

theorem elementPt_injective : Function.Injective (elementPt G X) := fun x x' h => by
  have := ((fibreVal_fibrePt (F := actFunctor G X) (b := level.{u} 0) _).symm.trans
    (congrArg fibreVal h)).trans (fibreVal_fibrePt _)
  exact congrArg Prod.snd this

/-- The action. -/
noncomputable def smulMap : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
    (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) ⟶
      tensoredUnderlying (orderedBarProj G) (proj G X) :=
  @CategoryTheory.inv _ _ _ _
    (lift (familyMap G X 1) (OrderedElements.pushMap (actFunctor G X) (lastHom.{u} 1)))
    (segal_isIso G X 1) ≫
    OrderedElements.pushMap (actFunctor G X) (endHom.{u} 1)

theorem lift_smulMap :
    lift (familyMap G X 1) (OrderedElements.pushMap (actFunctor G X) (lastHom.{u} 1)) ≫
      smulMap G X = OrderedElements.pushMap (actFunctor G X) (endHom.{u} 1) :=
  @IsIso.hom_inv_id_assoc _ _ _ _ _ (segal_isIso G X 1) _ _

theorem familyMap_fibrePt (k : ℕ) (a : (actFunctor G X).obj (level.{u} k)) :
    (familyMap G X k).app _ (fibrePt (actFunctor G X) (level.{u} k) a) =
      fibrePt (orderedBarFunctor G) (level.{u} k) a.1 :=
  Subtype.ext (((congrArg ((proj G X).app (op ⦋0⦌)) (fibrePt_val a)).trans
    (ComposableArrows.ext₀ rfl)).trans (fibrePt_val (F := orderedBarFunctor G) a.1).symm)

/-- The action of `g` on `x` is `g • x`. -/
theorem smulMap_app (g : G) (x : X) :
    (smulMap G X).app _ (scalar G g, elementPt G X x) = elementPt G X (g • x) := by
  let a : (actFunctor G X).obj (level.{u} 1) := (fun _ => g, x)
  have h := congrFun (congrArg (fun φ : actFibre G X 1 ⟶ _ => ⇑(φ.app (op ⦋0⦌)))
    (lift_smulMap G X)) (fibrePt (actFunctor G X) (level.{u} 1) a)
  have h1 : ((familyMap G X 1).app (op ⦋0⦌) (fibrePt (actFunctor G X) (level.{u} 1) a),
      (OrderedElements.pushMap (actFunctor G X) (lastHom.{u} 1)).app (op ⦋0⦌)
        (fibrePt (actFunctor G X) (level.{u} 1) a)) = (scalar G g, elementPt G X x) := by
    refine Prod.ext (familyMap_fibrePt G X 1 a) ((pushMap_fibrePt _ a).trans ?_)
    exact congrArg (fibrePt _ _) (Prod.ext (funext fun i => i.elim0) (map_lastVertex G X 1 a))
  refine ((congrArg ((smulMap G X).app (op ⦋0⦌)) h1).symm.trans h).trans
    ((pushMap_fibrePt _ a).trans (congrArg (fibrePt _ _)
      (Prod.ext (funext fun i => i.elim0) ?_)))
  change segProd (fun _ : Fin 1 => g) 0 1 • x = g • x
  rw [segProd_succ _ 0 Nat.one_pos]

/-! ### The fibres as nerves of partial orders -/

/-- The map of nerves of a functor between categories with morphisms in different universes. -/
def chainMap {C D : Type u} [Category.{u} C] [Category.{0} D] (F : C ⥤ D) :
    nerve C ⟶ nerve D where
  app _ := ↾fun σ => σ ⋙ F
  naturality _ _ _ := rfl

/-- The map of nerves of a functor between categories with morphisms in different universes. -/
def chainMap' {C D : Type u} [Category.{u} C] [Category.{0} D] (F : D ⥤ C) :
    nerve D ⟶ nerve C where
  app _ := ↾fun σ => σ ⋙ F
  naturality _ _ _ := rfl

/-- An element of `G` as an object over `[1]`. -/
def scalarFunctor : G ⥤ OrderedElements.Fibre (orderedBarFunctor G) (level.{u} 1) where
  obj g := ⟨fun _ => g⟩
  map h := ⟨fun _ => h.le⟩

/-- The element of `G` of an object over `[1]`. -/
def scalarValue : OrderedElements.Fibre (orderedBarFunctor G) (level.{u} 1) ⥤ G where
  obj v := v.val (0 : Fin 1)
  map h := homOfLE (h.down (0 : Fin 1))

/-- The underlying infinity-category of the monoidal category `G` is the nerve of `G`. -/
noncomputable def scalarIso : nerve G ≅ (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) :=
  { hom := chainMap (scalarFunctor G)
    inv := chainMap' (scalarValue G)
    hom_inv_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ rfl
    inv_hom_id := nerve_hom_ext_of_isThin fun v => ComposableArrows.ext₀
      (OrderedElements.Fibre.ext (funext fun i =>
        congrArg (v.obj 0).val (Subsingleton.elim (α := Fin 1) (0 : Fin 1) i))) } ≪≫
    OrderedElements.fibreIso (orderedBarFunctor G) (level.{u} 1)

/-- An element of `X` as an object over `[0]`. -/
def elementFunctor : X ⥤ OrderedElements.Fibre (actFunctor G X) (level.{u} 0) where
  obj x := ⟨(fun i => i.elim0, x)⟩
  map h := ⟨⟨fun i => i.elim0, h.le⟩⟩

/-- The element of `X` of an object over `[0]`. -/
def elementValue : OrderedElements.Fibre (actFunctor G X) (level.{u} 0) ⥤ X where
  obj v := v.val.2
  map h := homOfLE h.down.2

/-- The underlying infinity-category of the action is the nerve of `X`. -/
noncomputable def elementIso :
    nerve X ≅ (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) :=
  { hom := chainMap (elementFunctor G X)
    inv := chainMap' (elementValue G X)
    hom_inv_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ rfl
    inv_hom_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀
      (OrderedElements.Fibre.ext (Prod.ext (funext fun i => i.elim0) rfl)) } ≪≫
    OrderedElements.fibreIso (actFunctor G X) (level.{u} 0)

theorem scalarIso_hom_app (g : G) :
    (scalarIso G).hom.app (op ⦋0⦌) (nerveEquiv.symm g : (nerve G) _⦋0⦌) = scalar G g :=
  congrArg ((OrderedElements.fibreIso (orderedBarFunctor G) (level.{u} 1)).hom.app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

theorem elementIso_hom_app (x : X) :
    (elementIso G X).hom.app (op ⦋0⦌) (nerveEquiv.symm x : (nerve X) _⦋0⦌) = elementPt G X x :=
  congrArg ((OrderedElements.fibreIso (actFunctor G X) (level.{u} 0)).hom.app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

theorem scalarIso_inv_app (g : G) :
    (scalarIso G).inv.app _ (scalar G g) = nerveEquiv.symm g := by
  rw [← scalarIso_hom_app]
  exact (scalarIso G).hom_inv_id_app_apply (op ⦋0⦌) _

theorem elementIso_inv_app (x : X) :
    (elementIso G X).inv.app _ (elementPt G X x) = nerveEquiv.symm x := by
  rw [← elementIso_hom_app]
  exact (elementIso G X).hom_inv_id_app_apply (op ⦋0⦌) _

omit [MulLeftMono G] [MulRightMono G] in
theorem monotone_smul_left (x : X) : Monotone fun g : G => g • x :=
  fun g g' h => IsOrderedSMul.smul_le_smul_right g g' h x

omit [MulLeftMono G] [MulRightMono G] in
theorem monotone_smul_right (g : G) : Monotone fun x : X => g • x :=
  fun x x' h => IsOrderedSMul.smul_le_smul_left x x' h g

/-- The action with the element fixed. -/
theorem lift_const_elementPt_smulMap (x : X) :
    lift (𝟙 (deltaUnderlying 1 (orderedBarProj G) : SSet.{u})) (SSet.const (elementPt G X x)) ≫
      smulMap G X = (scalarIso G).inv ≫ nerveMap (monotone_smul_left G X x).functor ≫
        (elementIso G X).hom := by
  refine (cancel_mono (elementIso G X).inv).1 (nerve_hom_ext_of_isThin fun v => ?_)
  obtain ⟨g, rfl⟩ := exists_scalar G v
  refine congrArg ((elementIso G X).inv.app (op ⦋0⦌)) ?_
  refine Eq.trans ?_ ((congrArg (fun w => (elementIso G X).hom.app (op ⦋0⦌)
    ((nerveMap (monotone_smul_left G X x).functor).app (op ⦋0⦌) w))
      (scalarIso_inv_app G g)).symm)
  refine Eq.trans ?_ ((congrArg ((elementIso G X).hom.app (op ⦋0⦌))
    (show _ = nerveEquiv.symm (g • x) from ComposableArrows.ext₀ rfl)).trans
      (elementIso_hom_app G X (g • x))).symm
  exact (congrArg (fun w => (smulMap G X).app (op ⦋0⦌) (scalar G g, w))
    (const_app_vertex (elementPt G X x) (scalar G g))).trans (smulMap_app G X g x)

/-- The action with the scalar fixed. -/
theorem lift_const_scalar_smulMap (g : G) :
    lift (SSet.const (scalar G g))
        (𝟙 (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u})) ≫ smulMap G X =
      (elementIso G X).inv ≫ nerveMap (monotone_smul_right G X g).functor ≫
        (elementIso G X).hom := by
  refine (cancel_mono (elementIso G X).inv).1 (nerve_hom_ext_of_isThin fun v => ?_)
  obtain ⟨x, rfl⟩ := exists_elementPt G X v
  refine congrArg ((elementIso G X).inv.app (op ⦋0⦌)) ?_
  refine Eq.trans ?_ ((congrArg (fun w => (elementIso G X).hom.app (op ⦋0⦌)
    ((nerveMap (monotone_smul_right G X g).functor).app (op ⦋0⦌) w))
      (elementIso_inv_app G X x)).symm)
  refine Eq.trans ?_ ((congrArg ((elementIso G X).hom.app (op ⦋0⦌))
    (show _ = nerveEquiv.symm (g • x) from ComposableArrows.ext₀ rfl)).trans
      (elementIso_hom_app G X (g • x))).symm
  exact (congrArg (fun w => (smulMap G X).app (op ⦋0⦌) (w, elementPt G X x))
    (const_app_vertex (scalar G g) (elementPt G X x))).trans (smulMap_app G X g x)

/-- A map of nerves of preorders that is conjugate to one that preserves all least upper bounds
preserves small colimits exactly when that one does. -/
theorem preservesSmallColimits_conj_iff.{w} {C D : SSet.{u}} {P Q : Type u} [PartialOrder P]
    [PartialOrder Q] (e : nerve P ≅ C) (e' : nerve Q ≅ D) (f : nerve P ⟶ nerve Q) :
    SSet.PreservesSmallColimits.{w} (e.inv ≫ f ≫ e'.hom) ↔ SSet.PreservesSmallColimits.{w} f := by
  constructor
  · intro h K hK p c hc
    have h' := (mapsToColimit_of_isIso e.hom hc).comp fun c' hc' =>
      (h K hK _ c' hc').comp fun _ hc'' => mapsToColimit_of_isIso e'.inv hc''
    rwa [Category.assoc, Category.assoc, e'.hom_inv_id, Category.comp_id,
      e.hom_inv_id_assoc] at h'
  · intro h K hK p c hc
    exact (mapsToColimit_of_isIso e.inv hc).comp fun c' hc' =>
      (h K hK _ c' hc').comp fun _ hc'' => mapsToColimit_of_isIso e'.hom hc''

end OrderedAction

end InfinityCat
