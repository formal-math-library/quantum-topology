import Canon.Lemmas.FurtherTheory.RelativeTensor.Contraction
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.OrderedBarEnds
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.BarContraction.Decalage
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The two-sided bar construction of an ordered monoid and its contraction

The bar construction of the regular actions of an ordered monoid `G` is the nerve of the ordered
elements of one functor, with value `G^k × G × G` at `[k]`.  Adjoining the last entry to the family
is an endofunctor of these elements, with natural morphisms to the identity and to the product of
all entries that carry elements to their images.  So the product of `G` is universal among the
balanced functors.

## Main definitions and results

* `FurtherTheory.OrderedTwoSided.twoSidedFunctor G`
* `FurtherTheory.OrderedTwoSided.isPullback_twoSided`: its elements are the bar construction.
* `FurtherTheory.OrderedTwoSided.shift`, `FurtherTheory.OrderedTwoSided.shiftToId`,
  `FurtherTheory.OrderedTwoSided.shiftToProduct`: the extra degeneracy.
* `FurtherTheory.OrderedTwoSided.isEquivalence_balancedRestriction_cutMap`: the universal property.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.OrderedTwoSided

open InfinityCat InfinityCat.MonoidBar FurtherTheory.StableRelativeTensor.OrderedBar
open InfinityCat.OrderedAction (level actFunctor proj)

section Families

variable {M : Type u} [Monoid M]

/-- Ordered products do not see an entry adjoined after them. -/
theorem segProd_snoc_of_le {k : ℕ} (a : Fin k → M) (y : M) (i : ℕ) {j : ℕ} (hj : j ≤ k) :
    segProd (Fin.snoc a y : Fin (k + 1) → M) i j = segProd a i j := by
  unfold segProd
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have ht' : t < k := by
    have := List.mem_range'_1.1 ht
    omega
  rw [dif_pos (by omega), dif_pos ht']
  exact Fin.snoc_castSucc (α := fun _ => M) y a ⟨t, ht'⟩

/-- An ordered product up to an adjoined last entry. -/
theorem segProd_snoc_last {k : ℕ} (a : Fin k → M) (y : M) {i : ℕ} (hi : i ≤ k) :
    segProd (Fin.snoc a y : Fin (k + 1) → M) i (k + 1) = segProd a i k * y := by
  rw [← segProd_mul _ hi (Nat.le_succ k), segProd_snoc_of_le a y i le_rfl,
    segProd_succ _ k (Nat.lt_succ_self k)]
  exact congrArg _ (Fin.snoc_last (α := fun _ => M) y a)

end Families

variable {G : Type u} [Monoid G]

/-- The map of the two-sided bar construction of a monotone map: the scalars before its image
multiply the first entry, those after it the last. -/
def twoSidedMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (v : (Fin k → G) × (G × G)) :
    (Fin m → G) × (G × G) :=
  (barMap φ v.1, (v.2.1 * segProd v.1 0 (φ 0), segProd v.1 (φ (Fin.last m)) k * v.2.2))

/-- The identity maps a family to itself. -/
theorem twoSidedMap_id {k : ℕ} (v : (Fin k → G) × (G × G)) : twoSidedMap OrderHom.id v = v := by
  refine Prod.ext (barMap_id v.1) (Prod.ext ?_ ?_)
  · change v.2.1 * segProd v.1 0 0 = v.2.1
    rw [segProd_self, mul_one]
  · change segProd v.1 k k * v.2.2 = v.2.2
    rw [segProd_self, one_mul]

/-- The maps of the two-sided bar construction compose contravariantly. -/
theorem twoSidedMap_comp {l m k : ℕ} (ψ : Fin (l + 1) →o Fin (m + 1))
    (φ : Fin (m + 1) →o Fin (k + 1)) (v : (Fin k → G) × (G × G)) :
    twoSidedMap (φ.comp ψ) v = twoSidedMap ψ (twoSidedMap φ v) := by
  refine Prod.ext (barMap_comp ψ φ v.1) (Prod.ext ?_ ?_)
  · change v.2.1 * segProd v.1 0 (φ (ψ 0)) =
      v.2.1 * segProd v.1 0 (φ 0) * segProd (barMap φ v.1) 0 (ψ 0)
    rw [segProd_barMap φ v.1 0 _ (Nat.zero_le _) (Fin.is_le _), mul_assoc]
    congr 1
    exact (segProd_mul v.1 (Nat.zero_le _) (Fin.le_def.1 (φ.monotone (Fin.zero_le _)))).symm
  · change segProd v.1 (φ (ψ (Fin.last l))) k * v.2.2 =
      segProd (barMap φ v.1) (ψ (Fin.last l)) m * (segProd v.1 (φ (Fin.last m)) k * v.2.2)
    rw [segProd_barMap φ v.1 _ m (Fin.is_le _) le_rfl, ← mul_assoc]
    congr 1
    exact (segProd_mul v.1 (Fin.le_def.1 (φ.monotone (Fin.le_last _))) (Fin.is_le _)).symm

variable [LinearOrder G] [MulLeftMono G] [MulRightMono G]

attribute [local instance] isOrderedSMul_self

/-- The maps of the two-sided bar construction are monotone. -/
theorem monotone_twoSidedMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) :
    Monotone (twoSidedMap φ : (Fin k → G) × (G × G) → (Fin m → G) × (G × G)) :=
  fun _ _ h => ⟨monotone_barMap φ h.1, mul_le_mul' h.2.1 (segProd_le_segProd h.1 _ _),
    mul_le_mul' (segProd_le_segProd h.1 _ _) h.2.2⟩

variable (G)

/-- The two-sided bar construction of the regular actions, with values in partial orders. -/
def twoSidedFunctor : (DeltaN.{u} 1)ᵒᵖ ⥤ PartOrd.{u} where
  obj Y := PartOrd.of ((Fin (Y.unop.shape 0).len → G) × (G × G))
  map f := PartOrd.ofHom ⟨twoSidedMap (f.unop 0).toOrderHom, monotone_twoSidedMap _⟩
  map_id _ := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x => twoSidedMap_id x))
  map_comp f g := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x =>
    twoSidedMap_comp (g.unop 0).toOrderHom (f.unop 0).toOrderHom x))

/-- Forgetting the last entry. -/
def toRight : OrderedElements (twoSidedFunctor G) ⥤ OrderedElements (rightFunctor G) where
  obj x := ⟨x.base, (x.val.1, x.val.2.1)⟩
  map f := ⟨f.1, ⟨f.2.1, f.2.2.1⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the first entry. -/
def toLeft : OrderedElements (twoSidedFunctor G) ⥤ OrderedElements (actFunctor G G) where
  obj x := ⟨x.base, (x.val.1, x.val.2.2)⟩
  map f := ⟨f.1, ⟨f.2.1, f.2.2.2⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {G}

/-- Morphisms of the right and of the left action with one image move the last entry
monotonically over the base of the first. -/
theorem segProd_mul_le {x y : OrderedElements (rightFunctor G)}
    {x' y' : OrderedElements (actFunctor G G)} (f : x ⟶ y) (f' : x' ⟶ y')
    (hx : (forgetFirst G).obj x = (InfinityCat.OrderedAction.forgetElement G G).obj x')
    (hy : (forgetFirst G).obj y = (InfinityCat.OrderedAction.forgetElement G G).obj y')
    (hf : (forgetFirst G).map f = eqToHom hx ≫
      (InfinityCat.OrderedAction.forgetElement G G).map f' ≫ eqToHom hy.symm) :
    (twoSidedFunctor G).map f.1 (x.val.1, (x.val.2, x'.val.2)) ≤
      (y.val.1, (y.val.2, y'.val.2)) := by
  obtain ⟨b, a, x⟩ := x
  obtain ⟨c, d, y⟩ := y
  obtain ⟨b', a', x'⟩ := x'
  obtain ⟨c', d', y'⟩ := y'
  obtain ⟨rfl, rfl⟩ : b = b' ∧ HEq a a' := by injection hx; exact ⟨‹_›, ‹_›⟩
  obtain ⟨rfl, rfl⟩ : c = c' ∧ HEq d d' := by injection hy; exact ⟨‹_›, ‹_›⟩
  obtain ⟨f, h⟩ := f
  obtain ⟨f', h'⟩ := f'
  obtain rfl : f = f' := (show f = 𝟙 b ≫ f' ≫ 𝟙 c from congrArg Subtype.val hf).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨h.1, h.2, h'.2⟩

/-- **The bar construction of the regular actions** is the nerve of the elements of one functor. -/
theorem isPullback_twoSided :
    IsPullback (nerveMap (toRight G)) (nerveMap (toLeft G)) (rightProj G) (proj G G) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows (OrderedElements (twoSidedFunctor G)) Δ.unop.len at s t
    change s ⋙ toRight G = t ⋙ toRight G at h₁
    change s ⋙ toLeft G = t ⋙ toLeft G at h₂
    refine OrderedElements.functor_ext _
      (congrArg (· ⋙ OrderedElements.π (rightFunctor G)) h₁) fun i => ?_
    have hr := Functor.congr_obj h₁ i
    have hl := Functor.congr_obj h₂ i
    change (toRight G).obj (s.obj i) = (toRight G).obj (t.obj i) at hr
    change (toLeft G).obj (s.obj i) = (toLeft G).obj (t.obj i) at hl
    generalize s.obj i = x at hr hl
    generalize t.obj i = y at hr hl
    obtain ⟨b, a, x, x'⟩ := x
    obtain ⟨c, d, y, y'⟩ := y
    obtain ⟨rfl, hd⟩ : b = c ∧ HEq (a, x) (d, y) := by injection hr; exact ⟨‹_›, ‹_›⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_of_heq hd)
    obtain ⟨-, rfl⟩ : True ∧ x' = y' := by
      injection hl with _ h
      exact ⟨trivial, (Prod.ext_iff.1 h).2⟩
    rfl
  · intro σ τ h
    change ComposableArrows (OrderedElements (rightFunctor G)) Δ.unop.len at σ
    change ComposableArrows (OrderedElements (actFunctor G G)) Δ.unop.len at τ
    change σ ⋙ forgetFirst G = τ ⋙ InfinityCat.OrderedAction.forgetElement G G at h
    have hobj := Functor.congr_obj h
    let ρ : ComposableArrows (OrderedElements (twoSidedFunctor G)) Δ.unop.len :=
      OrderedElements.lift (twoSidedFunctor G) (σ ⋙ OrderedElements.π (rightFunctor G))
        (fun i => ((σ.obj i).val.1, ((σ.obj i).val.2, (τ.obj i).val.2)))
        fun {i j} f => segProd_mul_le (σ.map f) (τ.map f) (hobj i) (hobj j)
          (Functor.congr_hom h f)
    refine ⟨ρ, OrderedElements.functor_ext _ rfl fun _ => rfl, OrderedElements.functor_ext _
      (congrArg (· ⋙ OrderedElements.π (orderedBarFunctor G)) h) fun i => ?_⟩
    have hi := hobj i
    change (⟨(σ.obj i).base, ((σ.obj i).val.1, (τ.obj i).val.2)⟩ :
      OrderedElements (actFunctor G G)) = τ.obj i
    change (forgetFirst G).obj (σ.obj i) =
      (InfinityCat.OrderedAction.forgetElement G G).obj (τ.obj i) at hi
    generalize σ.obj i = x at hi
    generalize τ.obj i = y at hi
    obtain ⟨b, a, x⟩ := x
    obtain ⟨c, d, y⟩ := y
    obtain ⟨rfl, rfl⟩ : b = c ∧ HEq a d := by injection hi; exact ⟨‹_›, ‹_›⟩
    rfl

/-! ### The extra degeneracy -/

/-- The product of all entries of an element. -/
def total {k : ℕ} (v : (Fin k → G) × (G × G)) : G :=
  v.2.1 * segProd v.1 0 k * v.2.2

/-- The family with its last entry adjoined and one in its place. -/
def shiftVal {k : ℕ} (v : (Fin k → G) × (G × G)) : (Fin (k + 1) → G) × (G × G) :=
  (Fin.snoc v.1 v.2.2, (v.2.1, 1))

omit [LinearOrder G] [MulLeftMono G] [MulRightMono G] in
/-- Adjoining the last entry is natural in the interval with a further last vertex. -/
theorem twoSidedMap_shiftVal {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    (ψ : Fin (m + 2) →o Fin (k + 2)) (h : ∀ i : Fin (m + 1), ψ i.castSucc = (φ i).castSucc)
    (h' : ψ (Fin.last (m + 1)) = Fin.last (k + 1)) (v : (Fin k → G) × (G × G)) :
    twoSidedMap ψ (shiftVal v) = shiftVal (twoSidedMap φ v) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
  · change segProd (Fin.snoc v.1 v.2.2 : Fin (k + 1) → G) (ψ i.castSucc) (ψ i.succ) =
      (Fin.snoc (barMap φ v.1) (segProd v.1 (φ (Fin.last m)) k * v.2.2) : Fin (m + 1) → G) i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.succ_last, h', h]
      exact segProd_snoc_last v.1 v.2.2 (Fin.is_le (φ (Fin.last m)))
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, h, h]
      exact segProd_snoc_of_le v.1 v.2.2 _ (Fin.is_le (φ i.succ))
  · change v.2.1 * segProd (Fin.snoc v.1 v.2.2 : Fin (k + 1) → G) 0 (ψ 0) =
      v.2.1 * segProd v.1 0 (φ 0)
    rw [show ψ 0 = (φ 0).castSucc from h 0]
    exact congrArg _ (segProd_snoc_of_le v.1 v.2.2 0 (Fin.is_le (φ 0)))
  · change segProd (Fin.snoc v.1 v.2.2 : Fin (k + 1) → G) (ψ (Fin.last (m + 1))) (k + 1) * 1 = 1
    rw [h', Fin.val_last, segProd_self, mul_one]

omit [MulLeftMono G] [MulRightMono G] in
/-- Adjoining the last entry is monotone. -/
theorem monotone_shiftVal {k : ℕ} :
    Monotone (shiftVal : (Fin k → G) × (G × G) → (Fin (k + 1) → G) × (G × G)) := by
  intro v v' h
  refine ⟨fun i => ?_, h.2.1, le_rfl⟩
  change (Fin.snoc v.1 v.2.2 : Fin (k + 1) → G) i ≤ (Fin.snoc v'.1 v'.2.2 : Fin (k + 1) → G) i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using h.2.2
  | cast i => simpa only [Fin.snoc_castSucc] using h.1 i

/-- The maps of the bar construction over adjoined last vertices commute with adjoining the last
entry. -/
theorem map_addMarked_shiftVal {b c : (DeltaN.{u} 1)ᵒᵖ} (f : b ⟶ c)
    (v : (twoSidedFunctor G).obj b) :
    (twoSidedFunctor G).map (DeltaN.addMarked.op.map f) (shiftVal v) =
      shiftVal ((twoSidedFunctor G).map f v) :=
  twoSidedMap_shiftVal (f.unop 0).toOrderHom (SimplexCategory.addTop.map (f.unop 0)).toOrderHom
    (SimplexCategory.addTop_map_apply_castSucc _) (SimplexCategory.addTop_map_apply_last _) v

variable (G) in
/-- Adjoining the last entry to the family, over the interval with a further last vertex. -/
def shift : OrderedElements (twoSidedFunctor G) ⥤ OrderedElements (twoSidedFunctor G) where
  obj x := ⟨DeltaN.addMarked.op.obj x.base, shiftVal x.val⟩
  map {x _} f := ⟨DeltaN.addMarked.op.map f.1,
    (map_addMarked_shiftVal f.1 x.val).le.trans (monotone_shiftVal f.2)⟩
  map_id _ := Subtype.ext (DeltaN.addMarked.op.map_id _)
  map_comp _ _ := Subtype.ext (DeltaN.addMarked.op.map_comp _ _)

/-- Leaving out the last vertex gives the element back. -/
theorem map_skipMarked_shiftVal {b : (DeltaN.{u} 1)ᵒᵖ} (v : (twoSidedFunctor G).obj b) :
    (twoSidedFunctor G).map ((NatTrans.op DeltaN.skipMarked.{u}).app b) (shiftVal v) = v := by
  let k := (b.unop.shape 0).len
  let φ : Fin (k + 1) → Fin (k + 2) := (Fin.last (k + 1)).succAbove
  have hφ : ∀ i, (φ i : ℕ) = i := fun i => congrArg Fin.val (Fin.succAbove_last_apply i)
  let a : Fin k → G := v.1
  let x : G := v.2.1
  let y : G := v.2.2
  refine Prod.ext (funext fun i : Fin k => ?_) (Prod.ext ?_ ?_)
  · change segProd (Fin.snoc a y : Fin (k + 1) → G) (φ i.castSucc) (φ i.succ) = a i
    rw [hφ, hφ, Fin.val_castSucc, Fin.val_succ, segProd_snoc_of_le a y i i.isLt]
    exact segProd_succ a i i.isLt
  · change x * segProd (Fin.snoc a y : Fin (k + 1) → G) 0 (φ 0) = x
    rw [hφ, Fin.val_zero, segProd_self, mul_one]
  · change segProd (Fin.snoc a y : Fin (k + 1) → G) (φ (Fin.last k)) (k + 1) * 1 = y
    rw [hφ, Fin.val_last, segProd_snoc_last a y le_rfl, segProd_self, one_mul, mul_one]

/-- The product of all entries, over the last vertex. -/
theorem map_lastVertex_shiftVal {b : (DeltaN.{u} 1)ᵒᵖ} (v : (twoSidedFunctor G).obj b) :
    (twoSidedFunctor G).map (DeltaN.lastVertex.app b) (shiftVal v) =
      (fun i => i.elim0, (total v, 1)) := by
  let k := (b.unop.shape 0).len
  let a : Fin k → G := v.1
  let x : G := v.2.1
  let y : G := v.2.2
  refine Prod.ext (funext fun i => i.elim0) (Prod.ext ?_ ?_)
  · change x * segProd (Fin.snoc a y : Fin (k + 1) → G) 0 (k + 1) = x * segProd a 0 k * y
    rw [segProd_snoc_last a y (Nat.zero_le k), mul_assoc]
  · change segProd (Fin.snoc a y : Fin (k + 1) → G) (k + 1) (k + 1) * 1 = 1
    rw [segProd_self, mul_one]

variable (G) in
/-- The element with one entry `g`, over `[0]`. -/
def unitSection : G ⥤ OrderedElements (twoSidedFunctor G) where
  obj g := ⟨level.{u} 0, (fun i => i.elim0, (g, 1))⟩
  map {g g'} h := ⟨𝟙 _, by
    have h' : ((fun i => i.elim0, (g, 1)) : (Fin 0 → G) × (G × G)) ≤ (fun i => i.elim0, (g', 1)) :=
      ⟨fun i => i.elim0, h.le, le_rfl⟩
    rw [CategoryTheory.Functor.map_id]
    exact h'⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (Category.comp_id _).symm

/-- Forgetting the adjoined vertex, from the shifted element to the element. -/
def shiftToId : shift G ⟶ 𝟭 (OrderedElements (twoSidedFunctor G)) where
  app x := ⟨(NatTrans.op DeltaN.skipMarked.{u}).app x.base, (map_skipMarked_shiftVal x.val).le⟩
  naturality _ _ f := Subtype.ext
    ((NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _).naturality f.1)

omit [LinearOrder G] [MulLeftMono G] [MulRightMono G] in
/-- The maps of the bar construction keep the product of all entries. -/
theorem total_twoSidedMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    (v : (Fin k → G) × (G × G)) : total (twoSidedMap φ v) = total v := by
  change v.2.1 * segProd v.1 0 (φ 0) * segProd (barMap φ v.1) 0 m *
    (segProd v.1 (φ (Fin.last m)) k * v.2.2) = v.2.1 * segProd v.1 0 k * v.2.2
  rw [segProd_barMap φ v.1 0 m (Nat.zero_le _) le_rfl, ← mul_assoc, mul_assoc v.2.1,
    mul_assoc v.2.1]
  congr 2
  refine Eq.trans ?_ (segProd_mul v.1 (Nat.zero_le _) (Fin.is_le (φ (Fin.last m))))
  congr 1
  exact segProd_mul v.1 (Nat.zero_le _) (Fin.le_def.1 (φ.monotone (Fin.zero_le _)))

/-- The product of all entries is monotone. -/
theorem total_le_total {k : ℕ} {v v' : (Fin k → G) × (G × G)} (h : v ≤ v') : total v ≤ total v' :=
  mul_le_mul' (mul_le_mul' h.2.1 (segProd_le_segProd h.1 _ _)) h.2.2

/-- Along a morphism of elements the product of all entries grows. -/
theorem total_le {x y : OrderedElements (twoSidedFunctor G)} (f : x ⟶ y) :
    total x.val ≤ total y.val :=
  (total_twoSidedMap (f.1.unop 0).toOrderHom x.val).symm.le.trans (total_le_total f.2)

variable (G) in
/-- The element of the product of all entries. -/
def productFunctor : OrderedElements (twoSidedFunctor G) ⥤ OrderedElements (twoSidedFunctor G) where
  obj x := ⟨level.{u} 0, (fun i => i.elim0, (total x.val, 1))⟩
  map {x y} f := ⟨𝟙 _, by
    have h : ((fun i => i.elim0, (total x.val, 1)) : (Fin 0 → G) × (G × G)) ≤
      (fun i => i.elim0, (total y.val, 1)) := ⟨fun i => i.elim0, total_le f, le_rfl⟩
    rw [CategoryTheory.Functor.map_id]
    exact h⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (Category.comp_id _).symm

/-- Keeping the adjoined vertex, from the shifted element to the product of all entries. -/
def shiftToProduct : shift G ⟶ productFunctor G where
  app x := ⟨DeltaN.lastVertex.app x.base, (map_lastVertex_shiftVal x.val).le⟩
  naturality _ _ f := Subtype.ext (DeltaN.lastVertex.naturality f.1)

/-! ### The contraction of the bar construction -/

/-- Edges that are coCartesian over an isomorphic total space are coCartesian. -/
theorem isCoCartesianEdge_hom_app {X Y B : SSet.{u}} (i : X ≅ Y) (q : Y ⟶ B) {e : X _⦋1⦌}
    (he : IsCoCartesianEdge (i.hom ≫ q) e) : IsCoCartesianEdge q (i.hom.app _ e) := by
  intro n σ₀ τ hσ hτ
  obtain ⟨σ, h₁, h₂⟩ := he n (σ₀ ≫ i.inv) τ
    (by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact hσ)
    ((congrArg (i.inv.app _) hτ).trans (Iso.hom_inv_id_app_apply _ _ _))
  refine ⟨σ ≫ i.hom, ?_, (Category.assoc _ _ _).trans h₂⟩
  exact (congrArg (· ≫ i.hom) h₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (σ₀ ≫ ·) i.inv_hom_id).trans (Category.comp_id _)))

variable (G) in
/-- The bar construction of the regular actions as a nerve of ordered elements. -/
noncomputable def barIso : nerve (OrderedElements (twoSidedFunctor G)) ≅ regularBar G :=
  (isPullback_twoSided (G := G)).isoPullback

variable (G) in
/-- The elements lie over the simplex category as the bar construction does. -/
theorem barIso_hom_barToBase :
    (barIso G).hom ≫ barToBase (orderedBarProj G) (rightProj G) (proj G G) =
      nerveMap (OrderedElements.π (twoSidedFunctor G)) := by
  rw [barToBase, ← Category.assoc]
  exact congrArg (· ≫ rightProj G ≫ orderedBarProj G)
    (isPullback_twoSided (G := G)).isoPullback_hom_fst

/-- A morphism that carries the one element to the other is coCartesian in the bar
construction. -/
theorem isCoCartesianEdge_barIso {x y : OrderedElements (twoSidedFunctor G)} (f : x ⟶ y)
    (hf : (twoSidedFunctor G).map f.1 x.val = y.val) :
    IsCoCartesianEdge (barToBase (orderedBarProj G) (rightProj G) (proj G G))
      ((barIso G).hom.app _ (ComposableArrows.mk₁ f)) := by
  refine isCoCartesianEdge_hom_app _ _ ?_
  rw [barIso_hom_barToBase]
  exact (OrderedElements.isCoCartesianEdge_iff (twoSidedFunctor G) f).2 hf

variable (G) in
/-- The functor `g ↦ g ⊗ 1` to the bar construction. -/
noncomputable def unitMap : nerve G ⟶ regularBar G :=
  InfinityCat.OrderedAction.chainMap (unitSection G) ≫ (barIso G).hom

variable (G) in
/-- The product is monotone in two variables. -/
theorem mul_mono (x x' y y' : G) (hx : x ≤ x') (hy : y ≤ y') : x * y ≤ x' * y' :=
  mul_le_mul' hx hy

omit [MulLeftMono G] [MulRightMono G] in
/-- All cuts of a family have its product as their product. -/
theorem leastCut_mul {k : ℕ} (a : Fin k → G) (x y : G) :
    leastCut (· * ·) a x y = total (a, (x, y)) := by
  have h : ∀ i, cutAt (· * ·) a x y i = total (a, (x, y)) := fun i => by
    change x * segProd a 0 i * (segProd a i k * y) = x * segProd a 0 k * y
    rw [← mul_assoc, mul_assoc x, segProd_mul a (Nat.zero_le _) (Fin.is_le _)]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (h 0).le)
    (Finset.le_inf' _ _ fun i _ => (h i).ge)

/-- The value of the product on an element of the bar construction. -/
theorem cutMap_barIso (z : (nerve (OrderedElements (twoSidedFunctor G))) _⦋0⦌) :
    nerveEquiv ((cutMap (mul_mono G)).app _ ((barIso G).hom.app _ z)) =
      total (nerveEquiv z).val := by
  refine (toNerve_app_vertex _ (cutVal_le (mul_mono G)) _).trans ?_
  have hr : rightVal G ((barIso G).hom.app _ z) = (toRight G).obj (nerveEquiv z) :=
    congrArg (fun φ : nerve (OrderedElements (twoSidedFunctor G)) ⟶
      nerve (OrderedElements (rightFunctor G)) => nerveEquiv (φ.app (op ⦋0⦌) z))
      (isPullback_twoSided (G := G)).isoPullback_hom_fst
  have hl : leftVal G ((barIso G).hom.app _ z) = (toLeft G).obj (nerveEquiv z) :=
    congrArg (fun φ : nerve (OrderedElements (twoSidedFunctor G)) ⟶
      nerve (OrderedElements (actFunctor G G)) => nerveEquiv (φ.app (op ⦋0⦌) z))
      (isPullback_twoSided (G := G)).isoPullback_hom_snd
  rw [cutVal, hr, hl]
  exact leastCut_mul _ _ _

variable (G) in
/-- The elements `g ⊗ 1` have product `g`. -/
theorem unitMap_comp_cutMap : unitMap G ≫ cutMap (mul_mono G) = 𝟙 (nerve G) := by
  refine nerve_hom_ext_of_isThin fun z => nerveEquiv.injective ?_
  refine (cutMap_barIso ((InfinityCat.OrderedAction.chainMap (unitSection G)).app _ z)).trans ?_
  change nerveEquiv z * segProd (fun i : Fin 0 => i.elim0) 0 0 * 1 = nerveEquiv z
  rw [segProd_self, mul_one, mul_one]

variable (G) in
/-- Replacing an element of the bar construction by the product of its entries. -/
theorem nerveMap_productFunctor :
    nerveMap (productFunctor G) ≫ (barIso G).hom =
      (barIso G).hom ≫ cutMap (mul_mono G) ≫ unitMap G := by
  rw [unitMap, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (barIso G).hom) (OrderedElements.nerve_hom_ext _ rfl fun z =>
    ComposableArrows.ext₀ (congrArg (unitSection G).obj (cutMap_barIso z).symm))

/-- The homotopy of the bar construction of a transformation of functors to its elements. -/
noncomputable def barHomotopy {F F' : OrderedElements (twoSidedFunctor G) ⥤
    OrderedElements (twoSidedFunctor G)} (θ : F ⟶ F') : regularBar G ⊗ Δ[1] ⟶ regularBar G :=
  (barIso G).inv ▷ Δ[1] ≫ nerveHomotopy θ ≫ (barIso G).hom

section

variable {F F' : OrderedElements (twoSidedFunctor G) ⥤ OrderedElements (twoSidedFunctor G)}
  (θ : F ⟶ F')

/-- The homotopy starts at the first functor. -/
theorem ι₀_barHomotopy :
    ι₀ ≫ barHomotopy θ = (barIso G).inv ≫ nerveMap F ≫ (barIso G).hom :=
  congrArg ((barIso G).inv ≫ · ≫ (barIso G).hom) (ι₀_nerveHomotopy θ)

/-- The homotopy ends at the second functor. -/
theorem ι₁_barHomotopy :
    ι₁ ≫ barHomotopy θ = (barIso G).inv ≫ nerveMap F' ≫ (barIso G).hom :=
  congrArg ((barIso G).inv ≫ · ≫ (barIso G).hom) (ι₁_nerveHomotopy θ)

/-- The homotopy has coCartesian components when the transformation carries elements to their
images. -/
theorem isCoCartesianEdge_barHomotopy
    (h : ∀ x, (twoSidedFunctor G).map (θ.app x).1 (F.obj x).val = (F'.obj x).val)
    (v : (regularBar G) _⦋0⦌) :
    IsCoCartesianEdge (barToBase (orderedBarProj G) (rightProj G) (proj G G))
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ barHomotopy θ)) := by
  let x := nerveEquiv ((barIso G).inv.app _ v)
  have e : lift (SSet.const v) (𝟙 Δ[1]) ≫ barHomotopy θ =
      (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ nerveHomotopy θ) ≫ (barIso G).hom := by
    have hx : (SSet.const v : Δ[1] ⟶ _) ≫ (barIso G).inv = SSet.const (nerveEquiv.symm x) :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (Equiv.symm_apply_apply _ _).symm)
    rw [← hx]
    rfl
  rw [e, SSet.yonedaEquiv_comp, component_nerveHomotopy]
  exact isCoCartesianEdge_barIso (θ.app x) (h x)

end

/-- A balanced functor that preserves colimits in each variable preserves them along `g ↦ g ⊗ 1`. -/
theorem preservesSmallColimits_unitMap_comp {E : SSet.{u}} [Quasicategory E]
    {F : regularBar G ⟶ E}
    (hF : IsBalancedCocontinuous.{w} (orderedBarProj G) (rightProj G) (proj G G) F) :
    SSet.PreservesSmallColimits.{w} (unitMap G ≫ F) := by
  obtain ⟨-, H, hH, e⟩ := hF
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋0⦌
  have hs : unitMap G ≫ barToBase (orderedBarProj G) (rightProj G) (proj G G) = SSet.const s := by
    rw [unitMap, Category.assoc, barIso_hom_barToBase]
    rfl
  let j := Subcomplex.lift (unitMap G) (range_le_fibre _ s _ hs)
  have hj : j ≫ (fibre (barToBase (orderedBarProj G) (rightProj G) (proj G G)) s).ι = unitMap G :=
    Subcomplex.lift_ι _ _
  have hj' : j ≫ barEnds (orderedBarProj G) (rightProj G) (proj G G) =
      (firstIso G).hom ≫ lift (𝟙 _) (SSet.const (InfinityCat.OrderedAction.elementPt G G 1)) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
    refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (Subcomplex.ι _)).1 ?_)
      ((cancel_mono (Subcomplex.ι _)).1 ?_)
    · refine (congrArg (j ≫ ·) ((congrArg (· ≫ _) (lift_fst _ _)).trans
        (Subcomplex.lift_ι _ _))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.fst _ _) hj).trans ?_))
      refine (Category.assoc _ _ _).trans ((congrArg
        (InfinityCat.OrderedAction.chainMap (unitSection G) ≫ ·)
          (isPullback_twoSided (G := G)).isoPullback_hom_fst).trans ?_)
      exact (congrArg (InfinityCat.OrderedAction.chainMap (firstFunctor G) ≫ ·)
        (OrderedElements.fibreIso_hom_ι (rightFunctor G) (level.{u} 0))).symm
    · refine (congrArg (j ≫ ·) ((congrArg (· ≫ _) (lift_snd _ _)).trans
        (Subcomplex.lift_ι _ _))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.snd _ _) hj).trans ?_))
      refine (Category.assoc _ _ _).trans ((congrArg
        (InfinityCat.OrderedAction.chainMap (unitSection G) ≫ ·)
          (isPullback_twoSided (G := G)).isoPullback_hom_snd).trans ?_)
      have hpt : (SSet.const (InfinityCat.OrderedAction.elementPt G G 1) : nerve G ⟶ _) ≫
          (tensoredUnderlying (orderedBarProj G) (proj G G)).ι = SSet.const (ComposableArrows.mk₀
            (⟨level.{u} 0, (fun i => i.elim0, 1)⟩ : OrderedElements (actFunctor G G))) :=
        (SSet.const_comp _ _).trans (congrArg SSet.const
          (InfinityCat.OrderedAction.fibrePt_val (F := actFunctor G G) (b := level.{u} 0) _))
      exact hpt.symm
  have e' := e.comp_left j
  rw [← Category.assoc, hj, ← Category.assoc, hj', Category.assoc] at e'
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e').2 ?_
  exact PresentableObj.preservesSmallColimits_comp
    (fun K _ p c hc => mapsToColimit_of_isIso (firstIso G).hom hc) (hH.1 _)

variable (G) in
/-- The transformation that leaves out the adjoined vertex ends at the identity. -/
theorem ι₁_shiftToId : ι₁ ≫ barHomotopy shiftToId = 𝟙 (regularBar G) :=
  (ι₁_barHomotopy _).trans (Iso.inv_hom_id _)

variable (G) in
/-- The transformation that multiplies the entries ends at the elements `g ⊗ 1`. -/
theorem ι₁_shiftToProduct :
    ι₁ ≫ barHomotopy shiftToProduct = cutMap (mul_mono G) ≫ unitMap G :=
  (ι₁_barHomotopy _).trans ((congrArg ((barIso G).inv ≫ ·)
    (nerveMap_productFunctor G)).trans (Iso.inv_hom_id_assoc _ _))

section

variable {E : SSet.{u}} [Quasicategory E] {F : regularBar G ⟶ E}
  (hF : ∀ e, IsCoCartesianEdge (barToBase (orderedBarProj G) (rightProj G) (proj G G)) e →
    InfinityCat.IsInvertibleEdge (Edge.mk' (F.app _ e)))

include hF

/-- A functor that inverts the coCartesian edges is determined by its values at `g ⊗ 1`. -/
theorem areNaturallyEquivalent_cutMap_comp :
    AreNaturallyEquivalent (cutMap (mul_mono G) ≫ unitMap G ≫ F) F := by
  have h := areNaturallyEquivalent_of_inverts hF (h₁ := barHomotopy shiftToProduct)
    (h₂ := barHomotopy shiftToId) ((ι₀_barHomotopy _).trans (ι₀_barHomotopy _).symm)
    (isCoCartesianEdge_barHomotopy _ fun x => map_lastVertex_shiftVal x.val)
    (isCoCartesianEdge_barHomotopy _ fun x => map_skipMarked_shiftVal x.val)
  rwa [reassoc_of% ι₁_shiftToProduct G, reassoc_of% ι₁_shiftToId G] at h

/-- A functor that inverts the coCartesian edges and has initial values at `g ⊗ 1` has initial
values. -/
theorem isHomInitial_app (h : ∀ g, IsHomInitial E ((unitMap G ≫ F).app (op ⦋0⦌) g))
    (v : (regularBar G) _⦋0⦌) : IsHomInitial E (F.app (op ⦋0⦌) v) := by
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_cutMap_comp hF).exists_edge v
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact (IsStronglyInitial.of_invStruct (isStronglyInitial_of_isHomInitial (h _)) I).isHomInitial

end

/-- **The unit law for an ordered monoid**: when the product preserves small colimits in each
variable, it is universal among the balanced functors on the bar construction. -/
theorem isEquivalence_balancedRestriction_cutMap {E : SSet.{u}} [Quasicategory E]
    (hP : IsBalancedCocontinuous.{w} (orderedBarProj G) (rightProj G) (proj G G)
      (cutMap (mul_mono G))) : InfinityCat.IsEquivalence (balancedRestriction hP E) :=
  isEquivalence_balancedRestriction_of_contraction hP
    (by rw [unitMap_comp_cutMap]; exact areNaturallyEquivalent_refl _)
    ((ι₀_barHomotopy _).trans (ι₀_barHomotopy _).symm) (ι₁_shiftToId G) (ι₁_shiftToProduct G)
    (isCoCartesianEdge_barHomotopy _ fun x => map_skipMarked_shiftVal x.val)
    (isCoCartesianEdge_barHomotopy _ fun x => map_lastVertex_shiftVal x.val)
    fun _ hF => preservesSmallColimits_unitMap_comp hF

end FurtherTheory.OrderedTwoSided
