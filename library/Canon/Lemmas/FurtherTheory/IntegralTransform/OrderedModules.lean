import Canon.Lemmas.FurtherTheory.IntegralTransform.OrderedSquares
import Canon.Lemmas.InfinityCat.OrderedActionFibre
import Mathlib.Algebra.Order.Hom.Monoid

/-!
# An ordered monoid acting on another through a homomorphism

A monotone homomorphism `f : A → B` of ordered monoids lets `A` act on `B` by `f a * b`.  The
infinity-category `B`, as tensored over `A` through `f`, is the bar construction of this ordered
action.

## Main definitions and results

* `FurtherTheory.IntegralTransform.Ordered.isPullback_mapFunctor`: ordered elements of a pullback
  of functors to partial orders.
* `FurtherTheory.IntegralTransform.Ordered.Along f`: the ordered set `B` with the action of `A`.
* `FurtherTheory.IntegralTransform.Ordered.tensoredIso f`: the tensored infinity-category.
-/

noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open MonoidalClosed

open InfinityCat InfinityCat.MonoidBar

namespace FurtherTheory.IntegralTransform.Ordered

/-! ### Ordered elements of a pullback -/

section Pullback

variable {D : Type} [Category.{0} D] {F F₁ F₂ F₃ : D ⥤ PartOrd.{0}} {α₁ : F ⟶ F₁} {α₂ : F ⟶ F₂}
  {β₁ : F₁ ⟶ F₃} {β₂ : F₂ ⟶ F₃}

/-- If every value of `F` is the pullback of the values of `F₁` and `F₂` over `F₃`, as ordered
sets, then so are the nerves of the ordered elements. -/
theorem isPullback_mapFunctor (w : α₁ ≫ β₁ = α₂ ≫ β₂)
    (hle : ∀ (X : D) (x y : F.obj X), α₁.app X x ≤ α₁.app X y → α₂.app X x ≤ α₂.app X y → x ≤ y)
    (hex : ∀ (X : D) (a : F₁.obj X) (b : F₂.obj X), β₁.app X a = β₂.app X b →
      ∃ x : F.obj X, α₁.app X x = a ∧ α₂.app X x = b) :
    IsPullback (nerveMap (OrderedElements.mapFunctor α₁)) (nerveMap (OrderedElements.mapFunctor α₂))
      (nerveMap (OrderedElements.mapFunctor β₁)) (nerveMap (OrderedElements.mapFunctor β₂)) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun α : F ⟶ F₃ => (nerveMap (OrderedElements.mapFunctor α)).app Δ) w
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows (OrderedElements F) Δ.unop.len at s t
    change s ⋙ OrderedElements.mapFunctor α₁ = t ⋙ OrderedElements.mapFunctor α₁ at h₁
    change s ⋙ OrderedElements.mapFunctor α₂ = t ⋙ OrderedElements.mapFunctor α₂ at h₂
    refine OrderedElements.functor_ext F (congrArg (· ⋙ OrderedElements.π F₁) h₁) fun i => ?_
    have hv₁ := Functor.congr_obj h₁ i
    have hv₂ := Functor.congr_obj h₂ i
    change (OrderedElements.mapFunctor α₁).obj (s.obj i) =
      (OrderedElements.mapFunctor α₁).obj (t.obj i) at hv₁
    change (OrderedElements.mapFunctor α₂).obj (s.obj i) =
      (OrderedElements.mapFunctor α₂).obj (t.obj i) at hv₂
    generalize s.obj i = x at hv₁ hv₂
    generalize t.obj i = y at hv₁ hv₂
    obtain ⟨b, x⟩ := x
    obtain ⟨b', y⟩ := y
    obtain rfl : b = b' := congrArg OrderedElements.base hv₁
    have h₁ := OrderedElements.val_injective F₁ hv₁
    have h₂ := OrderedElements.val_injective F₂ hv₂
    exact congrArg (OrderedElements.mk b)
      (le_antisymm (hle b x y h₁.le h₂.le) (hle b y x h₁.ge h₂.ge))
  · intro σ τ h
    change ComposableArrows (OrderedElements F₁) Δ.unop.len at σ
    change ComposableArrows (OrderedElements F₂) Δ.unop.len at τ
    change σ ⋙ OrderedElements.mapFunctor β₁ = τ ⋙ OrderedElements.mapFunctor β₂ at h
    have hπ : τ ⋙ OrderedElements.π F₂ = σ ⋙ OrderedElements.π F₁ :=
      congrArg (· ⋙ OrderedElements.π F₃) h.symm
    have hb : ∀ i, (τ.obj i).base = (σ.obj i).base := Functor.congr_obj hπ
    have key : ∀ (x : OrderedElements F₁) (y : OrderedElements F₂) (hxy : y.base = x.base),
        (OrderedElements.mapFunctor β₁).obj x = (OrderedElements.mapFunctor β₂).obj y →
          β₁.app _ x.val = β₂.app _ (F₂.map (eqToHom hxy) y.val) := by
      rintro ⟨b, x⟩ ⟨b', y⟩ hxy hi
      obtain rfl : b' = b := hxy
      refine (OrderedElements.val_injective F₃ hi).trans (congrArg (β₂.app b') ?_)
      simp
    choose v hv₁ hv₂ using fun i => hex _ _ _ (key _ _ (hb i) (Functor.congr_obj h i))
    have hmono : ∀ {i j : Fin (Δ.unop.len + 1)} (f : i ⟶ j),
        F.map ((σ ⋙ OrderedElements.π F₁).map f) (v i) ≤ v j := by
      intro i j f
      refine hle _ _ _ ?_ ?_
      · refine le_of_eq_of_le (DFunLike.congr_fun (congrArg PartOrd.Hom.hom
          (α₁.naturality _)) (v i)) ?_
        refine le_trans (le_of_eq (congrArg (F₁.map _) (hv₁ i))) ?_
        exact (σ.map f).2.trans (hv₁ j).ge
      · refine le_of_eq_of_le (DFunLike.congr_fun (congrArg PartOrd.Hom.hom
          (α₂.naturality _)) (v i)) ?_
        refine le_trans (le_of_eq (congrArg (F₂.map _) (hv₂ i))) ?_
        have hm := Functor.congr_hom hπ f
        change (τ.map f).1 = eqToHom (hb i) ≫ (σ.map f).1 ≫ eqToHom (hb j).symm at hm
        refine le_trans (le_of_eq ?_)
          (((F₂.map (eqToHom (hb j))).hom.monotone (τ.map f).2).trans (hv₂ j).ge)
        change F₂.map (σ.map f).1 (F₂.map _ (τ.obj i).val) =
          F₂.map (eqToHom (hb j)) (F₂.map (τ.map f).1 (τ.obj i).val)
        rw [OrderedElements.map_map_apply, OrderedElements.map_map_apply, hm]
        simp
    refine ⟨OrderedElements.lift F (σ ⋙ OrderedElements.π F₁) v hmono,
      OrderedElements.functor_ext F₁ rfl fun i => ?_,
      OrderedElements.functor_ext F₂ hπ.symm fun i => ?_⟩
    · exact congrArg (OrderedElements.mk _) (hv₁ i)
    · exact (congrArg (OrderedElements.mk _) (hv₂ i)).trans
        (OrderedElements.mk_map_eqToHom F₂ (τ.obj i) (hb i))

end Pullback

/-! ### The action through a homomorphism -/

section Family

variable {A B : Type} [Monoid A] [PartialOrder A] [Monoid B] [PartialOrder B] (f : A →*o B)

/-- The ordered set `B` with the action `a • b = f a * b` of `A`. -/
def Along (_ : A →*o B) : Type := B

instance : PartialOrder (Along f) := inferInstanceAs (PartialOrder B)

instance : MulAction A (Along f) := MulAction.compHom B f.toMonoidHom

/-- The family `f a₁, …, f aₙ, b`. -/
def joinFamily {n : ℕ} (x : (Fin n → A) × Along f) : Fin (n + 1) → B :=
  Fin.snoc (α := fun _ => B) (fun i => f (x.1 i)) x.2

theorem joinFamily_castSucc {n : ℕ} (x : (Fin n → A) × Along f) (i : Fin n) :
    joinFamily f x i.castSucc = f (x.1 i) :=
  Fin.snoc_castSucc (α := fun _ => B) _ _ _

theorem joinFamily_last {n : ℕ} (x : (Fin n → A) × Along f) :
    joinFamily f x (Fin.last n) = x.2 :=
  Fin.snoc_last (α := fun _ => B) _ _

/-- The products of the entries that act. -/
theorem segProd_joinFamily {n : ℕ} (x : (Fin n → A) × Along f) {a b : ℕ} (hb : b ≤ n) :
    segProd (joinFamily f x) a b = f (segProd x.1 a b) := by
  unfold segProd
  rw [map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  have h : i < n := by
    have := List.mem_range'_1.1 hi
    omega
  rw [Function.comp_apply, dif_pos h, dif_pos (Nat.lt_succ_of_lt h)]
  exact joinFamily_castSucc f x ⟨i, h⟩

/-- The products up to the marked entry are given by the action. -/
theorem segProd_joinFamily_last {n : ℕ} (x : (Fin n → A) × Along f) {a : ℕ} (ha : a ≤ n) :
    segProd (joinFamily f x) a (n + 1) = segProd x.1 a n • x.2 := by
  rw [← segProd_mul _ ha (Nat.le_succ n), segProd_joinFamily f x le_rfl,
    segProd_succ _ n (Nat.lt_succ_self n)]
  exact congrArg (f (segProd x.1 a n) * ·) (joinFamily_last f x)

/-- Families are ordered by their entries. -/
theorem joinFamily_le_iff {n : ℕ} {x y : (Fin n → A) × Along f} :
    joinFamily f x ≤ joinFamily f y ↔ (∀ i, f (x.1 i) ≤ f (y.1 i)) ∧ x.2 ≤ y.2 := by
  refine ⟨fun h => ⟨fun i => ?_, ?_⟩, fun h i => ?_⟩
  · rw [← joinFamily_castSucc, ← joinFamily_castSucc]
    exact h _
  · exact ((joinFamily_last f x).ge.trans (h (Fin.last n))).trans (joinFamily_last f y).le
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · exact ((joinFamily_last f x).le.trans h.2).trans (joinFamily_last f y).ge
    · rw [joinFamily_castSucc, joinFamily_castSucc]
      exact h.1 i

/-- The maps of the action are those of the families. -/
theorem joinFamily_actMap {m n : ℕ} (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (x : (Fin n → A) × Along f) :
    joinFamily f (ActionBar.actMap φ.toOrderHom x) =
      barMap (SimplexCategory.addTop.map φ).toOrderHom (joinFamily f x) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · refine (joinFamily_last f _).trans ?_
    refine (segProd_joinFamily_last f x
      (Nat.lt_succ_iff.1 (φ.toOrderHom (Fin.last m)).isLt)).symm.trans ?_
    refine (congrArg₂ (segProd (joinFamily f x)) ?_ ?_).symm
    · exact congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc φ (Fin.last m))
    · exact congrArg Fin.val (SimplexCategory.addTop_map_apply_last φ)
  · refine (joinFamily_castSucc f _ i).trans ?_
    have ha := congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc φ i.castSucc)
    have hb := congrArg Fin.val
      ((congrArg (SimplexCategory.addTop.map φ).toOrderHom (Fin.castSucc_succ i).symm).trans
        (SimplexCategory.addTop_map_apply_castSucc φ i.succ))
    exact ((congrArg₂ (segProd (joinFamily f x)) ha hb).trans
      (segProd_joinFamily f x (Nat.lt_succ_iff.1 (φ.toOrderHom i.succ).isLt))).symm

end Family

variable {A B : Type} [Monoid A] [PartialOrder A] [MulLeftMono A] [MulRightMono A]
  [Monoid B] [PartialOrder B] [MulLeftMono B] [MulRightMono B] (f : A →*o B)

instance : ActionBar.MonotoneAction A (Along f) :=
  ⟨fun ha hx => mul_le_mul' (α := B) (f.monotone' ha) hx⟩

/-- The monoidal functor of a monotone homomorphism. -/
abbrev monoidalMap : Total A ⟶ Total B := homMap f.toMonoidHom f.monotone'

/-- The families of the action, as families of `B` with the last element marked. -/
def join : ActionBar.functor A (Along f) ⟶ markedBar B where
  app X := PartOrd.ofHom ⟨fun x => joinFamily (n := (X.unop.shape 0).len) f x,
    fun _ _ h => (joinFamily_le_iff f).2 ⟨fun i => f.monotone' (h.1 i), h.2⟩⟩
  naturality _ _ g := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x =>
    joinFamily_actMap f (g.unop 0) x))

/-- Leaving out the marked entry. -/
def forgetMarked : markedBar B ⟶ orderedBarFunctor B :=
  Functor.whiskerRight (NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _)
    (orderedBarFunctor B)

/-- Leaving out the marked entry leaves the others. -/
theorem forgetMarked_app (X : (DeltaN.{0} 1)ᵒᵖ) (z : Fin ((X.unop.shape 0).len + 1) → B) :
    (forgetMarked (B := B)).app X z = fun i : Fin (X.unop.shape 0).len => z i.castSucc :=
  MonoidNerve.barMap_δ_last B z

/-- The families of the action are those of `B` whose entries before the marked one come from
`A`. -/
theorem isPullback_join :
    IsPullback (ActionBar.toMonoid A (Along f)) (nerveMap (OrderedElements.mapFunctor (join f)))
      (monoidalMap f) (nerveMap (markedTarget B)) := by
  have hj : ∀ (X : (DeltaN.{0} 1)ᵒᵖ) (x : (ActionBar.functor A (Along f)).obj X),
      (forgetMarked (B := B)).app X ((join f).app X x) = fun i => f (x.1 i) := fun X x =>
    (forgetMarked_app X _).trans (funext fun i => joinFamily_castSucc f x i)
  refine isPullback_mapFunctor (β₂ := forgetMarked (B := B)) ?_ (fun X x y h₁ h₂ => ⟨h₁, ?_⟩)
    fun X a b h => ?_
  · ext X x
    exact (hj X x).symm
  · exact ((joinFamily_le_iff f).1 h₂).2
  · refine ⟨(a, b (Fin.last _)), rfl, funext fun i => ?_⟩
    refine Fin.lastCases (joinFamily_last f _) (fun i => ?_) i
    exact (joinFamily_castSucc f _ i).trans (congrFun (h.trans (forgetMarked_app X b)) i)

/-- The infinity-category `B` as tensored over `A` through `f`. -/
abbrev Tensored : SSet.{0} := leftModuleOfFunctor (orderedBarProj B) (monoidalMap f)

/-- The map that forgets the object of `B`. -/
abbrev Tensored.toAlgebra : Tensored f ⟶ Total A :=
  leftModuleOfFunctor.toAlgebra (orderedBarProj B) (monoidalMap f)

/-- The objects of `B` as tensored over `A` are the families of `B` whose entries before the
marked one come from `A`. -/
theorem isPullback_tensored :
    IsPullback (Tensored.toAlgebra f) (pullback.snd _ _ ≫ toFamilies B) (monoidalMap f)
      (nerveMap (markedTarget B)) :=
  (IsPullback.of_hasPullback (monoidalMap f) (selfTensored.toOperad (orderedBarProj B))).of_iso
    (Iso.refl _) (Iso.refl _) (familiesIso B) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (toFamilies_markedTarget B).symm)

/-- The infinity-category `B`, as tensored over `A` through `f`, is the bar construction of the
action of `A` on `B`. -/
def tensoredIso : Tensored f ≅ nerve (OrderedElements (ActionBar.functor A (Along f))) :=
  (isPullback_tensored f).isoIsPullback _ _ (isPullback_join f)

theorem tensoredIso_hom_toMonoid :
    (tensoredIso f).hom ≫ ActionBar.toMonoid A (Along f) = Tensored.toAlgebra f :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

theorem tensoredIso_hom_join :
    (tensoredIso f).hom ≫ nerveMap (OrderedElements.mapFunctor (join f)) =
      pullback.snd _ _ ≫ toFamilies B :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

theorem tensoredIso_inv_toAlgebra :
    (tensoredIso f).inv ≫ Tensored.toAlgebra f = ActionBar.toMonoid A (Along f) := by
  rw [← tensoredIso_hom_toMonoid, Iso.inv_hom_id_assoc]

/-- The coCartesian edges of the objects are those of their families. -/
theorem tensoredIso_inv_snd : (tensoredIso f).inv ≫ pullback.snd _ _ =
    nerveMap (OrderedElements.mapFunctor (join f)) ≫ ofFamilies B := by
  rw [Iso.inv_comp_eq, ← Category.assoc, tensoredIso_hom_join, Category.assoc]
  exact ((Category.comp_id _).symm.trans (congrArg (pullback.snd _ _ ≫ ·)
    (familiesIso B).hom_inv_id.symm))

end FurtherTheory.IntegralTransform.Ordered
