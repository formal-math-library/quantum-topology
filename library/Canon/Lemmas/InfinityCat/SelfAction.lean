import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.MonoidElements
import Canon.Lemmas.InfinityCat.OrderedActionBar

/-!
# A commutative monoid of endomorphisms acting on itself

A commutative monoid `K` gives a monoidal category with one object, whose endomorphisms are the
elements of `K` and whose tensor product is the multiplication.  It acts on itself.  In contrast to
the bar construction of an ordered monoid, this monoidal category has parallel arrows.

## Main definitions and results

* `InfinityCat.SelfAction.barMonoid K`, `InfinityCat.SelfAction.actMonoid K`: the bar constructions
  of the monoid and of its action, with values in monoids.
* `InfinityCat.SelfAction.isDeltaMonoidal_proj`: the monoidal infinity-category.
* `InfinityCat.SelfAction.isLeftTensored_toActing`: it is left tensored over itself.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace ActionBar

open MonoidBar

/-! ### The bar construction of a commutative monoid acting on itself -/

universe u

variable {K : Type u} [CommMonoid K] {m k : ℕ}

/-- In a commutative monoid, ordered products are multiplicative in the family. -/
theorem segProd_mul_family (x y : Fin k → K) (a b : ℕ) :
    segProd (x * y) a b = segProd x a b * segProd y a b := by
  rw [segProd, segProd, segProd, ← List.prod_map_mul]
  congr 2
  funext i
  split_ifs
  · rfl
  · exact (one_mul 1).symm

/-- So the maps of the bar construction are multiplicative, -/
theorem barMap_mul (φ : Fin (m + 1) →o Fin (k + 1)) (x y : Fin k → K) :
    barMap φ (x * y) = barMap φ x * barMap φ y :=
  funext fun _ => segProd_mul_family x y _ _

/-- and so are those of the action of the monoid on itself. -/
theorem actMap_mul (φ : Fin (m + 1) →o Fin (k + 1)) (x y : (Fin k → K) × K) :
    actMap φ (x * y) = actMap φ x * actMap φ y := by
  refine Prod.ext (barMap_mul φ x.1 y.1) ?_
  show segProd (x.1 * y.1) _ _ * (x.2 * y.2) = _
  rw [segProd_mul_family]
  exact mul_mul_mul_comm _ _ _ _

/-- An entry that is acted on by units alone is kept. -/
theorem actMap_pair (φ : Fin (m + 1) →o Fin (k + 1)) (x : K) :
    actMap φ ((1 : Fin k → K), x) = (1, x) :=
  Prod.ext (barMap_one φ) ((congrArg (· * x) (segProd_one _ _)).trans (one_mul x))

end ActionBar

namespace SelfAction

open MonoidBar ActionBar

variable (K : Type) [CommMonoid K]

/-- The bar construction of a commutative monoid, with values in monoids. -/
def barMonoid : (DeltaN.{0} 1)ᵒᵖ ⥤ MonCat.{0} where
  obj X := MonCat.of (Fin (X.unop.shape 0).len → K)
  map f := MonCat.ofHom
    { toFun := barMap (f.unop 0).toOrderHom
      map_one' := barMap_one _
      map_mul' := barMap_mul _ }
  map_id _ := MonCat.hom_ext (MonoidHom.ext fun x => barMap_id x)
  map_comp f g := MonCat.hom_ext (MonoidHom.ext fun x =>
    barMap_comp (g.unop 0).toOrderHom (f.unop 0).toOrderHom x)

/-- The bar construction of its action on itself, with values in monoids. -/
def actMonoid : (DeltaN.{0} 1)ᵒᵖ ⥤ MonCat.{0} where
  obj X := MonCat.of ((Fin (X.unop.shape 0).len → K) × K)
  map f := MonCat.ofHom
    { toFun := actMap (f.unop 0).toOrderHom
      map_one' := actMap_pair _ 1
      map_mul' := actMap_mul _ }
  map_id _ := MonCat.hom_ext (MonoidHom.ext fun x => actMap_id x)
  map_comp f g := MonCat.hom_ext (MonoidHom.ext fun x =>
    actMap_comp (g.unop 0).toOrderHom (f.unop 0).toOrderHom x)

/-- The monoidal category with one object and endomorphisms `K`, over the opposite of the simplex
category. -/
abbrev proj : nerve (MonoidElements (barMonoid K)) ⟶ NDelta.{0} 1 :=
  nerveMap (MonoidElements.π _)

/-- It is a monoidal infinity-category. -/
theorem isDeltaMonoidal_proj : IsDeltaMonoidal 1 (proj K) := by
  refine ⟨MonoidElements.isCoCartesianFibration_nerveMap_π _, fun I => ?_⟩
  have h := MonoidElements.isIso_pi_lift_pushMap (barMonoid K)
    (fun c : DeltaN.Cell I => (DeltaN.cellHom.{0} I c).op) (barFunctor_segal K I)
  exact ⟨fun c => MonoidElements.pushMap _ (DeltaN.cellHom I c).op,
    fun c => MonoidElements.isAssociatedFunctor_pushMap _ _,
    @isEquivalence_of_isIso _ _ _ h (@quasicategory_fibre _ _ _
      (MonoidElements.isCoCartesianFibration_nerveMap_π (barMonoid K)).1 _)⟩

/-- Forgetting the entry acted on. -/
def forget : actMonoid K ⟶ barMonoid K where
  app _ := MonCat.ofHom (MonoidHom.fst _ _)
  naturality _ _ _ := rfl

/-- The same category acted on, over the acting one. -/
abbrev toActing : nerve (MonoidElements (actMonoid K)) ⟶ nerve (MonoidElements (barMonoid K)) :=
  nerveMap (MonoidElements.mapFunctor (forget K))

/-- It is left tensored. -/
theorem isLeftTensored_toActing : IsLeftTensored (proj K) (toActing K) where
  isDeltaMonoidal := isDeltaMonoidal_proj K
  isIsofibration := MonoidElements.isIsofibration_nerveMap_mapFunctor (forget K)
    (fun _ => MonoidHom.inl _ _) fun _ _ => rfl
  isCoCartesianFibration := MonoidElements.isCoCartesianFibration_nerveMap_π (actMonoid K)
  isCoCartesianEdge_map e he := by
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨m, hm⟩ := MonoidElements.exists_mul_eq_one f he
    rw [nerveMap_app_mk₁]
    exact MonoidElements.isCoCartesianEdge_of_mul_eq_one (F := barMonoid K) _ (m := m.1)
      (congrArg Prod.fst hm) ((mul_comm (G := Fin _ → K) _ _).trans (congrArg Prod.fst hm))
  segal n := by
    let l : (op (DeltaN.of.{0} fun _ : Fin 1 => ⦋n⦌)) ⟶ op (DeltaN.of fun _ => ⦋0⦌) :=
      Quiver.Hom.op (X := DeltaN.of fun _ => ⦋0⦌) (Y := DeltaN.of fun _ => ⦋n⦌)
        fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)
    have hl (x : (Fin n → K) × K) : ((actMonoid K).map l x).2 = x.2 :=
      (congrArg (· * x.2) (segProd_self x.1 n)).trans (one_mul x.2)
    refine ⟨MonoidElements.pushMap (actMonoid K) l,
      MonoidElements.isAssociatedFunctor_pushMap (actMonoid K) l, ?_⟩
    have := MonoidElements.isIso_lift_fibreMap_pushMap (forget K) l
      ⟨fun x y h => by
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg (fun z => z.2.2) h
        exact Prod.ext h₁ ((hl x).symm.trans (h₂.trans (hl y))),
        fun z => ⟨(z.1, z.2.2), Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (hl _))⟩⟩
    exact @isEquivalence_of_isIso _ _ _ this (@quasicategory_fibre _ _ _
      (MonoidElements.isCoCartesianFibration_nerveMap_π (actMonoid K)).1 _)

end SelfAction

end InfinityCat
