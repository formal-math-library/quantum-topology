import Canon.Lemmas.InfinityCat.MonoidBar
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.DeltaBaseChange
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.OrderedElements
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The bar construction of an ordered monoid

For a monoid `M` with a partial order for which the product is monotone in both arguments the bar
construction takes values in partial orders.  The nerve of its ordered elements over the nerve of
the opposite of the simplex category is the monoidal infinity-category of the monoidal category
`M`, with one morphism `a ⟶ b` when `a ≤ b` and the product as tensor product.

A monoidal infinity-category whose underlying infinity-category is the nerve of a partial order
has good relative tensor products: there every simplicial object is constant.

## Main definitions and results

* `InfinityCat.MonoidBar.orderedBarFunctor M`, `InfinityCat.MonoidBar.orderedBarProj M`.
* `InfinityCat.MonoidBar.isDeltaMonoidal_orderedBarProj`.
* `InfinityCat.hasGoodRelativeTensorProducts_of_iso_nerve_thin`.
* `InfinityCat.MonoidBar.hasGoodRelativeTensorProducts_of_isPullback_orderedBarProj`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-! ### Simplicial objects of a partial order -/

section Thin

variable {J : Type u} [Category.{0} J] [Quiver.IsThin J] (hJ : ∀ x y : J, (x ≅ y) → x = y)

/-- The vertex `[0]` of the nerve of the opposite of the simplex category. -/
abbrev vertexZero : (NDelta.{u} 1) _⦋0⦌ := nerveEquiv.symm (op (DeltaN.of fun _ => ⦋0⦌))

/-- An isomorphism of simplicial sets is injective on vertices. -/
theorem injective_app_zero {U V : SSet.{u}} (e : U ≅ V) :
    Function.Injective (e.hom.app (op ⦋0⦌)) :=
  ((isIso_iff_bijective _).1 inferInstance).1

include hJ in
/-- A simplicial object of a thin category without isomorphisms other than identities takes one
value: there are morphisms both ways between `[0]` and every other object of the simplex
category. -/
theorem obj_eq_of_thin (F : (DeltaN.{u} 1)ᵒᵖ ⥤ J) (X : (DeltaN.{u} 1)ᵒᵖ) :
    F.obj X = F.obj (op (DeltaN.of fun _ => ⦋0⦌)) := by
  let φ : op (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌) ⟶ X :=
    Quiver.Hom.op (fun _ => SimplexCategory.const _ ⦋0⦌ 0)
  let ψ : X ⟶ op (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌) :=
    Quiver.Hom.op (fun j => SimplexCategory.const ⦋0⦌ (X.unop.shape j) 0)
  exact hJ _ _ ⟨F.map ψ, F.map φ, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

include hJ in
/-- A cocone under a simplicial object of a thin category without isomorphisms other than
identities is a colimit exactly when its point is the one value of the simplicial object. -/
theorem nonempty_isColimit_iff_of_thin (F : (DeltaN.{u} 1)ᵒᵖ ⥤ J) (c : Cocone F) :
    Nonempty (IsColimit c) ↔ c.pt = F.obj (op (DeltaN.of fun _ => ⦋0⦌)) := by
  constructor
  · rintro ⟨hc⟩
    let c' : Cocone F :=
      { pt := F.obj (op (DeltaN.of fun _ => ⦋0⦌))
        ι :=
          { app := fun X => eqToHom (obj_eq_of_thin hJ F X)
            naturality := fun _ _ _ => Subsingleton.elim _ _ } }
    exact hJ _ _ ⟨hc.desc c', c.ι.app _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · intro hpt
    exact ⟨{ desc := fun s => eqToHom hpt ≫ s.ι.app _
             fac := fun _ _ => Subsingleton.elim _ _
             uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩

include hJ in
/-- A cocone in the nerve, under a simplicial object with the value `x` on vertices, is a
colimit cocone with vertex `x`. -/
theorem isColimitCocone_of_thin {U : SSet.{u}} (e : U ≅ nerve J)
    (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ U) (x : U _⦋0⦌) (hx : ι₁ ≫ h = const x)
    (h₀ : ∀ v, (ι₀ ≫ h).app _ v = x) : IsColimitCocone h x := by
  refine (isColimitCocone_comp_iso_iff e.hom h x).1 ?_
  obtain ⟨F, hF⟩ : ∃ F : (DeltaN.{u} 1)ᵒᵖ ⥤ J, nerveMap F = ι₀ ≫ h ≫ e.hom :=
    ⟨_, nerveMap_functorOfNerveMap _⟩
  obtain ⟨c, hc, hpt⟩ := exists_nerveCocone_eq (h ≫ e.hom) (e.hom.app _ x) hF.symm
    (ι₁_comp_comp_eq_const e.hom hx)
  refine (congrArg₂ IsColimitCocone hc hpt).mp ((isColimitCocone_nerveCocone_iff c).2
    ((nonempty_isColimit_iff_of_thin hJ F c).2 ?_))
  apply nerveEquiv.symm.injective
  rw [hpt, ← h₀ (vertexZero)]
  exact (congrArg (fun φ : NDelta.{u} 1 ⟶ nerve J =>
    φ.app _ (vertexZero)) hF).symm.trans
      (nerveMap_app_mk₀ F _)

include hJ in
/-- A simplicial object in the nerve takes one value on vertices. -/
theorem app_eq_of_thin {U : SSet.{u}} (e : U ≅ nerve J) (d : NDelta.{u} 1 ⟶ U)
    (v w : (NDelta.{u} 1) _⦋0⦌) : d.app _ v = d.app _ w := by
  have key : ∀ X : (DeltaN.{u} 1)ᵒᵖ, e.hom.app (op ⦋0⦌) (d.app (op ⦋0⦌)
      (nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌)) = nerveEquiv.symm
      ((functorOfNerveMap (d ≫ e.hom)).obj (op (DeltaN.of fun _ => ⦋0⦌))) := fun X => by
    rw [← obj_eq_of_thin hJ _ X]
    exact (nerveEquiv.symm_apply_apply _).symm
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective w
  exact injective_app_zero e
    ((key X).trans (key Y).symm)

/-- Two maps to a simplicial set isomorphic to the nerve of a thin category that agree on
vertices are equal. -/
theorem nerve_hom_ext_of_iso_thin {K U : SSet.{u}} (e : U ≅ nerve J) {f g : K ⟶ U}
    (h : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) : f = g :=
  (cancel_mono e.hom).1 (nerve_hom_ext_of_isThin fun v => congrArg (e.hom.app _) (h v))

include hJ in
/-- A monoidal infinity-category whose underlying infinity-category is the nerve of a thin
category without isomorphisms other than identities has good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_iso_nerve_thin {D : SSet.{u}} (r : D ⟶ NDelta.{u} 1)
    (hr : IsDeltaMonoidal 1 r) (e : (deltaUnderlying 1 r : SSet.{u}) ≅ nerve J) :
    HasGoodRelativeTensorProducts r := by
  refine ⟨hr, fun A d G _ _ _ _ => ⟨?_, fun h x y T _ hcol _ => ?_⟩⟩
  · refine ⟨fst _ _ ≫ d ≫ const (d.app _ (NDelta.corolla 1)), d.app _ (NDelta.corolla 1), ?_, ?_⟩
    · rw [ι₀_fst_assoc, comp_const]
      exact nerve_hom_ext_of_iso_thin e fun v =>
        (const_app_vertex _ _).trans (app_eq_of_thin hJ e d _ v)
    · refine isColimitCocone_of_thin hJ e _ _ ?_ fun v => ?_
      · rw [ι₁_fst_assoc, comp_const]
      · rw [ι₀_fst_assoc, comp_const, const_app_vertex]
  · obtain ⟨hx, hs⟩ := hcol
    have hx' : ∀ v, (ι₀ ≫ h).app _ v = x := fun v => by
      obtain ⟨F, hF⟩ : ∃ F : (DeltaN.{u} 1)ᵒᵖ ⥤ J, nerveMap F = ι₀ ≫ h ≫ e.hom :=
        ⟨_, nerveMap_functorOfNerveMap _⟩
      obtain ⟨c, hc, hpt⟩ := exists_nerveCocone_eq (h ≫ e.hom) (e.hom.app _ x) hF.symm
        (ι₁_comp_comp_eq_const e.hom hx)
      have hcol' : IsColimitCocone (nerveCocone c) (nerveEquiv.symm c.pt) :=
        (congrArg₂ IsColimitCocone hc hpt).mpr
          ((isColimitCocone_comp_iso_iff e.hom h x).2 ⟨hx, hs⟩)
      have hval := (nonempty_isColimit_iff_of_thin hJ F c).1
        ((isColimitCocone_nerveCocone_iff c).1 hcol')
      rw [app_eq_of_thin hJ e (ι₀ ≫ h) v (vertexZero)]
      apply injective_app_zero e
      rw [← hpt, hval]
      exact (congrArg (fun φ : NDelta.{u} 1 ⟶ nerve J =>
        φ.app _ (vertexZero)) hF).symm.trans
          (nerveMap_app_mk₀ F _)
    refine isColimitCocone_of_thin hJ e _ _ (ι₁_comp_comp_eq_const T hx) fun v => ?_
    exact congrArg (T.app _) (hx' v)

end Thin

/-- With one tensor product an underlying monoidal infinity-category is one: the inclusion of
the only axis changes nothing. -/
theorem isDeltaMonoidal_of_isUnderlyingMonoidal_one {C D : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    {k : Fin 1} {r : D ⟶ NDelta.{u} 1} (h : IsUnderlyingMonoidal p k r) : IsDeltaMonoidal 1 r := by
  obtain ⟨hp, t, sq⟩ := h
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine isDeltaMonoidal_of_isPullback_nerveMap (DeltaN.incl.{u} (0 : Fin 1)) sq hp ?_ fun I => ?_
  · exact congrArg DeltaN.of (funext fun j => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl)
  · refine ⟨Equiv.piCongrRight fun j => finCongr
      (by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl), fun c j x => ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases key x with rfl | rfl <;> rfl

/-! ### The ordered bar construction -/

namespace MonoidBar

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- Ordered products are monotone in the family. -/
theorem segProd_le_segProd {k : ℕ} {x y : Fin k → M} (h : x ≤ y) (a b : ℕ) :
    segProd x a b ≤ segProd y a b := by
  refine List.Forall₂.prod_le_prod' (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun i _ => ?_)))
  split_ifs
  · exact h _
  · exact le_rfl

/-- The maps of the bar construction are monotone. -/
theorem monotone_barMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) :
    Monotone (barMap φ : (Fin k → M) → Fin m → M) :=
  fun _ _ h _ => segProd_le_segProd h _ _

variable (M) in
/-- The bar construction of an ordered monoid, with values in partial orders. -/
def orderedBarFunctor : (DeltaN.{u} 1)ᵒᵖ ⥤ PartOrd.{u} where
  obj X := PartOrd.of (Fin (X.unop.shape 0).len → M)
  map f := PartOrd.ofHom ⟨barMap (f.unop 0).toOrderHom, monotone_barMap _⟩
  map_id X := by
    ext x j
    exact congrFun (barMap_id x) j
  map_comp f g := by
    ext x j
    exact congrFun (barMap_comp (g.unop 0).toOrderHom (f.unop 0).toOrderHom x) j

variable (M) in
/-- The monoidal infinity-category of an ordered monoid. -/
abbrev orderedBarProj : nerve (OrderedElements (orderedBarFunctor M)) ⟶ NDelta.{u} 1 :=
  nerveMap (OrderedElements.π (orderedBarFunctor M))

/-- The inert morphism of a cell picks out the entry of that cell. -/
theorem orderedBarFunctor_map_cellHom (I : Fin 1 → SimplexCategory) (c : DeltaN.Cell I)
    (x : Fin (I 0).len → M) (j : Fin 1) :
    (orderedBarFunctor M).map (DeltaN.cellHom.{u} I c).op x j = x (c 0) :=
  barFunctor_map_cellHom I c x j

variable (M) in
/-- The ordered bar construction gives a monoidal infinity-category. -/
theorem isDeltaMonoidal_orderedBarProj : IsDeltaMonoidal 1 (orderedBarProj M) := by
  refine ⟨OrderedElements.isCoCartesianFibration_nerveMap_π _, fun I => ?_⟩
  have hiso := OrderedElements.isIso_pi_lift_pushMap (orderedBarFunctor M)
    (fun c : DeltaN.Cell I => (DeltaN.cellHom.{u} I c).op)
    (fun a a' h i => by
      have := h ((Equiv.piUnique fun k => Fin (I k).len).symm i) (0 : Fin 1)
      exact (orderedBarFunctor_map_cellHom I _ a 0).symm.le.trans
        (this.trans (orderedBarFunctor_map_cellHom I _ a' 0).le))
    (fun y => by
      obtain ⟨a, ha⟩ := (barFunctor_segal M I).2 y
      exact ⟨a, fun i => congrFun ha i⟩)
  exact ⟨fun c => OrderedElements.pushMap (orderedBarFunctor M) (DeltaN.cellHom I c).op,
    fun c => OrderedElements.isAssociatedFunctor_pushMap (orderedBarFunctor M) _,
    @isEquivalence_of_isIso _ _ _ hiso (@quasicategory_fibre _ _ _
      (OrderedElements.isCoCartesianFibration_nerveMap_π (orderedBarFunctor M)).1 _)⟩

/-- The elements over an object have no isomorphisms other than identities. -/
theorem fibre_eq_of_iso {b : (DeltaN.{u} 1)ᵒᵖ} (x y : OrderedElements.Fibre (orderedBarFunctor M) b)
    (e : x ≅ y) : x = y :=
  OrderedElements.Fibre.ext (le_antisymm e.hom.down e.inv.down)

instance isThin_fibre {b : (DeltaN.{u} 1)ᵒᵖ} :
    Quiver.IsThin (OrderedElements.Fibre (orderedBarFunctor M) b) := fun _ _ => inferInstance

/-- A monoidal infinity-category pulled back from that of an ordered monoid has good relative
tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isPullback_orderedBarProj {D : SSet.{u}}
    {r : D ⟶ NDelta.{u} 1} {t : D ⟶ nerve (OrderedElements (orderedBarFunctor M))}
    {g : NDelta.{u} 1 ⟶ NDelta.{u} 1} (sq : IsPullback t r (orderedBarProj M) g)
    (hr : IsDeltaMonoidal 1 r) : HasGoodRelativeTensorProducts r := by
  obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective (g.app _ (NDelta.corolla.{u} 1))
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback sq hb.symm
  exact hasGoodRelativeTensorProducts_of_iso_nerve_thin (fun x y => fibre_eq_of_iso x y) r hr
    (e ≪≫ (OrderedElements.fibreIso (orderedBarFunctor M) b).symm)

end MonoidBar

end InfinityCat
