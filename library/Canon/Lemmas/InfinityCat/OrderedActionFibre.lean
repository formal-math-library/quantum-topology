import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.OrderedActionBar
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# The infinity-category of an ordered action over `[0]`

The objects over `[0]` of the bar construction of an ordered action on `P` are the elements of
`P` and its morphisms are the inequalities.  An equivariant monotone map with a Galois adjoint
gives a linear functor, maps of underlying infinity-categories and their units and counits.

## Main definitions

* `InfinityCat.ActionBar.point x`, `InfinityCat.ActionBar.value y`: elements and objects.
* `InfinityCat.ActionBar.rightUnderlying`, `InfinityCat.ActionBar.counitUnderlying`: a right
  adjoint and its counit.
* `InfinityCat.ActionBar.double`, `InfinityCat.ActionBar.halfDown`, `InfinityCat.ActionBar.halfUp`:
  doubling of natural numbers and its adjoints.
* `InfinityCat.ActionBar.monotoneUnderlying`, `InfinityCat.ActionBar.unitUnderlying`: a monotone
  map and, for a left adjoint, its unit.
-/

namespace InfinityCat.ActionBar

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite MonoidBar

universe u

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]
  {P : Type u} [PartialOrder P] [MulAction M P] [MonotoneAction M P]
  {Q : Type u} [PartialOrder Q] [MulAction M Q] [MonotoneAction M Q]

/-- The object `[0]` of the opposite of the simplex category. -/
abbrev zero : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)

/-- The object `[1]` of the opposite of the simplex category. -/
abbrev one : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋1⦌)

/-- The morphism of the inclusion of `[0]` in `[1]` that leaves out `i`. -/
abbrev leg (i : Fin 2) : one.{u} ⟶ zero :=
  Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋1⦌ from
    fun _ => SimplexCategory.δ i)

/-- A vertex of the nerve of the ordered elements of the action on `P`. -/
abbrev vertex (b : (DeltaN.{u} 1)ᵒᵖ) (a : Fin (b.unop.shape 0).len → M) (x : P) :
    (nerve (OrderedElements (functor M P))) _⦋0⦌ :=
  nerveEquiv.symm ⟨b, (a, x)⟩

/-- The object of the monoid `M`. -/
noncomputable def monoidObject (a : M) : (deltaUnderlying 1 (orderedBarProj M) : SSet.{u}) _⦋0⦌ :=
  (OrderedElements.toFibre (orderedBarFunctor M) one).app _
    (nerveEquiv.symm (⟨fun _ => a⟩ : OrderedElements.Fibre (orderedBarFunctor M) one))

/-- The map to the fibre over `[0]`. -/
noncomputable def underlyingMap :
    nerve (OrderedElements.Fibre (functor M P) zero) ⟶
      (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) :=
  OrderedElements.toFibre (functor M P) zero

/-- The object of `P` in the tensored infinity-category. -/
noncomputable def point (x : P) :
    (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋0⦌ :=
  underlyingMap.app _
    (nerveEquiv.symm (⟨(fun i => Fin.elim0 i, x)⟩ : OrderedElements.Fibre (functor M P) zero))

/-- The element of an object over `[0]`. -/
def value (y : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋0⦌) : P :=
  (nerveEquiv y.1).val.2

theorem value_point (x : P) : value (point (M := M) x) = x :=
  rfl

/-- Every object over `[0]` is one of `P`. -/
theorem eq_point (y : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋0⦌) :
    y = point (value y) := by
  obtain ⟨⟨⟨e, x⟩⟩, rfl⟩ : ∃ s : OrderedElements.Fibre (functor M P) zero,
      (underlyingMap (M := M) (P := P)).app (op ⦋0⦌) (nerveEquiv.symm s) = y := by
    obtain ⟨s, hs⟩ := (OrderedElements.toFibre_app_bijective (functor M P) zero _).2 y
    exact ⟨nerveEquiv s, (congrArg _ (nerveEquiv.symm_apply_apply s)).trans hs⟩
  have he : e = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
  subst he
  rfl

/-- The morphism of the base under an edge between two ordered elements. -/
theorem edgeMk_base {x y : OrderedElements (functor M P)} (f : x ⟶ y)
    (i : x.base ⟶ y.base)
    (h : (toMonoid M P ≫ orderedBarProj M).app _ (nerve.edgeMk f).edge = (nerve.edgeMk i).edge) :
    f.1 = i := by
  have h' : ComposableArrows.mk₁ f.1 = ComposableArrows.mk₁ i :=
    (nerveMap_app_mk₁ (OrderedElements.π (functor M P)) f).symm.trans h
  have h'' := congrArg nerve.homEquiv
    (Edge.ext (e := nerve.edgeMk f.1) (e' := nerve.edgeMk i) h')
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h''
  exact h''

theorem point_val (x : P) :
    (point (M := M) x).1 = vertex zero (fun i => Fin.elim0 i) x :=
  ComposableArrows.ext₀ rfl

/-- The morphism from `(a, x)` over `[1]` to `x`. -/
def keepHom (a : M) (x : P) : (⟨one, (fun _ => a, x)⟩ : OrderedElements (functor M P)) ⟶
    ⟨zero, (fun i => Fin.elim0 i, x)⟩ :=
  ⟨leg.{u} 0, le_of_eq (Prod.ext (funext fun i => Fin.elim0 i)
    ((congrArg (· • x) (segProd_self (fun _ : Fin 1 => a) 1)).trans (one_smul M x)))⟩

/-- The morphism from `(a, x)` over `[1]` to `a • x`. -/
def actHom (a : M) (x : P) : (⟨one, (fun _ => a, x)⟩ : OrderedElements (functor M P)) ⟶
    ⟨zero, (fun i => Fin.elim0 i, a • x)⟩ :=
  ⟨leg.{u} 1, le_of_eq (Prod.ext (funext fun i => Fin.elim0 i)
    (congrArg (· • x) (segProd_succ (fun _ : Fin 1 => a) 0 Nat.one_pos)))⟩

/-- The edge from `(a, x)` over `[1]` to `x`. -/
noncomputable def keepEdge (a : M) (x : P) :
    Edge (vertex one (fun _ => a) x) (point (M := M) x).1 :=
  (nerve.edgeMk (keepHom a x)).ofEq rfl (point_val x).symm

/-- The edge from `(a, x)` over `[1]` to `a • x`. -/
noncomputable def actEdge (a : M) (x : P) :
    Edge (vertex one (fun _ => a) x) (point (M := M) (a • x)).1 :=
  (nerve.edgeMk (actHom a x)).ofEq rfl (point_val (a • x)).symm

/-- Two coCartesian edges over the two maps `[0] → [1]` out of an object over `a` compute the
action: the first keeps the element and the second acts on it by `a`. -/
theorem value_of_legs {a : M}
    {m y : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋0⦌}
    {x : (nerve (OrderedElements (functor M P))) _⦋0⦌} {π : Edge x m.1} {c : Edge x y.1}
    (hx : (toMonoid M P).app _ x = (monoidObject a).1)
    (hπ : (toMonoid M P ≫ orderedBarProj M).app _ π.edge =
      (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) 0)).edge)
    (hπc : IsCoCartesianEdge (toMonoid M P ≫ orderedBarProj M) π.edge)
    (hc : (toMonoid M P ≫ orderedBarProj M).app _ c.edge =
      (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) 1)).edge)
    (hcc : IsCoCartesianEdge (toMonoid M P ≫ orderedBarProj M) c.edge) :
    x = vertex one (fun _ => a) (value m) ∧ value y = a • value m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = point k := ⟨_, eq_point m⟩
  obtain ⟨l, rfl⟩ : ∃ l, y = point l := ⟨_, eq_point y⟩
  obtain ⟨⟨b, e, v⟩, rfl⟩ := nerveEquiv.symm.surjective x
  have hx' : (OrderedElements.mapFunctor (forget M P)).obj ⟨b, (e, v)⟩ =
      (⟨one, fun _ => a⟩ : OrderedElements (orderedBarFunctor M)) :=
    congrArg (fun s : ComposableArrows _ 0 => s.obj 0) hx
  obtain rfl : b = one := congrArg OrderedElements.base hx'
  obtain rfl : e = fun _ => a := eq_of_heq (OrderedElements.mk.inj hx').2
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective (x := (⟨one, (fun _ => a, v)⟩ :
    OrderedElements (functor M P))) (y := ⟨zero, (fun i => Fin.elim0 i, k)⟩) π
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective (x := (⟨one, (fun _ => a, v)⟩ :
    OrderedElements (functor M P))) (y := ⟨zero, (fun i => Fin.elim0 i, l)⟩) c
  have hfb : f.1 = leg 0 := edgeMk_base f _ hπ
  have hgb : g.1 = leg 1 := edgeMk_base g _ hc
  have hf := (OrderedElements.isCoCartesianEdge_iff (functor M P) f).1 hπc
  have hg := (OrderedElements.isCoCartesianEdge_iff (functor M P) g).1 hcc
  rw [hfb] at hf
  rw [hgb] at hg
  have hk : k = v := (congrArg Prod.snd hf).symm.trans
    ((congrArg (· • v) (segProd_self (fun _ : Fin 1 => a) 1)).trans (one_smul M v))
  have hl : l = a • v := (congrArg Prod.snd hg).symm.trans
    (congrArg (· • v) (segProd_succ (fun _ : Fin 1 => a) 0 Nat.one_pos))
  subst hk hl
  exact ⟨rfl, rfl⟩

/-- Two morphisms give a triangle on edges with their simplices. -/
theorem nonempty_triangle {C : Type u} [Category.{0} C] {x y z : C} (k : x ⟶ y) (l : y ⟶ z)
    {x' y' z' : (nerve C) _⦋0⦌} {f : Edge x' y'} {f' : Edge y' z'} {d : Edge x' z'}
    (hf : f.edge = ComposableArrows.mk₁ k) (hf' : f'.edge = ComposableArrows.mk₁ l)
    (hd : d.edge = ComposableArrows.mk₁ (k ≫ l)) : Nonempty (Edge.CompStruct f f' d) :=
  ⟨Edge.CompStruct.mk (ComposableArrows.mk₂ k l) ((nerve.δ₂_mk₂_eq k l).trans hf.symm)
    ((nerve.δ₀_mk₂_eq k l).trans hf'.symm) ((nerve.δ₁_mk₂_eq k l).trans hd.symm)⟩

/-- The edge of an inequality. -/
noncomputable def fibreEdge {x y : P} (hxy : x ≤ y) : Edge (point (M := M) x) (point y) :=
  (nerve.edgeMk (⟨le_rfl, hxy⟩ : (⟨(fun i => Fin.elim0 i, x)⟩ :
    OrderedElements.Fibre (functor M P) zero) ⟶ ⟨(fun i => Fin.elim0 i, y)⟩)).map underlyingMap

/-- A morphism between objects over `[0]` goes up in `P`. -/
theorem value_le_value {x y : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋0⦌}
    (e : Edge x y) : value x ≤ value y := by
  obtain ⟨k, rfl⟩ : ∃ k, x = point k := ⟨_, eq_point x⟩
  obtain ⟨l, rfl⟩ : ∃ l, y = point l := ⟨_, eq_point y⟩
  obtain ⟨f, -⟩ := nerve.edgeMk_surjective (x := (⟨zero, (fun i => Fin.elim0 i, k)⟩ :
    OrderedElements (functor M P))) (y := ⟨zero, (fun i => Fin.elim0 i, l)⟩)
    ((e.map (tensoredUnderlying (orderedBarProj M) (toMonoid M P)).ι).ofEq (point_val k)
      (point_val l))
  have hf := f.2
  rw [show f.1 = 𝟙 zero from Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)] at hf
  exact (le_of_eq_of_le
    (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((functor M P).map_id zero)) _).symm hf).2

/-- Every triangle over `[0]` commutes. -/
theorem nonempty_fibreTriangle
    {x y z : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋0⦌}
    (f : Edge x y) (f' : Edge y z) (d : Edge x z) : Nonempty (Edge.CompStruct f f' d) := by
  let e := OrderedElements.fibreIso (functor M P) zero
  obtain ⟨x', hx⟩ := nerveEquiv.symm.surjective (e.inv.app _ x)
  obtain ⟨y', hy⟩ := nerveEquiv.symm.surjective (e.inv.app _ y)
  obtain ⟨z', hz⟩ := nerveEquiv.symm.surjective (e.inv.app _ z)
  obtain ⟨k, hk⟩ := nerve.edgeMk_surjective ((f.map e.inv).ofEq hx.symm hy.symm)
  obtain ⟨l, hl⟩ := nerve.edgeMk_surjective ((f'.map e.inv).ofEq hy.symm hz.symm)
  obtain ⟨m, hm⟩ := nerve.edgeMk_surjective ((d.map e.inv).ofEq hx.symm hz.symm)
  obtain ⟨c⟩ := nonempty_triangle k l (f := f.map e.inv) (f' := f'.map e.inv) (d := d.map e.inv)
    (congrArg Edge.edge hk).symm (congrArg Edge.edge hl).symm
    ((congrArg Edge.edge hm).symm.trans (congrArg ComposableArrows.mk₁ (Subsingleton.elim m _)))
  have hid : ∀ t, e.hom.app (op ⦋1⦌) (e.inv.app (op ⦋1⦌) t) = t := fun t =>
    congrArg (fun φ => φ.app (op ⦋1⦌) t) e.inv_hom_id
  exact ⟨Edge.CompStruct.mk (e.hom.app _ c.simplex)
    (((SSet.δ_naturality_apply _ _ _).symm.trans (congrArg (e.hom.app _) c.d₂)).trans (hid _))
    (((SSet.δ_naturality_apply _ _ _).symm.trans (congrArg (e.hom.app _) c.d₀)).trans (hid _))
    (((SSet.δ_naturality_apply _ _ _).symm.trans (congrArg (e.hom.app _) c.d₁)).trans (hid _))⟩

/-! ### Equivariant maps and their adjoints -/

section Galois

variable (g : P →o Q) (hg : ∀ (a : M) (x : P), g (a • x) = a • g x) (h : Q →o P)

/-- The linear functor of an equivariant monotone map. -/
abbrev linearMap : nerve (OrderedElements (functor M P)) ⟶ nerve (OrderedElements (functor M Q)) :=
  nerveMap (OrderedElements.mapFunctor (ActionBar.map g hg))

/-- The functor of an equivariant monotone map is linear. -/
theorem isLinearFunctor_linearMap :
    IsLinearFunctor (orderedBarProj M) (toMonoid M P) (toMonoid M Q) (linearMap g hg) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf := (OrderedElements.isCoCartesianEdge_iff (functor M P) f).1 he
  rw [nerveMap_app_mk₁]
  refine (OrderedElements.isCoCartesianEdge_iff (functor M Q) _).2 ?_
  exact (congrArg (fun φ => φ x.val) ((ActionBar.map g hg).naturality f.1)).symm.trans
    (congrArg ((ActionBar.map g hg).app y.base) hf)

variable {g h}

omit [MulLeftMono M] [MulRightMono M] [MonotoneAction M P] in
include hg in
/-- The comparison inequality of the right adjoint of an equivariant map. -/
theorem smul_right_le (gc : GaloisConnection g h) (a : M) (n : Q) : a • h n ≤ h (a • n) :=
  gc.le_u (by rw [hg]; exact MonotoneAction.smul_le_smul le_rfl (gc.l_u_le n))

omit [MulLeftMono M] [MulRightMono M] [MonotoneAction M P] in
include hg in
/-- The comparison inequality of the left adjoint of an equivariant map. -/
theorem left_smul_le (gc : GaloisConnection h g) (a : M) (n : Q) : h (a • n) ≤ a • h n :=
  gc.l_le (by rw [hg]; exact MonotoneAction.smul_le_smul le_rfl (gc.le_u_l n))

variable (gc : GaloisConnection g h)

/-- The right adjoint as a functor over the monoid. -/
abbrev rightFunctor : OrderedElements (functor M Q) ⥤ OrderedElements (functor M P) :=
  laxFunctor h (smul_right_le hg gc)

/-- The right adjoint on the underlying infinity-categories. -/
noncomputable def rightUnderlying :
    (tensoredUnderlying (orderedBarProj M) (toMonoid M Q) : SSet.{u}) ⟶
      tensoredUnderlying (orderedBarProj M) (toMonoid M P) :=
  fibreMap (nerveMap (rightFunctor hg gc))
    (show nerveMap (rightFunctor hg gc) ≫ nerveMap (OrderedElements.π (functor M P)) =
      nerveMap (OrderedElements.π (functor M Q)) from (nerveMap_comp' _ _).symm) _

/-- The counit over the monoid. -/
def counitOver : rightFunctor hg gc ⋙ OrderedElements.mapFunctor (ActionBar.map g hg) ⟶
    𝟭 (OrderedElements (functor M Q)) where
  app x := ⟨𝟙 x.base, le_of_eq_of_le
    (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((functor M Q).map_id x.base)) _)
    (show (x.val.1, g (h x.val.2)) ≤ x.val from ⟨le_rfl, gc.l_u_le x.val.2⟩)⟩
  naturality _ _ f := Subtype.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)

/-- The counit over the monoid does not move the base. -/
theorem nerveHomotopy_counitOver_comp :
    nerveHomotopy (counitOver hg gc) ≫ toMonoid M Q =
      fst _ _ ≫ toMonoid M Q := by
  rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight]
  have e : Functor.whiskerRight (counitOver hg gc) (OrderedElements.mapFunctor (forget M Q)) =
      𝟙 (OrderedElements.mapFunctor (forget M Q)) := by
    ext x
    exact Subtype.ext rfl
  exact (congrArg nerveHomotopy e).trans (nerveHomotopy_id _)

/-- A transformation over the monoid restricted to the underlying infinity-categories. -/
noncomputable def restrictTransformation
    (H : nerve (OrderedElements (functor M Q)) ⊗ Δ[1] ⟶ nerve (OrderedElements (functor M Q)))
    (hH : H ≫ toMonoid M Q = fst _ _ ≫ toMonoid M Q) :
    (tensoredUnderlying (orderedBarProj M) (toMonoid M Q) : SSet.{u}) ⊗ Δ[1] ⟶
      tensoredUnderlying (orderedBarProj M) (toMonoid M Q) :=
  Subcomplex.lift (((tensoredUnderlying (orderedBarProj M) (toMonoid M Q)).ι ▷ Δ[1]) ≫ H) (by
    refine range_le_fibre _ _ _ ?_
    rw [Category.assoc, reassoc_of% hH, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      fibre_ι_comp]
    rfl)

/-- The counit on the underlying infinity-categories. -/
noncomputable def counitUnderlying :
    (tensoredUnderlying (orderedBarProj M) (toMonoid M Q) : SSet.{u}) ⊗ Δ[1] ⟶
      tensoredUnderlying (orderedBarProj M) (toMonoid M Q) :=
  restrictTransformation (nerveHomotopy (counitOver hg gc)) (nerveHomotopy_counitOver_comp hg gc)

theorem rightUnderlying_point (n : Q) :
    (rightUnderlying hg gc).app _ (point n) = point (h n) :=
  Subtype.ext (ComposableArrows.ext₀ rfl)

theorem underlying_point (x : P) :
    (isLinearFunctor_linearMap g hg).underlying.app _ (point x) = point (g x) :=
  Subtype.ext (ComposableArrows.ext₀ rfl)

/-- A component of the counit. -/
noncomputable def counitEdge (n : Q) :
    Edge ((isLinearFunctor_linearMap g hg).underlying.app _
      ((rightUnderlying hg gc).app _ (point n))) (point n) :=
  (fibreEdge (M := M) (gc.l_u_le n)).ofEq
    (by rw [rightUnderlying_point, underlying_point]) rfl

theorem counitEdge_edge (n : Q) : (counitEdge hg gc n).edge =
    yonedaEquiv (lift (const (point n)) (𝟙 Δ[1]) ≫ counitUnderlying hg gc) := by
  have h₁ : (counitEdge hg gc n).edge.1 = ComposableArrows.mk₁
      ((counitOver hg gc).app ⟨zero, (fun i => Fin.elim0 i, n)⟩) :=
    ComposableArrows.ext₁ rfl rfl (Subtype.ext rfl)
  refine Subtype.ext ((h₁.trans (component_nerveHomotopy (counitOver hg gc) _).symm).trans ?_)
  refine (congrArg (fun t => SSet.yonedaEquiv (lift (const t) (𝟙 Δ[1]) ≫
    nerveHomotopy (counitOver hg gc))) (point_val (M := M) n).symm).trans ?_
  rfl

theorem value_rightUnderlying
    (y : (tensoredUnderlying (orderedBarProj M) (toMonoid M Q) : SSet.{u}) _⦋0⦌) :
    value ((rightUnderlying hg gc).app _ y) = h (value y) := by
  obtain ⟨k, rfl⟩ : ∃ k, y = point k := ⟨_, eq_point y⟩
  rw [rightUnderlying_point]
  rfl

/-- Edges between points are invertible only between equal points. -/
theorem value_eq_of_isInvertibleEdge
    {x y : (tensoredUnderlying (orderedBarProj M) (toMonoid M P) : SSet.{u}) _⦋0⦌}
    {e : Edge x y} (he : IsInvertibleEdge e) : value x = value y := by
  obtain ⟨g', -, -⟩ := he
  exact le_antisymm (value_le_value e) (value_le_value g')

end Galois

section LeftAdjoint

/-- A monotone map on the elements over `[0]`. -/
def monotoneFibre (k : Q →o P) :
    OrderedElements.Fibre (functor M Q) zero ⥤ OrderedElements.Fibre (functor M P) zero where
  obj s := ⟨(s.val.1, k s.val.2)⟩
  map e := ⟨e.down.1, k.monotone e.down.2⟩

/-- A monotone map on the underlying infinity-categories. -/
noncomputable def monotoneUnderlying (k : Q →o P) :
    (tensoredUnderlying (orderedBarProj M) (toMonoid M Q) : SSet.{u}) ⟶
      tensoredUnderlying (orderedBarProj M) (toMonoid M P) :=
  (OrderedElements.fibreIso (functor M Q) zero).inv ≫ nerveMap (monotoneFibre k) ≫
    (OrderedElements.fibreIso (functor M P) zero).hom

theorem monotoneUnderlying_point (k : Q →o P) (n : Q) :
    (monotoneUnderlying (M := M) k).app _ (point n) = point (k n) := by
  refine (congrArg (fun t => (nerveMap (monotoneFibre (M := M) k) ≫
    (OrderedElements.fibreIso (functor M P) zero).hom).app _ t)
    (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm
      (⟨(fun i => Fin.elim0 i, n)⟩ : OrderedElements.Fibre (functor M Q) zero)))
      (OrderedElements.fibreIso (functor M Q) zero).hom_inv_id)).trans ?_
  exact congrArg ((OrderedElements.fibreIso (functor M P) zero).hom.app _) (ComposableArrows.ext₀ rfl)

variable {g : P →o Q} (hg : ∀ (a : M) (x : P), g (a • x) = a • g x) {h : Q →o P}
  (gc : GaloisConnection h g)

/-- The unit on the elements over `[0]`. -/
def unitFibre : 𝟭 (OrderedElements.Fibre (functor M Q) zero) ⟶
    monotoneFibre h ⋙ monotoneFibre g where
  app s := ⟨le_rfl, gc.le_u_l s.val.2⟩
  naturality _ _ _ := Subsingleton.elim _ _

/-- The unit on the underlying infinity-categories. -/
noncomputable def unitUnderlying :
    (tensoredUnderlying (orderedBarProj M) (toMonoid M Q) : SSet.{u}) ⊗ Δ[1] ⟶
      tensoredUnderlying (orderedBarProj M) (toMonoid M Q) :=
  ((OrderedElements.fibreIso (functor M Q) zero).inv ▷ Δ[1]) ≫ nerveHomotopy (unitFibre gc) ≫
    (OrderedElements.fibreIso (functor M Q) zero).hom

/-- A component of the unit. -/
noncomputable def unitEdge (n : Q) :
    Edge (point (M := M) n) ((isLinearFunctor_linearMap g hg).underlying.app _
      ((monotoneUnderlying h).app _ (point n))) :=
  (fibreEdge (M := M) (gc.le_u_l n)).ofEq rfl
    (by rw [monotoneUnderlying_point, underlying_point])

theorem unitEdge_edge (n : Q) : (unitEdge hg gc n).edge =
    yonedaEquiv (lift (const (point (M := M) n)) (𝟙 Δ[1]) ≫ unitUnderlying gc) := by
  let e := OrderedElements.fibreIso (functor M Q) zero
  let s : OrderedElements.Fibre (functor M Q) zero := ⟨(fun i => Fin.elim0 i, n)⟩
  have hs : e.inv.app _ (point (M := M) n) = nerveEquiv.symm s :=
    congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm s)) e.hom_inv_id
  symm
  refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (nerveHomotopy (unitFibre gc) ≫ e.hom))
      ((lift_whiskerRight _ _ _).trans (congrArg (lift · (𝟙 Δ[1]))
        ((const_comp _ _).trans (congrArg SSet.const hs))))))).trans ?_
  refine ((component_comp _ e.hom _).trans
    (congrArg (e.hom.app _) (component_nerveHomotopy (unitFibre gc) s))).trans ?_
  exact congrArg (e.hom.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

end LeftAdjoint

/-! ### The natural numbers under multiplication -/

section Nat

instance : MonotoneAction ℕ ℕ := ⟨fun ha hx => Nat.mul_le_mul ha hx⟩

instance : MonotoneAction ℕ (ℕ × ℕ) :=
  ⟨fun ha hx => ⟨Nat.mul_le_mul ha hx.1, Nat.mul_le_mul ha hx.2⟩⟩

/-- Doubling. -/
def double : ℕ →o ℕ := ⟨fun x => 2 * x, fun _ _ h => Nat.mul_le_mul_left 2 h⟩

theorem double_smul (a x : ℕ) : double (a • x) = a • double x := Nat.mul_left_comm 2 a x

/-- Halving, rounded down. -/
def halfDown : ℕ →o ℕ := ⟨fun x => x / 2, fun _ _ h => Nat.div_le_div_right h⟩

theorem double_halfDown : GaloisConnection double halfDown := fun x n => by
  show 2 * x ≤ n ↔ x ≤ n / 2
  omega

/-- Halving, rounded up. -/
def halfUp : ℕ →o ℕ :=
  ⟨fun x => (x + 1) / 2, fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right h 1)⟩

theorem halfUp_double : GaloisConnection halfUp double := fun n x => by
  show (n + 1) / 2 ≤ x ↔ n ≤ 2 * x
  omega

end Nat

end InfinityCat.ActionBar
