import Canon.Lemmas.FactorizationHomology.GapConfiguration
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FurtherNotions.StrictColimit

/-!
# The bar construction of a point

The colimit of the constant diagram at a point is the homotopy type of the nerve of its shape. So
if a functor from the shape to a group tells two parallel arrows apart, then no diagram of that
shape has a colimit cocone with a contractible vertex and invertible legs. The pieces of a point
over the disc-like subsets of `[-1, 1]` that contain both end points are points, and so are the
objects of the simplicial object that they give by gaps.

## Main results

* `FurtherNotions.PointDiagram.map_eq_map_of_isColimitCocone`
* `FurtherNotions.PointDiagram.exists_gapDegree`: every number of gaps occurs.
* `FurtherNotions.PointDiagram.map_eq_map_of_bar`
-/

universe v

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

noncomputable section

/-! ### Diagrams of points -/

namespace FurtherNotions.PointDiagram

open CoherentNerve InfinityCat SSet SatakeTheory.AnimatedEquivalence

variable {A : Type} [Category.{v} A] {P : Kan.{v}}

variable (A) in
/-- The shape `A` itself. -/
abbrev wholeShape : Over (nerve A) :=
  Over.mk (𝟙 (nerve A))

/-- The diagram of the constant functor at `P` is constant. -/
theorem shapeDiagram_const : shapeDiagram (valueDiagram ((Functor.const A).obj P)) (wholeShape A) =
    SSet.const (vertexOf P) := by
  refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Eq.trans (congrArg ((ofNerve Kan.{v}).app _) ?_) (NatTrans.naturality_apply
    (ofNerve Kan.{v}) (SimplexCategory.const _ ⦋0⦌ 0).op (nerveEquiv.symm P))
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => rfl

variable (A P) in
/-- The values of the constant functor project to the shape. -/
def valuesProj : shapeValues ((Functor.const A).obj P) (wholeShape A) ⟶ nerve A where
  app _ := ↾fun z => z.1.1

/-- A point of `P` gives a section. -/
def valuesSection (p : P.obj _⦋0⦌) :
    nerve A ⟶ shapeValues ((Functor.const A).obj P) (wholeShape A) where
  app d := ↾fun x => valueOver (wholeShape A) x
    (P.obj.map (SimplexCategory.const d.unop ⦋0⦌ 0).op p)
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => shapeValues_ext ?_ ?_
    · rfl
    · exact congrArg (Sigma.mk _)
        (Functor.map_comp_apply P.obj (SimplexCategory.const d.unop ⦋0⦌ 0).op θ p)

/-- A functor to a group whose nerve is homotopic to a constant map does not tell parallel arrows
apart. -/
theorem map_eq_map_of_homotopy {G : Type v} [Group G] {Φ : A ⥤ SingleObj G}
    {t : (nerve (SingleObj G)) _⦋0⦌} (H : SSet.Homotopy (nerveMap Φ) (SSet.const t)) {a b : A}
    (f g : a ⟶ b) : Φ.map f = Φ.map g := by
  have h₁ : SSet.const t = nerveMap ((Functor.const A).obj (nerveEquiv t)) := by
    obtain ⟨M, rfl⟩ := nerveEquiv.symm.surjective t
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  let α := homotopyTransformation H.h H.h₀ (H.h₁.trans h₁)
  have h := (α.naturality f).trans (α.naturality g).symm
  exact (cancel_mono (α.app b)).1 h

/-- If the contractible space `P` is equivalent to the values of the constant functor at `P`, then
parallel arrows of the shape cannot be told apart. -/
theorem map_eq_map_of_isHomotopyEquivalence {S : SSet.{v}}
    {κ : shapeValues ((Functor.const A).obj P) (wholeShape A) ⟶ S}
    (hκ : HigherCat.IsWeakEquivalence κ) {k : P.obj ⟶ S} (hk : IsHomotopyEquivalence k)
    {p : P.obj _⦋0⦌} (hp : Nonempty (SSet.Homotopy (𝟙 P.obj) (SSet.const p))) {G : Type v} [Group G]
    (Φ : A ⥤ SingleObj G) {a b : A} (f g : a ⟶ b) : Φ.map f = Φ.map g := by
  obtain ⟨l, -, ⟨H⟩⟩ := hk
  obtain ⟨H'⟩ := hp
  have : SSet.KanComplex (nerve (SingleObj G)) := HigherCat.kanComplex_nerve_of_groupoid _
  obtain ⟨c, hc⟩ := (hκ (nerve (SingleObj G))).2 (.mk (valuesProj A P ≫ nerveMap Φ))
  obtain ⟨w, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
  have h₁ : HigherCat.HomotopyClass.mk w = .mk (SSet.const (w.app _ (k.app _ p))) := by
    have h := HigherCat.HomotopyClass.mk_comp_congr_left
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H) w
    have h' := HigherCat.HomotopyClass.mk_comp_congr_right l
      (HigherCat.HomotopyClass.mk_comp_congr_left
        (HigherCat.HomotopyClass.mk_eq_of_homotopy H') (k ≫ w))
    rw [Category.id_comp, const_comp, comp_const] at h'
    rw [Category.id_comp, Category.assoc] at h
    exact h.symm.trans h'
  have h₂ : HigherCat.HomotopyClass.mk (nerveMap Φ) = .mk (SSet.const (w.app _ (k.app _ p))) := by
    have h := congrArg (HigherCat.HomotopyClass.precomp (valuesSection p) _) hc
    have h' := HigherCat.HomotopyClass.mk_comp_congr_right (valuesSection p ≫ κ) h₁
    rw [comp_const] at h'
    exact h.symm.trans h'
  obtain ⟨K⟩ := HigherCat.nonempty_homotopy_of_mk_eq h₂
  exact map_eq_map_of_homotopy K f g

/-- If the constant diagram at a contractible space has a colimit cocone with the same vertex, then
parallel arrows of the shape cannot be told apart. -/
theorem map_eq_map_of_isColimitCocone_const {J : Type (v + 1)} [Category.{v} J] (F : J ⥤ A)
    [IsIso (StrictColimit.lowerNerve F)] {h : nerve J ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{v}}
    (hh : IsColimitCocone h (vertexOf P)) (h₀ : ι₀ ≫ h = SSet.const (vertexOf P)) {p : P.obj _⦋0⦌}
    (hp : Nonempty (SSet.Homotopy (𝟙 P.obj) (SSet.const p))) {G : Type v} [Group G]
    (Φ : A ⥤ SingleObj G) {a b : A} (f g : a ⟶ b) : Φ.map f = Φ.map g := by
  obtain ⟨S, κ, hκ⟩ : ∃ (S : Kan.{v}) (κ : shapeValues ((Functor.const A).obj P) (wholeShape A) ⟶
      S.obj), HigherCat.IsWeakEquivalence κ := by
    obtain ⟨R, η, hR, hη⟩ := HigherCat.exists_functor_isWeakEquivalence_kanComplex.{v}
    exact ⟨⟨R.obj _, hR _⟩, η.app _, hη _⟩
  have h₁ := isColimitCocone_labellingOfMap hκ
  have h₂ := (isColimitCocone_whiskerRight_iff (asIso (StrictColimit.lowerNerve F)) _ _ h₁.1).2 h₁
  obtain ⟨e, he⟩ := hh.exists_isInvertibleEdge h₂ (h₀.trans (((ι₀_comp_assoc _ _).trans
    (congrArg (_ ≫ ·) ((labellingOfMap κ).toStrictCocone.ι₀_cylinder.trans
      shapeDiagram_const))).trans (comp_const _ _)).symm)
  obtain ⟨k, hk⟩ := exists_isHomotopyEquivalence_of_isInvertibleEdge he
  exact map_eq_map_of_isHomotopyEquivalence hκ hk hp Φ f g

/-- A space that is equivalent to a point is contractible. -/
theorem exists_homotopy_const {Q : Kan.{v}} (q : Q.obj _⦋0⦌) (hQ : ∀ d, Subsingleton (Q.obj.obj d))
    {e : Edge (vertexOf Q) (vertexOf P)} (he : IsInvertibleEdge e) :
    ∃ p : P.obj _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 P.obj) (SSet.const p)) := by
  obtain ⟨k, l, -, ⟨H⟩⟩ := exists_isHomotopyEquivalence_of_isInvertibleEdge he
  have : SSet.KanComplex P.obj := P.property
  have h : l ≫ k.hom = SSet.const (k.hom.app _ q) :=
    (congrArg (· ≫ k.hom) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ =>
      (hQ d).elim _ _ : l = SSet.const q)).trans (const_comp _ _)
  exact ⟨_, KanHomotopy.homotopy_symm ⟨h ▸ H⟩⟩

/-- **Parallel arrows of the shape cannot be told apart** by functors to groups when a diagram of
spaces has a colimit cocone with invertible legs and vertex equivalent to a point. -/
theorem map_eq_map_of_isColimitCocone {J : Type (v + 1)} [Category.{v} J] (F : J ⥤ A)
    [IsIso (StrictColimit.lowerNerve F)] {h : nerve J ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{v}}
    {y : SSet.infinityCategoryOfSpaces.{v} _⦋0⦌} (hh : IsColimitCocone h y)
    (hi : IsInvertibleTransformation h) {Q : Kan.{v}} (q : Q.obj _⦋0⦌)
    (hQ : ∀ d, Subsingleton (Q.obj.obj d)) {e : Edge (vertexOf Q) y} (he : IsInvertibleEdge e)
    {G : Type v} [Group G] (Φ : A ⥤ SingleObj G) {a b : A} (f g : a ⟶ b) : Φ.map f = Φ.map g := by
  obtain ⟨P, rfl⟩ := exists_eq_vertexOf y
  have := quasicategory_infinityCategoryOfSpaces.{v}
  obtain ⟨p, hp⟩ := exists_homotopy_const q hQ he
  obtain ⟨h', h₀, hh'⟩ := hh.exists_of_areNaturallyEquivalent_of_apex ⟨h, rfl, hh.1, hi⟩
  exact map_eq_map_of_isColimitCocone_const F hh' h₀ hp Φ f g

end FurtherNotions.PointDiagram

/-! ### The bar construction -/

namespace FurtherNotions.PointDiagram

open CartesianMonoidalCategory CoherentNerve InfinityCat SSet
open FactorizationHomology (IntervalOp)
open FactorizationHomology.IntervalOp (Disc)

/-- Every number of gaps occurs. -/
theorem exists_gapDegree (n : ℕ) :
    ∃ U : Disc.containsEnds.{0}.FullSubcategory, IntervalOp.gapDegree U.obj.down.1 = n := by
  let X : FactorizationHomology.Bridge.GapData :=
    { deg := n
      start := fun i => ((i : ℕ) : ℝ) / (n + 1)
      stop := fun i => ((i : ℕ) : ℝ) / (n + 1)
      start_le_stop := fun _ => le_rfl
      neg_one_lt := fun i => lt_of_lt_of_le neg_one_lt_zero (by positivity)
      stop_lt_one := fun i => (div_lt_one (by positivity)).2 (by exact_mod_cast i.2)
      separated := fun i j h => by
        have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
        gcongr }
  exact ⟨X.toDisc, congrArg FactorizationHomology.Bridge.GapData.deg
    (FactorizationHomology.Bridge.GapData.data_toDisc.{0} X)⟩

/-- The edge of a cylinder at a vertex, along a map of the base. -/
theorem component_whiskerRight {K L C : SSet.{1}} (f : K ⟶ L) (h : L ⊗ Δ[1] ⟶ C) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ f ▷ Δ[1] ≫ h) =
      SSet.yonedaEquiv (lift (const (f.app _ k)) (𝟙 Δ[1]) ≫ h) := by
  rw [← Category.assoc, lift_whiskerRight, const_comp]

/-- A simplicial object given by gaps has a cocone with invertible legs when the pieces do. -/
theorem isInvertibleTransformation_bar {C : SSet.{1}} [Quasicategory C]
    {h : nerve Disc.containsEnds.{0}.FullSubcategory ⊗ Δ[1] ⟶ C} (hh : IsInvertibleTransformation h)
    {bar : NDelta.{1} 1 ⊗ Δ[1] ⟶ C}
    (e : AreNaturallyEquivalent h (Disc.gapsMap ▷ Δ[1] ≫ bar)) :
    IsInvertibleTransformation bar := by
  intro k
  obtain ⟨⟨Y⟩, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨U, hU⟩ := exists_gapDegree (Y.down 0).len
  let u : (nerve Disc.containsEnds.{0}.FullSubcategory) _⦋0⦌ := nerveEquiv.symm U
  have hk : Disc.gapsMap.app (op ⦋0⦌) u =
      (show NDelta.{1} 1 _⦋0⦌ from nerveEquiv.symm (op Y)) := by
    refine ComposableArrows.ext₀ (congrArg op (congrArg ULift.up (funext fun i => ?_)))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrArg SimplexCategory.mk hU
  have : Quasicategory (Δ[1] : SSet.{1}) := ChainColimit.quasicategory_stdSimplex 1
  let a : Edge _ _ := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))
  have ha (t : (Δ[1] : SSet.{1}) ⟶ C) : (a.map t).edge = SSet.yonedaEquiv t :=
    (SSet.yonedaEquiv_comp (𝟙 Δ[1]) t).symm.trans (congrArg SSet.yonedaEquiv (Category.id_comp t))
  have h₁ := (isInvertibleEdge_map_iff_of_areNaturallyEquivalent
    (e.comp_left (lift (const u) (𝟙 Δ[1]))) a).1
      (isInvertibleEdge_of_edge_eq (ha _).symm (hh u))
  refine isInvertibleEdge_of_edge_eq ((ha _).trans ?_) h₁
  exact (component_whiskerRight Disc.gapsMap bar u).trans
    (congrArg (fun k => SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ bar)) hk)

/-- **The colimit of the bar construction of a point along a diagram with a loop is no point.** -/
theorem map_eq_map_of_bar {A : Type} [SmallCategory A] {J : Type 1} [Category.{0} J] (F : J ⥤ A)
    [IsIso (StrictColimit.lowerNerve F)] (φ : J ⥤ (DeltaN.{1} 1)ᵒᵖ)
    {h : nerve Disc.containsEnds.{0}.FullSubcategory ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{0}}
    (hh : IsInvertibleTransformation h) {Q : Kan.{0}} (q : Q.obj _⦋0⦌)
    (hQ : ∀ d, Subsingleton (Q.obj.obj d)) (h₁ : ι₁ ≫ h = SSet.const (vertexOf Q))
    {bar : NDelta.{1} 1 ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{0}}
    (e : AreNaturallyEquivalent h (Disc.gapsMap ▷ Δ[1] ≫ bar))
    {y : infinityCategoryOfSpaces.{0} _⦋0⦌} (hy : ι₁ ≫ bar = SSet.const y)
    (hb : IsColimitCocone (nerveMap φ ▷ Δ[1] ≫ bar) y) {G : Type} [Group G] (Φ : A ⥤ SingleObj G)
    {a b : A} (f g : a ⟶ b) : Φ.map f = Φ.map g := by
  have := quasicategory_infinityCategoryOfSpaces.{0}
  have hi := isInvertibleTransformation_bar hh e
  obtain ⟨U, -⟩ := exists_gapDegree 0
  let u : (nerve Disc.containsEnds.{0}.FullSubcategory) _⦋0⦌ := nerveEquiv.symm U
  obtain ⟨ε, hε⟩ : ∃ ε : Edge (vertexOf Q) y, InfinityCat.IsInvertibleEdge ε := by
    have h₂ := e.comp_left ι₁
    rw [h₁, ι₁_comp_assoc, hy, comp_const] at h₂
    have h₃ := h₂.exists_edge u
    rwa [SSet.const_app_vertex, SSet.const_app_vertex] at h₃
  refine map_eq_map_of_isColimitCocone F hb (fun j => ?_) q hQ hε Φ f g
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
    (component_whiskerRight (nerveMap φ) bar j).symm (hi _)

end FurtherNotions.PointDiagram

end
