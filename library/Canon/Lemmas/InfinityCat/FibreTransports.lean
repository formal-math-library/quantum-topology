import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible

/-!
# Transport between the fibres of a left fibration

Let `W` be a left fibration over a quasicategory. A class of edges of the base takes a point of
the fibre over its source to one component of the fibre over its target: that of the end of any
lift of an edge of the class. This is functorial in the class and natural in `W`.

## Main definitions and results

* `InfinityCat.Transports`: the relation.
* `InfinityCat.Transports.exists_right`, `InfinityCat.Transports.trans`,
  `InfinityCat.Transports.div`: existence, composition and division.
* `InfinityCat.transports_id_iff`: along an identity it is being in one component.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet
open SSet (overFibreMap leftFibrations)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}} {W W' : Over B} {u v w : B _⦋0⦌}

/-- A point over the source and one over the target of a class of edges are the ends of an edge
over an edge of the class. -/
def Transports (a : hoObj u ⟶ hoObj v) (x : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌)
    (y : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌) : Prop :=
  ∃ (ε : Edge ((pullback.fst _ _ : _ ⟶ W.left).app _ x) ((pullback.fst _ _ : _ ⟶ W.left).app _ y))
    (e : Edge u v), W.hom.app _ ε.edge = e.edge ∧ edgeClass e = a

/-- The image of a point of a fibre. -/
theorem hom_app_fst (x : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌) :
    W.hom.app _ ((pullback.fst _ _ : _ ⟶ W.left).app _ x) = u :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := W.hom)
    (g := SSet.const (X := Δ[0]) u)) (op ⦋0⦌)) x :).trans (SSet.const_app_vertex _ _)

/-- Points of a fibre are determined by their images. -/
theorem fibre_point_ext {x y : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}
    (h : (pullback.fst _ _ : _ ⟶ W.left).app _ x = (pullback.fst _ _ : _ ⟶ W.left).app _ y) :
    x = y :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h).trans (SSet.yonedaEquiv_symm_comp _ _).symm))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- A point of a fibre with a given image. -/
theorem exists_fibre_point (y : W.left _⦋0⦌) (h : W.hom.app _ y = u) :
    ∃ x : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌,
      (pullback.fst _ _ : _ ⟶ W.left).app _ x = y :=
  ⟨SSet.yonedaEquiv (pullback.lift (SSet.const (X := Δ[0]) y) (𝟙 _)
      (by rw [Category.id_comp, SSet.const_comp, h])),
    by rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]⟩

/-- The map of fibres on images. -/
theorem fst_app_overFibreMap (f : W ⟶ W')
    (x : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌) :
    (pullback.fst _ _ : _ ⟶ W'.left).app _ ((overFibreMap f u).app _ x) =
      f.left.app _ ((pullback.fst _ _ : _ ⟶ W.left).app _ x) := by
  have h : overFibreMap f u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.left :=
    pullback.lift_fst _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x

namespace Transports

variable {a : hoObj u ⟶ hoObj v} {b : hoObj v ⟶ hoObj w}
  {x : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}
  {y : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}
  {z : (pullback W.hom (SSet.const (X := Δ[0]) w)) _⦋0⦌}

/-- An edge over an edge gives transport along its class. -/
theorem of_edge (e : Edge u v)
    (ε : Edge ((pullback.fst _ _ : _ ⟶ W.left).app _ x) ((pullback.fst _ _ : _ ⟶ W.left).app _ y))
    (h : W.hom.app _ ε.edge = e.edge) : Transports (edgeClass e) x y :=
  ⟨ε, e, h, rfl⟩

variable [Quasicategory B] (hW : leftFibrations W.hom)

include hW

/-- **Every point is transported somewhere.** -/
theorem exists_right (a : hoObj u ⟶ hoObj v)
    (x : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌) : ∃ y, Transports a x y := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨t, ht, ε, hε⟩ := LeftClass.exists_edge_from hW (hom_app_fst x) e
  obtain ⟨y, rfl⟩ := exists_fibre_point t ht
  exact ⟨y, of_edge e ε hε⟩

/-- **Division**: two transports of one point differ by one over any edge of the quotient. -/
theorem div (h : Transports a x y) {c : hoObj u ⟶ hoObj w} (h' : Transports c x z) (g : Edge v w)
    (hg : a ≫ edgeClass g = c) :
    ∃ δ : Edge ((pullback.fst _ _ : _ ⟶ W.left).app _ y)
      ((pullback.fst _ _ : _ ⟶ W.left).app _ z), W.hom.app _ δ.edge = g.edge := by
  obtain ⟨ε, e, he, rfl⟩ := h
  obtain ⟨ε', e', he', rfl⟩ := h'
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff e g e').2 hg
  obtain ⟨τ, h₂, h₁, hτ⟩ := hW.exists_triangle ε.edge ε'.edge σ.simplex
    (ε.src_eq.trans ε'.src_eq.symm) (σ.d₂.trans he.symm) (σ.d₁.trans he'.symm)
  exact ⟨Edge.mk (W.left.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (W.left.δ 0) h₂).trans ε.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (W.left.δ 0) h₁).trans ε'.tgt_eq)),
    (δ_naturality_apply W.hom 0 τ).trans ((congrArg (B.δ 0) hτ).trans σ.d₀)⟩

/-- Division, on classes. -/
theorem div' (h : Transports a x y) {c : hoObj u ⟶ hoObj w} (h' : Transports c x z)
    (hb : a ≫ b = c) : Transports b y z := by
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq b
  obtain ⟨δ, hδ⟩ := h.div hW h' g hb
  exact of_edge g δ hδ

/-- **Composition.** -/
theorem trans (h : Transports a x y) (h' : Transports b y z) : Transports (a ≫ b) x z := by
  obtain ⟨ε, e, he, rfl⟩ := h
  obtain ⟨ε', e', he', rfl⟩ := h'
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  obtain ⟨c, ⟨s⟩⟩ := exists_compStruct ε ε'
  let g : Edge u w := (c.map W.hom).ofEq (hom_app_fst x) (hom_app_fst z)
  refine ⟨c, g, rfl, ((TwoCells.nonempty_compStruct_iff e e' g).1 ⟨Edge.CompStruct.mk
    (W.hom.app _ s.simplex) ((s.map W.hom).d₂.trans he) ((s.map W.hom).d₀.trans he')
    (s.map W.hom).d₁⟩).symm⟩

end Transports

variable [Quasicategory B] (hW : leftFibrations W.hom)
  {x x' : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌}

omit [Quasicategory B] in
/-- A point transports to itself. -/
theorem transports_id_self (x : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌) :
    Transports (𝟙 (hoObj u)) x x :=
  ⟨Edge.id _, Edge.id u, by
    rw [Edge.id_edge, Edge.id_edge, SSet.σ_naturality_apply, hom_app_fst],
    HomotopyCategory.homMk_id _⟩

include hW

/-- **Along an identity it is being in one component.** -/
theorem transports_id_iff : Transports (𝟙 (hoObj u)) x x' ↔ π₀.mk x = π₀.mk x' := by
  constructor
  · intro h
    obtain ⟨δ, hδ⟩ := (transports_id_self x).div hW h (Edge.id u)
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
    have hq : SSet.yonedaEquiv.symm δ.edge ≫ W.hom =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const u := by
      rw [SSet.comp_const]
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hδ, Edge.id_edge]
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => B.map g.op u) (Subsingleton.elim _ _)
    let p : Δ[1] ⟶ pullback W.hom (SSet.const (X := Δ[0]) u) := pullback.lift _ _ hq
    have hp : (pullback.fst _ _ : _ ⟶ W.left).app _ (SSet.yonedaEquiv p) = δ.edge := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    refine π₀.sound (Edge.mk (SSet.yonedaEquiv p) (fibre_point_ext ?_) (fibre_point_ext ?_))
    · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hp).trans δ.src_eq)
    · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hp).trans δ.tgt_eq)
  · intro h
    have := InfinityCat.kanComplex_fibre_of_leftFibration hW u
    obtain ⟨ε⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
    refine ⟨ε.map (pullback.fst _ _), Edge.id u, ?_, HomotopyCategory.homMk_id _⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := W.hom)
      (g := SSet.const (X := Δ[0]) u)) (op ⦋1⦌)) ε.edge :).trans ?_
    rw [Edge.id_edge]
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => B.map g.op u) (Subsingleton.elim _ _)

namespace Transports

variable {a : hoObj u ⟶ hoObj v} {y y' : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}

/-- Transports of one point are in one component. -/
theorem π₀_mk_eq (h : Transports a x y) (h' : Transports a x y') : π₀.mk y = π₀.mk y' :=
  (transports_id_iff hW).1 (h.div' hW h' (Category.comp_id a))

/-- Transport depends on components alone. -/
theorem congr (h : Transports a x y) (hx : π₀.mk x = π₀.mk x') (hy : π₀.mk y = π₀.mk y') :
    Transports a x' y' := by
  have := (((transports_id_iff hW).2 hx.symm).trans hW h).trans hW ((transports_id_iff hW).2 hy)
  rwa [Category.id_comp, Category.comp_id] at this

/-- Transport along a class with a right inverse reverses. -/
theorem inv (h : Transports a x y) {b : hoObj v ⟶ hoObj u} (hab : a ≫ b = 𝟙 _) :
    Transports b y x :=
  h.div' hW (transports_id_self x) hab

/-- Transport along a class with a left inverse reaches everything. -/
theorem exists_left {b : hoObj v ⟶ hoObj u} (hba : b ≫ a = 𝟙 _)
    (y : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌) : ∃ x, Transports a x y := by
  obtain ⟨x, hx⟩ := exists_right hW b y
  exact ⟨x, hx.inv hW hba⟩

omit [Quasicategory B] hW in
/-- Maps over the base preserve transport. -/
theorem map (f : W ⟶ W') (h : Transports a x y) :
    Transports a ((overFibreMap f u).app _ x) ((overFibreMap f v).app _ y) := by
  obtain ⟨ε, e, he, rfl⟩ := h
  refine ⟨(ε.map f.left).ofEq (fst_app_overFibreMap f x).symm (fst_app_overFibreMap f y).symm, e,
    ?_, rfl⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋1⦌)) ε.edge :).trans ?_
  exact he

end Transports

end InfinityCat

end
