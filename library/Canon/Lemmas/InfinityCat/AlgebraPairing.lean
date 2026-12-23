import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.CommutativeModules
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.Components
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# Two maps of commutative algebras and the multiplication of their target

Two maps of commutative algebras from `a` to `b` give a map from the pair `(a, a)` to the pair
`(b, b)`, and followed by the multiplication of `b` one from the pair `(a, a)` to `b`.

## Main definition and results

* `InfinityCat.IsAlgebraPairing`: the map from the pair.
* `InfinityCat.exists_isAlgebraPairing`
* `InfinityCat.homMk_eq_of_rho`: maps into a tuple are determined by their components.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- In the nerve of a category the first two edges of a triangle determine the third. -/
theorem nerve_edge_eq_of_compStruct {D : Type u} [Category.{0} D]
    {x y z x' y' z' : (nerve D) _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} {f' : Edge x' y'}
    {g' : Edge y' z'} {h' : Edge x' z'} (c : Edge.CompStruct f g h) (c' : Edge.CompStruct f' g' h')
    (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) : h.edge = h'.edge :=
  c.d₁.symm.trans ((congrArg _ (nerve_ext_two (c.d₂.trans (hf.trans c'.d₂.symm))
    (c.d₀.trans (hg.trans c'.d₀.symm)))).trans c'.d₁)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- Maps into an object over `{*, 1, …, n}` are determined, up to homotopy, by their composites with
its projections. -/
theorem homMk_eq_of_rho [IsSymmetricMonoidal q] [Quasicategory V] {n : ℕ} {x y : V _⦋0⦌}
    (hx : q.app _ x = NFin.pt n) {c : Fin n → V _⦋0⦌} (r : ∀ i, Edge x (c i))
    (hr : ∀ i, q.app _ (r i).edge = (NFin.rho n i).edge ∧ IsCoCartesianEdge q (r i).edge)
    {h h' : Edge y x} (hh : q.app _ h.edge = q.app _ h'.edge)
    (H : ∀ i, HomotopyCategory.homMk h.toTruncated ≫ HomotopyCategory.homMk (r i).toTruncated =
      HomotopyCategory.homMk h'.toTruncated ≫ HomotopyCategory.homMk (r i).toTruncated) :
    HomotopyCategory.homMk h.toTruncated = HomotopyCategory.homMk h'.toTruncated := by
  have hq : IsInfinityOperad q := Checks.SymmetricMonoidalOperad.isInfinityOperad
  choose d hd using fun i => exists_compStruct h (r i)
  have hd' (i : Fin n) : Nonempty (Edge.CompStruct h' (r i) (d i)) :=
    (TwoCells.nonempty_compStruct_iff _ _ _).2
      ((H i).symm.trans ((TwoCells.nonempty_compStruct_iff _ _ _).1 (hd i)))
  obtain ⟨W, hW₂, hW₀, hW₁, -⟩ := FoundationalLemmas.InfinityOperad.exists_homotopy_of_components
    (hq.2.2.1 n x (fun i => (r i).edge) hx fun i => ⟨(r i).src_eq, hr i⟩) (fun i => (r i).src_eq)
    h.edge h'.edge h.tgt_eq h'.tgt_eq (h.src_eq.trans h'.src_eq.symm) hh
    (fun i => (hd i).some.simplex) (fun i => (hd' i).some.simplex) (fun i => (hd i).some.d₂)
    (fun i => (hd i).some.d₀) (fun i => (hd' i).some.d₂) (fun i => (hd' i).some.d₀)
    (fun i => (hd i).some.d₁.trans (hd' i).some.d₁.symm)
    fun i => nerve_ext_two (D := FinPtd.{u})
      (((hd i).some.map q).d₂.trans (hh.trans ((hd' i).some.map q).d₂.symm))
      (((hd i).some.map q).d₀.trans ((hd' i).some.map q).d₀.symm)
  exact ((Category.comp_id _).symm.trans (congrArg _ (HomotopyCategory.homMk_id _).symm)).trans
    ((TwoCells.nonempty_compStruct_iff h (Edge.id x) h').1 ⟨Edge.CompStruct.mk W hW₂ hW₀ hW₁⟩)

/-- The value of an edge of algebras at an object, as an edge of their values. -/
theorem exists_algebraEdge_value {a b : (commutativeAlgebras q : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (x : NFin.{u} _⦋0⦌) :
    ∃ ε : Edge ((algebraSection q a).app _ x) ((algebraSection q b).app _ x),
      ε.edge = (evalVertex V x).app _ e.edge.1 ∧ q.app _ ε.edge = NFin.σ 0 x := by
  have h (v : (commutativeAlgebras q : SSet.{u}) _⦋0⦌) :
      (evalVertex V x).app _ v.1 = (algebraSection q v).app _ x :=
    (congrArg _ (Equiv.apply_symm_apply _ v.1).symm).trans (evalVertex_homVertexEquiv _ _)
  refine ⟨(e.map ((operadAlgebras (𝟙 NFin.{u}) q).ι ≫ evalVertex V x)).ofEq (h a) (h b), rfl, ?_⟩
  exact (congrArg (fun φ => φ.app (op ⦋1⦌) ((Subcomplex.lift _
    (range_evalVertex_le q (𝟙 _) x (Z := operadAlgebras (𝟙 NFin.{u}) q) inf_le_left)).app _
      e.edge)) (fibre_ι_comp q x)).trans (const_app_one x _)

/-- Two maps of commutative algebras from `a` to `b`, applied to a pair and followed by the
multiplication of `b`, are the map `J` from the pair `(a, a)` to `b`. -/
def IsAlgebraPairing {a b : (commutativeAlgebras q : SSet.{u}) _⦋0⦌} (e : Fin 2 → Edge a b)
    (J : Edge ((algebraSection q a).app _ (NFin.pt 2)) ((algebraSection q b).app _ (NFin.pt 1))) :
    Prop :=
  ∃ (s : Edge ((algebraSection q a).app _ (NFin.pt 2)) ((algebraSection q b).app _ (NFin.pt 2)))
    (ε : Fin 2 → Edge ((algebraSection q a).app _ (NFin.pt 1))
      ((algebraSection q b).app _ (NFin.pt 1)))
    (d : Fin 2 → Edge ((algebraSection q a).app _ (NFin.pt 2))
      ((algebraSection q b).app _ (NFin.pt 1))),
    q.app _ s.edge = NFin.σ 0 (NFin.pt 2) ∧
    (∀ k, (ε k).edge = (evalVertex V (NFin.pt 1)).app _ (e k).edge.1) ∧
    Nonempty (Edge.CompStruct s ((NFin.fold 2).map (algebraSection q b)) J) ∧
    (∀ k, Nonempty (Edge.CompStruct s ((NFin.rho 2 k).map (algebraSection q b)) (d k))) ∧
    ∀ k, Nonempty (Edge.CompStruct ((NFin.rho 2 k).map (algebraSection q a)) (ε k) (d k))

/-- An algebra lies over the identity. -/
theorem app_algebraSection (a : (commutativeAlgebras q : SSet.{u}) _⦋0⦌) {n : SimplexCategoryᵒᵖ}
    (x : NFin.{u}.obj n) : q.app n ((algebraSection q a).app n x) = x :=
  congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => φ.app n x) (isOperadMap_algebraSection q a).1

/-- The projections of an algebra are coCartesian. -/
theorem isCoCartesianEdge_algebraSection_rho (a : (commutativeAlgebras q : SSet.{u}) _⦋0⦌) (n : ℕ)
    (k : Fin n) : IsCoCartesianEdge q ((NFin.rho n k).map (algebraSection q a)).edge :=
  ((isOperadMap_algebraSection q a).2 _ ⟨NFin.isInertEdge_rho n k, isCoCartesianEdge_id _⟩).2

/-- The map from the pair lies over the fold map. -/
theorem IsAlgebraPairing.app_edge {a b : (commutativeAlgebras q : SSet.{u}) _⦋0⦌}
    {e : Fin 2 → Edge a b} {J} (h : IsAlgebraPairing e J) :
    q.app _ J.edge = (NFin.fold 2).edge := by
  obtain ⟨s, ε, d, hs, -, ⟨c⟩, -⟩ := h
  exact nerve_edge_eq_of_compStruct (D := FinPtd.{u}) (c.map q) (.idComp (NFin.fold 2)) hs
    (app_algebraSection b _)

/-- **Two maps of commutative algebras give a map from the pair.** -/
theorem exists_isAlgebraPairing [IsSymmetricMonoidal q]
    {a b : (commutativeAlgebras q : SSet.{u}) _⦋0⦌} (e : Fin 2 → Edge a b) :
    ∃ J, IsAlgebraPairing e J := by
  have hq : IsInfinityOperad q := Checks.SymmetricMonoidalOperad.isInfinityOperad
  have := hq.1
  choose ε hε hεq using fun k => exists_algebraEdge_value (e k) (NFin.pt 1)
  choose d hd using fun k => exists_compStruct ((NFin.rho 2 k).map (algebraSection q a)) (ε k)
  have hdq (k : Fin 2) : q.app _ (d k).edge = (NFin.rho 2 k).edge :=
    nerve_edge_eq_of_compStruct (D := FinPtd.{u}) ((hd k).some.map q) (.compId (NFin.rho 2 k))
      (app_algebraSection a _) (hεq k)
  obtain ⟨h, ⟨h₁, h₀, hh, hT⟩, -⟩ := FoundationalLemmas.InfinityOperad.exists_edge_of_projections hq
    (x := (algebraSection q b).app _ (NFin.pt 2)) (y := (algebraSection q a).app _ (NFin.pt 2))
    (app_algebraSection b _) (e := fun k => ((NFin.rho 2 k).map (algebraSection q b)).edge)
    (e' := fun k => (d k).edge) (fun k => ⟨Edge.src_eq _, app_algebraSection b _,
      isCoCartesianEdge_algebraSection_rho b 2 k⟩)
    (app_algebraSection a _) (fun k => ⟨Edge.src_eq _, hdq k⟩)
    fun k => (d k).tgt_eq.trans (Edge.tgt_eq _).symm
  obtain ⟨J, hJ⟩ := exists_compStruct (Edge.mk h h₁ h₀) ((NFin.fold 2).map (algebraSection q b))
  refine ⟨J, Edge.mk h h₁ h₀, ε, d, hh, hε, hJ, fun k => ?_, hd⟩
  obtain ⟨T, hT₂, hT₀, hT₁, -⟩ := hT k
  exact ⟨Edge.CompStruct.mk T hT₂ hT₀ hT₁⟩

end InfinityCat
