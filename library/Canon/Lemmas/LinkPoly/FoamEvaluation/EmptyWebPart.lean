/-
The grading of the state space of the empty web on the multiples of the class of the empty foam.
-/
import Canon.LinkPoly.FoamEvaluation.Diagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeHomogeneous
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam

/-!
# Degrees in the state space of the empty web

A class of degree `j` in the state space of the empty web pairs with the empty foam to a
polynomial whose monomials have degree `j / 2`, so a multiple of the class of the empty foam by a
nonzero homogeneous polynomial of degree `d` lies in no part but that of degree `2 d`.

* `GlFoam.Witness.emptyDiagram`: the diagram without segments.
* `GlFoam.StateSpace.ofPolynomial`: the multiples of that class in a web without segments.
* `GlFoam.StateSpace.eq_two_mul_of_smul_empty_mem_part`: the grading on the multiples of the empty
  foam's class.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Witness

/-- The diagram without segments. -/
abbrev emptyDiagram : DrawnDiagram where
  numEdges := 0
  tail := Fin.elim0
  head := Fin.elim0
  colour := Fin.elim0
  colour_pos e := e.elim0
  tail_ne_head e := e.elim0
  existsUnique_next e := e.elim0
  existsUnique_prev e := e.elim0
  colour_next e := e.elim0
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective x := x.elim (fun c => c.elim0) fun c => c.elim0
  crosses c := c.elim0
  meet e := e.elim0
  quad_edge c := c.elim0
  quad_quad c := c.elim0

end Witness

namespace StateSpace

open Witness

variable (N : ℕ) (k : Type) [CommRing k]

/-- The pairing of a class of the empty web with the empty foam. -/
noncomputable def emptyPairing : StateSpace N k PlaneWeb.empty →ₗ[SymPoly N k] SymPoly N k :=
  Submodule.liftQ _ ((foamPairing N k PlaneWeb.empty).flip (Finsupp.single emptyBetween 1))
    fun u hu => LinearMap.mem_ker.2 <|
      (LinearMap.flip_apply _ u _).trans <|
        LinearMap.congr_fun (LinearMap.mem_ker.1 hu) (Finsupp.single emptyBetween 1)

/-- The pairing with the empty foam of a foam class is the value of the stacked foam. -/
theorem emptyPairing_foamClass (F : FoamBetween PlaneWeb.empty PlaneWeb.empty) :
    emptyPairing N k (foamClass N k F) =
      (F.stack emptyBetween).toDecoratedFoam.polynomialValue N k := by
  exact (LinearMap.flip_apply _ _ _).trans (foamPairing_single N k F emptyBetween)

/-- The class of the empty foam pairs to `1` with the empty foam. -/
theorem emptyPairing_empty : emptyPairing N k (foamClass N k emptyBetween) = 1 := by
  rw [emptyPairing_foamClass]
  refine Subtype.ext ?_
  show MvPolynomial.map (Int.castRingHom k) (DecoratedFoam.integralValue _ N).1 = 1
  rw [DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack emptyBetween emptyBetween) 1
    ((map_one (algebraMap (MvPolynomial (Fin N) ℤ) _)).trans
      (evaluation_of_numTriangles_eq_zero _ rfl N).symm)]
  exact map_one _

/-- A class of degree `j` pairs with the empty foam to monomials of degree `j / 2`. -/
theorem two_mul_degree_emptyPairing {j : ℤ} {x : StateSpace N k PlaneWeb.empty}
    (hx : x ∈ part N k PlaneWeb.empty j) :
    ∀ d ∈ (emptyPairing N k x).1.support, 2 * (d.degree : ℤ) = j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, d₀, F, hp, hF, rfl, rfl⟩ := hx
    intro d hd
    by_cases h : ∀ f, (F.decoration f).1 ≠ 0
    · rw [map_smul, emptyPairing_foamClass, smul_eq_mul, MulMemClass.coe_mul] at hd
      classical
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hd)
      have hhom : (F.stack emptyBetween).toDecoratedFoam.IsHomogeneous :=
        F.stack_isHomogeneous emptyBetween hF (by rintro ⟨t⟩; exact t.elim0)
      have e := DecoratedFoam.two_mul_degree_eq_of_mem_support _
        (FoamBetween.isClosed_stack F emptyBetween) hhom
        (DecoratedFoam.algebraMap_integralValue _ N (FoamBetween.isClosed_stack F emptyBetween))
        (MvPolynomial.support_map_subset _ _ hb)
      have he : emptyBetween.toDecoratedFoam.degree N = 0 := by
        have : IsEmpty (Triangulation.Facet emptyBetween.vertex) :=
          ⟨by rintro ⟨t⟩; exact t.elim0⟩
        have : IsEmpty (Fin emptyBetween.numTriangles) := ⟨fun t => t.elim0⟩
        simp [DecoratedFoam.degree, Foam.degree, Triangulation.points, finsum_of_isEmpty,
          Finset.univ_eq_empty]
      rw [FoamBetween.stack_decoratedDegree F emptyBetween N h
        (by rintro ⟨t⟩; exact t.elim0), he, add_zero] at e
      have ha' : a.degree = d₀ := by
        by_contra hne
        exact MvPolynomial.mem_support_iff.1 ha (hp.coeff_eq_zero hne)
      rw [map_add, ha']
      push_cast
      linarith
    · simp only [not_forall, not_not] at h
      obtain ⟨f, hf⟩ := h
      rw [foamClass_eq_zero N k F fun c => DecoratedFoam.numerator_eq_zero _ hf c, smul_zero,
        map_zero] at hd
      simp at hd
  | zero => simp
  | add x y _ _ hx hy =>
    intro d hd
    rw [map_add, AddMemClass.coe_add] at hd
    classical
    exact (Finset.mem_union.1 (MvPolynomial.support_add hd)).elim (hx d) (hy d)
  | smul a x _ hx =>
    intro d hd
    rw [LinearMap.map_smul_of_tower] at hd
    exact hx d (MvPolynomial.support_smul hd)

/-- A multiple of the empty foam's class by a nonzero homogeneous polynomial of degree `d` has
no degree but `2 d`. -/
theorem eq_two_mul_of_smul_empty_mem_part {p : SymPoly N k} (hp0 : p.1 ≠ 0) {d : ℕ}
    (hp : p.1.IsHomogeneous d) {j : ℤ}
    (h : p • foamClass N k emptyBetween ∈ part N k PlaneWeb.empty j) : j = 2 * d := by
  obtain ⟨a, ha⟩ : p.1.support.Nonempty := Finset.nonempty_iff_ne_empty.2
    (MvPolynomial.support_eq_empty.not.2 hp0)
  have e := two_mul_degree_emptyPairing N k h a (by
    rw [map_smul, emptyPairing_empty, smul_eq_mul, mul_one]; exact ha)
  have ha' : a.degree = d := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.1 ha (hp.coeff_eq_zero hne)
  rw [← e, ha']

/-- The multiple of the class of the empty foam in the state space of a web without segments. -/
noncomputable def ofPolynomial {Γ : PlaneWeb} (h : Γ.numEdges = 0) (p : SymPoly N k) :
    StateSpace N k Γ :=
  (PlaneWeb.eq_empty h).symm ▸ (p • foamClass N k emptyBetween)

/-- In a web without segments the multiple by a homogeneous polynomial of degree `d` lies in the
part of degree `2 d`, and in no other unless it is zero. -/
theorem ofPolynomial_mem_part_iff {Γ : PlaneWeb} (h : Γ.numEdges = 0) {p : SymPoly N k}
    (hp0 : p.1 ≠ 0) {d : ℕ} (hp : p.1.IsHomogeneous d) {j : ℤ} :
    ofPolynomial N k h p ∈ part N k Γ j ↔ j = 2 * d := by
  obtain rfl := PlaneWeb.eq_empty h
  refine ⟨eq_two_mul_of_smul_empty_mem_part N k hp0 hp, ?_⟩
  rintro rfl
  refine Submodule.subset_span ⟨p, d, emptyBetween, hp, by rintro ⟨t⟩; exact t.elim0, ?_, rfl⟩
  have : IsEmpty (Triangulation.Facet emptyBetween.vertex) :=
    ⟨by rintro ⟨t⟩; exact t.elim0⟩
  have : IsEmpty (Fin emptyBetween.numTriangles) := ⟨fun t => t.elim0⟩
  simp [DecoratedFoam.degree, Foam.degree, Triangulation.points, finsum_of_isEmpty,
    Finset.univ_eq_empty]

/-- The state space of a web without segments is not zero. -/
theorem ofPolynomial_one_ne_zero [Nontrivial k] {Γ : PlaneWeb} (h : Γ.numEdges = 0) :
    ofPolynomial N k h 1 ≠ 0 := by
  obtain rfl := PlaneWeb.eq_empty h
  intro e
  have := congrArg (emptyPairing N k) e
  rw [map_zero] at this
  simp only [ofPolynomial, one_smul, emptyPairing_empty] at this
  exact one_ne_zero this

end StateSpace

end GlFoam
