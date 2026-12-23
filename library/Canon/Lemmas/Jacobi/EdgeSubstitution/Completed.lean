/-
The map of completed open diagrams that puts a two-legged series into the edges.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.LowestTerm
import Canon.Lemmas.Jacobi.EdgeSubstitution.Stu
import Canon.Lemmas.RingTheory.GradedCompletionMap

/-!
# A two-legged series in the edges of the terms of a series

## Main statements

* `Jacobi.edgeMap`: the map of the completed space of open diagrams that puts the series into the
  edges.
* `Jacobi.eq_edgeMap`: it is the only continuous linear map with its values at diagrams.
* `Jacobi.edgeMap_bijective`: it is bijective if the strut has a coefficient other than zero in the
  series.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} (hβ : IsTwoLegged k β)

/-- The part of degree `N` of the insertion into edges. -/
def insertEdgesPart {S : Type} {κ : S → SiteKind} (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (N : ℕ) : TangleSpace k κ →ₗ[k] degreePart k κ N :=
  (insertEdges k β N hκ).codRestrict _ fun x => by
    induction x using TangleSpace.induction_on with
    | h0 => rw [map_zero]; exact zero_mem _
    | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
    | hsmul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    | hof D => rw [insertEdges_of]; exact edgeInserted_mem_degreePart hβ D

/-- In the degree of a combination of diagrams the series `r s + ⋯` multiplies it by a power. -/
theorem insertEdges_of_mem_degreePart (h0 : component _ 0 β = 0) {r : k}
    (h1 : component _ 1 β = r • of k _ SmallDiagram.strut) {S : Type} {κ : S → SiteKind}
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) {N : ℕ} {y : TangleSpace k κ}
    (hy : y ∈ degreePart k κ N) : insertEdges k β N hκ y = r ^ N • y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, rfl, rfl⟩ := hy
    rw [insertEdges_of]
    exact edgeInserted_self h0 h1 D
  | zero => rw [map_zero, smul_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul t a _ ha => rw [map_smul, ha, smul_comm]

/-- The series `β` put into the edges of open diagrams, as many times in each component as its
degree, on the completed space. -/
def edgeMap : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  ofParts (insertEdgesPart hβ fun _ => by simp)

/-- The value at a diagram. -/
theorem component_edgeMap_of (D : TangleDiagram Unit) (N : ℕ) :
    component _ N (edgeMap hβ (ofHomogeneous _ D.degree ⟨of k _ D, of_mem_degreePart k _ D⟩)) =
      edgeInserted k β (fun _ => SiteKind.asterisk) N D := by
  rw [edgeMap, component_ofParts_ofHomogeneous _ _ fun N hN => Subtype.ext ?_]
  · exact insertEdges_of k β N _ D
  · exact (insertEdges_of k β N _ D).trans (edgeInserted_of_lt hβ.component_zero hN)

/-- **The insertion into edges is the only continuous linear map with its values at diagrams.** -/
theorem eq_edgeMap {Ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hΨ : ∀ N, ∃ M, ∀ x ∈ degreeGE _ M, Ψ x ∈ degreeGE _ N)
    (h : ∀ (D : TangleDiagram Unit) (N : ℕ),
      component _ N (Ψ (ofHomogeneous _ D.degree ⟨of k _ D, of_mem_degreePart k _ D⟩)) =
        edgeInserted k β (fun _ => SiteKind.asterisk) N D) : Ψ = edgeMap hβ := by
  refine linearMap_ext hΨ (fun N => ⟨N, fun x hx => ofParts_mem_degreeGE _ hx⟩) fun d a => ?_
  obtain ⟨a, ha⟩ := a
  suffices ∃ ha', Ψ (ofHomogeneous _ d ⟨a, ha'⟩) = edgeMap hβ (ofHomogeneous _ d ⟨a, ha'⟩) from
    this.2
  refine Submodule.span_induction (p := fun a _ => ∃ ha', Ψ (ofHomogeneous _ d ⟨a, ha'⟩) =
    edgeMap hβ (ofHomogeneous _ d ⟨a, ha'⟩)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D, rfl, rfl⟩
    exact ⟨of_mem_degreePart k _ D, GradedCompletion.ext fun N =>
      (h D N).trans (component_edgeMap_of hβ D N).symm⟩
  · exact ⟨zero_mem _, by rw [show (⟨0, zero_mem _⟩ : degreePart k _ d) = 0 from rfl,
      map_zero, map_zero, map_zero]⟩
  · rintro x y _ _ ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨add_mem hx hy, ?_⟩
    rw [show (⟨x + y, add_mem hx hy⟩ : degreePart k _ d) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
      map_add, map_add, map_add, ex, ey]
  · rintro r x _ ⟨hx, ex⟩
    refine ⟨Submodule.smul_mem _ r hx, ?_⟩
    rw [show (⟨r • x, Submodule.smul_mem _ r hx⟩ : degreePart k _ d) = r • ⟨x, hx⟩ from rfl,
      map_smul, map_smul, map_smul, ex]

/-- The insertion into edges keeps the filtration. -/
theorem edgeMap_mem_degreeGE {N : ℕ}
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hx : x ∈ degreeGE _ N) : edgeMap hβ x ∈ degreeGE _ N :=
  ofParts_mem_degreeGE _ hx

/-- The first term of a series with `r s + ⋯` in the edges. -/
theorem component_edgeMap_of_mem_degreeGE {r : k}
    (h1 : component _ 1 β = r • of k _ SmallDiagram.strut) {N : ℕ}
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hx : x ∈ degreeGE _ N) : component _ N (edgeMap hβ x) = r ^ N • component _ N x :=
  (component_ofParts_of_mem_degreeGE _ hx).trans
    (insertEdges_of_mem_degreePart hβ.component_zero h1 _ (component_mem N x))

/-- The insertion of `r s + ⋯` into edges is bijective for `r ≠ 0`. -/
theorem edgeMap_bijective {r : k} (hr : r ≠ 0)
    (h1 : component _ 1 β = r • of k _ SmallDiagram.strut) : Function.Bijective (edgeMap hβ) :=
  bijective_of_component _ (fun N => Units.mk0 (r ^ N) (pow_ne_zero N hr))
    (fun _ _ hx => edgeMap_mem_degreeGE hβ hx)
    fun _ _ hx => component_edgeMap_of_mem_degreeGE hβ h1 hx

/-- The insertion of the strut changes nothing. -/
theorem edgeMap_openStrut (h : IsTwoLegged k (openStrut k)) : edgeMap h = LinearMap.id := by
  refine (eq_edgeMap h (fun N => ⟨N, fun x hx => hx⟩) fun D N => ?_).symm
  rw [LinearMap.id_apply, component_ofHomogeneous]
  rcases lt_trichotomy N D.degree with hN | rfl | hN
  · rw [if_neg hN.ne, edgeInserted_of_lt h.component_zero hN]
  · rw [if_pos rfl, edgeInserted_self h.component_zero (r := 1)
      (by rw [one_smul]; exact component_openStrut k 1), one_pow, one_smul]
  · obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
    have hn : n < N := by
      have hn := hc.two_mul
      rw [Nat.card_eq_fintype_card, Fintype.card_sum] at hn
      rw [degree] at hN
      omega
    rw [if_neg hN.ne', edgeInserted_eq k _ _ _ hc, seriesAtCuts, Finset.sum_eq_zero fun d hd => ?_,
      cutValue, map_zero, smul_zero]
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 1 := by
      by_contra hall
      have e : ∑ i, d i = N := Finset.Nat.mem_antidiagonalTuple.mp hd
      rw [Finset.sum_congr rfl fun i _ => not_not.mp fun h => hall ⟨i, h⟩, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at e
      omega
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by
      rw [component_openStrut, if_neg hi, map_zero]⟩)

end Jacobi

end
