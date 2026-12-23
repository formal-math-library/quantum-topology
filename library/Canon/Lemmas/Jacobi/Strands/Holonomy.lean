/-
The holonomy of diagrams on a segment of feet.
-/
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.Strands.Iterated
import Canon.Lemmas.Jacobi.Strands.Weight
import Canon.RingTheory.GradedCompletion
import Mathlib.Data.Set.Finite.List

/-!
# The holonomy along a segment

The connected diagrams on `n` lines have weights on the parameters of a segment of feet.  The
holonomy over an interval of parameters is the sum over the lists of such diagrams of the iterated
weight times the product of the classes, the least parameter on the left; the strands point up, so
the left factor comes first along them.

## Main definitions

* `Jacobi.Strands.Piece`: a connected named diagram on `n` lines.
* `Jacobi.Strands.pieceDensity`, `Jacobi.Strands.pieceParameter`: its weight on the parameters.
* `Jacobi.Strands.holonomy`: the holonomy.

## Main results

* `Jacobi.Strands.isDensityFamily_piece`
* `Jacobi.Strands.sum_antidiagonal_iterated_mul`, `Jacobi.Strands.holonomy_mul`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ}

/-- A connected named graph without small loop on `n` lines, with the legs numbered line by line,
upwards on each. -/
structure Piece (n : ℕ) where
  /-- The number of trivalent vertices. -/
  t : ℕ
  /-- One less than the number of legs. -/
  s : ℕ
  /-- The line of each leg. -/
  col : Fin (s + 1) → Fin n
  /-- The graph. -/
  graph : Diagram (Fin t) (Fin (s + 1))
  monotone : Monotone col
  loopFree : graph.IsLoopFree
  connected : ∀ w, graph.Linked w (Sum.inr 0)

namespace Piece

variable (P : Piece n)

/-- The degree: half the number of vertices. -/
def degree : ℕ := (P.t + (P.s + 1)) / 2

/-- The vertices are of even number. -/
theorem even_vertices : Even (P.t + (P.s + 1)) := by
  have h := prod_eq_prod_tails P.graph.pair_pair
    (Invariance.isEdgeDirection_edgeTails P.graph) fun _ => (-1 : ℝ)
  simp only [Finset.prod_const, Finset.card_univ, HalfEdge, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, mul_neg, mul_one, neg_neg, one_pow] at h
  rw [neg_one_pow_eq_one_iff_even (by norm_num)] at h
  rw [Nat.even_add] at h ⊢
  simpa [Nat.even_mul, show ¬ Even 3 by decide] using h

theorem two_mul_degree : 2 * P.degree = P.t + (P.s + 1) :=
  Nat.two_mul_div_two_of_even P.even_vertices

theorem degree_pos : 0 < P.degree := by
  have := P.two_mul_degree
  omega

/-- The number of namings. -/
def namingCount : ℕ := P.t.factorial * 6 ^ P.t

/-- The diagram on the strands. -/
def diagram : TangleDiagram (Fin n) where
  V := Fin P.t
  L := Fin (P.s + 1)
  graph := P.graph
  legs i := (List.finRange (P.s + 1)).filter fun l => P.col l = i
  legs_nodup i := (List.nodup_finRange _).filter _
  legs_disjoint i j h a ha hb := by
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact h (ha.2.symm.trans hb.2)
  legs_cover l := ⟨P.col l, by simp⟩
  linked_leg v := ⟨0, P.connected _⟩

/-- The class divided by the number of namings. -/
def value : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) :=
  (P.namingCount : ℝ)⁻¹ • TangleSpace.of ℝ _ P.diagram

theorem value_mem : P.value ∈ TangleSpace.degreePart ℝ (fun _ : Fin n => SiteKind.interval)
    P.degree := by
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨P.diagram, ?_, rfl⟩)
  change (Fintype.card (Fin P.t) + Fintype.card (Fin (P.s + 1))) / 2 = P.degree
  simp [degree]

end Piece

/-- The pieces of one shape. -/
theorem finite_piece_shape (t s : ℕ) : {P : Piece n | P.t = t ∧ P.s = s}.Finite := by
  have : Finite (Diagram (Fin t) (Fin (s + 1))) :=
    Finite.of_injective (fun D => D.pair) fun D E h => by cases D; cases E; simp_all
  refine Set.Finite.subset (finite_range fun q : {q : (Fin (s + 1) → Fin n) ×
      Diagram (Fin t) (Fin (s + 1)) // Monotone q.1 ∧ q.2.IsLoopFree ∧
        ∀ w, q.2.Linked w (Sum.inr 0)} =>
      (⟨t, s, q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2⟩ : Piece n)) ?_
  rintro ⟨t', s', col, D, h1, h2, h3⟩ ⟨e1, e2⟩
  subst e1 e2
  exact ⟨⟨(col, D), h1, h2, h3⟩, rfl⟩

/-- The pieces of degree at most `d`. -/
theorem finite_piece_degree (d : ℕ) : {P : Piece n | P.degree ≤ d}.Finite := by
  refine Set.Finite.subset ((finite_Iio (2 * d + 1)).biUnion fun t _ =>
    (finite_Iio (2 * d + 1)).biUnion fun s _ => finite_piece_shape (n := n) t s) ?_
  intro P hP
  have := P.two_mul_degree
  simp only [mem_ofPred_eq] at hP
  simp only [mem_iUnion, mem_Iio, mem_ofPred_eq]
  exact ⟨P.t, by omega, P.s, by omega, rfl, rfl⟩

/-- The lists of total degree `d`. -/
theorem finite_pieceLists (d : ℕ) :
    {L : List (Piece n) | (L.map Piece.degree).sum = d}.Finite := by
  have : Finite {P : Piece n // P.degree ≤ d} := (finite_piece_degree d).to_subtype
  refine Set.Finite.subset ((List.finite_length_le {P : Piece n // P.degree ≤ d} d).image
    (List.map Subtype.val)) ?_
  intro L hL
  simp only [mem_ofPred_eq] at hL
  have hle : ∀ P ∈ L, P.degree ≤ d := fun P hP =>
    hL ▸ List.le_sum_of_mem (List.mem_map_of_mem hP)
  refine ⟨L.attach.map fun P => ⟨P.1, hle P.1 P.2⟩, ?_, ?_⟩
  · simp only [mem_ofPred_eq, List.length_map, List.length_attach]
    have := List.card_nsmul_le_sum (L.map Piece.degree) 1 fun x hx => by
      obtain ⟨P, -, rfl⟩ := List.mem_map.1 hx
      exact P.degree_pos
    simp at this
    omega
  · simp [List.map_map, Function.comp_def]

variable (p v : Feet n)

/-- The weight of a piece in the slopes, zero where the configuration is not admissible. -/
def pieceDensity (P : Piece n) : Coord P.t (P.s + 1) → ℝ :=
  (admissibleSlopes p v P.col 0 P.graph univ).indicator (weightDensity p v P.col 0 P.graph)

/-- The parameter of the configuration with given slopes. -/
def pieceParameter (P : Piece n) (u : Coord P.t (P.s + 1)) : ℝ :=
  (system p v P.col 0 P.graph).solve u (Sum.inr 0)

theorem measurableSet_admissibleSlopes {t s : ℕ} (col : Fin s → Fin n) (root : Fin s)
    (D : Diagram (Fin t) (Fin s)) {J : Set ℝ} (hJ : MeasurableSet J) :
    MeasurableSet (admissibleSlopes p v col root D J) :=
  (system p v col root D).isOpen_nonsingular.measurableSet.inter
    ((system p v col root D).measurable_solve (measurableSet_admissible p v col root D hJ))

/-- The pieces form a family of densities. -/
theorem isDensityFamily_piece : IsDensityFamily (pieceDensity p v) (pieceParameter p v) where
  integrable P := (integrable_weightDensity p v P.col 0 P.graph).indicator
    (measurableSet_admissibleSlopes p v P.col 0 P.graph MeasurableSet.univ)
  measurable P := (measurable_pi_apply _).comp (system p v P.col 0 P.graph).measurable_solve
  level P c := by
    have hne : (coordinate (t := P.t) (Sum.inr (0 : Fin (P.s + 1)))).linear ≠ 0 := fun h => by
      have := congrArg (fun f : Coord P.t (P.s + 1) →ₗ[ℝ] ℝ => f (Pi.single (Sum.inr 0) 1)) h
      simp [coordinate] at this
    refine measure_mono_null (fun u hu => ?_)
      ((system p v P.col 0 P.graph).volume_constrained _ hne c)
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hu
    obtain ⟨hc, hg⟩ := hu
    have hmem := mem_of_indicator_ne_zero hg
    exact ⟨(system p v P.col 0 P.graph).solve u, ⟨hmem.2.1, hc⟩,
      (system p v P.col 0 P.graph).slope_solve hmem.1 hmem.2.1⟩

/-- The term of degree `d` of the holonomy over an interval of parameters. -/
def holonomyTerm (d : ℕ) (a b : ℝ) : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) :=
  ∑ L ∈ (finite_pieceLists (n := n) d).toFinset,
    iterated (pieceDensity p v) (pieceParameter p v) L a b • (L.map Piece.value).prod

theorem holonomyTerm_mem (d : ℕ) (a b : ℝ) : holonomyTerm p v d a b ∈
    TangleSpace.degreePart ℝ (fun _ : Fin n => SiteKind.interval) d := by
  refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ ?_
  rw [Set.Finite.mem_toFinset] at hL
  rw [← show (L.map Piece.degree).sum = d from hL]
  exact SetLike.list_prod_map_mem_graded L _ _ fun P _ => P.value_mem

/-- The holonomy over an interval of parameters of the segment `λ ↦ p + λ v` of feet. -/
def holonomy (a b : ℝ) :
    GradedCompletion (TangleSpace.degreePart ℝ (fun _ : Fin n => SiteKind.interval)) :=
  ⟨PowerSeries.mk fun d => holonomyTerm p v d a b, fun d => by
    rw [PowerSeries.coeff_mk]
    exact holonomyTerm_mem p v d a b⟩

theorem component_holonomy (d : ℕ) (a b : ℝ) :
    GradedCompletion.component _ d (holonomy p v a b) = holonomyTerm p v d a b := by
  change PowerSeries.coeff d (PowerSeries.mk fun d => holonomyTerm p v d a b) = _
  rw [PowerSeries.coeff_mk]

/-- **The products of the sums over two consecutive intervals** make the sum over their union,
for every family of densities on the pieces. -/
theorem sum_antidiagonal_iterated_mul {X : Piece n → Type*} [∀ P, MeasureSpace (X P)]
    {g π : ∀ P, X P → ℝ} (h : IsDensityFamily g π) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (d : ℕ) :
    ∑ q ∈ Finset.antidiagonal d,
      (∑ L ∈ (finite_pieceLists (n := n) q.1).toFinset,
          iterated g π L a c • (L.map Piece.value).prod) *
        (∑ L ∈ (finite_pieceLists (n := n) q.2).toFinset,
          iterated g π L c b • (L.map Piece.value).prod) =
      ∑ L ∈ (finite_pieceLists (n := n) d).toFinset,
        iterated g π L a b • (L.map Piece.value).prod := by
  simp only [Finset.sum_mul_sum, iterated_split h _ hac hcb, Finset.sum_smul,
    ← Finset.sum_product', smul_mul_smul_comm]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2.1 ++ x.2.2, x.2.1.length⟩)
    (fun y _ => ⟨(((y.1.take y.2).map Piece.degree).sum, ((y.1.drop y.2).map Piece.degree).sum),
      (y.1.take y.2, y.1.drop y.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, L, M⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Set.Finite.mem_toFinset, mem_ofPred_eq] at hx ⊢
    simp only [List.map_append, List.sum_append, List.length_append, Finset.mem_range]
    omega
  · rintro ⟨L, j⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Set.Finite.mem_toFinset, mem_ofPred_eq] at hy ⊢
    exact ⟨by rw [← List.sum_append, ← List.map_append, List.take_append_drop]; exact hy.1,
      trivial, trivial⟩
  · rintro ⟨⟨i, j⟩, L, M⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Set.Finite.mem_toFinset, mem_ofPred_eq] at hx
    simp [hx.2.1, hx.2.2]
  · rintro ⟨L, j⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    simp only [List.take_append_drop, List.length_take]
    congr 1
    omega
  · rintro ⟨⟨i, j⟩, L, M⟩ hx
    simp [List.prod_append]

/-- **Consecutive intervals multiply.** -/
theorem holonomy_mul {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    holonomy p v a c * holonomy p v c b = holonomy p v a b :=
  Subtype.ext <| PowerSeries.ext fun d => by
    change PowerSeries.coeff d ((PowerSeries.mk fun d => holonomyTerm p v d a c) *
      PowerSeries.mk fun d => holonomyTerm p v d c b) =
        PowerSeries.coeff d (PowerSeries.mk fun d => holonomyTerm p v d a b)
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    exact sum_antidiagonal_iterated_mul (isDensityFamily_piece p v) hac hcb d

/-- The holonomy over an empty interval is one. -/
theorem holonomy_self (a : ℝ) : holonomy p v a a = 1 := by
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  change PowerSeries.coeff d (PowerSeries.mk fun d => holonomyTerm p v d a a) =
    PowerSeries.coeff d 1
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, holonomyTerm]
  rcases eq_or_ne d 0 with rfl | hd
  · rw [if_pos rfl, Finset.sum_eq_single ([] : List (Piece n))]
    · simp [iterated_nil]
    · intro L hL hne
      obtain ⟨P, M, rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [iterated_cons_eq_zero _ _ le_rfl, zero_smul]
    · simp
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun L hL => ?_
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq] at hL
    cases L with
    | nil => simp at hL; omega
    | cons P M => rw [iterated_cons_eq_zero _ _ le_rfl, zero_smul]

end Jacobi.Strands

end
