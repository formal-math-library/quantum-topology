/-
The exponential formula for the bipartite graphs without legs, by degree.
-/
import Canon.Lemmas.Combinatorics.GraphSum.GatheringAdd
import Canon.Lemmas.Combinatorics.GraphSum.Naturality
import Canon.Lemmas.GromovWitten.AnyLift.Gatherings
import Canon.Lemmas.Homfly.FangZong.EdgeSum
import Canon.Lemmas.Homfly.FangZong.FixedPointSum
import Canon.Lemmas.TopologicalVertex.Gluing.Diagrams

/-!
# Bipartite graphs without legs

The graphs of the fixed maps to the resolved conifold have vertices over two fixed points, and each
edge joins a vertex over the one to a vertex over the other and has a degree. The sum over all such
graphs is the exponential of the sum over the connected ones. This follows from the exponential
formula for graphs with one leg: if the factor of the leg is the degree of its vertex, its positions
add up to the degree of the graph.

## Main definitions

* `GromovWitten.AnyLift.coverSum`: the sum over the connected graphs of a degree.

## Main results

* `GromovWitten.AnyLift.completeOfPowerSum_coverSum`: the exponential formula.
-/

noncomputable section

open Finset BipartiteGraphSum SplitProduct Homfly.TorusKnot SymmetricFunction TopologicalVertex
open GraphSum hiding weight connectedSum
open GromovWitten.TorusKnotBrane (incidenceGraph connected_iff_isConnectedFrom)

namespace GromovWitten.AnyLift

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The degrees of edges, each one more than the datum of the edge. -/
abbrev degrees (D : Multiset (Fin N)) : Multiset ℕ := D.map fun k : Fin N => (k : ℕ) + 1

variable (A B : Multiset ℕ → R) (y : ℕ → R)

/-- The weight of a vertex over the first point. The factor of a leg is the degree of the vertex. -/
def nearVertex (Z : Multiset Unit) (D : Multiset (Fin N)) : PowerSeries R :=
  (if Z = 0 then 1 else ((degrees D).sum : PowerSeries R)) * PowerSeries.C (A (degrees D))

/-- The weight of a vertex over the second point. -/
def farVertex (D : Multiset (Fin N)) : PowerSeries R :=
  PowerSeries.C (B (degrees D))

/-- The weight of an edge, the variable counting its degree less one. -/
def edgeSeries (k : Fin N) : PowerSeries R :=
  PowerSeries.monomial (k : ℕ) (y (k + 1))

/-! ### Connected graphs -/

/-- A graph without legs: the ends of its edges and their degrees, less one. -/
abbrev GraphData (N p q e : ℕ) : Type :=
  (Fin e → Fin p) × (Fin e → Fin q) × (Fin e → Fin N)

/-- The graph is connected and its degrees add up to `d`. -/
def IsConnectedOf {p q e : ℕ} (d : ℕ) (r : GraphData N p q e) : Prop :=
  (incidenceGraph fun x => (r.1 x, r.2.1 x)).Connected ∧ ∑ x, ((r.2.2 x : ℕ) + 1) = d

/-- The product of the weights of the edges and the vertices. -/
def graphWeight {p q e : ℕ} (r : GraphData N p q e) : R :=
  (∏ x, y (r.2.2 x + 1)) * ((∏ v, A (degrees (legsAt r.2.2 r.1 v))) *
    ∏ u, B (degrees (legsAt r.2.2 r.2.1 u)))

/-- **The positions of a leg** add up to the degree of the graph. -/
theorem sum_weight_leg {p q e : ℕ} (r : GraphData N p q e) :
    ∑ v : Fin p, weight (nearVertex A) (farVertex B) (edgeSeries y) (fun _ : Fin 1 => ())
        ⟨fun _ => v, r.1, r.2.1, r.2.2⟩ =
      PowerSeries.monomial (∑ x, (r.2.2 x : ℕ))
        ((∑ x, ((r.2.2 x : ℕ) + 1) : ℕ) * graphWeight A B y r) := by
  classical
  have h : ∀ v : Fin p, ∏ u, nearVertex A (legsAt (fun _ : Fin 1 => ()) (fun _ => v) u)
      (legsAt r.2.2 r.1 u) = (degrees (legsAt r.2.2 r.1 v)).sum *
        PowerSeries.C (∏ u, A (degrees (legsAt r.2.2 r.1 u))) := fun v => by
    have h1 : ∀ u, legsAt (fun _ : Fin 1 => ()) (fun _ => v) u = 0 ↔ v ≠ u := fun u => by
      by_cases h : v = u <;> simp [legsAt, h]
    simp only [nearVertex, prod_mul_distrib, map_prod, h1, ite_not]
    rw [prod_ite_eq]
    simp
  have h2 : ∑ v, (degrees (legsAt r.2.2 r.1 v)).sum = ∑ x, ((r.2.2 x : ℕ) + 1) := by
    rw [← sum_fiberwise univ r.1]
    refine sum_congr rfl fun v _ => ?_
    rw [degrees, legsAt, Multiset.map_map, Finset.sum]
    congr!
  simp only [weight, h, ← sum_mul, ← Nat.cast_sum, h2, farVertex, edgeSeries,
    PowerSeries.prod_monomial, ← map_prod, graphWeight]
  rw [← map_natCast (PowerSeries.C (R := R)), ← map_mul, ← map_mul,
    ← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.monomial_mul_monomial, zero_add]
  exact congrArg _ (by ring)

variable [Algebra ℚ R]

variable (N) in
open Classical in
/-- The sum over the connected graphs of degree `d`, up to the numberings of edges and vertices. -/
def coverSum (d : ℕ) : R :=
  ∑ e ∈ range (d + 1), ∑ p ∈ range (e + 2), ∑ q ∈ range (e + 1), symFactor e p q *
    ∑ r : GraphData N p q e with IsConnectedOf d r, graphWeight A B y r

/-- The graphs with a leg. -/
theorem coeff_diagonal_connectedList (d : ℕ) :
    PowerSeries.coeff d (PowerSeries.diagonal
      (connectedList (nearVertex A) (farVertex B) (edgeSeries (N := N) y) () [])) =
        d * coverSum N A B y d := by
  classical
  rw [PowerSeries.coeff_diagonal, coverSum, mul_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun e j => PowerSeries.coeff j (PowerSeries.coeff e
      (connectedList (nearVertex A) (farVertex B) (edgeSeries (N := N) y) () [])))]
  refine sum_congr rfl fun e he => ?_
  have he' : e ≤ d := Nat.lt_succ_iff.1 (mem_range.1 he)
  rw [connectedList, connectedSeries, PowerSeries.coeff_mk, map_sum, mul_sum]
  refine sum_congr (congrArg range (by simp; omega)) fun p _ => ?_
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have hs : (symFactor e p q : PowerSeries R) = PowerSeries.C (symFactor e p q) :=
    RingHom.congr_fun (RingHom.ext_rat _ (PowerSeries.C.comp (algebraMap ℚ R))) _
  have hc : connectedSum (nearVertex A) (farVertex B) (edgeSeries (N := N) y)
      (E := Fin e) (A := Fin p) (B := Fin q) (0 : Fin 1) (fun _ => ()) =
        ∑ r : GraphData N p q e with (incidenceGraph fun x => (r.1 x, r.2.1 x)).Connected,
        PowerSeries.monomial (∑ x, (r.2.2 x : ℕ))
          ((∑ x, ((r.2.2 x : ℕ) + 1) : ℕ) * graphWeight A B y r) := by
    simp only [connectedSum, sum_filter, ← sum_weight_leg]
    rw [← (graphEquivProd (L := Fin 1)).symm.sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    rw [← (Equiv.funUnique (Fin 1) (Fin p)).symm.sum_comp]
    have hG : ∀ v, (graphEquivProd.symm
        ((Equiv.funUnique (Fin 1) (Fin p)).symm v, r)).IsConnectedFrom (0 : Fin 1) ↔
          (incidenceGraph fun x => (r.1 x, r.2.1 x)).Connected := fun v =>
      (connected_iff_isConnectedFrom _ _ (fun _ => rfl) (fun _ => rfl) _).symm
    simp only [hG]
    split_ifs
    · rfl
    · simp
  rw [connectedCoeff, hs, PowerSeries.coeff_C_mul, mul_left_comm]
  refine congrArg _ ((congrArg _ hc).trans ?_)
  simp only [map_sum, PowerSeries.coeff_monomial]
  rw [mul_sum, ← sum_filter, filter_filter]
  have hd : ∀ r : GraphData N p q e,
      d - e = ∑ x, (r.2.2 x : ℕ) ↔ ∑ x, ((r.2.2 x : ℕ) + 1) = d := fun r => by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  simp only [hd]
  exact sum_congr (Finset.ext fun r => by rw [mem_filter, mem_filter]; rfl) fun r hr => by
    rw [(mem_filter.1 hr).2.2]

/-! ### All graphs -/

/-- The gatherings of edges for a weight that depends on the degrees. -/
theorem gatheringSum_degrees (M : Multiset (Fin N)) :
    gatheringSum (fun D => PowerSeries.C (A (degrees D))) M =
      PowerSeries.C (gatheringSum A (degrees M)) := by
  rw [degrees, gatheringSum_map_eq, gatheringSum, gatheringSum, map_setPartitionSum]

/-- The gatherings of a list of values. -/
theorem sideList_eq_gatheringSum {γ : Type*} (φ : Multiset γ → R) (L : List γ) :
    sideList φ L = gatheringSum φ L := by
  have h : univ.val.map L.get = (L : Multiset γ) := by rw [Fin.univ_val_map, List.ofFn_get]
  rw [← h, gatheringSum_map]
  rfl

/-- The degrees of numbered edges. -/
theorem degrees_eq_cycleParts {e : ℕ} (d : Fin e → Fin N) :
    degrees (univ.val.map d) = cycleParts (tupleType d) := by
  have h : ∑ x, ({(d x : ℕ)} : Multiset ℕ) = univ.val.map fun x => (d x : ℕ) := by
    rw [← Multiset.sum_map_singleton (univ.val.map fun x => (d x : ℕ)), Multiset.map_map]
    rfl
  simp only [cycleParts, tupleType, map_sum, Finsupp.toMultiset_single, one_smul, h,
    Multiset.map_map]
  rfl

variable {A}

/-- The gatherings of edges and at most one leg. -/
theorem gatheringSum_leg (hA : A 0 = 0) (K : List Unit) (hK : K.length ≤ 1)
    (M : Multiset (Fin N)) :
    gatheringSum (mixedWeight (nearVertex A)) ((K : Multiset Unit).map Sum.inl + M.map Sum.inr) =
      (degrees M).sum ^ K.length * PowerSeries.C (gatheringSum A (degrees M)) := by
  have h : ∀ (Z : Multiset Unit) (U : Multiset (Fin N)),
      mixedWeight (nearVertex A) (Z.map Sum.inl + U.map Sum.inr) = nearVertex A Z U := fun Z U => by
    rw [mixedWeight, filterMap_getLeft_add, filterMap_getRight_add]
  have h0 : ∀ M : Multiset (Fin N), gatheringSum (mixedWeight (nearVertex A)) (M.map Sum.inr) =
      PowerSeries.C (gatheringSum A (degrees M)) := fun M => by
    rw [gatheringSum_map_eq, ← gatheringSum_degrees]
    refine congrArg (gatheringSum · M) (funext fun U => ?_)
    simpa [nearVertex] using h 0 U
  match K, hK with
  | [], _ => simp [h0]
  | [x], _ =>
    have h1 := sum_mul_gatheringSum (φ := fun D : Multiset (Fin N) => PowerSeries.C (A (degrees D)))
      (by simp [degrees, hA]) (fun k : Fin N => (((k : ℕ) + 1 : ℕ) : PowerSeries R)) M
    have h2 : ∀ U : Multiset (Fin N), (U.map fun k : Fin N =>
        (((k : ℕ) + 1 : ℕ) : PowerSeries R)).sum = ((degrees U).sum : ℕ) := fun U => by
      rw [degrees, Nat.cast_multiset_sum, Multiset.map_map]
      rfl
    simp only [h2, gatheringSum_degrees] at h1
    rw [List.length_singleton, pow_one, h1, Multiset.coe_singleton, Multiset.map_singleton,
      Multiset.singleton_add, gatheringSum_cons (by simpa [nearVertex, hA] using h 0 0),
      splitMul_map]
    refine splitMul_congr (fun U _ => ?_) fun U _ => (h0 U).trans (gatheringSum_degrees A U).symm
    simpa [nearVertex] using h {x} U

/-- All graphs with at most one leg. -/
theorem coeff_diagonal_allList (hA : A 0 = 0) (K : List Unit) (hK : K.length ≤ 1) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.diagonal
        (allList (nearVertex A) (farVertex B) (edgeSeries (N := N) y) K)) =
      n ^ K.length * ∑ e ∈ range (n + 1), algebraMap ℚ R (e.factorial : ℚ)⁻¹ *
        ∑ d : Fin e → Fin N with ∑ x, ((d x : ℕ) + 1) = n, (∏ x, y (d x + 1)) *
          (gatheringSum A (cycleParts (tupleType d)) *
            gatheringSum B (cycleParts (tupleType d))) := by
  rw [PowerSeries.coeff_diagonal,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun e j => PowerSeries.coeff j (PowerSeries.coeff e
      (allList (nearVertex A) (farVertex B) (edgeSeries (N := N) y) K))), mul_sum]
  refine sum_congr rfl fun e he => ?_
  have he' : e ≤ n := Nat.lt_succ_iff.1 (mem_range.1 he)
  have hq : algebraMap ℚ (PowerSeries R) (e.factorial : ℚ)⁻¹ =
      PowerSeries.C (algebraMap ℚ R (e.factorial : ℚ)⁻¹) :=
    RingHom.congr_fun (RingHom.ext_rat _ (PowerSeries.C.comp (algebraMap ℚ R))) _
  rw [coeff_allList_eq_sum, hq, PowerSeries.coeff_C_mul, mul_left_comm, map_sum,
    mul_sum (univ.filter _), sum_filter]
  refine congrArg _ (sum_congr rfl fun d _ => ?_)
  have h1 := gatheringSum_leg hA K hK (univ.val.map d)
  have h2 : gatheringSum (farVertex B) (univ.val.map d) = _ :=
    gatheringSum_degrees B (univ.val.map d)
  rw [degrees_eq_cycleParts] at h1 h2
  rw [Fin.univ_val_map, Multiset.map_coe, Multiset.map_coe, Multiset.coe_add] at h1
  rw [Fin.univ_val_map] at h2
  have hs : ((cycleParts (tupleType d)).sum : ℕ) = ∑ x, ((d x : ℕ) + 1) := by
    rw [← degrees_eq_cycleParts, degrees, Multiset.map_map]
    rfl
  have hd : n - e = ∑ x, (d x : ℕ) ↔ ∑ x, ((d x : ℕ) + 1) = n := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  rw [sideList_eq_gatheringSum, sideList_eq_gatheringSum, h1, h2, hs]
  simp only [edgeSeries, PowerSeries.prod_monomial]
  rw [mul_assoc, ← map_mul, ← map_natCast (PowerSeries.C (R := R)), ← map_pow, ← map_mul,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_monomial]
  simp only [hd]
  split_ifs with h
  · rw [h]
    ring
  · rw [zero_mul]

variable {B} (hA : A 0 = 0) (hB : B 0 = 0)
include hA hB

/-- All graphs without legs are the exponential of the connected graphs. -/
theorem diagonal_allList_nil :
    PowerSeries.diagonal (allList (nearVertex A) (farVertex B) (edgeSeries (N := N) y) []) =
      completeSeries fun d => (d : R) * coverSum N A B y d := by
  simp only [← coeff_diagonal_connectedList]
  set Z := PowerSeries.diagonal
    (allList (nearVertex A) (farVertex B) (edgeSeries (N := N) y) []) with hZ
  set C := PowerSeries.diagonal
    (connectedList (nearVertex A) (farVertex B) (edgeSeries (N := N) y) () []) with hC
  have h1 : ∀ n : ℕ, PowerSeries.coeff n (C * Z) = n * PowerSeries.coeff n Z := fun n => by
    have h := splitSum_connectedList (φ := nearVertex A) (ψ := farVertex B)
      (edgeSeries (N := N) y) (by simp [nearVertex, hA]) (by simp [farVertex, hB]) () []
    rw [splitSum_nil] at h
    rw [hC, hZ, ← map_mul, h, coeff_diagonal_allList B y hA [()] le_rfl,
      coeff_diagonal_allList B y hA [] (Nat.zero_le _)]
    simp
  have h0 : PowerSeries.constantCoeff Z = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ,
      coeff_diagonal_allList B y hA [] (Nat.zero_le _)]
    simp [cycleParts, tupleType]
  have h2 : PowerSeries.constantCoeff C = 0 := by
    have := h1 0
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, h0, mul_one, Nat.cast_zero,
      zero_mul] at this
  refine eq_completeSeries h0 (PowerSeries.ext fun n => ?_)
  have h3 := PowerSeries.eq_X_mul_shift_add_const C
  rw [h2, map_zero, add_zero] at h3
  have h4 := h1 (n + 1)
  rw [h3, mul_assoc, PowerSeries.coeff_succ_X_mul] at h4
  rw [PowerSeries.coeff_derivative, mul_comm, ← Nat.cast_succ, ← h4]
  rfl

/-- **The exponential formula**: the exponential of the sums over connected graphs is the sum over
the cycle types of the edges, whose ends over each point are gathered into vertices. -/
theorem completeOfPowerSum_coverSum {n : ℕ} (hn : n ≤ N) :
    completeOfPowerSum (fun d => (d : R) * coverSum N A B y d) n =
      ∑ μ ∈ cycleTypes n, (μ.prod fun j k => invFactorial k * y (j + 1) ^ k) *
        (gatheringSum A (cycleParts μ) * gatheringSum B (cycleParts μ)) := by
  rw [← coeff_completeSeries, ← diagonal_allList_nil y hA hB,
    coeff_diagonal_allList B y hA [] (Nat.zero_le _), List.length_nil, pow_zero, one_mul,
    sum_tuples_eq_sum_cycleTypes (fun k : Fin N => y (k + 1)) (fun μ =>
      gatheringSum A (cycleParts μ) * gatheringSum B (cycleParts μ)) hn]
  refine sum_congr rfl fun μ hμ => congrArg (· * _) ?_
  have hs : μ.support ⊆ range N :=
    (mem_finsupp_iff.1 (mem_filter.1 hμ).1).1.trans (range_mono hn)
  rw [Finsupp.prod_of_support_subset μ hs _ fun j _ => by simp [invFactorial], prod_range,
    prod_mul_distrib, map_prod]
  rfl

end GromovWitten.AnyLift
