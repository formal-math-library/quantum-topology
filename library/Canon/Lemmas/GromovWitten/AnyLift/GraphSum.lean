/-
The exponential of the graph sums of the resolved conifold.
-/
import Canon.Lemmas.GromovWitten.AnyLift.ClosedGraphs
import Canon.Lemmas.GromovWitten.AnyLift.WeightRing
import Canon.Lemmas.GromovWitten.VirtualClass.FixedSum

/-!
# The exponential of the graph sums of the resolved conifold

Virtual localisation gives an invariant of the resolved conifold as a sum over connected graphs. For
every lift of the torus action to the two line bundles, the exponential of these sums is the sum
over all graphs: it runs over the cycle types of the covers of the line, with an amplitude at each
of the two fixed points.

## Main definitions

* `GromovWitten.AnyLift.coverSeries`: the genus series of the graph sums of a degree.

## Main results

* `GromovWitten.AnyLift.coeff_coverSeries`: its coefficients.
* `GromovWitten.AnyLift.completeOfPowerSum_coverSeries`: the exponential.
* `GromovWitten.AnyLift.conifoldSum_mem`: an algebra with the coefficients of the sums over all
  graphs contains the sums over the connected graphs.
-/

noncomputable section

open Finset Homfly.TorusKnot SymmetricFunction BipartiteGraphSum TopologicalVertex.HodgeSide
open GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane FurtherTheory.TorusKnotBrane
open StatementNotions.GromovWitten
open GraphSum (gatheringSum_map_eq)

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K] {g d p q e N : ℕ} (w : Fin 2 → Fin 3 → K)

/-! ### The graphs and their data -/

/-- A vertex of a graph of fixed maps is the number of its markings. -/
theorem flagVertex_eq_vertexNumber {h : ℕ} (H : HasHodgeNumbers g) (hg : h ≤ g) (α : Fin 2)
    {ι : Type} [Fintype ι] (k : ι → ℕ) :
    flagVertex w α h (fun i => w α 0 / (k i : K)) =
      vertexNumber h (w α) ((univ.val.map k).map (Prod.mk 0)) := by
  have e : (univ.val.map k).map (Prod.mk (0 : Fin 3)) = univ.val.map fun f : Fin (Fintype.card ι) =>
      ((0 : Fin 3), k ((Fintype.equivFin ι).symm f)) := by
    rw [Multiset.map_map, ← Multiset.map_univ_val_equiv (Fintype.equivFin ι).symm,
      Multiset.map_map]
    rfl
  rw [flagVertex, H.markedVertexContribution_eq hg, e, vertexNumber_eq]
  rfl

/-- The graph of fixed maps of some data and the genera of the vertices. -/
def dataGraph (r : GraphData N p q e) (hr : IsConnectedOf d r) (γ : Fin p ⊕ Fin q → Fin (g + 1))
    (hγ : (∑ v, (γ v : ℕ)) + e + 1 = g + p + q) : FixedGraph g d 0 p q e where
  genus := γ
  ends x := (r.1 x, r.2.1 x)
  degree x := ⟨(r.2.2 x : ℕ) + 1, Nat.lt_succ_of_le (hr.2 ▸
    single_le_sum (f := fun x => (r.2.2 x : ℕ) + 1) (fun _ _ => Nat.zero_le _) (mem_univ x))⟩
  leg := Fin.elim0
  connected := hr.1
  degree_pos _ := Nat.succ_pos _
  degree_sum := hr.2
  genus_eq := hγ

/-- The markings at the vertices. -/
def markingsAt (r : GraphData N p q e) : Fin p ⊕ Fin q → Multiset (Fin 3 × ℕ) :=
  Sum.elim (fun v => (degrees (legsAt r.2.2 r.1 v)).map (Prod.mk 0))
    fun u => (degrees (legsAt r.2.2 r.2.1 u)).map (Prod.mk 0)

/-- Every edge has two ends. -/
theorem sum_card_markingsAt (r : GraphData N p q e) : ∑ v, (markingsAt r v).card = 2 * e := by
  simp [markingsAt, Fintype.sum_sum_type, sum_card_legsAt, two_mul]

/-- Every vertex of a connected graph has an edge. -/
theorem markingsAt_ne_zero {r : GraphData N p q e} (hr : IsConnectedOf d r) (hd : 0 < d)
    (v : Fin p ⊕ Fin q) : markingsAt r v ≠ 0 := by
  have h := card_le_of_connected _ hr.1
  let Γ : FixedGraph (e + 1 - (p + q)) d 0 p q e := dataGraph r hr 0 (by simp; omega)
  obtain ⟨i, β, rfl⟩ := exists_endOf Γ (edges_pos hd Γ) v
  cases β <;> simp [markingsAt, legsAt, endOf, Γ, dataGraph]

/-- The weight of a graph of fixed maps. -/
theorem weight_dataGraph (H : HasHodgeNumbers g) {r : GraphData N p q e} (hr : IsConnectedOf d r)
    {γ : Fin p ⊕ Fin q → Fin (g + 1)} (hγ : (∑ v, (γ v : ℕ)) + e + 1 = g + p + q) :
    (dataGraph r hr γ hγ).weight w ![] =
      (∏ x, edgeContribution (w 0 0) (w 0 1) (w 0 2) (-1) (-1) ((r.2.2 x : ℕ) + 1)) *
        ∏ v, vertexNumber (γ v) (w (vertexPlace v)) (markingsAt r v) := by
  rw [weight_eq]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun v _ => ?_)
  rw [vertexFactor_eq_flagVertex]
  refine (flagVertex_eq_vertexNumber w H (Nat.lt_succ_iff.1 (γ v).isLt) _ fun i :
    {i // endOf (dataGraph r hr γ hγ) i (endBit v) = v} => (r.2.2 i : ℕ) + 1).trans
    (congrArg _ ((congrArg _ (map_univ_subtype (fun i => (r.2.2 i : ℕ) + 1)
      (fun i => endOf (dataGraph r hr γ hγ) i (endBit v)) v)).trans ?_))
  cases v <;> simp [markingsAt, legsAt, endOf, endBit, dataGraph] <;> congr!

/-! ### The powers of the coupling -/

/-- A vertex over a fixed point, by the degrees of its edges. -/
def pointVertex (α : Fin 2) (M : Multiset ℕ) : LaurentSeries K :=
  TopologicalVertex.HodgeSide.vertexSeries (w α) (M.map (Prod.mk 0))

/-- A cover of the line. -/
def lineCover (k : ℕ) : LaurentSeries K :=
  HahnSeries.C (-edgeContribution (w 0 0) (w 0 1) (w 0 2) (-1) (-1) k)

/-- The weight of a graph with a series at each vertex. -/
theorem graphWeight_eq (r : GraphData N p q e) :
    graphWeight (pointVertex w 0) (pointVertex w 1) (lineCover w) r =
      HahnSeries.C ((-1) ^ e * ∏ x, edgeContribution (w 0 0) (w 0 1) (w 0 2) (-1) (-1)
        ((r.2.2 x : ℕ) + 1)) *
        ∏ v, TopologicalVertex.HodgeSide.vertexSeries (w (vertexPlace v)) (markingsAt r v) := by
  rw [graphWeight, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ rfl
  simp only [lineCover, ← map_prod, prod_neg, card_univ, Fintype.card_fin]

open Classical in
/-- **The power `2 g - 2`** collects the graphs of genus `g`. -/
theorem sum_coeff_graphWeight (H : HasHodgeNumbers g) (hd : 0 < d) (hN : d ≤ N) :
    ∑ r : GraphData N p q e with IsConnectedOf d r,
      (graphWeight (pointVertex w 0) (pointVertex w 1) (lineCover w) r).coeff (2 * (g : ℤ) - 2) =
      (-1) ^ (g + 1) * ∑ Γ : FixedGraph g d 0 p q e, Γ.weight w ![] := by
  have h : ∀ r : GraphData N p q e, IsConnectedOf d r →
      (graphWeight (pointVertex w 0) (pointVertex w 1) (lineCover w) r).coeff (2 * (g : ℤ) - 2) =
        ∑ γ : Fin p ⊕ Fin q → Fin (g + 1) with
            (∑ v, (γ v : ℕ)) + e + 1 = g + Fintype.card (Fin p ⊕ Fin q),
          ((-1) ^ e * ∏ x, edgeContribution (w 0 0) (w 0 1) (w 0 2) (-1) (-1)
            ((r.2.2 x : ℕ) + 1)) * ∏ v, (-1) ^ ((γ v : ℕ) + 1) *
              vertexNumber (γ v) (w (vertexPlace v)) (markingsAt r v) := fun r hr => by
    rw [graphWeight_eq, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      TopologicalVertex.HodgeSide.coeff_prod_vertexSeries _ (markingsAt_ne_zero hr hd)
        (sum_card_markingsAt r) (by simpa using card_le_of_connected _ hr.1), mul_sum]
  have hlt : ∀ (Γ : FixedGraph g d 0 p q e) x, (Γ.degree x : ℕ) - 1 < N := fun Γ x => by
    have := (Γ.degree x).isLt
    have := Γ.degree_pos x
    omega
  rw [mul_sum, sum_congr rfl fun r hr => h r (mem_filter.1 hr).2, sum_sigma']
  refine sum_bij' (fun x hx => dataGraph x.1 (mem_filter.1 (mem_sigma.1 hx).1).2 x.2 ?_)
    (fun Γ _ => ⟨(fun x => (Γ.ends x).1, fun x => (Γ.ends x).2, fun x => ⟨_, hlt Γ x⟩), Γ.genus⟩)
    (fun _ _ => mem_univ _) (fun Γ _ => mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, Γ.connected, ?_⟩,
      mem_filter.2 ⟨mem_univ _, ?_⟩⟩) (fun x hx => rfl) (fun Γ _ => ?_) fun x hx => ?_
  · have := (mem_filter.1 (mem_sigma.1 hx).2).2
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← add_assoc] at this
  · exact (sum_congr rfl fun x _ => Nat.sub_add_cancel (Γ.degree_pos x)).trans Γ.degree_sum
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← add_assoc]
    exact Γ.genus_eq
  · obtain ⟨γ, ends, deg, leg, -, hpos, -, -⟩ := Γ
    simp only [dataGraph, FixedGraph.mk.injEq, true_and]
    exact ⟨funext fun x => Fin.ext (Nat.sub_add_cancel (hpos x)), Subsingleton.elim _ _⟩
  · have hγ := (mem_filter.1 (mem_sigma.1 hx).2).2
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hγ
    have hs : (-1 : K) ^ (g + 1) = (-1) ^ e * (-1) ^ ∑ v, ((x.2 v : ℕ) + 1) := by
      rw [← pow_add, sum_add_distrib, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul, mul_one, neg_one_pow_eq_pow_mod_two,
        neg_one_pow_eq_pow_mod_two (n := _ + _)]
      congr 1
      omega
    rw [weight_dataGraph w H, hs, prod_mul_distrib, prod_pow_eq_pow_sum]
    ring

/-! ### The exponential -/

/-- The genus series of the sums over the connected graphs of degree `d`, for the weights `1`, `a`
and `b` of the torus at the first fixed point. -/
def coverSeries (a b : K) (d : ℕ) : LaurentSeries K :=
  genusSeries fun g => (-1) ^ (g + 1) * conifoldSum 1 g d a b

/-- **The coefficients of the series** are the sums over the connected graphs. -/
theorem coeff_coverSeries (a b : K) (d g : ℕ) :
    (coverSeries a b d).coeff (2 * (g : ℤ) - 2) = (-1) ^ (g + 1) * conifoldSum 1 g d a b := by
  rw [coverSeries, genusSeries, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
    if_neg (by omega), show (2 * (g : ℤ) - 2 - -2).natAbs = 2 * g by omega]
  simp

/-- The series has no other powers. -/
theorem coeff_coverSeries_of_ne (a b : K) (d : ℕ) {m : ℤ} (hm : ∀ g : ℕ, m ≠ 2 * (g : ℤ) - 2) :
    (coverSeries a b d).coeff m = 0 := by
  rw [coverSeries, genusSeries, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs
  · rfl
  · rw [PowerSeries.coeff_mk, if_neg]
    rintro ⟨g, hg⟩
    exact hm g (by omega)

variable (H : ∀ g, HasHodgeNumbers g) (a b : K)
include H

/-- The series is the sum over the connected graphs with a series at each vertex. -/
theorem coverSum_eq_coverSeries (hd : 0 < d) (hN : d ≤ N) :
    coverSum N (pointVertex (fun α => conifoldWeight 1 a b (triangle α)) 0)
      (pointVertex (fun α => conifoldWeight 1 a b (triangle α)) 1)
      (lineCover fun α => conifoldWeight 1 a b (triangle α)) d = coverSeries a b d := by
  classical
  have hs : ∀ e p q, (symFactor e p q : LaurentSeries K) =
      HahnSeries.C ((p.factorial * q.factorial * e.factorial : ℕ) : K)⁻¹ := fun e p q => by
    rw [symFactor, RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries K))
      (HahnSeries.C.comp (algebraMap ℚ K))) _, RingHom.comp_apply, map_inv₀]
    congr 2
    simp only [map_mul, map_natCast]
    push_cast
    ring
  ext m
  simp only [coverSum, HahnSeries.coeff_sum, hs, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul]
  by_cases hm : ∃ g : ℕ, m = 2 * (g : ℤ) - 2
  · obtain ⟨g, rfl⟩ := hm
    simp only [sum_coeff_graphWeight _ (H g) hd hN]
    rw [coeff_coverSeries, ← sumFixedGraph_weight 1 a b g hd, sumFixedGraph, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have h0 : ∀ Γ : FixedGraph g d 0 p (e + 1) e, False := fun Γ => by
      have h1 := card_le_of_connected _ Γ.connected
      have h2 := (Γ.ends ⟨0, edges_pos hd Γ⟩).1.pos
      omega
    rw [sum_range_succ _ (e + 1), sum_eq_zero fun Γ _ => (h0 Γ).elim, zero_div, add_zero, mul_sum]
    exact sum_congr rfl fun q _ => by ring
  · rw [coeff_coverSeries_of_ne a b d (not_exists.1 hm)]
    refine sum_eq_zero fun e _ => sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    rw [sum_eq_zero fun r hr => ?_, mul_zero]
    have hr := (mem_filter.1 hr).2
    rw [graphWeight_eq, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      TopologicalVertex.HodgeSide.coeff_prod_vertexSeries_of_ne _ (markingsAt_ne_zero hr hd)
        (sum_card_markingsAt r) (by simpa using card_le_of_connected _ hr.1) (not_exists.1 hm),
      mul_zero]

omit H in
/-- Only the values up to the index enter Newton's recursion. -/
theorem completeOfPowerSum_congr_of_le {R : Type*} [CommRing R] [Algebra ℚ R] {s s' : ℕ → R} {n : ℕ}
    (h : ∀ j, 0 < j → j ≤ n → s j = s' j) : completeOfPowerSum s n = completeOfPowerSum s' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [completeOfPowerSum]
    | succ n =>
      rw [completeOfPowerSum, completeOfPowerSum]
      exact congrArg _ (sum_congr rfl fun i _ => by
        rw [h _ (Nat.succ_pos _) (by omega), ih _ (by omega) fun j h0 hj => h j h0 (by omega)])

/-- **The exponential of the sums over the connected graphs** is the sum over all graphs. -/
theorem completeOfPowerSum_coverSeries (d : ℕ) :
    completeOfPowerSum (fun k => (k : LaurentSeries K) * coverSeries a b k) d =
      twoSidedSum a b d 0 0 := by
  have h0 : ∀ (w : Fin 2 → Fin 3 → K) α, pointVertex w α 0 = 0 := fun w α => vertexSeries_zero _
  rw [completeOfPowerSum_congr_of_le fun k hk hkd => by
      rw [← coverSum_eq_coverSeries H a b hk hkd],
    completeOfPowerSum_coverSum _ (h0 _ 0) (h0 _ 1) le_rfl, twoSidedSum]
  refine sum_congr rfl fun μ _ => congrArg₂ (· * ·) ?_ ?_
  · rw [coverWeight, map_finsuppProd]
    refine Finsupp.prod_congr fun j _ => ?_
    rw [map_mul, map_pow]
    exact congrArg (· * _) (RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries K))
      (HahnSeries.C.comp (algebraMap ℚ K))) _)
  · simp only [markedAmplitude_zero_right, coverFlags, gatheringSum_map_eq]
    rfl

omit H in
/-- A subring that contains the complete functions contains the power sums. -/
theorem powerSum_mem {R : Type*} [CommRing R] [Algebra ℚ R] {A : Subring R} {s : ℕ → R}
    (h : ∀ n, completeOfPowerSum s n ∈ A) (n : ℕ) : s (n + 1) ∈ A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 : s (n + 1) = (n + 1 : ℕ) * completeOfPowerSum s (n + 1) -
        ∑ i : Fin n, s (i + 1) * completeOfPowerSum s (n - i) := by
      have h2 : ((n + 1 : ℕ) : R) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
      rw [completeOfPowerSum, h2, ← Algebra.smul_def, smul_inv_smul₀ (by positivity),
        Fin.sum_univ_castSucc]
      simp [completeOfPowerSum]
    rw [h1]
    exact sub_mem (mul_mem (natCast_mem _ _) (h _)) (sum_mem fun i _ => mul_mem (ih i i.2) (h _))

/-- **From all graphs to the connected ones**: an algebra that contains the coefficients of the sums
over all graphs contains the sums over the connected graphs. -/
theorem conifoldSum_mem {S : Subalgebra ℚ K} {a b : K}
    (h : ∀ d, twoSidedSum a b d 0 0 ∈ coeffSubring S) {g d : ℕ} (hd : 0 < d) :
    conifoldSum 1 g d a b ∈ S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h1 := powerSum_mem (A := coeffSubring S) (fun n =>
    (completeOfPowerSum_coverSeries H a b n).symm ▸ h n) d (2 * (g : ℤ) - 2)
  rw [← map_natCast (HahnSeries.C (Γ := ℤ)), HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    coeff_coverSeries, smul_eq_mul] at h1
  have := algebraRat.charZero K
  convert S.smul_mem h1 ((-1) ^ (g + 1) / (d + 1 : ℕ) : ℚ) using 1
  rw [Algebra.smul_def, map_div₀, map_pow, map_neg, map_one, map_natCast, mul_left_comm,
    ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 d.succ_ne_zero), ← mul_assoc, ← mul_pow]
  simp

end GromovWitten.AnyLift
