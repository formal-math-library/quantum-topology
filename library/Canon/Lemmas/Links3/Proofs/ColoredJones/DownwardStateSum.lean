import Canon.Lemmas.ColoredJones.Tail.BracketVertexSum
import Canon.Lemmas.ColoredJones.Tail.NugatorySum
import Canon.Lemmas.ColoredJones.Tail.VertexGround
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.Vogel.Basic
import Canon.Lemmas.Links3.Proofs.ColoredJones.CrossingWeight
import Canon.Lemmas.Links3.Proofs.ColoredJones.DownwardTurning
import Canon.Lemmas.Links3.Proofs.ColoredJones.VertexSumData
import Canon.Published3.ColoredJones.DownwardStateSum

/-!
# The state sum of a downward diagram

The proof about the tails of the coloured Jones polynomials sums over the states of any diagram
code, which count at every end of an arc the strands that leave there. Garoufalidis and Lê sum over
the labels of the arcs of a diagram whose strands run downwards at every crossing. An arc with the
label `a` has `n - a` strands leaving at its start and `a` at its end. With this the weights of a
state agree up to the factor of the framing, a sign, and factors at the ends of the arcs that cancel
along the arcs. Every oriented code comes from a downward diagram, so the two sums agree on all
codes.

## Main results

* `Published3.Links.DownwardStateSum.vertexSum_eq_stateSum`: the coloured vertex sum is the state
  sum times a unit.
* `Published3.Links.DownwardStateSum.exists_vertexSum_eq`: the vertex sum of every oriented code is
  such a state sum.
-/

open Diagram Diagram.PD Finset

namespace Published3.Links.DownwardStateSum

open CombinatorialMapB DownwardTurning
open ColoredJones.Tail.ContractionState (prod_zpow_eq_zpow_sum)

/-! ### The weights of a crossing -/

variable {R : Type*} [CommRing R] {η A v : Rˣ} {φ : PowerSeries ℤ →+* R}

/-- The weight of a crossing does not change when the crossing is turned by half a turn, which
exchanges above with below and left with right and reverses the strands, and the labels are
subtracted from `n`. -/
theorem crossingWeight_halfTurn (v : Rˣ) {n a b c d : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hd : d ≤ n) (s : Bool) :
    ColouredJones.crossingWeight v n s (n - b) (n - a) (n - d) (n - c) =
      ColouredJones.crossingWeight v n s a b c d := by
  have e : ∀ x ≤ n, ((n - x : ℕ) : ℤ) = n - x := fun x hx => Nat.cast_sub hx
  unfold ColouredJones.crossingWeight
  cases s
  · simp only [Bool.false_eq_true, if_false]
    refine if_ctx_congr (by omega) (fun h => ?_) fun _ => rfl
    have h2 : (b : ℤ) = c + d - a := by omega
    rw [show n - a - (n - d) = b - c by omega, show n - c - (n - b) = b - c by omega,
      show d - a = b - c by omega, e a ha, e b hb, e c hc, e d hd, sub_sub_cancel,
      mul_right_comm _ (qBinomial (v ^ 2) (d : ℤ) _)]
    congr 5
    rw [h2]
    ring_nf
  · simp only [if_true]
    refine if_ctx_congr (by omega) (fun h => ?_) fun _ => rfl
    rw [show n - d - (n - a) = c - b by omega, show n - b - (n - c) = c - b by omega,
      show a - d = c - b by omega, e a ha, e b hb, e c hc, e d hd, sub_sub_cancel,
      mul_right_comm _ (qBinomial (v ^ 2) (c : ℤ) _)]
    congr 4
    ring_nf

/-- Units on the left-hand side of an equation are moved to the other side. -/
theorem eq_units_mul {ua ub uc ud E : Rˣ} {W T : R} (h : (ub * ua : R) * W = E * (ud * uc * T)) :
    W = ((E * (ua⁻¹ * ub⁻¹ * uc * ud) : Rˣ) : R) * T := by
  have ha : ((ua⁻¹ : Rˣ) : R) * ua = 1 := ua.inv_mul
  have hb : ((ub⁻¹ : Rˣ) : R) * ub = 1 := ub.inv_mul
  simp only [Units.val_mul]
  linear_combination ((ua⁻¹ : Rˣ) : R) * ((ub⁻¹ : Rˣ) : R) * h -
    W * (((ub⁻¹ : Rˣ) : R) * ub) * ha - W * hb

/-- The two weights of a crossing with the labels `a`, `b` below and `c`, `d` above. -/
theorem crossingWeight_eq (hv : v = A ^ (-2 : ℤ)) (hq : φ PowerSeries.X = (v : R) ^ 2)
    (hη : (η : R) ^ 4 = -(A : R) ^ 2) {n a b c d : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hd : d ≤ n) (h : a + b = c + d) :
    ColouredJones.crossingWeight v n true a b c d =
      ((A ^ (-(n ^ 2 + 2 * n) : ℤ) * η ^ (2 * (d - a) : ℤ) *
        ((PD.qUnit φ (n - a))⁻¹ * (PD.qUnit φ (n - b))⁻¹ * PD.qUnit φ (n - c) *
          PD.qUnit φ (n - d)) : Rˣ) : R) *
        ColoredJones.Tail.crossingWeight η A φ n (n - b) d c (n - a) ∧
    ColouredJones.crossingWeight v n false a b c d =
      ((A ^ (n ^ 2 + 2 * n : ℤ) * η ^ (2 * (d - a) : ℤ) *
        ((PD.qUnit φ (n - a))⁻¹ * (PD.qUnit φ (n - b))⁻¹ * PD.qUnit φ (n - c) *
          PD.qUnit φ (n - d)) : Rˣ) : R) *
        ColoredJones.Tail.crossingWeight η A φ n (n - a) (n - b) d c := by
  have e : ∀ x ≤ n, ((n - x : ℕ) : ℤ) = n - x := fun x hx => Nat.cast_sub hx
  have key := CrossingWeight.crossingWeight_comparison hv hq hη (n := n) (a := n - b) (b := n - a)
    (c := n - d) (d := n - c) (by omega)
  have hu : ∀ m, qPochhammerSelf ((v : R) ^ 2) m = (PD.qUnit φ m : R) := fun m =>
    (CrossingWeight.map_qPochhammerSelf _ hq m).symm
  rw [crossingWeight_halfTurn v ha hb hc hd, crossingWeight_halfTurn v ha hb hc hd,
    e a ha, e b hb, e c hc, e d hd, sub_sub_cancel, sub_sub_cancel, hu, hu, hu, hu,
    show (n - a + (n - c) - (n - b) - (n - d) : ℤ) = 2 * (d - a) by omega] at key
  exact ⟨eq_units_mul key.1, eq_units_mul key.2⟩

/-! ### The states -/

variable (X : DownwardDiagram) {n : ℕ} (r : X.Arc → Fin (n + 1))

/-- The two ends of an arc are ends of the same arc. -/
theorem arc_edge (d : X.toPD.Dart) : X.arc (X.toPD.edge d) = X.arc d := by
  unfold DownwardDiagram.arc
  by_cases h : X.orientation.out d = true
  · rw [dif_pos h, dif_neg (by rw [X.orientation.out_edge, h]; decide)]
    exact Subtype.ext (X.toPD.edge_edge d)
  · rw [dif_neg h, dif_pos (by rw [X.orientation.out_edge, Bool.eq_false_iff.2 h]; rfl)]

/-- The numbers of strands that leave the crossings at the darts, in the state `r`. -/
def counts (d : X.toPD.Dart) : ℤ :=
  if X.orientation.out d = true then n - (r (X.arc d) : ℕ) else (r (X.arc d) : ℕ)

/-- The factors of the ends of the arcs. -/
noncomputable def endFactor (φ : PowerSeries ℤ →+* R) (d : X.toPD.Dart) : Rˣ :=
  if X.orientation.out d = true then (PD.qUnit φ (n - r (X.arc d)))⁻¹
  else PD.qUnit φ (n - r (X.arc d))

/-- The factors of the two ends of an arc cancel. -/
theorem prod_endFactor (φ : PowerSeries ℤ →+* R) : ∏ d, endFactor X r φ d = 1 :=
  prod_involution (fun d _ => X.toPD.edge d)
    (fun d _ => by
      rw [endFactor, endFactor, arc_edge, X.orientation.out_edge]
      cases X.orientation.out d <;> simp)
    (fun d _ _ => X.toPD.edge_ne d) (fun d _ => mem_univ _) fun d _ => X.toPD.edge_edge d

/-- The dart at which a strand leaves a crossing is opposite to that at which it arrives. -/
theorem opp_arrival (b : Bool) (c : X.toPD.Crossing) :
    X.toPD.opp (X.arrival b c) = X.toPD.outDart X.orientation b c := by
  have h : ((c, if X.toPD.isOver (c, 0) = b then 0 else 1) : X.toPD.Dart) =
      if X.toPD.isOver (c, 0) = b then (c, 0) else (c, 1) := by split_ifs <;> rfl
  unfold DownwardDiagram.arrival PD.outDart
  simp only [h]
  split_ifs <;> first | rfl | exact X.toPD.opp_opp _

/-- The dart at which a strand arrives at a crossing is opposite to that at which it leaves. -/
theorem arrival_eq (b : Bool) (c : X.toPD.Crossing) :
    X.arrival b c = X.toPD.opp (X.toPD.outDart X.orientation b c) := by
  rw [← opp_arrival, X.toPD.opp_opp]

/-- The weight of a crossing in the vertex sum, read from an end of the under strand. -/
theorem localWeight_eq {D : PD} {N : ℕ} {c : D.Crossing} {p : ZMod 4} (hp : D.isOver (c, p) = false)
    (m : D.Dart → ℤ) :
    D.localWeight η A φ N m c = if ∑ j : ZMod 4, m (c, j) = 2 * N then
      ColoredJones.Tail.crossingWeight η A φ N (m (c, p)) (m (c, p + 1)) (m (c, p + 2))
        (m (c, p + 3)) else 0 := by
  have h : D.isOver (c, p - 1) = true := by rw [D.isOver_sub_one, hp]; rfl
  have e : ∀ i : ZMod 4, i - 1 + 1 = i ∧ i - 1 + 2 = i + 1 ∧ i - 1 + 3 = i + 2 ∧ i - 1 = i + 3 := by
    decide
  rw [localWeight_eq_of_isOver h, (e p).1, (e p).2.1, (e p).2.2.1, (e p).2.2.2]

/-- The weights of a crossing in the two sums. -/
theorem weight_eq (hv : v = A ^ (-2 : ℤ)) (hq : φ PowerSeries.X = (v : R) ^ 2)
    (hη : (η : R) ^ 4 = -(A : R) ^ 2) (c : X.toPD.Crossing) :
    X.weight v r c =
      ((A ^ (-X.toPD.sign X.orientation c * (n ^ 2 + 2 * n : ℤ)) *
        η ^ (-∑ i, side X.orientation (c, i) * (2 * counts X r (c, i) - n)) *
          ∏ i, endFactor X r φ (c, i) : Rˣ) : R) *
        X.toPD.localWeight η A φ n (counts X r) c := by
  obtain ⟨p, q, hp, hq', hov, hov', hkind⟩ := X.toPD.exists_crossing_darts X.orientation c
  have hpo : X.orientation.out (c, p) = true := hp ▸ X.toPD.out_outDart X.orientation false c
  have hqo : X.orientation.out (c, q) = true := hq' ▸ X.toPD.out_outDart X.orientation true c
  have hp2 : X.orientation.out (c, p + 2) = false := by
    have := X.orientation.out_opp (c, p)
    rwa [hpo] at this
  have hq2 : X.orientation.out (c, q + 2) = false := by
    have := X.orientation.out_opp (c, q)
    rwa [hqo] at this
  have hle : ∀ d, (r (X.arc d) : ℕ) ≤ n := fun d => Nat.lt_succ_iff.1 (r (X.arc d)).2
  have hsign := VertexSum.crossingKind_eq X.toPD X.orientation c
  have e : ∀ i : ZMod 4, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i + 3 ∧ i + 3 + 1 = i ∧
      i + 3 + 2 = i + 1 ∧ i + 2 + 1 = i + 3 := by
    decide
  rw [DownwardDiagram.weight, localWeight_eq hov, PD.sum_eq_around _ p, PD.sum_eq_around _ p,
    PD.prod_eq_around _ p]
  simp only [DownwardDiagram.labelOut, DownwardDiagram.labelIn, arrival_eq, X.toPD.opp_opp]
  rw [show X.toPD.outDart X.orientation true c = (c, q) from hq',
    show X.toPD.outDart X.orientation false c = (c, p) from hp]
  simp only [opp]
  have h0 := hle (c, p)
  have h1 := hle (c, p + 1)
  have h2 := hle (c, p + 2)
  have h3 := hle (c, p + 3)
  have hzero : ∀ {s : Bool} {a b c d : ℕ}, a + b ≠ c + d →
      ColouredJones.crossingWeight v n s a b c d = 0 :=
    fun h => if_neg fun h' => h h'.2.1
  rcases hkind with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · rw [hk, eq_comm, decide_eq_true_eq] at hsign
    rw [(e p).2.1] at hq2 ⊢
    simp only [counts, endFactor, side, rot, hpo, hqo, hp2, hq2, (e p).1, (e p).2.2.1,
      (e p).2.2.2.2, if_true, Bool.false_eq_true, if_false, Bool.true_eq_false]
    rw [hsign, if_neg (by decide)]
    generalize (r (X.arc (c, p)) : ℕ) = a₀ at *
    generalize (r (X.arc (c, p + 1)) : ℕ) = a₁ at *
    generalize (r (X.arc (c, p + 2)) : ℕ) = a₂ at *
    generalize (r (X.arc (c, p + 3)) : ℕ) = a₃ at *
    by_cases h : a₀ + a₁ = a₃ + a₂
    · rw [if_pos (by omega), (crossingWeight_eq hv hq hη h0 h1 h3 h2 h).2]
      exact congrArg (fun u : Rˣ => (u : R) * _)
        (congrArg₂ _ (congrArg₂ _ (by ring_nf) (congrArg (η ^ ·) (by omega))) (by ac_rfl))
    · rw [if_neg (by omega), mul_zero, hzero h]
  · rw [hk, eq_comm, decide_eq_false_iff_not] at hsign
    have hs : X.toPD.sign X.orientation c = 1 := by
      unfold PD.sign at hsign ⊢
      split_ifs at hsign ⊢
      exacts [rfl, (hsign rfl).elim]
    rw [(e p).2.2.2.1] at hq2 ⊢
    simp only [counts, endFactor, side, rot, hpo, hqo, hp2, hq2, (e p).1, (e p).2.2.1,
      (e p).2.2.2.2, if_true, Bool.false_eq_true, if_false, Bool.true_eq_false]
    rw [hs, if_pos rfl]
    generalize (r (X.arc (c, p)) : ℕ) = a₀ at *
    generalize (r (X.arc (c, p + 1)) : ℕ) = a₁ at *
    generalize (r (X.arc (c, p + 2)) : ℕ) = a₂ at *
    generalize (r (X.arc (c, p + 3)) : ℕ) = a₃ at *
    by_cases h : a₃ + a₀ = a₂ + a₁
    · rw [if_pos (by omega), (crossingWeight_eq hv hq hη h3 h0 h2 h1 h).1]
      exact congrArg (fun u : Rˣ => (u : R) * _)
        (congrArg₂ _ (congrArg₂ _ (by ring_nf) (congrArg (η ^ ·) (by omega))) (by ac_rfl))
    · rw [if_neg (by omega), mul_zero, hzero h]

/-- The counts at the two ends of an arc add up to `n`. -/
theorem counts_edge (d : X.toPD.Dart) : counts X r (X.toPD.edge d) = n - counts X r d := by
  rw [counts, counts, arc_edge, X.orientation.out_edge]
  cases X.orientation.out d <;> simp

/-- A sum over the darts as a sum over the arcs. -/
theorem sum_arc (f : X.toPD.Dart → ℤ) :
    ∑ d : X.Arc, (f d.1 + f (X.toPD.edge d.1)) = ∑ d, f d := by
  have h : ∑ d, (if X.orientation.out d = true then f (X.toPD.edge d) else 0) =
      ∑ d, if X.orientation.out d = true then 0 else f d :=
    Fintype.sum_equiv X.toPD.edgePerm _ _ fun d => by
      change _ = if X.orientation.out (X.toPD.edge d) = true then 0 else f (X.toPD.edge d)
      rw [X.orientation.out_edge]
      cases X.orientation.out d <;> rfl
  rw [← sum_subtype (univ.filter fun d => X.orientation.out d = true) (fun d => by simp)
    fun d => f d + f (X.toPD.edge d), sum_filter]
  calc _ = ∑ d, ((if X.orientation.out d = true then f d else 0) +
        if X.orientation.out d = true then f (X.toPD.edge d) else 0) :=
      sum_congr rfl fun d _ => by split_ifs <;> simp
    _ = _ := by
      rw [sum_add_distrib, h, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by split_ifs <;> simp

/-- The turns of the crossings in terms of the arcs. -/
theorem sum_side_mul :
    -∑ d, side X.orientation d * (2 * counts X r d - n) =
      ∑ d, (side X.orientation (X.toPD.edge d) - side X.orientation d) * counts X r d := by
  have h : ∑ d, side X.orientation d * counts X r (X.toPD.edge d) =
      ∑ d, side X.orientation (X.toPD.edge d) * counts X r d :=
    Fintype.sum_equiv X.toPD.edgePerm _ _ fun d => by
      change _ = side X.orientation (X.toPD.edge (X.toPD.edge d)) * counts X r (X.toPD.edge d)
      rw [X.toPD.edge_edge]
  simp only [sub_mul, sum_sub_distrib, ← h, counts_edge]
  rw [← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun d _ => by ring

/-- An even power of `-1`. -/
theorem neg_one_zpow_two_mul (k : ℤ) : (-1 : Rˣ) ^ (2 * k) = 1 := by
  rw [zpow_mul, show ((-1 : Rˣ) ^ (2 : ℤ)) = (-1) ^ 2 from zpow_natCast _ 2, neg_one_sq, one_zpow]

/-- The relation between `η` and `A` for integral exponents. -/
theorem zpow_four (hη : η ^ 4 = -A ^ 2) : η ^ (4 : ℤ) = -1 * A ^ (2 : ℤ) := by
  rw [show η ^ (4 : ℤ) = η ^ 4 from zpow_natCast η 4, hη, neg_one_mul]
  exact congrArg _ (zpow_natCast A 2).symm

/-- The factors of the arcs in the state sum as powers of `η`. -/
theorem prod_arc (hv : v = A ^ (-2 : ℤ)) (hη : η ^ 4 = -A ^ 2) :
    ∏ d : X.Arc, v ^ (X.turns d.1 * (2 * ((r d : ℕ) : ℤ) - n)) =
      (-1) ^ (n * ∑ d : X.Arc, X.turns d.1) * η ^ ∑ d, 4 * X.turns d * counts X r d := by
  have hA : A ^ (2 : ℤ) = -1 * η ^ (4 : ℤ) := by
    rw [zpow_four hη, neg_one_mul, neg_one_mul, neg_neg]
  have h : ∀ t a : ℤ, v ^ (t * (2 * a - n)) = (-1) ^ (n * t) * η ^ (4 * t * (n - 2 * a)) := by
    intro t a
    rw [hv, ← zpow_mul, show -2 * (t * (2 * a - n)) = 2 * (t * (n - 2 * a)) by ring, zpow_mul, hA,
      mul_zpow, ← zpow_mul, show 4 * (t * (n - 2 * a)) = 4 * t * (n - 2 * a) by ring,
      show t * (n - 2 * a) = n * t + 2 * (-(t * a)) by ring, zpow_add, neg_one_zpow_two_mul,
      mul_one]
  have harc : ∀ d : X.Arc, X.arc d.1 = d := fun d => dif_pos d.2
  rw [prod_congr rfl fun d _ => h _ _, prod_mul_distrib, prod_zpow_eq_zpow_sum,
    prod_zpow_eq_zpow_sum, mul_sum, ← sum_arc]
  congr 2
  refine sum_congr rfl fun d _ => ?_
  rw [counts_edge, counts, harc, if_pos d.2, X.turns_edge]
  ring

/-- The product of the weights of the crossings. -/
theorem prod_weight (hv : v = A ^ (-2 : ℤ)) (hq : φ PowerSeries.X = (v : R) ^ 2)
    (hη : (η : R) ^ 4 = -(A : R) ^ 2) :
    ∏ c, X.weight v r c =
      ((A ^ (-X.toPD.writhe X.orientation * (n ^ 2 + 2 * n : ℤ)) *
        η ^ (∑ d, (side X.orientation (X.toPD.edge d) - side X.orientation d) *
          counts X r d) : Rˣ) : R) * ∏ c, X.toPD.localWeight η A φ n (counts X r) c := by
  rw [prod_congr rfl fun c _ => weight_eq X r hv hq hη c, prod_mul_distrib, ← Units.coe_prod,
    prod_mul_distrib, prod_mul_distrib, prod_zpow_eq_zpow_sum,
    prod_zpow_eq_zpow_sum, ← sum_mul, sum_neg_distrib,
    ← Fintype.prod_prod_type (f := endFactor X r φ), prod_endFactor, mul_one,
    sum_neg_distrib,
    ← Fintype.sum_prod_type (f := fun d => side X.orientation d * (2 * counts X r d - n)),
    sum_side_mul]
  rfl

/-- The states of the two sums. -/
theorem sum_counts {M : Type*} [AddCommMonoid M] (F : (X.toPD.Dart → ℤ) → M) :
    ∑ r : X.Arc → Fin (n + 1), F (counts X r) = ∑ m ∈ X.toPD.arcValues n, F m := by
  have harc : ∀ d : X.Arc, X.arc d.1 = d := fun d => dif_pos d.2
  have hout : ∀ (r : X.Arc → Fin (n + 1)) (d : X.Arc), counts X r d.1 = n - (r d : ℕ) :=
    fun r d => by rw [counts, harc, if_pos d.2]
  refine sum_bij (fun r _ => counts X r) (fun r _ => ?_) (fun r _ r' _ h => ?_) (fun m hm => ?_)
    fun _ _ => rfl
  · simp only [arcValues, mem_filter, Fintype.mem_piFinset, mem_Icc]
    refine ⟨fun d => ?_, counts_edge X r⟩
    have := (r (X.arc d)).2
    rw [counts]
    split_ifs <;> omega
  · funext d
    have h1 := congrFun h d.1
    rw [hout, hout] at h1
    exact Fin.ext (by omega)
  · simp only [arcValues, mem_filter, Fintype.mem_piFinset, mem_Icc] at hm
    refine ⟨fun d => ⟨(n - m d.1).toNat, by have := hm.1 d.1; omega⟩, mem_univ _,
      funext fun d => ?_⟩
    have h1 : ∀ d, X.orientation.out d = true →
        counts X (fun d => ⟨(n - m d.1).toNat, by have := hm.1 d.1; omega⟩ :
          X.Arc → Fin (n + 1)) d = m d := fun d hd => by
      have := hm.1 d
      refine (hout _ ⟨d, hd⟩).trans ?_
      dsimp only
      omega
    by_cases hd : X.orientation.out d = true
    · exact h1 d hd
    · have h2 := h1 (X.toPD.edge d) (by rw [X.orientation.out_edge, Bool.eq_false_iff.2 hd]; rfl)
      rw [counts_edge, hm.2] at h2
      omega

/-- The values of a component without crossings. -/
theorem loopWeight_eq (hv : v = A ^ (-2 : ℤ)) (hη : η ^ 4 = -A ^ 2) (n : ℕ) :
    (loopWeight η n : R) = (((-1) ^ (n : ℤ) : Rˣ) : R) *
      ∑ a ∈ range (n + 1), ((v ^ (2 * (a : ℤ) - n) : Rˣ) : R) := by
  rw [loopWeight, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← Units.val_mul]
  have h1 : ((n + 1 - 1 - a : ℕ) : ℤ) = n - a := by
    rw [mem_range] at ha
    omega
  rw [h1, zpow_mul, zpow_four hη, mul_zpow, hv, ← zpow_mul, ← zpow_mul,
    show (2 * (n - a) - n : ℤ) = n + 2 * (-a) by ring, zpow_add, neg_one_zpow_two_mul, mul_one]
  congr 3
  ring

/-- The vertex sum for the turning of a downward diagram. -/
theorem vertexSum_quarterTurns (hv : v = A ^ (-2 : ℤ)) (hq : φ PowerSeries.X = (v : R) ^ 2)
    (hη : η ^ 4 = -A ^ 2) (n : ℕ) :
    X.toPD.vertexSum η A φ (quarterTurns X) n =
      (((-1) ^ (n * (∑ d : X.Arc, X.turns d.1 + X.toPD.loops)) *
        A ^ (X.toPD.writhe X.orientation * (n ^ 2 + 2 * n : ℤ)) : Rˣ) : R) * X.stateSum v n := by
  have hη' : (η : R) ^ 4 = -(A : R) ^ 2 := by
    have := congrArg Units.val hη
    simpa using this
  have h : ∀ r : X.Arc → Fin (n + 1), (∏ c, X.weight v r c) *
      ∏ d : X.Arc, ((v ^ (X.turns d.1 * (2 * ((r d : ℕ) : ℤ) - n)) : Rˣ) : R) =
      ((A ^ (-X.toPD.writhe X.orientation * (n ^ 2 + 2 * n : ℤ)) *
        (-1) ^ (n * ∑ d : X.Arc, X.turns d.1) : Rˣ) : R) *
        (((η ^ ∑ d, quarterTurns X d * counts X r d : Rˣ) : R) *
          ∏ c, X.toPD.localWeight η A φ n (counts X r) c) := fun r => by
    have hτ : ∑ d, quarterTurns X d * counts X r d = ∑ d, 4 * X.turns d * counts X r d +
        ∑ d, (side X.orientation (X.toPD.edge d) - side X.orientation d) * counts X r d := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun d _ => by rw [quarterTurns]; ring
    rw [prod_weight X r hv hq hη', ← Units.coe_prod, prod_arc X r hv hη, hτ, zpow_add]
    simp only [Units.val_mul]
    ring
  rw [DownwardDiagram.stateSum, sum_congr rfl fun r _ => h r, ← mul_sum,
    sum_counts X fun m => ((η ^ ∑ d, quarterTurns X d * m d : Rˣ) : R) *
      ∏ c, X.toPD.localWeight η A φ n m c, ← sum_vertexWeight_eq_sum_prod, vertexSum,
    loopWeight_eq hv hη, mul_pow, ← Units.val_pow_eq_pow_val]
  have hu : ((-1 : Rˣ) ^ (n : ℤ)) ^ X.toPD.loops =
      (-1) ^ (n * (∑ d : X.Arc, X.turns d.1 + X.toPD.loops)) *
        A ^ (X.toPD.writhe X.orientation * (n ^ 2 + 2 * n : ℤ)) *
        (A ^ (-X.toPD.writhe X.orientation * (n ^ 2 + 2 * n : ℤ)) *
          (-1) ^ (n * ∑ d : X.Arc, X.turns d.1)) := by
    rw [neg_mul, zpow_neg, mul_assoc, mul_inv_cancel_left, ← zpow_add, ← zpow_natCast, ← zpow_mul,
      show (n * (∑ d : X.Arc, X.turns d.1 + X.toPD.loops) + n * ∑ d : X.Arc, X.turns d.1 : ℤ) =
        n * X.toPD.loops + 2 * (n * ∑ d : X.Arc, X.turns d.1) by ring, zpow_add,
      neg_one_zpow_two_mul, mul_one]
  rw [hu, Units.val_mul]
  ring

/-- The corners of the Seifert circles. -/
theorem cornerTurn_seifert (D : PD) (o : D.Orientation) (d : D.Dart) :
    D.cornerTurn (D.seifertResolution o) d = 1 - 2 * side o d := by
  have h := D.out_smooth_seifert o d
  by_cases hc : D.isOver d = D.seifertResolution o d.1
  · rw [smooth, if_pos hc] at h
    rw [cornerTurn, if_pos hc, side, if_neg]
    · rfl
    · rw [show D.rot d = (d.1, d.2 + 1) from rfl, h]
      cases o.out d <;> decide
  · rw [smooth, if_neg hc] at h
    have h2 := o.out_opp (d.1, d.2 - 1)
    rw [h, Bool.not_not] at h2
    rw [cornerTurn, if_neg hc, side, if_pos]
    · rfl
    · rw [← h2]
      exact congrArg o.out (Prod.ext rfl (by simp only [rot, opp]; ring))

/-- The arcs of a downward diagram make as many full turns, up to an even number, as there are
components and crossings. -/
theorem exists_sum_turns_eq : ∃ j : ℤ, ∑ d : X.Arc, X.turns d.1 + X.toPD.loops =
    X.toPD.numComponentsB + X.toPD.numCrossings + 2 * j := by
  obtain ⟨k, hk, -⟩ := exists_sum_turnWeight
    (IsStateTurning.of_isTurning _ (isTurning_quarterTurns X))
    (X.toPD.seifertResolution X.orientation) X.orientation.out_edge
    (X.toPD.out_smooth_seifert X.orientation)
  have h0 : ∑ d, (1 - 2 * side X.orientation d) = 0 := by
    have h : ∑ d, (1 - side X.orientation d) = ∑ d, side X.orientation d :=
      (sum_congr rfl fun d _ => (side_rot X.orientation d).symm).trans
        (Equiv.sum_comp X.toPD.rotPerm (side X.orientation))
    rw [sum_sub_distrib] at h
    rw [sum_sub_distrib, ← mul_sum]
    omega
  have h1 : ∑ d with X.orientation.out d = true,
      X.toPD.turnWeight (quarterTurns X) (X.toPD.seifertResolution X.orientation) d =
      4 * ∑ d : X.Arc, X.turns d.1 := by
    have h2 : ∑ d : X.Arc, ((1 - 2 * side X.orientation d.1) +
        (1 - 2 * side X.orientation (X.toPD.edge d.1))) = 0 :=
      (sum_arc X fun d => 1 - 2 * side X.orientation d).trans h0
    have h3 : 2 * ∑ d with X.orientation.out d = true,
        X.toPD.turnWeight (quarterTurns X) (X.toPD.seifertResolution X.orientation) d =
        2 * (4 * ∑ d : X.Arc, X.turns d.1) +
          ∑ d : X.Arc, ((1 - 2 * side X.orientation d.1) +
            (1 - 2 * side X.orientation (X.toPD.edge d.1))) := by
      rw [sum_subtype (p := fun d => X.orientation.out d = true)
        (univ.filter fun d => X.orientation.out d = true) (fun d => by simp)
        fun d => X.toPD.turnWeight (quarterTurns X) (X.toPD.seifertResolution X.orientation) d,
        mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [turnWeight, cornerTurn_seifert, quarterTurns]
      ring
    omega
  have h2 := X.toPD.numCircles_seifert_parity X.orientation
  have h3 := numCircles_eq X.toPD (X.toPD.seifertResolution X.orientation)
  rw [h1] at hk
  change X.toPD.numCircles (fun c => decide (X.toPD.sign X.orientation c = -1)) = _ at h3
  rw [h3] at h2
  exact ⟨(∑ d : X.Arc, X.turns d.1 + X.toPD.loops - X.toPD.numComponentsB -
    X.toPD.numCrossings) / 2, by omega⟩

/-- The writhe has the parity of the number of crossings. -/
theorem exists_writhe_eq (D : PD) (o : D.Orientation) :
    ∃ j : ℤ, D.writhe o = D.numCrossings + 2 * j := by
  refine ⟨∑ c, if D.sign o c = 1 then 0 else -1, ?_⟩
  have h : ∀ c, D.sign o c = 1 + 2 * if D.sign o c = 1 then 0 else -1 := fun c => by
    rcases D.sign_eq_one_or o c with h | h <;> simp [h]
  rw [writhe, sum_congr rfl fun c _ => h c, sum_add_distrib, ← mul_sum]
  simp

/-- **The coloured vertex sum is the state sum** at the square root `A⁻²` of `q = A⁻⁴`, for every
turning of the code, up to the factor `(-1)ⁿ A ^ (n² + 2 n)` of the framing for each full twist and
a sign `(-1)ⁿ` for each component. -/
theorem vertexSum_eq_stateSum (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {τ : X.toPD.Dart → ℤ}
    (hτ : IsTurning X.toPD.rotPerm X.toPD.edgePerm (fun _ => -1) τ) (n : ℕ) :
    X.toPD.vertexSum η A φ τ n =
      (((-1) ^ (n * X.toPD.numComponentsB) *
        ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ X.toPD.writhe X.orientation : Rˣ) : R) *
        X.stateSum (A ^ (-2 : ℤ)) n := by
  have hq : φ PowerSeries.X = ((A ^ (-2 : ℤ) : Rˣ) : R) ^ 2 := by
    rw [hφ, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    rfl
  rw [← multiBracketAt_chebyshevS_eq_vertexSum _ hη hφ hτ,
    multiBracketAt_chebyshevS_eq_vertexSum _ hη hφ (isTurning_quarterTurns X),
    vertexSum_quarterTurns X rfl hq hη]
  obtain ⟨j, hj⟩ := exists_sum_turns_eq X
  obtain ⟨k, hk⟩ := exists_writhe_eq X.toPD X.orientation
  congr 2
  rw [hj, mul_zpow, ← mul_assoc]
  congr 1
  · rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, hk]
    push_cast
    rw [show (n * (X.toPD.numComponentsB + X.toPD.numCrossings + 2 * j) : ℤ) =
      n * X.toPD.numComponentsB + n * (X.toPD.numCrossings + 2 * k) + 2 * (n * (j - k)) by ring,
      zpow_add, neg_one_zpow_two_mul, mul_one]
  · rw [← zpow_natCast, ← zpow_mul]
    push_cast
    rw [mul_comm]

/-- **Every coloured vertex sum is a state sum**: every oriented code with a turning is the code of
a downward diagram. -/
theorem exists_vertexSum_eq (D : PD) (o : D.Orientation) (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {τ : D.Dart → ℤ}
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) :
    ∃ turns h₁ h₂, ∀ n, D.vertexSum η A φ τ n =
      (((-1) ^ (n * D.numComponentsB) * ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ D.writhe o : Rˣ) : R) *
        DownwardDiagram.stateSum ⟨D, o, turns, h₁, h₂⟩ (A ^ (-2 : ℤ)) n :=
  let ⟨turns, h₁, h₂, _⟩ := exists_strandTurn_eq D o hτ
  ⟨turns, h₁, h₂, vertexSum_eq_stateSum ⟨D, o, turns, h₁, h₂⟩ hη hφ hτ⟩

end Published3.Links.DownwardStateSum
