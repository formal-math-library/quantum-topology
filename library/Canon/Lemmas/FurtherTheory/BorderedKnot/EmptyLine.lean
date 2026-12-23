/-
Type DA bimodules whose outgoing line has no points.
-/
import Canon.BorderedKnot.Minimum
import Canon.Lemmas.BorderedKnot.ShortInputs
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bimodules onto the line without points

The algebra of the line without points is the field with two elements.  So a finite-dimensional
graded differential module over the algebra of another line is a type DA bimodule onto that line.
It is graded by a one-manifold if its Alexander grading is a sum of gradings by the arcs.

## Main results

* `FurtherTheory.EmptyLine.isDABimodule_of_coeff`: the laws of a type DA bimodule.
* `FurtherTheory.EmptyLine.isGradedBy_iff_arcs`: the grading as a sum of gradings by the arcs.
* `FurtherTheory.EmptyLine.isDABimodule_constant`: the value at `v = 0` of a differential module
  that is free of finite rank over `F[v]`.
-/

namespace FurtherTheory.EmptyLine

open BorderedKnot SliceAlgebra Polynomial

variable {m k : ℕ} {S : Finset ℕ}

/-! ### The algebra without points -/

/-- The line without points has one state. -/
theorem state_eq (x y : IdemState 0 0) : x = y :=
  Subtype.ext ((Finset.card_eq_zero.1 x.card).trans (Finset.card_eq_zero.1 y.card).symm)

/-- The only pure element without points is an idempotent. -/
theorem eq_idem (p : PureElement 0 0 ∅) (x : IdemState 0 0) : p = PureElement.idem x :=
  PureElement.ext (state_eq _ _) (state_eq _ _) (funext fun t => p.support t (by omega))
    (Finset.subset_empty.1 (by simpa using p.gens_subset))

/-- The unit without points is the idempotent of the only state. -/
theorem one_eq (x : IdemState 0 0) :
    (1 : SliceAlgebra 0 0 ∅) = basisElem (PureElement.idem x) := by
  rw [one_def]
  exact Finset.sum_eq_single x (fun y _ h => absurd (state_eq _ _) h)
    fun h => absurd (Finset.mem_univ x) h

/-- Multiples of the unit multiply as their coefficients. -/
theorem smul_one_mul_smul_one (c d : ZMod 2) :
    (c • (1 : SliceAlgebra 0 0 ∅)) * (d • 1) = (c * d) • 1 := by
  simp only [mul_def, map_smul, LinearMap.smul_apply, one_mul', smul_smul, mul_comm]

/-- Multiples of the unit are cycles. -/
theorem differential_smul_one (c : ZMod 2) :
    differential (c • (1 : SliceAlgebra 0 0 ∅)) = 0 := by
  rw [map_smul, one_eq ⟨∅, by decide⟩, differential_idem, smul_zero]

/-- The linear extension of a multiple of the unit. -/
theorem extend_smul_one (f : PureElement m k S → ZMod 2) (u : SliceAlgebra m k S) :
    extend (fun a => f a • (1 : SliceAlgebra 0 0 ∅)) u = extend f u • 1 := by
  refine LinearMap.congr_fun (g := (extend f).smulRight 1) (ext_basisElem fun p => ?_) u
  rw [extend_basisElem, LinearMap.smulRight_apply, extend_basisElem]

/-! ### The laws of a type DA bimodule -/

/-- **A finite-dimensional graded differential module is a type DA bimodule onto the line without
points.**  The coefficients of its differential are `d x y`, those of its action `μ x a y`. -/
theorem isDABimodule_of_coeff {X : DAOperations 0 0 ∅ m k S} {d : X.Gen → X.Gen → ZMod 2}
    {μ : X.Gen → PureElement m k S → X.Gen → ZMod 2}
    (op_nil : ∀ x y, X.op x [] y = d x y • 1) (op_single : ∀ x a y, X.op x [a] y = μ x a y • 1)
    (op_long : ∀ x as y, 2 ≤ as.length → X.op x as y = 0)
    (hd : ∀ x y, d x y ≠ 0 → X.right x = X.right y ∧ X.maslov y = X.maslov x - 1 ∧
      X.alexander y = X.alexander x)
    (hμ : ∀ x a y, μ x a y ≠ 0 → (a.left = X.right x ∧ a.right = X.right y) ∧
      X.maslov y = X.maslov x + a.maslov ∧ X.alexander y = X.alexander x + a.alexander)
    (unit_self : ∀ x, μ x (PureElement.idem (X.right x)) x = 1)
    (unit_other : ∀ x y, x ≠ y → μ x (PureElement.idem (X.right x)) y = 0)
    (d_sq : ∀ x y, ∑ z, d x z * d z y = 0)
    (leibniz : ∀ x a y, ∑ z, d x z * μ z a y +
      extend (fun b => μ x b y) (differential (basisElem a)) = ∑ z, μ x a z * d z y)
    (assoc : ∀ x a b y, ∑ z, μ x a z * μ z b y =
      extend (fun u => μ x u y) (basisElem a * basisElem b)) :
    X.IsDABimodule where
  outgoing _ _ _ _ _ := ⟨state_eq _ _, state_eq _ _⟩
  incoming x as y h := by
    match as, h with
    | [], h => exact (hd x y fun e => h (by rw [op_nil, e, zero_smul])).1
    | [a], h => exact (hμ x a y fun e => h (by rw [op_single, e, zero_smul])).1
    | _ :: _ :: _, h => exact absurd (op_long _ _ _ (by simp)) h
  unit_self x := by rw [op_single, unit_self, one_smul, one_eq]
  unit_other x y h := by rw [op_single, unit_other x y h, zero_smul]
  unit_among x as y h _ := op_long x as y h
  maslov_op x as y b h := by
    rw [eq_idem b ⟨∅, by decide⟩, (PureElement.idem_gradings _).1]
    match as, h with
    | [], h =>
      have := (hd x y fun e => h (by rw [op_nil, e, zero_smul]; rfl)).2.1
      simp [this]
    | [a], h =>
      have := (hμ x a y fun e => h (by rw [op_single, e, zero_smul]; rfl)).2.1
      simp [this]
    | _ :: _ :: _, h => exact absurd (by rw [op_long _ _ _ (by simp)]; rfl) h
  alexander_op x as y b h := by
    rw [eq_idem b ⟨∅, by decide⟩, (PureElement.idem_gradings _).2.1]
    match as, h with
    | [], h =>
      have := (hd x y fun e => h (by rw [op_nil, e, zero_smul]; rfl)).2.2
      simp [this]
    | [a], h =>
      have := (hμ x a y fun e => h (by rw [op_single, e, zero_smul]; rfl)).2.2
      simp [this]
    | _ :: _ :: _, h => exact absurd (by rw [op_long _ _ _ (by simp)]; rfl) h
  structure_eq x as y := by
    match as with
    | [] =>
      simp only [DAOperations.relation_nil, op_nil, differential_smul_one, smul_one_mul_smul_one,
        zero_add, ← Finset.sum_smul, d_sq, zero_smul]
    | [a] =>
      simp only [DAOperations.relation_single, op_nil, op_single, differential_smul_one,
        smul_one_mul_smul_one, extend_smul_one, zero_add, ← Finset.sum_smul, ← add_smul,
        ← leibniz x a y]
      rw [show ∀ c e : ZMod 2, e + (c + (c + e)) = 0 by decide, zero_smul]
    | [a, b] =>
      have h0 : ∀ u : SliceAlgebra m k S,
          extend (fun _ : PureElement m k S => (0 : SliceAlgebra 0 0 ∅)) u = 0 :=
        fun u => LinearMap.congr_fun (g := 0) (ext_basisElem fun p => extend_basisElem _ p) u
      simp only [DAOperations.relation_pair, op_long _ [_, _] _ le_rfl, h0, map_zero, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add, op_single, smul_one_mul_smul_one,
        extend_smul_one, ← Finset.sum_smul, ← add_smul, assoc x a b y]
      rw [show ∀ c : ZMod 2, c + c = 0 by decide, zero_smul]
    | a :: b :: c :: as =>
      exact X.relation_eq_zero_of_long 2 op_long _ _ _ (by simp) (by simp)

/-! ### The arcs of a one-manifold -/

/-- The boundary points are the incoming ones. -/
theorem mem_boundaryPoints {p : ℕ ⊕ ℕ} :
    p ∈ DAOperations.boundaryPoints 0 m ↔ ∃ t ∈ Finset.Icc 1 m, Sum.inr t = p := by
  simp [DAOperations.boundaryPoints]

/-- The two ends of an arc, one of which is upward. -/
theorem exists_ends {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : DAOperations.IsOrientedMatching 0 ∅ m S W) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 m) :
    ∃ s ∈ Finset.Icc 1 m, W (Sum.inr t) = Sum.inr s ∧ W (Sum.inr s) = Sum.inr t ∧
      (t ∈ S ↔ s ∉ S) := by
  obtain ⟨hq, h2, -, h⟩ := hW (Sum.inr t) (mem_boundaryPoints.2 ⟨t, ht, rfl⟩)
  obtain ⟨s, hs, h1⟩ := mem_boundaryPoints.1 hq
  rw [← h1] at h h2
  simp [DAOperations.IsUpward] at h
  exact ⟨s, hs, h1.symm, h2, by tauto⟩

/-- A sum over the ends of all arcs is twice the sum over their upward ends. -/
theorem sum_boundaryPoints {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : DAOperations.IsOrientedMatching 0 ∅ m S W)
    {f : ℕ ⊕ ℕ → ℚ} (hf : ∀ p ∈ DAOperations.boundaryPoints 0 m, f (W p) = f p) :
    ∑ p ∈ DAOperations.boundaryPoints 0 m, f p =
      2 * ∑ j ∈ S ∩ Finset.Icc 1 m, f (Sum.inr j) := by
  let e : ℕ → ℕ := fun t => (W (Sum.inr t)).elim id id
  have he : ∀ t ∈ Finset.Icc 1 m, e t ∈ Finset.Icc 1 m ∧ W (Sum.inr t) = Sum.inr (e t) ∧
      e (e t) = t ∧ (t ∈ S ↔ e t ∉ S) := fun t ht => by
    obtain ⟨s, hs, h1, h2, h3⟩ := exists_ends hW ht
    simp [e, h1, h2, hs, h3]
  have hB : DAOperations.boundaryPoints 0 m = (Finset.Icc 1 m).map ⟨Sum.inr, Sum.inr_injective⟩ :=
    Finset.ext fun p => by simp [mem_boundaryPoints]
  rw [hB, Finset.sum_map, ← Finset.sum_filter_add_sum_filter_not _ (· ∈ S), two_mul,
    Finset.filter_mem_eq_inter, Finset.inter_comm]
  refine congrArg _ (Finset.sum_nbij' e e ?_ ?_ ?_ ?_ ?_) <;> intro t ht <;>
    simp only [Finset.mem_filter, Finset.mem_inter] at ht ⊢
  · exact ⟨by have := (he t ht.1).2.2.2; tauto, (he t ht.1).1⟩
  · exact ⟨(he t ht.2).1, (he t ht.2).2.2.2.1 ht.1⟩
  · exact (he t ht.1).2.2.1
  · exact (he t ht.2).2.2.1
  · have := hf (Sum.inr t) (mem_boundaryPoints.2 ⟨t, ht.1, rfl⟩)
    rw [(he t ht.1).2.1] at this
    exact this.symm

/-- **A type DA bimodule onto the line without points is graded by a one-manifold if its Alexander
grading is the sum of gradings by the arcs.** -/
theorem isGradedBy_iff_arcs {X : DAOperations 0 0 ∅ m k S} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hX : X.IsDABimodule) :
    X.IsGradedBy W ↔ DAOperations.IsOrientedMatching 0 ∅ m S W ∧ ∃ gr : X.Gen → ℕ → ℚ,
      (∀ x, ∑ j ∈ S ∩ Finset.Icc 1 m, gr x j = X.alexander x) ∧
      ∀ x as y, X.op x as y ≠ 0 → ∀ j ∈ S ∩ Finset.Icc 1 m, ∀ i, W (Sum.inr j) = Sum.inr i →
        gr y j =
          gr x j + ((DAOperations.inputWeight as i : ℚ) - DAOperations.inputWeight as j) / 2 := by
  have hne : ∀ x as y, X.op x as y ≠ 0 → ∃ b, coeff (X.op x as y) b ≠ 0 := fun x as y h => by
    by_contra hn
    exact h (Finsupp.ext (f := (X.op x as y : PureElement 0 0 ∅ →₀ ZMod 2)) (g := 0)
      fun b => not_not.1 (not_exists.1 hn b))
  constructor
  · rintro ⟨hW, -, gr, h1, h2, h3⟩
    refine ⟨hW, fun x j => gr x (Sum.inr j), fun x => ?_, fun x as y h j hj i hi => ?_⟩
    · rw [h2 x, sum_boundaryPoints hW (h1 x)]
      ring
    · obtain ⟨b, hb⟩ := hne x as y h
      obtain ⟨hjS, hjI⟩ := Finset.mem_inter.1 hj
      obtain ⟨s, -, hs, -, hsS⟩ := exists_ends hW hjI
      obtain rfl : s = i := Sum.inr_injective (hs.symm.trans hi)
      have := h3 x as y b hb (Sum.inr j) (mem_boundaryPoints.2 ⟨j, hjI, rfl⟩)
      simp [hi, hjS, hsS.1 hjS] at this
      linarith
  · rintro ⟨hW, gr, h1, h2⟩
    classical
    let up : ℕ ⊕ ℕ → ℕ := Sum.elim id fun t => if t ∈ S then t else (W (Sum.inr t)).elim id id
    have hup : ∀ t ∈ Finset.Icc 1 m, ∀ s, W (Sum.inr t) = Sum.inr s →
        up (Sum.inr t) = if t ∈ S then t else s := fun t _ s hs => by simp [up, hs]
    have hc : ∀ x, ∀ p ∈ DAOperations.boundaryPoints 0 m, gr x (up (W p)) = gr x (up p) := by
      intro x p hp
      obtain ⟨t, ht, rfl⟩ := mem_boundaryPoints.1 hp
      obtain ⟨s, hs, hts, hst, h⟩ := exists_ends hW ht
      rw [hts, hup t ht s hts, hup s hs t hst]
      by_cases hS : t ∈ S <;> simp_all
    refine ⟨hW, hX.maslov_op, fun x p => gr x (up p), hc, fun x => ?_, fun x as y b hb p hp => ?_⟩
    · rw [sum_boundaryPoints hW (hc x), ← h1 x, mul_div_cancel_left₀ _ two_ne_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hjS, hjI⟩ := Finset.mem_inter.1 hj
      obtain ⟨s, -, hs, -⟩ := exists_ends hW hjI
      change gr x j = gr x (up (Sum.inr j))
      rw [hup j hjI s hs, if_pos hjS]
    · obtain ⟨t, ht, rfl⟩ := mem_boundaryPoints.1 hp
      obtain ⟨s, hs, hts, hst, h⟩ := exists_ends hW ht
      have h0 : X.op x as y ≠ 0 := fun e => hb (by rw [e]; rfl)
      change gr x (up (Sum.inr t)) + _ = gr y (up (Sum.inr t)) + _
      rw [hup t ht s hts]
      by_cases hS : t ∈ S
      · have := h2 x as y h0 t (Finset.mem_inter.2 ⟨hS, ht⟩) s hts
        simp [hts, hS, h.1 hS]
        linarith
      · have hsS : s ∈ S := by tauto
        have := h2 x as y h0 s (Finset.mem_inter.2 ⟨hsS, hs⟩) t hst
        simp [hts, hS, hsS]
        linarith

/-! ### The interval that joins two points -/

/-- The boundary points of a piece of a diagram that lies below a line of two points. -/
theorem boundaryPoints_eq : DAOperations.boundaryPoints 0 2 = {Sum.inr 1, Sum.inr 2} := by
  decide

/-- The interval of a minimum that joins two points can be oriented if exactly one of them is
upward. -/
@[simp]
theorem isOrientedMatching_minimumArcs_iff :
    DAOperations.IsOrientedMatching 0 ∅ 2 S (minimumArcs 1) ↔ (1 ∈ S ↔ 2 ∉ S) := by
  simp [DAOperations.IsOrientedMatching, boundaryPoints_eq, DAOperations.IsUpward, minimumArcs]
  tauto

/-- The Alexander grading of an element without weight at the upward right point of two. -/
@[simp]
theorem alexander_eq_of_right {a : PureElement 2 k {2}} (h : a.totalWeight 2 = 0) :
    a.alexander = (a.totalWeight 1 : ℚ) / 2 := by
  simp [PureElement.alexander, h, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]

/-- The Alexander grading of an element without weight at the upward left point of two. -/
@[simp]
theorem alexander_eq_of_left {a : PureElement 2 k {1}} (h : a.totalWeight 1 = 0) :
    a.alexander = (a.totalWeight 2 : ℚ) / 2 := by
  simp [PureElement.alexander, h, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]

/-! ### Modules over polynomials at the value zero -/

variable {G : Type*}

/-- The constant terms of a composite of two maps of free modules over polynomials. -/
theorem sum_coeff_zero_mul [Fintype G] {R : Type*} [CommSemiring R] (f : G →₀ R[X])
    (g : G → G →₀ R[X]) (y : G) :
    ∑ z, (f z).coeff 0 * (g z y).coeff 0 = ((f.sum fun z r => r • g z) y).coeff 0 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply, finsetSum_coeff]
  exact Finset.sum_congr rfl fun z _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_coeff_zero]

/-- The constant terms of an element acting on a vector are linear in the element. -/
theorem extend_coeff_zero (f : PureElement m k S → G →₀ (ZMod 2)[X]) (y : G)
    (u : SliceAlgebra m k S) : extend (fun b => (f b y).coeff 0) u = (extend f u y).coeff 0 := by
  induction u using induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, hu, hv, map_add, Finsupp.add_apply, coeff_add]
  | single p r =>
    rw [map_smul, map_smul, extend_basisElem, extend_basisElem, Finsupp.smul_apply, coeff_smul]

/-- **At `v = 0` a graded differential module over `F[v]`, free of finite rank, is a type DA
bimodule onto the line without points.** -/
theorem isDABimodule_constant {G : Type} [inst : Fintype G] {state : G → IdemState m k}
    {maslov : G → ℤ} {alexander : G → ℚ} {d : G → G →₀ (ZMod 2)[X]}
    {μ : G → PureElement m k S → G →₀ (ZMod 2)[X]}
    (idempotents : ∀ x a y, μ x a y ≠ 0 → a.left = state x ∧ a.right = state y)
    (diff_idempotents : ∀ x y, d x y ≠ 0 → state x = state y)
    (unit : ∀ x, μ x (PureElement.idem (state x)) = Finsupp.single x 1)
    (assoc : ∀ x a b, ((μ x a).sum fun y r => r • μ y b) =
      extend (μ x) (basisElem a * basisElem b))
    (diff_sq : ∀ x, ((d x).sum fun y r => r • d y) = 0)
    (leibniz : ∀ x a, ((d x).sum fun y r => r • μ y a) +
      extend (μ x) (differential (basisElem a)) = (μ x a).sum fun y r => r • d y)
    (graded : ∀ x a y n, (μ x a y).coeff n ≠ 0 → maslov y = maslov x + a.maslov ∧
      alexander y + (n : ℚ) / 2 = alexander x + a.alexander)
    (diff_graded : ∀ x y n, (d x y).coeff n ≠ 0 → maslov y = maslov x - 1 ∧
      alexander y + (n : ℚ) / 2 = alexander x) :
    DAOperations.IsDABimodule (m₂ := 0) (k₂ := 0) (S₂ := ∅)
      { Gen := G
        fintype := inst
        left := fun _ => ⟨∅, by decide⟩
        right := state
        maslov := maslov
        alexander := alexander
        op := fun x as y =>
          match as with
          | [] => (d x y).coeff 0 • 1
          | [a] => (μ x a y).coeff 0 • 1
          | _ :: _ :: _ => 0 } := by
  refine isDABimodule_of_coeff (fun _ _ => rfl) (fun _ _ _ => rfl) (fun x as y h => ?_)
    (fun x y h => ?_) (fun x a y h => ?_) (fun x => ?_) (fun x y h => ?_) (fun x y => ?_)
    (fun x a y => ?_) fun x a b y => ?_
  · match as, h with
    | _ :: _ :: _, _ => rfl
  · obtain ⟨hM, hA⟩ := diff_graded _ _ _ h
    exact ⟨diff_idempotents _ _ fun e => h (by rw [e, coeff_zero]), hM, by simpa using hA⟩
  · obtain ⟨hM, hA⟩ := graded _ _ _ _ h
    exact ⟨idempotents _ _ _ fun e => h (by rw [e, coeff_zero]), hM, by simpa using hA⟩
  · rw [unit, Finsupp.single_eq_same, coeff_one_zero]
  · rw [unit, Finsupp.single_eq_of_ne h.symm, coeff_zero]
  · rw [sum_coeff_zero_mul, diff_sq, Finsupp.zero_apply, coeff_zero]
  · rw [sum_coeff_zero_mul _ (μ · a), sum_coeff_zero_mul, extend_coeff_zero, ← leibniz x a,
      Finsupp.add_apply, coeff_add]
  · rw [sum_coeff_zero_mul _ (μ · b), extend_coeff_zero, assoc]

end FurtherTheory.EmptyLine
