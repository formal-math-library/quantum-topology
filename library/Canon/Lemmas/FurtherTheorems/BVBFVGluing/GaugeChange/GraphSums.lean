/-
Sums over the joinings of a collapsing graph, with an edge struck out.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.EdgeSigns
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.Lemmas.StatementNotions.BVBFV.SmoothHiddenFaces

/-!
# Collapsing graphs with an edge struck out

The face where one graph collapses is a sum over the ways of joining fields of the vertices.  If an
edge is struck out of each joining, the sum is one over the graphs with an edge less and two more
external fields, at the ends of that edge.

## Main definitions

* `FurtherTheorems.BVBFVGluing.graphSum`: the sum over the joinings of a graph.

## Main results

* `FurtherTheorems.BVBFVGluing.collapsedGraphTotal_eq`: the face of a graph as such a sum.
* `FurtherTheorems.BVBFVGluing.graphSum_strike`: **an edge struck out.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {k N : ℕ} {τ : Fin k → V.Monomial}
  {Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)} {a b : BulkInsertion V G τ}
  {x : Fin N → BulkInsertion V G τ}

/-- The joinings of the graph with the edges `E` and with the external fields `w` at the vertices
`place`. -/
def IsPlaced (w : Fin N → ι ⊕ ι) (place : Fin N → Fin k) (E : Fin k → Fin k → ℕ)
    (q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) × (Fin N → BulkInsertion V G τ)) :
    Prop :=
  IsLabelled w q ∧ (∀ c, insertionVertex (q.2 c) = place c) ∧ edgeMatrix q.1 = E

variable (V G) in
open Classical in
/-- The sum over the joinings of a graph of a function of their monomials and edges. -/
def graphSum (w : Fin N → ι ⊕ ι) (place : Fin N → Fin k) (E : Fin k → Fin k → ℕ)
    (F : (Fin k → V.Monomial) → List (Fin k × Fin k) → ℝ) : ℝ :=
  ∑ τ : Fin k → V.Monomial,
    ∑ q ∈ Finset.univ.filter (fun q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
      (Fin N → BulkInsertion V G τ) => IsPlaced w place E q),
      ((joiningSign q.1 q.2 : ℤ) : ℝ) * F τ (joinEdges τ q.1)

open Classical in
/-- The face of a graph as a sum over its joinings. -/
theorem collapsedGraphTotal_eq [Fintype ι] [DecidableEq ι] {j q : ℕ}
    (E : Fin (j + 2) → Fin (j + 2) → ℕ) (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 2))
    {p : P.M} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    {F : (Fin (j + 2) → V.Monomial) → List (Fin (j + 2) × Fin (j + 2)) → ℝ}
    (hF : ∀ τ Q, IsJoining V G τ [] Q → hiddenFaceIntegral V G τ Q p v = F τ (joinEdges τ Q)) :
    collapsedGraphTotal V G j E w place p v = graphSum V G w.get place E F := by
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hQ : IsJoining V G τ [] Q ∧ ∀ u u', edgeMatrix Q u u' = E u u'
  · rw [if_pos hQ]
    refine Eq.trans ?_ ((sum_labels (fun h => Q h = none)
      (fun h : BulkInsertion V G τ => (h.field, insertionVertex h)) (fun c => (w.get c, place c))
      fun key => ((sortingSign (actionOrder V G τ [] (collapsedRank V G τ [] Q key)) : ℤ) : ℝ) *
        F τ (joinEdges τ Q)).trans (Finset.sum_congr rfl fun x _ => ?_))
    · refine Finset.sum_congr rfl fun σ _ => if_congr (and_congr_right fun _ => ?_)
        (by rw [hF τ Q hQ.1]) rfl
      simp only [Prod.mk.injEq, forall_and]
      rfl
    · refine if_congr ?_ rfl rfl
      simp only [Prod.mk.injEq, forall_and]
      exact ⟨fun h => ⟨⟨hQ.1, h.1, h.2.1⟩, h.2.2, funext fun u => funext (hQ.2 u)⟩,
        fun h => ⟨h.1.2.1, h.1.2.2, h.2.1⟩⟩
  · rw [if_neg hQ]
    exact (Finset.sum_eq_zero fun x _ => if_neg fun h =>
      hQ ⟨h.1.1, fun u u' => congrFun (congrFun h.2.2 u) u'⟩).symm

/-- The edges of a graph without one of them. -/
theorem edgeMatrix_cutPair (hQ : IsJoining V G τ [] Q) (hab : Q a = some b) (ha : a.field.isLeft)
    (u u' : Fin k) :
    edgeMatrix Q u u' = edgeMatrix (cutPair Q a b) u u' +
      if u = insertionVertex a ∧ u' = insertionVertex b then 1 else 0 := by
  classical
  have hb : b.field.isLeft = false := by
    rcases (hQ a b hab).2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · rw [h2]; rfl
    · rw [h1] at ha; cases ha
  have hne : a ≠ b := fun h => by rw [h, hb] at ha; cases ha
  by_cases h : u = insertionVertex a ∧ u' = insertionVertex b
  · rw [if_pos h]
    have : (Finset.univ.filter fun h => collapseVertex V G h = u ∧ h.field.isLeft ∧
        (Q h).map (collapseVertex V G) = some u') =
        insert a (Finset.univ.filter fun h => collapseVertex V G h = u ∧ h.field.isLeft ∧
          (cutPair Q a b h).map (collapseVertex V G) = some u') := by
      ext g
      by_cases hga : g = a
      · subst hga
        have : collapseVertex V G g = u ∧ collapseVertex V G b = u' := ⟨h.1.symm, h.2.symm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or,
          iff_true, hab, Option.map_some, Option.some.injEq]
        exact ⟨this.1, ha, this.2⟩
      by_cases hgb : g = b
      · subst hgb
        simp [hb, hga]
      simp [cutPair_of_ne hga hgb, hga]
    rw [edgeMatrix, this, Finset.card_insert_of_notMem (by simp [cutPair_left])]
  · rw [if_neg h, add_zero]
    refine congrArg Finset.card (Finset.filter_congr fun g _ => ?_)
    by_cases hga : g = a
    · subst hga
      have : ¬(collapseVertex V G g = u ∧ collapseVertex V G b = u') := fun h' =>
        h ⟨h'.1.symm, h'.2.symm⟩
      simp only [hab, cutPair_left, ha, Option.map_some, Option.some.injEq, Option.map_none,
        reduceCtorEq, and_false, iff_false, true_and]
      exact this
    by_cases hgb : g = b
    · subst hgb
      simp [hb]
    rw [cutPair_of_ne hga hgb]

/-- The ends of an edge struck out become two external fields at its vertices. -/
theorem IsPlaced.cut {w : Fin N → ι ⊕ ι} {place : Fin N → Fin k} {E : Fin k → Fin k → ℕ} {i : ι}
    (hq : IsPlaced w place E (Q, x)) (hab : Q a = some b) (ha : a.field = Sum.inl i) :
    (insertionVertex a ≠ insertionVertex b ∧ 1 ≤ E (insertionVertex a) (insertionVertex b)) ∧
      IsPlaced (Fin.append w ![Sum.inl i, Sum.inr i])
        (Fin.append place ![insertionVertex a, insertionVertex b])
        (fun u u' => E u u' - if u = insertionVertex a ∧ u' = insertionVertex b then 1 else 0)
        (cutPair Q a b, Fin.append x ![a, b]) := by
  obtain ⟨hl, hp, rfl⟩ := hq
  have hleft : a.field.isLeft := by rw [ha]; rfl
  have hE := edgeMatrix_cutPair hl.1 hab hleft
  refine ⟨⟨(hl.cut hab ha).2, ?_⟩, (hl.cut hab ha).1, fun c => ?_, ?_⟩
  · rw [hE, if_pos ⟨rfl, rfl⟩]
    exact Nat.le_add_left 1 _
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa only [Fin.append_left] using hp c
    · simp only [Fin.append_right]
      fin_cases c <;> rfl
  · funext u u'
    rw [hE u u', Nat.add_sub_cancel]

/-- Two external fields at different vertices are joined to an edge. -/
theorem IsPlaced.join {w : Fin N → ι ⊕ ι} {place : Fin N → Fin k} {E : Fin k → Fin k → ℕ} {i : ι}
    {u u' : Fin k} (hq : IsPlaced (Fin.append w ![Sum.inl i, Sum.inr i])
      (Fin.append place ![u, u']) (fun v v' => E v v' - if v = u ∧ v' = u' then 1 else 0)
      (Q, Fin.append x ![a, b])) (hne : u ≠ u') (hE : 1 ≤ E u u') :
    IsPlaced w place E (joinPair Q a b, x) ∧ joinPair Q a b a = some b ∧ a.field = Sum.inl i ∧
      Q a = none ∧ Q b = none ∧ insertionVertex a = u ∧ insertionVertex b = u' := by
  obtain ⟨hl, hp, hQ⟩ := hq
  have hend : ∀ c, insertionVertex (![a, b] c) = ![u, u'] c := fun c => by
    simpa only [Fin.append_right] using hp (Fin.natAdd N c)
  have ha : insertionVertex a = u := hend 0
  have hb : insertionVertex b = u' := hend 1
  have hj := hl.join (by rwa [ha, hb])
  have hleft : a.field.isLeft := by rw [hj.2.2.1]; rfl
  refine ⟨⟨hj.1, fun c => ?_, ?_⟩, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2, ha, hb⟩
  · simpa only [Fin.append_left] using hp (Fin.castAdd 2 c)
  · funext v v'
    rw [edgeMatrix_cutPair hj.1.1 hj.2.1 hleft, cutPair_joinPair hj.2.2.2.1 hj.2.2.2.2, ha, hb]
    have h := congrFun (congrFun hQ v) v'
    simp only at h
    rw [h]
    by_cases hv : v = u ∧ v' = u'
    · rw [if_pos hv, hv.1, hv.2]
      omega
    · rw [if_neg hv]
      omega

open Classical in
/-- **An edge struck out** of a graph gives the graphs with an edge less and two more external
fields at its ends. -/
theorem graphSum_strike [Fintype ι] (w : Fin N → ι ⊕ ι) (place : Fin N → Fin k)
    (E : Fin k → Fin k → ℕ) {D : (Fin k → V.Monomial) → ℕ}
    (hD : ∀ τ, D τ = ∑ v, V.coeffDegree (τ v))
    (F : (Fin k → V.Monomial) → List (Fin k × Fin k) → ℝ) :
    graphSum V G w place E (fun τ es => ∑ s : Fin es.length,
        (-1) ^ (n * (D τ + s)) * F τ (es.eraseIdx s)) =
      (-1) ^ n * ∑ z : ι × Fin k × Fin k, if z.2.1 ≠ z.2.2 ∧ 1 ≤ E z.2.1 z.2.2 then
        graphSum V G (Fin.append w ![Sum.inl z.1, Sum.inr z.1]) (Fin.append place ![z.2.1, z.2.2])
          (fun u u' => E u u' - if u = z.2.1 ∧ u' = z.2.2 then 1 else 0) F else 0 := by
  simp only [graphSum]
  have hite : ∀ z : ι × Fin k × Fin k, (if z.2.1 ≠ z.2.2 ∧ 1 ≤ E z.2.1 z.2.2 then
      ∑ τ : Fin k → V.Monomial, ∑ q ∈ Finset.univ.filter
        (fun q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
            (Fin (N + 2) → BulkInsertion V G τ) =>
          IsPlaced (Fin.append w ![Sum.inl z.1, Sum.inr z.1]) (Fin.append place ![z.2.1, z.2.2])
            (fun u u' => E u u' - if u = z.2.1 ∧ u' = z.2.2 then 1 else 0) q),
        ((joiningSign q.1 q.2 : ℤ) : ℝ) * F τ (joinEdges τ q.1) else 0) =
      ∑ τ : Fin k → V.Monomial, ∑ q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
        (Fin (N + 2) → BulkInsertion V G τ), if (z.2.1 ≠ z.2.2 ∧ 1 ≤ E z.2.1 z.2.2) ∧
          IsPlaced (Fin.append w ![Sum.inl z.1, Sum.inr z.1]) (Fin.append place ![z.2.1, z.2.2])
            (fun u u' => E u u' - if u = z.2.1 ∧ u' = z.2.2 then 1 else 0) q then
        ((joiningSign q.1 q.2 : ℤ) : ℝ) * F τ (joinEdges τ q.1) else 0 := fun z => by
    split_ifs with hz
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ => if_congr (and_iff_right hz).symm rfl rfl
    · simp [hz]
  rw [Finset.sum_congr rfl fun z _ => hite z, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hvert : ∀ q ∈ Finset.univ.filter (fun q :
      (BulkInsertion V G τ → Option (BulkInsertion V G τ)) × (Fin N → BulkInsertion V G τ) =>
        IsPlaced w place E q),
      ((joiningSign q.1 q.2 : ℤ) : ℝ) * ∑ s : Fin (joinEdges τ q.1).length,
        (-1) ^ (n * (D τ + s)) * F τ ((joinEdges τ q.1).eraseIdx s) =
      ∑ ab : BulkInsertion V G τ × BulkInsertion V G τ,
        if q.1 ab.1 = some ab.2 ∧ ab.1.field.isLeft then
          (-1) ^ n * (((joiningSign (cutPair q.1 ab.1 ab.2) (Fin.append q.2 ![ab.1, ab.2]) : ℤ) : ℝ)
            * F τ (joinEdges τ (cutPair q.1 ab.1 ab.2))) else 0 := by
    rintro ⟨Q, x⟩ hq
    have hq := (Finset.mem_filter.1 hq).2
    simp only
    rw [sum_eraseIdx_joinEdges hq.1.1 fun s es => (-1) ^ (n * (D τ + s)) * F τ es, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 hab.2
      have hcast : ((n : ℤ) * ((∑ v, (V.coeffDegree (τ v) : ℤ)) + edgesBefore Q a + 1)) =
          ((n * (D τ + edgesBefore Q a) + n : ℕ) : ℤ) := by
        rw [hD]
        push_cast
        ring
      rw [joiningSign_cutPair hq.1.1 hq.1.2.1 hab.1 hab.2 (hq.1.cut hab.1 hi).1.2.1.1, hcast,
        Int.negOnePow_def, zpow_natCast]
      push_cast
      have hsq : ((-1 : ℝ) ^ (n * (D τ + edgesBefore Q a))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [pow_add]
      linear_combination (-1 : ℝ) ^ n *
        ((joiningSign (cutPair Q a b) (Fin.append x ![a, b]) : ℤ) : ℝ) *
          F τ (joinEdges τ (cutPair Q a b)) * hsq
    · exact mul_zero _
  rw [Finset.sum_congr rfl hvert]
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Fintype.sum_prod_type', ← Finset.sum_filter,
    Finset.mul_sum]
  have happ : ∀ {X : Type} (x' : Fin (N + 2) → X), Fin.append (fun c => x' (Fin.castAdd 2 c))
      ![x' (Fin.natAdd N 0), x' (Fin.natAdd N 1)] = x' := fun x' => by
    refine Eq.trans (congrArg _ (funext fun c => ?_)) Fin.append_castAdd_natAdd
    fin_cases c <;> rfl
  refine Finset.sum_nbij'
    (fun p => ((p.2.1.field.elim id id, insertionVertex p.2.1, insertionVertex p.2.2),
      (cutPair p.1.1 p.2.1 p.2.2, Fin.append p.1.2 ![p.2.1, p.2.2])))
    (fun z => ((joinPair z.2.1 (z.2.2 (Fin.natAdd N 0)) (z.2.2 (Fin.natAdd N 1)),
      fun c => z.2.2 (Fin.castAdd 2 c)), z.2.2 (Fin.natAdd N 0), z.2.2 (Fin.natAdd N 1)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨Q, x⟩, a, b⟩ hp
    obtain ⟨hq, hab, ha⟩ := Finset.mem_filter.1 hp
    obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 ha
    have h := (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2.cut hab hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only at hi ⊢
    rw [hi]
    exact h
  · rintro ⟨⟨i, u, u'⟩, Q, x'⟩ hp
    obtain ⟨hE, hq⟩ := (Finset.mem_filter.1 hp).2
    simp only at hq hE
    rw [← happ x'] at hq
    have h := hq.join hE.1 hE.2
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩, Finset.mem_univ _⟩, h.2.1, ?_⟩
    simp only
    rw [h.2.2.1]
    rfl
  · rintro ⟨⟨Q, x⟩, a, b⟩ hp
    obtain ⟨hq, hab, ha⟩ := Finset.mem_filter.1 hp
    have hq := (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2
    simp only [Fin.append_left, Fin.append_right]
    exact Prod.ext (Prod.ext (joinPair_cutPair hab (hq.1.1 a b hab).1) rfl) rfl
  · rintro ⟨⟨i, u, u'⟩, Q, x'⟩ hp
    obtain ⟨hE, hq⟩ := (Finset.mem_filter.1 hp).2
    simp only at hq hE
    rw [← happ x'] at hq
    have h := hq.join hE.1 hE.2
    refine Prod.ext (Prod.ext ?_ (Prod.ext h.2.2.2.2.2.1 h.2.2.2.2.2.2))
      (Prod.ext (cutPair_joinPair h.2.2.2.1 h.2.2.2.2.1) (happ x'))
    simp only
    rw [h.2.2.1]
    rfl
  · rintro ⟨⟨Q, x⟩, a, b⟩ hp
    rfl

variable {w : Fin N → ι ⊕ ι} {place : Fin N → Fin k} {E : Fin k → Fin k → ℕ}

/-- Only the values of lists without loops matter. -/
theorem graphSum_congr {F F' : (Fin k → V.Monomial) → List (Fin k × Fin k) → ℝ}
    (h : ∀ τ es, (∀ e ∈ es, e.1 ≠ e.2) → F τ es = F' τ es) :
    graphSum V G w place E F = graphSum V G w place E F' := by
  classical
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun q hq => ?_
  rw [h τ _ (joinEdges_loopless (Finset.mem_filter.1 hq).2.1.1)]

/-- The sum over the joinings of a graph is linear in the value. -/
theorem graphSum_add_sum {T : Type*} [Fintype T]
    (F : (Fin k → V.Monomial) → List (Fin k × Fin k) → ℝ) (a : T → ℝ)
    (F' : T → (Fin k → V.Monomial) → List (Fin k × Fin k) → ℝ) :
    graphSum V G w place E (fun τ es => F τ es + ∑ t, a t * F' t τ es) =
      graphSum V G w place E F + ∑ t, a t * graphSum V G w place E (F' t) := by
  classical
  simp only [graphSum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := T)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := T)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _)

/-- The sum over the joinings of a graph depends on the forms by the value only. -/
theorem graphSum_withForms (η : P.PairForm n)
    (χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
    (χ' : (r : G.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ) {j : ℕ}
    {place : Fin N → Fin (j + 2)} {E : Fin (j + 2) → Fin (j + 2) → ℕ}
    (F : (Fin (j + 2) → V.Monomial) → List (Fin (j + 2) × Fin (j + 2)) → ℝ) :
    graphSum V (G.withForms η χ χ') w place E F = graphSum V G w place E F := by
  classical
  refine Finset.sum_congr rfl fun τ _ => ?_
  let e : ((BulkInsertion V (G.withForms η χ χ') τ →
        Option (BulkInsertion V (G.withForms η χ χ') τ)) ×
      (Fin N → BulkInsertion V (G.withForms η χ χ') τ)) ≃
      ((BulkInsertion V G τ → Option (BulkInsertion V G τ)) × (Fin N → BulkInsertion V G τ)) :=
    ⟨fun q => q, fun q => q, fun _ => rfl, fun _ => rfl⟩
  refine Finset.sum_equiv e (fun q => ?_) fun q _ => ?_
  · rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (and_congr (and_congr
      (isJoining_withForms η χ χ' q.1) (and_congr Iff.rfl (forall_congr' fun c =>
        Eq.congr (field_withForms η χ χ' (q.2 c)) rfl))) (and_congr Iff.rfl (Eq.congr ?_ rfl)))
    funext u u'
    refine Finset.card_nbij' (fun h => h) (fun h => h) (fun h hh => ?_) (fun h hh => ?_)
      (fun _ _ => rfl) fun _ _ => rfl
    · obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hh
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1,
        (congrArg Sum.isLeft (field_withForms η χ χ' h)).symm.trans h2, h3⟩
    · obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hh
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1,
        (congrArg Sum.isLeft (field_withForms η χ χ' h)).trans h2, h3⟩
  · refine congrArg₂ (fun (s : List (ℤ × ℕ)) (es : List (Fin (j + 2) × Fin (j + 2))) =>
      ((sortingSign s : ℤ) : ℝ) * F τ es) ?_ (joinEdges_withForms η χ χ' q.1)
    exact (actionOrder_withForms η χ χ' _).trans (congrArg (actionOrder V G τ [])
      (funext fun h => collapsedRank_withForms η χ χ' q.1 _ h))

open Classical in
/-- The faces of all graphs with given edges and external fields. -/
theorem graphSum_eq_zero [Fintype ι] [DecidableEq ι] {j q : ℕ} {p : P.M}
    {v : Fin q → EuclideanSpace ℝ (Fin (n + 1))} {place : Fin N → Fin (j + 2)}
    {E : Fin (j + 2) → Fin (j + 2) → ℕ}
    {F : (Fin (j + 2) → V.Monomial) → List (Fin (j + 2) × Fin (j + 2)) → ℝ}
    (hF : ∀ τ Q, IsJoining V G τ [] Q → hiddenFaceIntegral V G τ Q p v = F τ (joinEdges τ Q))
    (h : ∀ (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 2)),
      collapsedGraphTotal V G j E w place p v = 0) :
    graphSum V G w place E F = 0 := by
  obtain ⟨l, hl, hw⟩ : ∃ (l : List (ι ⊕ ι)) (hl : l.length = N), l.get = w ∘ Fin.cast hl :=
    ⟨List.ofFn w, List.length_ofFn, funext fun c => List.get_ofFn w c⟩
  subst hl
  obtain rfl : l.get = w := hw
  rw [← collapsedGraphTotal_eq E l place v hF, h]

end FurtherTheorems.BVBFVGluing

end
