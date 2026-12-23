/-
Marked trivalent graphs with two vertices as combinations of theta graphs.
-/
import Canon.Lemmas.FurtherTheorems.LoopExpansion.ClosedMoves
import Canon.Lemmas.FurtherTheorems.LoopExpansion.CommonFactor
import Canon.Lemmas.FurtherTheorems.LoopExpansion.TwoVertices

/-!
# Two loops are carried by theta graphs

A trivalent graph with two vertices and no legs is a theta graph or consists of two loops joined by
an edge.  On the joining edge of the latter only the constant coefficient of the mark counts, and
then the relation IHX turns the graph into two theta graphs.

The marks of the three edges of a theta graph may be multiplied by a common power of `e ^ x`.

## Main definitions

* `FurtherTheorems.LoopExpansion.MarksIn S G f`: the marks of the edges of `G` lie in `S`.
* `FurtherTheorems.LoopExpansion.thetaSpan S`: the sums of series of theta graphs with marks in `S`.

## Main results

* `FurtherTheorems.LoopExpansion.closedValue_mem_thetaSpan`: all marked graphs with two vertices.
* `FurtherTheorems.LoopExpansion.expand_thetaGraph_mul_exp`: a common factor of the marks.
* `FurtherTheorems.LoopExpansion.exists_family_of_mem_thetaSpan`: finite families.
-/

noncomputable section

namespace FurtherTheorems.LoopExpansion

open Jacobi Jacobi.Diagram Jacobi.GaussianParts SkeinStructure.LoopExpansion

variable {k : Type*} [CommRing k]

section Marks

variable {V L : Type} [DecidableEq V] [DecidableEq L] (S : AddSubgroup (PowerSeries k))

/-- The mark of every edge lies in `S`, once it is moved to one half of the edge. -/
def MarksIn (G : Diagram V L) (f : HalfEdge V L → PowerSeries k) : Prop :=
  ∀ h, f h * PowerSeries.rescale (-1) (f (G.pair h)) ∈ S

variable {S} {G : Diagram V L} {f : HalfEdge V L → PowerSeries k} (hf : MarksIn S G f)
include hf

omit [DecidableEq V] [DecidableEq L] in
/-- When half-edges exchange their partners together with their marks, the marks of the edges stay
the same. -/
theorem MarksIn.conj {g : Equiv.Perm (HalfEdge V L)} (hg : ∀ h, g (g h) = h) :
    MarksIn S (G.conj g) fun h => f (g h) := fun h => by
  have e : (G.conj g).pair h = g (G.pair (g h)) := by
    obtain ⟨x, rfl⟩ := g.surjective h
    rw [Diagram.conj, map_pair_apply, hg]
  simp only [e, hg]
  exact hf (g h)

/-- Moving a mark to the other half of its edge. -/
theorem MarksIn.mergeMark (h₀ : HalfEdge V L) : MarksIn S G (mergeMark G f h₀) := fun h => by
  obtain ⟨h0, h1, h2⟩ := mergeMark_values h₀ G f
  by_cases e0 : h = h₀
  · rw [e0, h0, h1, map_one, mul_one]
    exact hf h₀
  by_cases e1 : h = G.pair h₀
  · have h := hf (G.pair h₀)
    rw [G.pair_pair] at h
    rwa [e1, h1, G.pair_pair, h0, one_mul, map_mul, PowerSeries.rescale_rescale, neg_one_mul,
      neg_neg, PowerSeries.rescale_one, RingHom.id_apply, mul_comm]
  · rw [h2 h e0 e1, h2 (G.pair h) (fun e => e1 (by rw [← e, G.pair_pair]))
      fun e => e0 (G.pair_injective e)]
    exact hf h

end Marks

section Span

/-- The sums of the series of theta graphs with marks in `S`, from the degree `1` on. -/
def thetaSpan (S : AddSubgroup (PowerSeries k)) : AddSubgroup (ℕ → OpenSpace k) :=
  AddSubgroup.closure {F | ∃ g : Fin 3 → PowerSeries k, (∀ j, g j ∈ S) ∧
    F = fun d => ((thetaGraph g).expand.1 (1 + d) : OpenSpace k)}

variable {S : AddSubgroup (PowerSeries k)} (p : LegPairs Empty)

/-- A marked theta graph. -/
theorem closedValue_theta_mem {f : HalfEdge (Fin 2) Empty → PowerSeries k}
    (hf : MarksIn S theta f) : (fun d => closedValue k 2 theta p f d) ∈ thetaSpan S := by
  set f' := mergeMark theta (mergeMark theta (mergeMark theta f (Sum.inl (0, 0)))
    (Sum.inl (0, 1))) (Sum.inl (0, 2)) with hf'
  have hmem : MarksIn S theta f' := ((hf.mergeMark _).mergeMark _).mergeMark _
  have h1 : ∀ j, f' (Sum.inl (1, j)) = 1 := fun j => by
    have hp : ∀ i, theta.pair (Sum.inl (0, i)) = Sum.inl (1, -i) := fun _ => rfl
    have h2 : (-1 : Fin 3) = 2 ∧ (-2 : Fin 3) = 1 := by decide
    fin_cases j <;> simp [hf', mergeMark, hp, h2]
  have hval : ∀ d, closedValue k 2 theta p f d = closedValue k 2 theta p f' d := fun d => by
    rw [hf', closedValue_flip, closedValue_flip, closedValue_flip]
  simp only [hval, ← expand_thetaGraph p h1]
  refine AddSubgroup.subset_closure ⟨_, fun j => ?_, rfl⟩
  have h := hmem (Sum.inl (0, j))
  rwa [show theta.pair (Sum.inl (0, j)) = Sum.inl (1, -j) from rfl, h1, map_one, mul_one] at h

/-- Marked graphs may have two half-edges at a vertex exchanged. -/
theorem closedValue_mem_of_swapSlots {G : Diagram (Fin 2) Empty} (v : Fin 2) {i j : Fin 3}
    (hij : i ≠ j) (h : ∀ f, MarksIn S (G.conj (slotSwap Empty (v, i) (v, j))) f →
      (fun d => closedValue k 2 (G.conj (slotSwap Empty (v, i) (v, j))) p f d) ∈ thetaSpan S)
    {f : HalfEdge (Fin 2) Empty → PowerSeries k} (hf : MarksIn S G f) :
    (fun d => closedValue k 2 G p f d) ∈ thetaSpan S := by
  have key := h _ (hf.conj fun h => Equiv.swap_apply_self _ _ h)
  simp only [closedValue_swapSlots G f _ v hij] at key
  exact neg_mem_iff.1 key

/-- A theta graph, in one of the two ways to join the two vertices. -/
theorem closedValue_mem_of_pair {G : Diagram (Fin 2) Empty}
    (h0 : G.pair (Sum.inl (0, 0)) = Sum.inl (1, 0)) (h1 : G.pair (Sum.inl (0, 1)) = Sum.inl (1, 2))
    (h2 : G.pair (Sum.inl (0, 2)) = Sum.inl (1, 1)) {f : HalfEdge (Fin 2) Empty → PowerSeries k}
    (hf : MarksIn S G f) : (fun d => closedValue k 2 G p f d) ∈ thetaSpan S := by
  obtain rfl : G = theta := by
    have h0' : G.pair (Sum.inl (1, 0)) = Sum.inl (0, 0) := by rw [← h0, pair_pair]
    have h1' : G.pair (Sum.inl (1, 2)) = Sum.inl (0, 1) := by rw [← h1, pair_pair]
    have h2' : G.pair (Sum.inl (1, 1)) = Sum.inl (0, 2) := by rw [← h2, pair_pair]
    refine Diagram.ext ?_
    rintro (⟨v, j⟩ | l)
    · fin_cases v <;> fin_cases j
      exacts [h0, h1, h2, h0', h2', h1']
    · exact l.elim
  exact closedValue_theta_mem p hf

/-- A theta graph, in the other way to join the two vertices. -/
theorem closedValue_mem_of_pair' {G : Diagram (Fin 2) Empty}
    (h0 : G.pair (Sum.inl (0, 0)) = Sum.inl (1, 0)) (h1 : G.pair (Sum.inl (0, 1)) = Sum.inl (1, 1))
    (h2 : G.pair (Sum.inl (0, 2)) = Sum.inl (1, 2)) {f : HalfEdge (Fin 2) Empty → PowerSeries k}
    (hf : MarksIn S G f) : (fun d => closedValue k 2 G p f d) ∈ thetaSpan S := by
  refine closedValue_mem_of_swapSlots p 1 (show (1 : Fin 3) ≠ 2 by decide) (fun f hf => ?_) hf
  refine closedValue_mem_of_pair p ?_ ?_ ?_ hf <;>
    simp [Diagram.conj, map_pair, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]

/-- Two loops joined by an edge. -/
theorem closedValue_mem_of_loop (hS : ∀ s ∈ S, PowerSeries.C (PowerSeries.constantCoeff s) ∈ S)
    {G : Diagram (Fin 2) Empty} (h0 : G.pair (Sum.inl (0, 0)) = Sum.inl (1, 0))
    (h1 : G.pair (Sum.inl (0, 1)) = Sum.inl (0, 2)) (h2 : G.pair (Sum.inl (1, 1)) = Sum.inl (1, 2))
    {f : HalfEdge (Fin 2) Empty → PowerSeries k} (hf : MarksIn S G f) :
    (fun d => closedValue k 2 G p f d) ∈ thetaSpan S := by
  have h0' : G.pair (Sum.inl (1, 0)) = Sum.inl (0, 0) := by rw [← h0, pair_pair]
  have h2' : G.pair (Sum.inl (1, 2)) = Sum.inl (1, 1) := by rw [← h2, pair_pair]
  set f₁ := mergeMark G (mergeMark G f (Sum.inl (0, 0))) (Sum.inl (0, 1)) with hf₁
  have hf10 : f₁ (Sum.inl (1, 0)) = 1 := by simp [hf₁, mergeMark, h0, h1]
  have hf02 : f₁ (Sum.inl (0, 2)) = 1 := by simp [hf₁, mergeMark, h1]
  have hm : MarksIn S G f₁ := (hf.mergeMark _).mergeMark _
  set f₂ := Function.update f₁ (Sum.inl (0, 0))
    (PowerSeries.C (PowerSeries.constantCoeff (f₁ (Sum.inl (0, 0))))) with hf₂
  have hf00 : f₂ (Sum.inl (0, 0)) = _ := Function.update_self _ _ _
  have hne : ∀ x, x ≠ Sum.inl (0, 0) → f₂ x = f₁ x := fun x hx => Function.update_of_ne hx _ _
  have hc : f₂ (Sum.inl (0, 0)) ∈ S := by
    have h := hm (Sum.inl (0, 0))
    rw [h0, hf10, map_one, mul_one] at h
    rw [hf00]
    exact hS _ h
  have hm₂ : MarksIn S G f₂ := fun h => by
    by_cases e0 : h = Sum.inl (0, 0)
    · rwa [e0, h0, hne (Sum.inl (1, 0)) (by simp), hf10, map_one, mul_one]
    by_cases e1 : h = Sum.inl (1, 0)
    · rw [e1, h0', hne (Sum.inl (1, 0)) (by simp), hf10, one_mul]
      rw [hf00, show PowerSeries.C (PowerSeries.constantCoeff (f₁ _)) = PowerSeries.rescale 0 _ from
        (DFunLike.congr_fun PowerSeries.rescale_zero _).symm] at hc ⊢
      rwa [PowerSeries.rescale_rescale, zero_mul]
    · rw [hne h e0, hne (G.pair h) fun e => e1 (by rw [← h0, ← e, pair_pair])]
      exact hm h
  have hval : ∀ d, closedValue k 2 G p f d =
      closedValue k 2 (G.conj (slotSwap Empty (0, 2) (1, 1))) p
          (fun h => f₂ (slotSwap Empty (0, 2) (1, 1) h)) d +
        closedValue k 2 (G.conj (slotSwap Empty (0, 2) (1, 2))) p
          (fun h => f₂ (slotSwap Empty (0, 2) (1, 2) h)) d := fun d => by
    rw [← closedValue_ihx G f₂ d (by decide) h0 hf00
      ((hne (Sum.inl (1, 0)) (by simp)).trans (hf10.trans (map_one PowerSeries.C).symm)),
      hf₂, closedValue_bridge f₁ d h1 hf02, hf₁, closedValue_flip, closedValue_flip]
  simp only [hval]
  refine add_mem (S := AddSubgroup (ℕ → OpenSpace k))
    (closedValue_mem_of_pair' p ?_ ?_ ?_ (hm₂.conj fun h => Equiv.swap_apply_self _ _ h))
    (closedValue_mem_of_pair p ?_ ?_ ?_ (hm₂.conj fun h => Equiv.swap_apply_self _ _ h)) <;>
    simp [Diagram.conj, map_pair, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2, h2']

/-- The three ways to complete an edge between two vertices to a trivalent graph. -/
theorem pair_cases {G : Diagram (Fin 2) Empty} (h0 : G.pair (Sum.inl (0, 0)) = Sum.inl (1, 0)) :
    (G.pair (Sum.inl (0, 1)) = Sum.inl (1, 2) ∧ G.pair (Sum.inl (0, 2)) = Sum.inl (1, 1)) ∨
      (G.pair (Sum.inl (0, 1)) = Sum.inl (1, 1) ∧ G.pair (Sum.inl (0, 2)) = Sum.inl (1, 2)) ∨
      (G.pair (Sum.inl (0, 1)) = Sum.inl (0, 2) ∧ G.pair (Sum.inl (1, 1)) = Sum.inl (1, 2)) := by
  have key : ∀ x : Fin 2 × Fin 3, ∃ y, G.pair (Sum.inl x) = Sum.inl y := fun x => by
    cases G.pair (Sum.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr l => exact l.elim
  choose q hq using key
  have hqq : ∀ x, q (q x) = x := fun x => Sum.inl_injective (by rw [← hq, ← hq, G.pair_pair])
  have hne : ∀ x, q x ≠ x := fun x h => G.pair_ne (Sum.inl x) (by rw [hq, h])
  have h00 : q (0, 0) = (1, 0) := Sum.inl_injective ((hq _).symm.trans h0)
  have hall : ∀ x : Fin 2 × Fin 3, x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (0, 2) ∨
    x = (1, 1) ∨ x = (1, 2) := by decide
  have h1 := hall (q (0, 1))
  have h2 := hall (q (0, 2))
  have h3 := hall (q (1, 1))
  simp only [hq, Sum.inl.injEq]
  clear hq h0 hall
  grind

/-- **Two loops are carried by theta graphs**: the values of every marked trivalent graph with two
vertices are sums of values of theta graphs. -/
theorem closedValue_mem_thetaSpan
    (hS : ∀ s ∈ S, PowerSeries.C (PowerSeries.constantCoeff s) ∈ S) (G : Diagram (Fin 2) Empty)
    {f : HalfEdge (Fin 2) Empty → PowerSeries k} (hf : MarksIn S G f) :
    (fun d => closedValue k 2 G p f d) ∈ thetaSpan S := by
  have h0 : ∀ {G : Diagram (Fin 2) Empty} {f : HalfEdge (Fin 2) Empty → PowerSeries k},
      G.pair (Sum.inl (0, 0)) = Sum.inl (1, 0) → MarksIn S G f →
        (fun d => closedValue k 2 G p f d) ∈ thetaSpan S := fun h hf => by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ := pair_cases h
    exacts [closedValue_mem_of_pair p h h1 h2 hf, closedValue_mem_of_pair' p h h1 h2 hf,
      closedValue_mem_of_loop p hS h h1 h2 hf]
  have h1 : ∀ {G : Diagram (Fin 2) Empty} {f : HalfEdge (Fin 2) Empty → PowerSeries k} (j : Fin 3),
      G.pair (Sum.inl (0, 0)) = Sum.inl (1, j) → MarksIn S G f →
        (fun d => closedValue k 2 G p f d) ∈ thetaSpan S := fun j h hf => by
    obtain rfl | hj := eq_or_ne j 0
    · exact h0 h hf
    · refine closedValue_mem_of_swapSlots p 1 hj (fun f hf => h0 ?_ hf) hf
      simp [Diagram.conj, map_pair, Equiv.swap_apply_of_ne_of_ne, h]
  obtain ⟨i, j, h⟩ := exists_edge G
  obtain rfl | hi := eq_or_ne i 0
  · exact h1 j h hf
  · refine closedValue_mem_of_swapSlots p 0 hi (fun f hf => h1 j ?_ hf) hf
    simp [Diagram.conj, map_pair, Equiv.swap_apply_of_ne_of_ne, h]

end Span




section Factor

/-- **The marks at a vertex may be multiplied by a common exponential.** -/
theorem closedValue_mul_exp [Algebra ℚ k] {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {ℓ : ℕ} (G : Diagram V L) (p : LegPairs L) (v : V)
    (f : HalfEdge V L → PowerSeries k) (d : ℕ) :
    closedValue k ℓ G p (fun h => if h ∈ Finset.univ.image fun j => Sum.inl (v, j) then
      PowerSeries.exp k * f h else f h) d = closedValue k ℓ G p f d := by
  refine sum_mul_exp (fun n => closedTerm k ℓ G p n) _ (fun n => ?_) f d
  rw [Finset.sum_image fun i _ j _ h => by simpa using h, ← sum_closedTerm_incr G n v]
  refine Finset.sum_congr rfl fun j _ => congrArg _ (funext fun h => ?_)
  simp [Beads.incr, Pi.single_apply]

/-- **The marks of a theta graph may be multiplied by a common power of the exponential.** -/
theorem expand_thetaGraph_mul_exp [Algebra ℚ k] (g : Fin 3 → PowerSeries k) (N d : ℕ) :
    ((thetaGraph fun j => PowerSeries.exp k ^ N * g j).expand.1 (1 + d) : OpenSpace k) =
      (thetaGraph g).expand.1 (1 + d) := by
  have key : ∀ g : Fin 3 → PowerSeries k,
      ((thetaGraph fun j => PowerSeries.exp k * g j).expand.1 (1 + d) : OpenSpace k) =
        (thetaGraph g).expand.1 (1 + d) := fun g => by
    let p : LegPairs Empty := ⟨id, fun _ => rfl⟩
    let f : HalfEdge (Fin 2) Empty → PowerSeries k :=
      Sum.elim (fun x => if x.1 = 0 then g x.2 else 1) fun _ => 1
    have h := closedValue_mul_exp (ℓ := 2) theta p 0 f d
    rw [← expand_thetaGraph p (fun j => by simp [f]), ← expand_thetaGraph p (fun j => by simp [f])]
      at h
    simpa [f] using h
  induction N with
  | zero => simp only [pow_zero, one_mul]
  | succ N ih => simpa only [pow_succ', mul_assoc, key] using ih

end Factor

section Family

variable {K : Type*} [Field K] [CharZero K] {S : AddSubgroup (PowerSeries K)}

/-- A sequence in the span is a sum of series of finitely many theta graphs. -/
theorem exists_family_of_mem_thetaSpan {F : ℕ → OpenSpace K} (hF : F ∈ thetaSpan S) :
    ∃ (r : ℕ) (g : Fin r → Fin 3 → PowerSeries K), (∀ i j, g i j ∈ S) ∧
      ∀ d, F d = ∑ i, ((thetaGraph (g i)).expand.1 (1 + d) : OpenSpace K) := by
  rw [thetaSpan, ← AddSubgroup.mem_toAddSubmonoid, AddSubgroup.closure_toAddSubmonoid] at hF
  obtain ⟨l, hl, rfl⟩ := AddSubmonoid.exists_list_of_mem_closure hF
  have key : ∀ i : Fin l.length, ∃ g : Fin 3 → PowerSeries K, (∀ j, g j ∈ S) ∧
      l.get i = fun d => ((thetaGraph g).expand.1 (1 + d) : OpenSpace K) := fun i => by
    obtain h | ⟨g, hg, h⟩ := hl _ (l.get_mem i)
    · exact h
    · refine ⟨Function.update g 0 ((-1 : K) • g 0), fun j => ?_, ?_⟩
      · obtain rfl | hj := eq_or_ne j 0
        · rw [Function.update_self, neg_one_smul]
          exact neg_mem (hg 0)
        · rw [Function.update_of_ne hj]
          exact hg j
      · rw [← neg_neg (l.get i), h]
        funext d
        exact (neg_one_smul K _).symm.trans
          (expand_withMarks_smul (thetaGraph g) (0 : Fin 3) (-1) (1 + d)).symm
  choose g hg hval using key
  refine ⟨l.length, g, hg, fun d => ?_⟩
  rw [show l.sum = ∑ i : Fin l.length, l.get i by rw [← List.sum_ofFn, List.ofFn_get],
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrFun (hval i) d

end Family

end FurtherTheorems.LoopExpansion

end
