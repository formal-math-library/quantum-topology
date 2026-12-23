/-
Lemmas only: a copy of the development in Detection/Balance/EvenSolution
over the quick check of stars.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.CycleBounds
import Canon.Lemmas.FloerLinks.Detection.Balance.CyclesParity
import Canon.Lemmas.FurtherTheory.GrigsbyNi.FreeParity
import Canon.Lemmas.FloerLinks.Detection.Balance.Pieces
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Coboundary

/-!
# Choosing moves that make all pieces even

A move adds one to the owners in some pieces.  If at every rim a move adds one to its three
pieces and on every component of the curve one adds one to the two pieces there, then a mod 2
vector orthogonal to all moves is a cycle of squares, so it bounds cubes and meets evenly many
owners.  Hence some of the moves make every piece even.

## Main results

* `FurtherTheory.GrigsbyNi.IsSampledChain.exists_even_moves`
-/

open Grid.Cubical Finset Relation

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Detection

/-- A square has none or two sides at a vertex. -/
private theorem card_sides_at (s : Square) (v : Vertex) :
    ((squareVertices s).filter fun w => s.boundary v w ≠ 0).card = 0 ∨
      ((squareVertices s).filter fun w => s.boundary v w ≠ 0).card = 2 := by
  by_cases hv : v ∈ squareVertices s
  · refine .inr ?_
    obtain ⟨⟨a, b, c⟩, p⟩ := s
    simp only [mem_squareVertices] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> cases p <;>
      simp [squareVertices, Square.boundary, Square.top, Square.middle₁, Square.middle₂, edgeChain,
        filter_insert, filter_singleton, Vertex.ext_iff]
  · exact .inl (card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ h =>
      hv (mem_squareVertices_of_boundary_ne_zero h)))

/-- A boundary value is none just when the reversed one is. -/
private theorem boundary_ne_zero_comm (s : Square) {u v : Vertex} :
    s.boundary u v ≠ 0 ↔ s.boundary v u ≠ 0 := by
  rw [boundary_swap s u v, ne_eq, ne_eq, neg_eq_zero]

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}
  {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ}

open Classical in
/-- **Some moves make all pieces even.**  If every edge with three squares has a move adding one
to their pieces and every component of the curve has a move adding one to the pieces at one of
its edges, then some of the moves make the owners in every piece evenly many. -/
theorem IsSampledChain.exists_even_moves (h : IsSampledChain lo hi S next sq τ lev)
    (own : Vertex → ι)
    (hown : ∀ v ∈ (univ.biUnion fun t => squareVertices (sq t)) \ S,
      IsSoleFreeAt sq τ (own v) v)
    {κ : Type*} [Fintype κ] (m : κ → List ι)
    (hrim : ∀ u v, curveChain S next u v = 0 →
      (univ.filter fun t => edgeSign sq τ t u v ≠ 0).card = 3 →
        ∃ i, ∀ q : ι → ZMod 2, (∀ t t', IsPieceStep S next sq τ t t' → q t = q t') →
          ((m i).map q).sum = ∑ t ∈ univ.filter fun t => edgeSign sq τ t u v ≠ 0, q t)
    (hbend : ∀ v ∈ S, ∃ (k : ℕ) (i : κ), ∀ q : ι → ZMod 2,
      (∀ t t', IsPieceStep S next sq τ t t' → q t = q t') →
        ((m i).map q).sum =
          ∑ t ∈ univ.filter fun t =>
            edgeSign sq τ t (next^[k] v) (next^[k + 1] v) ≠ 0, q t) :
    ∃ x : κ → Bool, ∀ t, Even
      ((((univ.biUnion fun r => squareVertices (sq r)) \ S).filter fun v =>
          ReflTransGen (IsPieceStep S next sq τ) t (own v)).card +
        ∑ i, if x i then
          ((m i).filter fun r => decide (ReflTransGen (IsPieceStep S next sq τ) t r)).length
        else 0) := by
  set W := (univ.biUnion fun t => squareVertices (sq t)) \ S with hW
  let Q : Setoid ι := ⟨ReflTransGen (IsPieceStep S next sq τ),
    fun _ => .refl, reflTransGen_isPieceStep_symm S next sq τ, ReflTransGen.trans⟩
  let cls : ι → Quotient Q := Quotient.mk Q
  have hcls : ∀ t r, cls r = cls t ↔ ReflTransGen (IsPieceStep S next sq τ) t r := fun t r =>
    Quotient.eq''.trans ⟨reflTransGen_isPieceStep_symm S next sq τ,
      reflTransGen_isPieceStep_symm S next sq τ⟩
  let M : κ → Quotient Q → ℤ := fun i φ => ((m i).filter fun r => decide (cls r = φ)).length
  let p : Quotient Q → ℤ := fun φ => (W.filter fun v => cls (own v) = φ).card
  obtain ⟨x, b, hxb⟩ := exists_even_correction M p fun q₀ hq₀ => by
    set q : ι → ZMod 2 := fun t => q₀ (cls t) with hq
    have hconst : ∀ t t', IsPieceStep S next sq τ t t' → q t = q t' := fun t t' ht => by
      simp only [hq, (hcls t t').2 (.single ht)]
    have hmove : ∀ i, ((m i).map q).sum = 0 := fun i => by
      refine Eq.trans ?_ (hq₀ i)
      simp only [M]
      induction m i with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
        rw [show q a = ∑ φ, if cls a = φ then q₀ φ else 0 by simp [hq], ← sum_add_distrib]
        refine sum_congr rfl fun φ _ => ?_
        by_cases e : cls a = φ <;> simp [e, mul_add, add_comm]
    set d : Vertex → Vertex → ZMod 2 := fun u v =>
      ∑ t ∈ univ.filter fun t => edgeSign sq τ t u v ≠ 0, q t with hd
    have hedge : ∀ u v t, edgeSign sq τ t u v ≠ 0 ↔ (sq t).boundary u v ≠ 0 := fun u v t =>
      ⟨right_ne_zero_of_mul, mul_ne_zero (Units.ne_zero _)⟩
    have hswap : ∀ u v, d u v = d v u := fun u v => by
      refine sum_congr (filter_congr fun t _ => ?_) fun _ _ => rfl
      rw [hedge, hedge, boundary_ne_zero_comm]
    have hoff : ∀ u v, curveChain S next u v = 0 → d u v = 0 := fun u v hc => by
      simp only [hd]
      set F := univ.filter fun t => edgeSign sq τ t u v ≠ 0 with hF
      rcases F.eq_empty_or_nonempty with e | ⟨t, ht⟩
      · simp [e]
      obtain ⟨r, r', -, hr, hrr, hrest⟩ := h.edges u v t hc (mem_filter.1 ht).2
      have hr' : edgeSign sq τ r' u v ≠ 0 := by
        rw [hrr]
        exact neg_ne_zero.2 hr
      have hne : r ≠ r' := fun e => hr (by rw [← e] at hrr; omega)
      by_cases hex : ∃ e, edgeSign sq τ e u v ≠ 0 ∧ e ≠ r ∧ e ≠ r'
      · obtain ⟨e, he, her, her'⟩ := hex
        have hset : F = {r, r', e} := by
          ext a
          simp only [hF, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          exact ⟨(hrest e he her her').2 a, by rintro (rfl | rfl | rfl) <;> assumption⟩
        obtain ⟨i, hi⟩ := hrim u v hc (by rw [← hF, hset]; simp [hne, Ne.symm her, Ne.symm her'])
        exact (hi q hconst).symm.trans (hmove i)
      · push Not at hex
        have hset : F = {r, r'} := by
          ext a
          simp only [hF, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          exact ⟨fun ha => (Classical.em (a = r)).imp_right (hex a ha),
            by rintro (rfl | rfl) <;> assumption⟩
        rw [hset, sum_pair hne, hconst r r' ⟨u, v, hc, hr, hr', fun a ha =>
          (Classical.em (a = r)).imp_right (hex a ha)⟩]
        exact CharTwo.add_self_eq_zero _
    -- across the curve the value is the same all along a component
    have hstep : ∀ v ∈ S, d (next.symm v) v = d v (next v) := fun v hv => by
      set U := univ.biUnion fun t => squareVertices (sq t)
      have hsum : ∑ w ∈ U, d v w = 0 := by
        simp only [hd, sum_filter]
        rw [sum_comm]
        refine sum_eq_zero fun t _ => ?_
        rw [← sum_filter, sum_const]
        have hset : (U.filter fun w => edgeSign sq τ t v w ≠ 0) =
            (squareVertices (sq t)).filter fun w => (sq t).boundary v w ≠ 0 := by
          ext w
          simp only [mem_filter, hedge]
          exact ⟨fun hw => ⟨mem_squareVertices_of_boundary_ne_zero
            ((boundary_ne_zero_comm _).1 hw.2), hw.2⟩,
            fun hw => ⟨mem_biUnion.2 ⟨t, mem_univ _, hw.1⟩, hw.2⟩⟩
        rw [hset]
        rcases card_sides_at (sq t) v with e | e <;> rw [e]
        · exact zero_nsmul _
        · exact (two_nsmul _).trans (CharTwo.add_self_eq_zero _)
      have hpS : next.symm v ∈ S := (h.curve.mem _).2 (by simpa using hv)
      have hp : next (next.symm v) = v := next.apply_symm_apply v
      have hne : next v ≠ next.symm v := fun e => h.curve.not_back v hv (by rw [e, hp])
      have hmem : ∀ w, curveChain S next v w ≠ 0 → w ∈ U := fun w hw => by
        obtain ⟨t₀, -, -, -, h0, -, -⟩ := h.knot v w hw
        refine mem_biUnion.2 ⟨t₀, mem_univ _, mem_squareVertices_of_boundary_ne_zero (v := v)
          ((boundary_ne_zero_comm _).1 ((hedge v w t₀).1 ?_))⟩
        rw [h0]
        exact hw
      have hn : curveChain S next v (next v) ≠ 0 := by
        simp only [curveChain, hv, true_and, if_true]
        rw [if_neg fun h' => h.curve.not_back v hv h'.2]
        norm_num
      have hs : curveChain S next v (next.symm v) ≠ 0 := by
        simp only [curveChain, hp, hpS, true_and, if_true]
        rw [if_neg fun h' => hne h'.2]
        norm_num
      have hsub : ({next v, next.symm v} : Finset Vertex) ⊆ U :=
        insert_subset (hmem _ hn) (singleton_subset_iff.2 (hmem _ hs))
      rw [← sum_subset hsub fun w _ hw => ?_, sum_pair hne] at hsum
      · rw [hswap (next.symm v) v]
        exact (CharTwo.add_eq_zero.1 hsum).symm
      · refine hoff v w ?_
        simp only [mem_insert, mem_singleton, not_or] at hw
        unfold curveChain
        rw [if_neg fun h' => hw.1 h'.2.symm, if_neg fun h' => hw.2 (by rw [← h'.2]; simp), sub_zero]
    have hon : ∀ v ∈ S, d v (next v) = 0 := fun v hv => by
      obtain ⟨k, i, hi⟩ := hbend v hv
      have hk : ∀ k, next^[k] v ∈ S ∧ d v (next v) = d (next^[k] v) (next^[k + 1] v) := by
        intro k
        induction k with
        | zero => exact ⟨hv, rfl⟩
        | succ k ih =>
          have hS : next^[k + 1] v ∈ S := by
            rw [Function.iterate_succ_apply']
            exact (h.curve.mem _).1 ih.1
          refine ⟨hS, ih.2.trans ?_⟩
          have := hstep _ hS
          rwa [Function.iterate_succ_apply' next k, next.symm_apply_apply,
            ← Function.iterate_succ_apply' next k, ← Function.iterate_succ_apply' next (k + 1)]
            at this
      rw [(hk k).2]
      exact (hi q hconst).symm.trans (hmove i)
    have hcycle : ∀ u v, ∑ t ∈ univ.filter fun t => (sq t).boundary u v ≠ 0, q t = 0 := fun u v => by
      have e : d u v = 0 := by
        by_cases hc : curveChain S next u v = 0
        · exact hoff u v hc
        by_cases h₁ : u ∈ S ∧ next u = v
        · exact h₁.2 ▸ hon u h₁.1
        by_cases h₂ : v ∈ S ∧ next v = u
        · exact (hswap u v).trans (h₂.2 ▸ hon v h₂.1)
        exact absurd (by simp [curveChain, h₁, h₂]) hc
      refine Eq.trans (sum_congr (filter_congr fun t _ => (hedge u v t).symm) fun _ _ => rfl) e
    have h01 : ∀ a : ZMod 2, a = if a = 1 then 1 else 0 := by decide
    obtain ⟨C, hCQ⟩ := exists_cubes_of_even_edges
      (Q := (univ.filter fun t => q t = 1).image sq) fun u v => by
        rw [filter_image, card_image_of_injective _ h.injective, filter_filter,
          ← ZMod.natCast_eq_zero_iff_even, ← hcycle u v, sum_congr rfl fun t _ => h01 (q t),
          sum_boole, filter_filter]
        simp only [and_comm]
    have hC : ∀ s ∉ Set.range sq, (s.cubeOn true ∈ C ↔ s.cubeOn false ∈ C) := fun s hs => by
      by_contra hne
      obtain ⟨t, -, ht⟩ := mem_image.1 ((hCQ s).2 hne)
      exact hs ⟨t, ht⟩
    have hqC : ∀ t, q t =
        if (sq t).cubeOn true ∈ C ↔ (sq t).cubeOn false ∈ C then 0 else 1 := fun t => by
      have e : q t = 1 ↔ ¬((sq t).cubeOn true ∈ C ↔ (sq t).cubeOn false ∈ C) := by
        rw [← hCQ]
        simp [h.injective.eq_iff]
      rw [h01 (q t)]
      by_cases hq1 : q t = 1
      · rw [if_pos hq1, if_neg (e.1 hq1)]
      · rw [if_neg hq1, if_pos (not_not.1 fun hn => hq1 (e.2 hn))]
    calc ∑ φ, q₀ φ * (p φ : ZMod 2) = ∑ v ∈ W, q (own v) := by
          rw [← sum_fiberwise W (fun v => cls (own v)) fun v => q (own v)]
          refine sum_congr rfl fun φ _ => ?_
          rw [sum_congr rfl fun v hv => show q (own v) = q₀ φ by
            simp only [hq, (mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
          simp [p, mul_comm]
      _ = ((W.filter fun v =>
          ¬((sq (own v)).cubeOn true ∈ C ↔ (sq (own v)).cubeOn false ∈ C)).card : ZMod 2) := by
          simp only [hqC]
          rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_one]
      _ = 0 := (ZMod.natCast_eq_zero_iff_even).2 ((IsSampledChain.even_card_ownerSides h) C hC own hown)
  refine ⟨x, fun t => ?_⟩
  have e := hxb (cls t)
  simp only [p, M, hcls] at e
  refine (Int.even_coe_nat _).1 ⟨b (cls t), ?_⟩
  push_cast
  rw [← two_mul]
  exact e

end FurtherTheory.GrigsbyNi
