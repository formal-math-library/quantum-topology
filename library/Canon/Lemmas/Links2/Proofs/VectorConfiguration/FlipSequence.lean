import Canon.Lemmas.Links2.Proofs.VectorConfiguration.Flip
import Canon.Lemmas.SpineCalculus.Filling.FlipStack
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Sequences of flips and walks in the flip graph

The filling of spines uses sequences of triangulations of a cone in which each triangulation arises
from the one before by exchanging the diagonal of a quadrilateral.  They are the walks in the flip
graph along which the set of vectors in use does not change.

## Main results

* `Published2.Links.VectorConfiguration.exists_isFlipSequence_iff`: sequences of flips are walks.
-/

noncomputable section

namespace Published2.Links.VectorConfiguration

open Published2.VectorConfiguration SpineCalculus.Filling

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V} {A : Finset ι}
  {T T' : Finset (Finset ι)}

/-- An alternating form which does not vanish at some vectors does not vanish at as many vectors
whose span contains them. -/
theorem map_ne_zero_of_mem_span {n : ℕ} (f : V [⋀^Fin n]→ₗ[ℝ] ℝ) {x y : Fin n → V} (hx : f x ≠ 0)
    (h : ∀ i, x i ∈ Submodule.span ℝ (Set.range y)) : f y ≠ 0 := by
  set U := Submodule.span ℝ (Set.range y)
  have hy (i : Fin n) : y i ∈ U := Submodule.subset_span ⟨i, rfl⟩
  have : Module.Finite ℝ U := .span_of_finite ℝ (Set.finite_range y)
  have hxi : LinearIndependent ℝ (fun i => ⟨x i, h i⟩ : Fin n → U) :=
    .of_comp U.subtype (by_contra fun h => hx (f.map_linearDependent x h))
  have key := (AlternatingMap.map_basis_ne_zero_iff (basisOfTopLeSpanOfCardEqFinrank
    (fun i => ⟨y i, hy i⟩ : Fin n → U) ?_
    (le_antisymm hxi.fintype_card_le_finrank (finrank_range_le_card y)))
    (f.compLinearMap U.subtype)).2 fun h0 => hx (DFunLike.congr_fun h0 fun i => (⟨x i, h i⟩ : U))
  · rwa [coe_basisOfTopLeSpanOfCardEqFinrank] at key
  · rw [← Submodule.span_span_coe_preimage]
    exact Submodule.span_mono fun u ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩

/-- A walk through given vertices. -/
theorem exists_walk {α : Type*} {G : SimpleGraph α} {n : ℕ} {v : ℕ → α}
    (h : ∀ j < n, G.Adj (v j) (v (j + 1))) :
    ∃ p : G.Walk (v 0) (v n), p.length = n ∧ ∀ j ≤ n, p.getVert j = v j := by
  induction n generalizing v with
  | zero => exact ⟨.nil, rfl, fun j hj => by simp [Nat.le_zero.1 hj]⟩
  | succ n ih =>
    obtain ⟨p, hp, hv⟩ := ih (v := fun j => v (j + 1)) fun j hj => h (j + 1) (by omega)
    refine ⟨.cons (h 0 n.succ_pos) p, by simp [hp], fun j hj => ?_⟩
    cases j with
    | zero => rfl
    | succ j => exact hv j (by omega)

/-- The maximal cells of the triangulation with the cells of all dimensions. -/
theorem mem_iff_maximal (h : IsConeTriangulation w A T) {s : Finset ι} :
    s ∈ T ↔ Maximal (· ∈ {C | ∃ s ∈ T, C ⊆ s}) s := by
  refine ⟨fun hs => ⟨⟨s, hs, subset_rfl⟩, fun D ⟨s', hs', hD⟩ hsD => ?_⟩, fun hs => ?_⟩
  · rwa [h.eq_of_subset hs hs' (hsD.trans hD)]
  · obtain ⟨s', hs', hss'⟩ := hs.prop
    rwa [← hs.eq_of_ge (y := s') ⟨s', hs', subset_rfl⟩ hss']

/-- A triangulation consists of the subsets of its maximal cells. -/
theorem eq_setOf_exists_subset {S : Set (Finset ι)} (h : IsTriangulation ℝ w A S)
    (hT : ∀ s, s ∈ T ↔ Maximal (· ∈ S) s) : S = {C | ∃ s ∈ T, C ⊆ s} := by
  ext C
  refine ⟨fun hC => ?_, fun ⟨s, hs, hC⟩ => h.mem_of_subset s ((hT s).1 hs).prop C hC⟩
  obtain ⟨D, hD, hCD, hs⟩ := exists_full_cell h hC
  exact ⟨D, (hT D).2 ((maximal_iff_span_eq h).2 ⟨hD, hs⟩), hCD⟩

/-- The maximal cells of a triangulation triangulate the cone. -/
theorem isConeTriangulation {S : Set (Finset ι)} (h : IsTriangulation ℝ w A S)
    (hT : ∀ s, s ∈ T ↔ Maximal (· ∈ S) s) : IsConeTriangulation w A T :=
  isConeTriangulation_iff.2 ⟨S, ⟨h, hT⟩, fun _ h' =>
    (eq_setOf_exists_subset h'.1 h'.2).trans (eq_setOf_exists_subset h hT).symm⟩

variable [DecidableEq ι]

/-- An exchange of the diagonal can be undone. -/
theorem isFlip_symm {det : V [⋀^Fin 4]→ₗ[ℝ] ℝ} {e : V} {q : Fin 4 → ι}
    (h : SpineCalculus.Filling.IsFlip w T T' q) (hT : IsConeTriangulation w A T)
    (he : det ![w (q 0), w (q 1), w (q 2), e] ≠ 0) :
    SpineCalculus.Filling.IsFlip w T' T ![q 1, q 0, q 3, q 2] := by
  have hold : oldPair ![q 1, q 0, q 3, q 2] = newPair q := by
    simp [oldPair, newPair, Finset.insert_comm (q 1), Finset.pair_comm (q 3)]
  have hnew : newPair ![q 1, q 0, q 3, q 2] = oldPair q := by
    simp [oldPair, newPair, Finset.insert_comm (q 1), Finset.pair_comm (q 3)]
  have hdis : ∀ t ∈ newPair q, t ∉ T := fun t ht => h.notMem_of_mem_newPair he hT ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ![q 1, q 0, q 3, q 2] = q ∘ ![1, 0, 3, 2] := by
      funext i
      fin_cases i <;> rfl
    exact e ▸ h.injective.comp (by decide)
  · rw [hold, h.eq_union]
    exact Finset.subset_union_right
  · rw [hold, hnew, h.eq_union]
    ext t
    have h1 := hdis t
    have h2 := @h.old_subset t
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  · obtain ⟨α, β, γ, hα, hβ, hγ, e⟩ := h.ratio
    refine ⟨β / γ, α / γ, γ⁻¹, by positivity, by positivity, by positivity, ?_⟩
    have h2 : w (q 2) = γ⁻¹ • (w (q 3) - α • w (q 0) + β • w (q 1)) := by
      rw [e, eq_inv_smul_iff₀ hγ.ne']
      abel
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h2]
    module

/-- The first triangle of a quadrilateral and a vector off its plane. -/
theorem det_ne_zero {det : V [⋀^Fin 4]→ₗ[ℝ] ℝ} {e : V} {q : Fin 4 → ι}
    (h : SpineCalculus.Filling.IsFlip w T T' q) (hT : IsConeTriangulation w A T)
    (he : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, det ![w a, w b, w c, e] ≠ 0) :
    det ![w (q 0), w (q 1), w (q 2), e] ≠ 0 := by
  obtain ⟨a, ha, b, hb, c, hc, he⟩ := he
  have hq := h.old_subset (by simp [oldPair] : {q 0, q 1, q 2} ∈ oldPair q)
  have hw {x} (hx : x ∈ A) :
      w x ∈ Submodule.span ℝ (Set.range ![w (q 0), w (q 1), w (q 2), e]) := by
    have h1 : w x ∈ Submodule.span ℝ (w '' A) := Submodule.subset_span ⟨x, hx, rfl⟩
    rw [← hT.span_eq _ hq] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨y, hy, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  refine map_ne_zero_of_mem_span det he fun i => ?_
  fin_cases i
  exacts [hw ha, hw hb, hw hc, Submodule.subset_span ⟨3, rfl⟩]

/-- **Sequences of flips are walks in the flip graph.**  Sets `T 0, …, T n` of cells form a sequence
of flips in the sense of the proofs exactly when they are the sets of maximal cells of the vertices
of a walk of length `n` in the official flip graph along which the same vectors stay in use.  If `n`
is not zero, then moreover the vectors of the configuration span a space of dimension three, and the
auxiliary vector `e` of the proofs is not in this space, which is tested by the form `det`. -/
theorem exists_isFlipSequence_iff [Nonempty ι] {det : V [⋀^Fin 4]→ₗ[ℝ] ℝ} {e : V} {n : ℕ}
    {T : ℕ → Finset (Finset ι)} :
    (∃ q, IsFlipSequence w det e A n q T) ↔
      (n ≠ 0 → Module.finrank ℝ (Submodule.span ℝ (w '' A)) = 3 ∧
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, det ![w a, w b, w c, e] ≠ 0) ∧
      ∃ (u v : {S // IsTriangulation ℝ w A S}) (p : (flipGraph ℝ w A).Walk u v), p.length = n ∧
        ∀ j ≤ n, (∀ s, s ∈ T j ↔ Maximal (· ∈ (p.getVert j).1) s) ∧
          ∀ i, {i} ∈ (p.getVert j).1 ↔ {i} ∈ u.1 := by
  constructor
  · rintro ⟨q, h⟩
    have hn (hn : n ≠ 0) : Module.finrank ℝ (Submodule.span ℝ (w '' A)) = 3 ∧
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, det ![w a, w b, w c, e] ≠ 0 := by
      have hn := Nat.pos_of_ne_zero hn
      have hT := h.isTriangulation 0 (Nat.zero_le n)
      have hq := (h.isFlip 0 hn).old_subset
        (by simp [oldPair] : {q 0 0, q 0 1, q 0 2} ∈ oldPair (q 0))
      have hs := hT.subset _ hq
      have hi := (h.isFlip 0 hn).injective
      refine ⟨?_, q 0 0, hs (by simp), q 0 1, hs (by simp), q 0 2, hs (by simp), h.det_ne 0 hn⟩
      rw [← hT.card_eq hq, Finset.card_eq_three]
      exact ⟨_, _, _, hi.ne (by decide), hi.ne (by decide), hi.ne (by decide), rfl⟩
    let v (j : ℕ) : {S // IsTriangulation ℝ w A S} := ⟨{C | ∃ s ∈ T (min j n), C ⊆ s},
      isTriangulation_closure (h.isTriangulation _ (min_le_right j n))⟩
    obtain ⟨p, hp, hv⟩ := exists_walk (G := flipGraph ℝ w A) (n := n) (v := v) fun j hj => by
      simp only [v, flipGraph, SimpleGraph.fromRel_adj, ne_eq, Subtype.mk.injEq, min_eq_left hj.le,
        min_eq_left (Nat.succ_le_of_lt hj)]
      have h1 := h.isTriangulation j hj.le
      refine ⟨fun h0 => ?_, .inl (isFlip_of_isFlip h1 (h.isFlip j hj))⟩
      obtain ⟨h2, h3⟩ := h.mem_newPair hj
        (by simp [newPair] : {q j 0, q j 1, q j 3} ∈ newPair (q j))
      rw [mem_iff_maximal (h.isTriangulation _ hj), ← h0, ← mem_iff_maximal h1] at h2
      exact h3 h2
    refine ⟨hn, _, _, p, hp, fun j hj => ?_⟩
    rw [hv j hj]
    simp only [v, min_eq_left hj, Nat.zero_min]
    refine ⟨fun s => mem_iff_maximal (h.isTriangulation j hj), fun i => ?_⟩
    simp only [Set.mem_ofPred_eq, Finset.singleton_subset_iff]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih (by omega)]
      exact (((exists_isFlip_iff (h.isTriangulation j (by omega)) (h.isTriangulation _ hj)
        (hn (by omega)).1).1 ⟨_, h.isFlip j hj⟩).2 i).symm
  · rintro ⟨hn, u, v, p, rfl, hp⟩
    have hT (j) (hj : j ≤ p.length) := isConeTriangulation (p.getVert j).2 (hp j hj).1
    have hv (j) (hj : j ≤ p.length) := eq_setOf_exists_subset (p.getVert j).2 (hp j hj).1
    have hi (j) (hj : j ≤ p.length) (i : ι) : (∃ s ∈ T j, i ∈ s) ↔ {i} ∈ u.1 := by
      rw [← (hp j hj).2 i, hv j hj]
      simp
    have key (j) (hj : j < p.length) : ∃ q, SpineCalculus.Filling.IsFlip w (T j) (T (j + 1)) q := by
      obtain ⟨h3, he⟩ := hn (by omega)
      have h := (SimpleGraph.fromRel_adj _ _ _).1 (p.adj_getVert_succ hj)
      rw [hv j hj.le, hv (j + 1) hj] at h
      have hij (i) := (hi j hj.le i).trans (hi (j + 1) hj i).symm
      rcases h.2 with h | h
      · exact (exists_isFlip_iff (hT j hj.le) (hT (j + 1) hj) h3).2 ⟨h, hij⟩
      · obtain ⟨q, hq⟩ := (exists_isFlip_iff (hT (j + 1) hj) (hT j hj.le) h3).2
          ⟨h, fun i => (hij i).symm⟩
        exact ⟨_, isFlip_symm hq (hT (j + 1) hj) (det_ne_zero hq (hT (j + 1) hj) he)⟩
    choose! q hq using key
    exact ⟨q, hT, hq, fun j hj => det_ne_zero (hq j hj) (hT j hj.le) (hn (by omega)).2⟩

end Published2.Links.VectorConfiguration
