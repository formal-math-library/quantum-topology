import Canon.Lemmas.Links3.BingWhitehead.Nest
import Canon.Lemmas.Links3.BingWhitehead.Pattern
import Canon.Published3.BingWhitehead.Sequence
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Defining sequences of all kinds exist

In the solid torus the doubles can be repeated: the embeddings onto the components of a double are
composed.  This gives a defining sequence for every sequence of kinds.
-/

noncomputable section

namespace Published3.BingWhitehead

open Metric Topology

theorem preconnectedSpace_solidTorus : PreconnectedSpace (Circle × closedBall (0 : ℂ) 1) := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  infer_instance

theorem connectedComponentIn_univ_eq (x : Circle × closedBall (0 : ℂ) 1) :
    connectedComponentIn Set.univ x = Set.univ := by
  have := preconnectedSpace_solidTorus
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

/-- There are standard doubles of both kinds that are given by disjoint embedded solid tori. -/
theorem exists_embeddings (b : Bool) : ∃ (ι : Type) (_ : Finite ι)
    (e : ι → Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1),
    (∀ i, IsClosedEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      IsStandardDouble b (⋃ i, Set.range (e i)) := by
  cases b with
  | true =>
    choose e f he hr hf h using fun i : Fin 1 × Fin 2 =>
      exists_isClosedEmbedding_parallelCopy i.1 (exists_isClosedEmbedding_bingTorus i.2)
    refine ⟨Fin 1 × Fin 2, inferInstance, e, he, ?_, 1, one_ne_zero, Set.iUnion_congr hr⟩
    simp only [hr]
    exact pairwise_disjoint_ramifiedBing 1
  | false =>
    choose e f he hr hf h using fun j : Fin 1 =>
      exists_isClosedEmbedding_parallelCopy j (exists_isClosedEmbedding_whiteheadTorus true)
    refine ⟨Fin 1, inferInstance, e, he, ?_, 1, fun _ => true, one_ne_zero, Set.iUnion_congr hr⟩
    simp only [hr]
    exact pairwise_disjoint_ramifiedWhitehead fun _ => true

/-- Every sequence of kinds has a defining sequence that starts with the whole solid torus. -/
theorem exists_isDefiningSequence (k : ℕ → Bool) :
    ∃ M : ℕ → Set (Circle × closedBall (0 : ℂ) 1), M 0 = Set.univ ∧ IsDefiningSequence k M := by
  have := preconnectedSpace_solidTorus
  choose ι hι e he hd hD using exists_embeddings
  refine ⟨fun n => nest n fun m => e (k m), rfl, ?_,
    antitone_nat_of_succ_le fun n => nest_succ_subset n _, fun n x hx => ?_⟩
  · refine (Set.finite_singleton Set.univ).subset ?_
    rintro _ ⟨x, -, rfl⟩
    exact connectedComponentIn_univ_eq x
  · obtain ⟨f, hf, hr, h⟩ :=
      exists_range_eq_component_nest n (fun m => he (k m)) (fun m => hd (k m)) hx
    exact ⟨f, hf, hr, h ▸ hD (k n)⟩

/-! ### The two kinds of standard doubles -/

theorem exists_mem_whiteheadTorus (b : Bool) (s : Circle) : ∃ x ∈ whiteheadTorus b, x.1 = s := by
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * t) = s := by
    obtain ⟨r, rfl⟩ := Circle.exp_surjective s
    refine ⟨Int.fract (r / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have h : r = 2 * Real.pi * (r / (2 * Real.pi)) := by field_simp
    conv_rhs => rw [h]
    exact exp_eq_exp_iff.2 ⟨-⌊r / (2 * Real.pi)⌋, by rw [Int.fract]; push_cast; ring⟩
  set u := Circle.exp ((if b then -1 else 1) * (Real.pi / 2 * t))
  have h : ((u⁻¹ : Circle) : ℂ) * (1 / 4) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe]
    norm_num
  refine ⟨(Circle.exp (2 * Real.pi * t), ⟨_, h⟩), ⟨t, rfl, ?_⟩, rfl⟩
  change ((u : ℂ) * ((u⁻¹ : Circle) * (1 / 4)), t) ∈ _
  have h1 : |t - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : level (1 / 2) (1 / 2) (1 / 4) t = 1 / 4 := by
    rw [level, abs_of_pos (by norm_num)]
    exact max_eq_left (by linarith)
  rw [Circle.coe_inv, mul_inv_cancel_left₀ u.coe_ne_zero, mem_ring]
  have h3 : ((1 / 4 : ℂ)).re = 1 / 4 ∧ ((1 / 4 : ℂ)).im = 0 := by norm_num
  rw [h3.1, h3.2, h2]
  norm_num

theorem exists_forall_mem_bingTorus_ne (l : Fin 2) : ∃ s : Circle, ∀ x ∈ bingTorus l, x.1 ≠ s := by
  refine ⟨Circle.exp (2 * Real.pi * (3 / 4 + l / 2)), ?_⟩
  rintro x ⟨t, h1, h2⟩ h3
  obtain ⟨n, rfl⟩ := exp_eq_exp_iff.1 (h1.symm.trans h3)
  have h4 := abs_le.1 (abs_sub_le_of_mem_ring h2)
  have h5 : n < 0 := by
    have : (n : ℝ) < 0 := by linarith
    exact_mod_cast this
  have h6 : -1 < n := by
    have : (-1 : ℝ) < n := by linarith
    exact_mod_cast this
  omega

/-- No set is a standard double of both kinds. -/
theorem IsStandardDouble.not_false {S : Set (Circle × closedBall (0 : ℂ) 1)}
    (h : IsStandardDouble true S) : ¬ IsStandardDouble false S := by
  rintro ⟨m, σ, hm, h1⟩
  obtain ⟨n, hn, rfl⟩ := h
  choose e f he hr hf hl using fun i : Fin n × Fin 2 =>
    exists_isClosedEmbedding_parallelCopy i.1 (exists_isClosedEmbedding_bingTorus i.2)
  choose e' f' he' hr' hf' hl' using fun j : Fin m =>
    exists_isClosedEmbedding_parallelCopy j (exists_isClosedEmbedding_whiteheadTorus (σ j))
  have hd := pairwise_disjoint_ramifiedBing n
  have hd' := pairwise_disjoint_ramifiedWhitehead σ
  simp only [ramifiedBing, ramifiedWhitehead, ← hr, ← hr'] at h1 hd hd'
  let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let y : Circle × closedBall (0 : ℂ) 1 := (1, ⟨0, by simp⟩)
  have h2 : e' j y ∈ ⋃ i, Set.range (e i) := h1 ▸ Set.mem_iUnion.2 ⟨j, y, rfl⟩
  obtain ⟨i, z, hz⟩ := Set.mem_iUnion.1 h2
  have h3 := connectedComponentIn_iUnion_image he hd Set.univ i (Set.mem_univ z)
  have h4 := connectedComponentIn_iUnion_image he' hd' Set.univ j (Set.mem_univ y)
  simp only [Set.image_univ, connectedComponentIn_univ_eq] at h3 h4
  rw [← h1, ← hz, h3, hr, hr'] at h4
  obtain ⟨s, hs⟩ := exists_forall_mem_bingTorus_ne i.2
  obtain ⟨x, hx, rfl⟩ := exists_mem_whiteheadTorus (σ j) s
  have h5 : copyMap m j x ∈ parallelCopy n i.1 (bingTorus i.2) := by
    rw [h4, parallelCopy_eq]
    exact ⟨x, hx, rfl⟩
  obtain ⟨w, hw, h6, -⟩ := h5
  exact hs w hw h6.symm

/-! ### The components of a defining sequence -/

/-- A standard double consists of finitely many embedded solid tori in the interior. -/
theorem IsStandardDouble.exists_eq {b : Bool} {S : Set (Circle × closedBall (0 : ℂ) 1)}
    (h : IsStandardDouble b S) : (∀ x ∈ S, ‖(x.2 : ℂ)‖ < 1) ∧ ∃ (ι : Type) (_ : Finite ι)
      (_ : Nonempty ι) (e : ι → Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1),
      (∀ i, IsClosedEmbedding (e i)) ∧ S = ⋃ i, Set.range (e i) := by
  cases b with
  | true =>
    obtain ⟨n, hn, rfl⟩ := h
    choose e f he hr hf h using fun i : Fin n × Fin 2 =>
      exists_isClosedEmbedding_parallelCopy i.1 (exists_isClosedEmbedding_bingTorus i.2)
    refine ⟨fun x hx => ?_, Fin n × Fin 2, inferInstance,
      ⟨(⟨0, Nat.pos_of_ne_zero hn⟩, 0)⟩, e, he, Set.iUnion_congr fun i => (hr i).symm⟩
    obtain ⟨i, y, -, -, h⟩ := Set.mem_iUnion.1 hx
    exact h ▸ norm_copy_lt i.1 (mem_closedBall_zero_iff.1 y.2.2)
  | false =>
    obtain ⟨n, σ, hn, rfl⟩ := h
    choose e f he hr hf h using fun j : Fin n =>
      exists_isClosedEmbedding_parallelCopy j (exists_isClosedEmbedding_whiteheadTorus (σ j))
    refine ⟨fun x hx => ?_, Fin n, inferInstance, ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩, e, he,
      Set.iUnion_congr fun i => (hr i).symm⟩
    obtain ⟨j, y, -, -, h⟩ := Set.mem_iUnion.1 hx
    exact h ▸ norm_copy_lt j (mem_closedBall_zero_iff.1 y.2.2)

theorem finite_components_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι] {A : ι → Set X}
    (hA : ∀ i, IsPreconnected (A i)) :
    ((fun x => connectedComponentIn (⋃ i, A i) x) '' ⋃ i, A i).Finite := by
  classical
  rw [Set.image_iUnion]
  refine Set.finite_iUnion fun i => ?_
  rcases (A i).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, Set.image_empty]
    exact Set.finite_empty
  · refine (Set.finite_singleton (connectedComponentIn (⋃ i, A i) y)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact connectedComponentIn_eq ((hA i).subset_connectedComponentIn hx (Set.subset_iUnion A i) hy)

variable {X : Type*} [TopologicalSpace X] {k : ℕ → Bool} {M : ℕ → Set X}

/-- All sets of a defining sequence have finitely many components. -/
theorem IsDefiningSequence.finite (h : IsDefiningSequence k M) (n : ℕ) :
    ((fun x => connectedComponentIn (M n) x) '' M n).Finite := by
  induction n with
  | zero => exact h.finite_components
  | succ n ih =>
    have := ih.to_subtype
    choose x hx hC using fun C : (fun x => connectedComponentIn (M n) x) '' M n => C.2
    choose e he hr hd using fun C => h.exists_isStandardDouble n (x C) (hx C)
    choose hi ι hι hι' d hde hdr using fun C => (hd C).exists_eq
    have h1 : M (n + 1) = ⋃ p : Σ C, ι C, e p.1 '' Set.range (d p.1 p.2) := by
      ext y
      rw [Set.mem_iUnion]
      constructor
      · intro hy
        have hy' : y ∈ M n := h.antitone n.le_succ hy
        let C : (fun x => connectedComponentIn (M n) x) '' M n := ⟨_, y, hy', rfl⟩
        have h0 : connectedComponentIn (M n) (x C) = connectedComponentIn (M n) y := hC C
        have h2 : y ∈ Set.range (e C) := by
          rw [hr C, h0]
          exact mem_connectedComponentIn hy'
        obtain ⟨z, hz⟩ := h2
        have h3 : z ∈ e C ⁻¹' M (n + 1) := by rwa [Set.mem_preimage, hz]
        rw [hdr C] at h3
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h3
        exact ⟨⟨C, i⟩, z, hi, hz⟩
      · rintro ⟨⟨C, i⟩, z, hz, rfl⟩
        have h3 : z ∈ e C ⁻¹' M (n + 1) := by
          rw [hdr C]
          exact Set.mem_iUnion.2 ⟨i, hz⟩
        exact h3
    have := preconnectedSpace_solidTorus
    rw [h1]
    exact finite_components_iUnion fun p =>
      (isPreconnected_range (hde p.1 p.2).continuous).image _ (he p.1).continuous.continuousOn

/-- The sets of a defining sequence are compact. -/
theorem IsDefiningSequence.isCompact (h : IsDefiningSequence k M) (n : ℕ) : IsCompact (M n) := by
  have h1 : M n = ⋃₀ ((fun x => connectedComponentIn (M n) x) '' M n) := by
    refine Set.Subset.antisymm (fun x hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩) ?_
    rintro x ⟨_, ⟨y, -, rfl⟩, hx⟩
    exact connectedComponentIn_subset _ _ hx
  rw [h1]
  refine (h.finite n).isCompact_sUnion ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, hr, -⟩ := h.exists_isStandardDouble n x hx
  simp only
  rw [← hr]
  exact isCompact_range he.continuous

/-! ### The weights -/

theorem bingWeight_succ (k : ℕ → Bool) (n : ℕ) : bingWeight k (n + 1) = bingWeight k n +
    if k n = true then (1 / 2) ^ {j ∈ Finset.range n | k j = false}.card else 0 := by
  rw [bingWeight, bingWeight, Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]

theorem card_whitehead_succ (k : ℕ → Bool) (n : ℕ) :
    {j ∈ Finset.range (n + 1) | k j = false}.card =
      {j ∈ Finset.range n | k j = false}.card + if k n = false then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

end Published3.BingWhitehead

end
