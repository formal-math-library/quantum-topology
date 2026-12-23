import Canon.Lemmas.Links2.Proofs.VectorConfiguration.ConeTriangulation
import Canon.Lemmas.SpineCalculus.Filling.FlipStep
import Canon.Published2.VectorConfiguration.Flip

/-!
# Flips of triangulated cones

In the filling of spines a flip exchanges the diagonal of a convex quadrilateral that consists of
two triangles of a triangulated cone.  In general a flip exchanges the two triangulations of a
circuit of a vector configuration.  The first kind of flip is the second one for circuits with two
vectors in each part.  For a configuration of rank three these are all flips between triangulations
with the same vectors; the remaining ones insert or remove a vector.

## Main results

* `Published2.Links.VectorConfiguration.isFlip_of_isFlip`: exchanges of diagonals are flips.
* `Published2.Links.VectorConfiguration.exists_isFlip_iff`: in rank three they are the flips that
  keep the set of vectors in use.
-/

noncomputable section

namespace Published2.Links.VectorConfiguration

open Published2.VectorConfiguration SpineCalculus.Filling

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V] {w : ι → V} {A : Finset ι}
  {T T' : Finset (Finset ι)}

/-- The proper subsets of a pair. -/
private theorem ssubset_pair_iff {x y : ι} (hxy : x ≠ y) {Q : Finset ι} :
    Q ⊂ {x, y} ↔ Q ⊆ {x} ∨ Q ⊆ {y} := by
  constructor
  · intro h
    obtain ⟨z, hz, hzQ⟩ := Finset.exists_of_ssubset h
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact .inr fun u hu => (Finset.mem_insert.1 (h.1 hu)).resolve_left fun e => hzQ (e ▸ hu)
    · rw [Finset.mem_singleton.1 hz] at hzQ
      refine .inl fun u hu => Finset.mem_singleton.2 ((Finset.mem_insert.1 (h.1 hu)).resolve_right
        fun e => hzQ (Finset.mem_singleton.1 e ▸ hu))
  · rintro (h | h)
    · exact h.trans_ssubset ⟨by simp, fun h => hxy (Finset.mem_singleton.1 (h (by simp))).symm⟩
    · exact h.trans_ssubset ⟨by simp, fun h => hxy (Finset.mem_singleton.1 (h (by simp)))⟩

/-- A set between a pair and a triple is the pair or the triple. -/
private theorem eq_union_inter {C p : Finset ι} {x : ι} (h : p ⊆ C) (h' : C ⊆ insert x p) :
    C = p ∪ C ∩ {x} ∪ ∅ := by
  ext u
  have h1 := @h u
  have h2 := @h' u
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_inter,
    Finset.notMem_empty, or_false] at h1 h2 ⊢
  tauto

/-- The triples that consist of a given set and a proper subset of a pair. -/
private theorem exists_ssubset_pair_iff {x y : ι} {p s : Finset ι} (hxy : x ≠ y) (hs : s.card = 3)
    (hx : (insert x p).card = 3) (hy : (insert y p).card = 3) :
    (∃ Q ⊂ {x, y}, ∃ E ∈ ({∅} : Set (Finset ι)), s = p ∪ Q ∪ E) ↔
      s = insert x p ∨ s = insert y p := by
  have key : ∀ {z : ι} {Q : Finset ι}, Q ⊆ {z} → p ∪ Q ∪ ∅ ⊆ insert z p := fun h => by
    rw [Finset.union_empty, Finset.insert_eq, Finset.union_comm]
    exact Finset.union_subset_union_left h
  constructor
  · rintro ⟨Q, hQ, _, rfl, rfl⟩
    exact ((ssubset_pair_iff hxy).1 hQ).imp
      (fun h => Finset.eq_of_subset_of_card_le (key h) (by rw [hs, hx]))
      fun h => Finset.eq_of_subset_of_card_le (key h) (by rw [hs, hy])
  · rintro (rfl | rfl)
    · exact ⟨{x}, (ssubset_pair_iff hxy).2 (.inl subset_rfl), ∅, rfl, by
        rw [Finset.union_empty, Finset.union_comm, Finset.insert_eq]⟩
    · exact ⟨{y}, (ssubset_pair_iff hxy).2 (.inr subset_rfl), ∅, rfl, by
        rw [Finset.union_empty, Finset.union_comm, Finset.insert_eq]⟩

/-- A set that does not contain a pair misses one of its members. -/
private theorem notMem_or_notMem {C : Finset ι} {x y : ι} (h : ¬{x, y} ⊆ C) : x ∉ C ∨ y ∉ C := by
  rwa [← not_and_or, ← Finset.singleton_subset_iff (a := y), ← Finset.insert_subset_iff]

/-- A set that misses a member of a larger set. -/
private theorem subset_of_notMem {C s t : Finset ι} {z : ι} (hC : C ⊆ s) (hz : z ∉ C)
    (hs : s ⊆ insert z t) : C ⊆ t :=
  (Finset.subset_insert_iff_of_notMem hz).1 (hC.trans hs)

/-- Only two triangles of a triangulation have a common edge inside the cone. -/
theorem eq_or_eq_of_pair_subset (hT : IsConeTriangulation w A T) {a b c d : ι} (hac : a ≠ c)
    (hb : b ∉ ({a, c} : Finset ι)) (hd : d ∉ ({a, c} : Finset ι)) (h1 : {a, b, c} ∈ T)
    (h2 : {a, c, d} ∈ T) {α β γ : ℝ} (hβ : 0 < β) (e : w d = α • w a - β • w b + γ • w c)
    {s : Finset ι} (hs : s ∈ T) (h : {a, c} ⊆ s) : s = {a, b, c} ∨ s = {a, c, d} := by
  have hb' : insert b ({a, c} : Finset ι) = {a, b, c} := Finset.insert_comm _ _ _
  have hd' : insert d ({a, c} : Finset ι) = {a, c, d} := by
    rw [Finset.insert_comm, Finset.pair_comm]
  have hcard : s.card = 3 := by
    rw [hT.card_eq hs, ← hT.card_eq h1, ← hb', Finset.card_insert_of_notMem hb,
      Finset.card_pair hac]
  obtain ⟨x, hx, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨h, by rw [hcard, Finset.card_pair hac]⟩
  obtain ⟨φ, hφb, hφ⟩ := hT.exists_form h1 (t := {a, c}) (b := b)
    (hb' ▸ Finset.subset_insert _ _) (by simp) hb
  have hφd : φ (w d) = -β := by simp [e, hφb, hφ a, hφ c]
  rcases lt_trichotomy (φ (w x)) 0 with h0 | h0 | h0
  · right
    rw [← hd', hT.eq_of_same_side hx hd hs (hd' ▸ h2) (φ := -φ) (fun i hi => by simp [hφ i hi])
      (by simpa using h0) (by simpa [hφd] using hβ)]
  · exfalso
    have hmem : w b ∈ Submodule.span ℝ (w '' (insert x {a, c} : Finset ι)) := by
      rw [hT.span_eq _ hs]
      exact Submodule.subset_span ⟨b, hT.subset _ h1 (by simp), rfl⟩
    have : Submodule.span ℝ (w '' (insert x {a, c} : Finset ι)) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h0
      · exact hφ i hi
    exact one_ne_zero (hφb.symm.trans (this hmem))
  · left
    rw [← hb', hT.eq_of_same_side hx hb hs (hb' ▸ h1) hφ h0 (hφb ▸ one_pos)]

/-- **The flips of the proofs are flips.**  A flip of a triangulation by maximal cells in the sense
of the proofs is a flip in the official sense of the triangulation with the cells of all dimensions.
-/
theorem isFlip_of_isFlip {q : Fin 4 → ι} (hT : IsConeTriangulation w A T)
    (h : SpineCalculus.Filling.IsFlip w T T' q) :
    Published2.VectorConfiguration.IsFlip ℝ w {C | ∃ s ∈ T, C ⊆ s} {C | ∃ s ∈ T', C ⊆ s} := by
  have hT' := h.isConeTriangulation hT
  obtain ⟨hinj, hold, heq, α, β, γ, hα, hβ, hγ, e⟩ := h
  have hne : ∀ i j, i ≠ j → q i ≠ q j := fun _ _ => hinj.ne
  have hab := hne 0 1 (by decide)
  have hac := hne 0 2 (by decide)
  have had := hne 0 3 (by decide)
  have hbc := hne 1 2 (by decide)
  have hbd := hne 1 3 (by decide)
  have hcd := hne 2 3 (by decide)
  have h1 : {q 0, q 1, q 2} ∈ T := hold (by simp [oldPair])
  have h2 : {q 0, q 2, q 3} ∈ T := hold (by simp [oldPair])
  have hmem : ∀ s, s ∈ T' ↔ s ∈ T ∧ s ≠ {q 0, q 1, q 2} ∧ s ≠ {q 0, q 2, q 3} ∨
      s = {q 0, q 1, q 3} ∨ s = {q 1, q 2, q 3} := fun s => by
    simp only [heq, oldPair, newPair, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or, ne_eq]
  generalize q 0 = a at *
  generalize q 1 = b at *
  generalize q 2 = c at *
  generalize q 3 = d at *
  have h3 : {a, b, d} ∈ T' := (hmem _).2 (.inr (.inl rfl))
  have h4 : {b, c, d} ∈ T' := (hmem _).2 (.inr (.inr rfl))
  have hpair : ∀ s ∈ T, {a, c} ⊆ s → s = {a, b, c} ∨ s = {a, c, d} := fun s hs h =>
    eq_or_eq_of_pair_subset hT hac (by simp [hab.symm, hbc]) (by simp [had.symm, hcd.symm]) h1 h2 hβ
      e hs h
  refine ⟨{b, d}, {a, c}, {∅}, ⟨by simp, ?_, ?_, fun C hC => ?_⟩, by simp, ⟨_, h1, ?_⟩, by simp,
    ?_, ?_⟩
  · simp [hab, hbc.symm, had, hcd]
  · refine ⟨fun j => if j = a then α else if j = b then β else if j = c then γ else 1, ?_, ?_⟩
    · intro j _
      dsimp only
      split_ifs <;> first | assumption | exact one_pos
    · rw [Finset.sum_pair hbd, Finset.sum_pair hac]
      simp only [hab.symm, hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm, if_true, if_false, e,
        one_smul]
      abel
  · obtain ⟨z, hz, hzC⟩ := Finset.exists_of_ssubset hC
    have hsub : ∀ {s : Finset ι}, {b, d} ∪ {a, c} ⊆ insert z s → LinearIndepOn ℝ w (s : Set ι) →
        LinearIndepOn ℝ w (C : Set ι) := fun h hs =>
      hs.mono (Finset.coe_subset.2 (subset_of_notMem hC.1 hzC h))
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl) | rfl | rfl
    · exact hsub (by simp [Finset.insert_subset_iff]) (hT.indep _ h2)
    · exact hsub (by simp [Finset.insert_subset_iff]) (hT.indep _ h1)
    · exact hsub (by simp [Finset.insert_subset_iff]) (hT'.indep _ h4)
    · exact hsub (by simp [Finset.insert_subset_iff]) (hT'.indep _ h3)
  · simp [Finset.insert_subset_iff]
  · ext C
    constructor
    · rintro ⟨⟨s, hs, hCs⟩, hC⟩
      rcases hpair s hs (hC.trans hCs) with rfl | rfl
      · exact ⟨C ∩ {b}, (ssubset_pair_iff hbd).2 (.inl Finset.inter_subset_right), ∅, rfl,
          eq_union_inter hC (hCs.trans (by simp [Finset.insert_subset_iff]))⟩
      · exact ⟨C ∩ {d}, (ssubset_pair_iff hbd).2 (.inr Finset.inter_subset_right), ∅, rfl,
          eq_union_inter hC (hCs.trans (by simp [Finset.insert_subset_iff]))⟩
    · rintro ⟨Q, hQ, _, rfl, rfl⟩
      rw [Finset.union_empty]
      refine ⟨?_, Finset.subset_union_left⟩
      rcases (ssubset_pair_iff hbd).1 hQ with h | h
      · exact ⟨_, h1, Finset.union_subset (by simp [Finset.insert_subset_iff]) (h.trans (by simp))⟩
      · exact ⟨_, h2, Finset.union_subset (by simp [Finset.insert_subset_iff]) (h.trans (by simp))⟩
  · ext C
    constructor
    · rintro ⟨s, hs, hCs⟩
      by_cases hsT : s ∈ T ∧ s ≠ {a, b, c} ∧ s ≠ {a, c, d}
      · exact .inl ⟨⟨s, hsT.1, hCs⟩, fun h => (hpair s hsT.1 (h.trans hCs)).elim hsT.2.1 hsT.2.2⟩
      replace hs := ((hmem s).1 hs).resolve_left hsT
      by_cases hP : {b, d} ⊆ C
      · right
        rcases hs with rfl | rfl
        · exact ⟨C ∩ {a}, (ssubset_pair_iff hac).2 (.inl Finset.inter_subset_right), ∅, rfl,
            eq_union_inter hP hCs⟩
        · exact ⟨C ∩ {c}, (ssubset_pair_iff hac).2 (.inr Finset.inter_subset_right), ∅, rfl,
            eq_union_inter hP (hCs.trans (by simp [Finset.insert_subset_iff]))⟩
      · refine .inl ⟨?_, fun h => ?_⟩
        · rcases notMem_or_notMem hP with h | h
          · exact ⟨_, h2, subset_of_notMem hCs h (by
              rcases hs with rfl | rfl <;> simp [Finset.insert_subset_iff])⟩
          · exact ⟨_, h1, subset_of_notMem hCs h (by
              rcases hs with rfl | rfl <;> simp [Finset.insert_subset_iff])⟩
        · have h := h.trans hCs
          rcases hs with rfl | rfl
          · simpa [hac.symm, hbc.symm, hcd] using h (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self c))
          · simpa [hab, hac, had] using h (Finset.mem_insert_self a _)
    · rintro (⟨⟨s, hs, hCs⟩, hn⟩ | ⟨M, hM, _, rfl, rfl⟩)
      · by_cases hsT : s ≠ {a, b, c} ∧ s ≠ {a, c, d}
        · exact ⟨s, (hmem s).2 (.inl ⟨hs, hsT⟩), hCs⟩
        rw [not_and_or, not_ne_iff, not_ne_iff] at hsT
        rcases notMem_or_notMem hn with h | h
        · exact ⟨_, h4, subset_of_notMem hCs h (by
            rcases hsT with rfl | rfl <;> simp [Finset.insert_subset_iff])⟩
        · exact ⟨_, h3, subset_of_notMem hCs h (by
            rcases hsT with rfl | rfl <;> simp [Finset.insert_subset_iff])⟩
      · rw [Finset.union_empty]
        rcases (ssubset_pair_iff hac).1 hM with h | h
        · exact ⟨_, h3, Finset.union_subset (by simp) (h.trans (by simp))⟩
        · exact ⟨_, h4, Finset.union_subset (by simp [Finset.insert_subset_iff])
            (h.trans (by simp))⟩

omit [DecidableEq ι] in
/-- The members of a triangulation by maximal cells are the cells with as many vectors as the
dimension of the span. -/
private theorem mem_iff_card (hT : IsConeTriangulation w A T) {s : Finset ι} : s ∈ T ↔
    (∃ t ∈ T, s ⊆ t) ∧ s.card = Module.finrank ℝ (Submodule.span ℝ (w '' A)) :=
  ⟨fun h => ⟨⟨s, h, subset_rfl⟩, hT.card_eq h⟩, fun ⟨⟨_, ht, hst⟩, h⟩ =>
    Finset.eq_of_subset_of_card_le hst (by rw [h, hT.card_eq ht]) ▸ ht⟩

/-- The two parts of a circuit are not both cells of a triangulation. -/
private theorem not_subset_of_isCircuit (hT : IsConeTriangulation w A T) {P N : Finset ι}
    (hc : IsCircuit ℝ w P N) (hN : N.Nonempty) (h : ∃ s ∈ T, N ⊆ s) : ¬∃ s ∈ T, P ⊆ s := by
  rintro ⟨t, ht, hPt⟩
  obtain ⟨s, hs, hNs⟩ := h
  obtain ⟨n, hn⟩ := hN
  obtain ⟨c, hpos, hsum⟩ := hc.exists_sum_eq
  have key : ∀ {B C : Finset ι}, B ⊆ C → B ⊆ P ∪ N →
      IsWeights C (∑ j ∈ B, Finsupp.single j (c j)) := fun hB hB' =>
    Finset.sum_induction _ (IsWeights _) (fun _ _ => IsWeights.add) ⟨fun _ => le_rfl, by simp⟩
      fun j hj => isWeights_single (hB hj) (hpos j (hB' hj)).le
  have h := DFunLike.congr_fun (hT.unique t ht s hs _ _ (key hPt Finset.subset_union_left)
    (key hNs Finset.subset_union_right) (by simpa using hsum)) n
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero fun j hj => ?_,
    Finset.sum_eq_single_of_mem n hn fun j _ hj => by rw [Finsupp.single_apply, if_neg hj],
    Finsupp.single_eq_same] at h
  · exact (hpos n (Finset.mem_union_right _ hn)).ne h
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact Finset.disjoint_left.1 hc.disjoint hj hn

/-- A circuit that exchanges two triangulations of a configuration of rank three with the same
vectors has two vectors in each part. -/
private theorem card_eq_two (hT : IsConeTriangulation w A T) (hT' : IsConeTriangulation w A T')
    (h3 : Module.finrank ℝ (Submodule.span ℝ (w '' A)) = 3) {P N : Finset ι}
    (hc : IsCircuit ℝ w P N) (hN : ∃ s ∈ T, N ⊆ s) (hP : ∃ s ∈ T', P ⊆ s)
    (hPT : ¬∃ s ∈ T, P ⊆ s) (hNT : ¬∃ s ∈ T', N ⊆ s)
    (hv : ∀ j, (∃ s ∈ T, j ∈ s) ↔ ∃ s ∈ T', j ∈ s) : P.card = 2 ∧ N.card = 2 := by
  obtain ⟨s, hs, hNs⟩ := hN
  obtain ⟨s', hs', hPs'⟩ := hP
  have key : ∀ {C : Finset ι} {S S' : Finset (Finset ι)}, (∃ s ∈ S, C ⊆ s) → (∃ s, s ∈ S') →
      (∀ j, (∃ s ∈ S, j ∈ s) → ∃ s ∈ S', j ∈ s) → (¬∃ s ∈ S', C ⊆ s) → 2 ≤ C.card := by
    rintro C S S' ⟨s, hs, hCs⟩ ⟨s', hs'⟩ hv hn
    by_contra! h
    rcases C.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact hn ⟨s', hs', Finset.empty_subset _⟩
    · obtain ⟨t, ht, hjt⟩ := hv j ⟨s, hs, hCs hj⟩
      exact hn ⟨t, ht, fun k hk => Finset.card_le_one.1 (Nat.lt_succ_iff.1 h) j hj k hk ▸ hjt⟩
  have hP2 := key ⟨s', hs', hPs'⟩ ⟨s, hs⟩ (fun j => (hv j).2) hPT
  have hN2 := key ⟨s, hs, hNs⟩ ⟨s', hs'⟩ (fun j => (hv j).1) hNT
  have h4 : (P ∪ N).card ≤ 4 := by
    obtain ⟨x, hx⟩ := hc.nonempty
    have hi := hc.linearIndepOn _ (Finset.erase_ssubset hx)
    have h := finrank_span_eq_card hi.linearIndependent
    rw [← Set.image_eq_range w] at h
    have hle : Submodule.span ℝ (w '' ((P ∪ N).erase x : Finset ι)) ≤ Submodule.span ℝ (w '' A) :=
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 ((Finset.erase_subset _ _).trans
        (Finset.union_subset (hPs'.trans (hT'.subset _ hs')) (hNs.trans (hT.subset _ hs))))))
    have : FiniteDimensional ℝ (Submodule.span ℝ (w '' A)) :=
      FiniteDimensional.span_of_finite ℝ (A.finite_toSet.image w)
    have := Submodule.finrank_mono hle
    rw [h, h3, show Fintype.card ((P ∪ N).erase x : Set ι) = ((P ∪ N).erase x).card from
      Fintype.card_coe _, Finset.card_erase_of_mem hx] at this
    omega
  rw [Finset.card_union_of_disjoint hc.disjoint] at h4
  omega

/-- **The flips of the proofs are the flips that keep the vectors.**  Let `T` and `T'` be
triangulations by maximal cells of a configuration of vectors that span a space of dimension three.
They differ by a flip in the sense of the proofs exactly when the triangulations with the cells of
all dimensions differ by a flip in the official sense and `T` and `T'` use the same vectors. -/
theorem exists_isFlip_iff (hT : IsConeTriangulation w A T) (hT' : IsConeTriangulation w A T')
    (h3 : Module.finrank ℝ (Submodule.span ℝ (w '' A)) = 3) :
    (∃ q, SpineCalculus.Filling.IsFlip w T T' q) ↔
      Published2.VectorConfiguration.IsFlip ℝ w {C | ∃ s ∈ T, C ⊆ s} {C | ∃ s ∈ T', C ⊆ s} ∧
        ∀ j, (∃ s ∈ T, j ∈ s) ↔ ∃ s ∈ T', j ∈ s := by
  constructor
  · rintro ⟨q, h⟩
    refine ⟨isFlip_of_isFlip hT h, fun j => ?_⟩
    have key : (∃ s ∈ oldPair q, j ∈ s) ↔ ∃ s ∈ newPair q, j ∈ s := by
      simp only [oldPair, newPair, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left]
      tauto
    have hmem : ∀ s, s ∈ T' ↔ s ∈ T ∧ s ∉ oldPair q ∨ s ∈ newPair q := fun s => by
      rw [h.eq_union, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨s, hs, hj⟩
      by_cases hsq : s ∈ oldPair q
      · obtain ⟨t, ht, hjt⟩ := key.1 ⟨s, hsq, hj⟩
        exact ⟨t, (hmem t).2 (.inr ht), hjt⟩
      · exact ⟨s, (hmem s).2 (.inl ⟨hs, hsq⟩), hj⟩
    · rintro ⟨s, hs, hj⟩
      rcases (hmem s).1 hs with hs | hs
      · exact ⟨s, hs.1, hj⟩
      · obtain ⟨t, ht, hjt⟩ := key.2 ⟨s, hs, hj⟩
        exact ⟨t, h.old_subset ht, hjt⟩
  · rintro ⟨⟨P, N, L, hc, hN, hNT, hL, hcell, hnew⟩, hv⟩
    -- the link of the circuit has the empty set as a member
    obtain ⟨Q, hQ, E, hE, hQE⟩ := hcell.subset ⟨hNT, subset_rfl⟩
    have hE0 : E = ∅ := Finset.eq_empty_of_forall_notMem fun j hj =>
      Finset.disjoint_left.1 (hL E hE) hj (Finset.mem_union_right _
        (hQE ▸ Finset.mem_union_right _ hj))
    subst hE0
    have hP : P.Nonempty := Finset.empty_ssubset.1 ((Finset.empty_subset Q).trans_ssubset hQ)
    have hPT := not_subset_of_isCircuit hT hc hN hNT
    have hP' : ∃ s ∈ T', P ⊆ s := hnew.symm.subset
      (.inr ⟨∅, Finset.empty_ssubset.2 hN, ∅, hE, by simp⟩)
    have hNT' : ¬∃ s ∈ T', N ⊆ s := fun h => by
      rcases hnew.subset h with ⟨-, h⟩ | ⟨M, hM, E, hE, h⟩
      · exact h subset_rfl
      · obtain ⟨p, hp⟩ := hP
        exact Finset.disjoint_left.1 hc.disjoint hp (h ▸ by simp [hp])
    obtain ⟨hP2, hN2⟩ := card_eq_two hT hT' h3 hc hNT hP' hPT hNT' hv
    obtain ⟨b, d, hbd, rfl⟩ := Finset.card_eq_two.1 hP2
    obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.1 hN2
    obtain ⟨⟨hab, had⟩, hcb, hcd⟩ : (a ≠ b ∧ a ≠ d) ∧ c ≠ b ∧ c ≠ d := by simpa using hc.disjoint
    have hcard : ∀ {x y z : ι}, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset ι).card = 3 :=
      fun h1 h2 h3 => Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
    -- the link has no other member
    have hL0 : L = {∅} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hE, fun E hE => ?_⟩
      obtain ⟨⟨s, hs, hsub⟩, -⟩ := hcell.symm.subset
        ⟨{b}, (ssubset_pair_iff hbd).2 (.inl subset_rfl), E, hE, rfl⟩
      have h := Finset.card_le_card hsub
      rw [hT.card_eq hs, h3, Finset.card_union_of_disjoint, Finset.union_comm, ← Finset.insert_eq,
        hcard hab.symm hcb.symm hac] at h
      · exact Finset.card_eq_zero.1 (by omega)
      · exact ((hL E hE).mono_right (Finset.union_subset Finset.subset_union_right
          (by simp))).symm
    subst hL0
    -- the triangles of the two triangulations
    have hold : ∀ s, s.card = 3 → (s ∈ T ∧ {a, c} ⊆ s ↔ s = insert b {a, c} ∨
        s = insert d {a, c}) := fun s hs => by
      rw [← exists_ssubset_pair_iff hbd hs (hcard hab.symm hcb.symm hac)
        (hcard had.symm hcd.symm hac), mem_iff_card hT, h3, and_iff_left hs]
      exact Set.ext_iff.1 hcell s
    have hnew3 : ∀ s, s.card = 3 → (s ∈ T' ↔ s ∈ T ∧ ¬{a, c} ⊆ s ∨ s = insert a {b, d} ∨
        s = insert c {b, d}) := fun s hs => by
      rw [← exists_ssubset_pair_iff hac hs (hcard hab had hbd) (hcard hcb hcd hbd),
        mem_iff_card hT', mem_iff_card hT, h3, and_iff_left hs, and_iff_left hs]
      exact Set.ext_iff.1 hnew s
    have holdPair : oldPair ![a, b, c, d] = {insert b {a, c}, insert d {a, c}} := by
      simp [oldPair, Finset.insert_comm b, Finset.insert_comm d, Finset.pair_comm d]
    have hnewPair : newPair ![a, b, c, d] = {insert a {b, d}, insert c {b, d}} := by
      simp [newPair, Finset.insert_comm c]
    have h3' : ∀ s ∈ T', s.card = 3 := fun s hs => h3 ▸ hT'.card_eq hs
    replace h3 : ∀ s ∈ T, s.card = 3 := fun s hs => h3 ▸ hT.card_eq hs
    obtain ⟨k, hk, e⟩ := hc.exists_sum_eq
    rw [Finset.sum_pair hbd, Finset.sum_pair hac] at e
    have hkd := hk d (by simp)
    refine ⟨![a, b, c, d], ?_, ?_, ?_, k a / k d, k b / k d, k c / k d,
      div_pos (hk a (by simp)) hkd, div_pos (hk b (by simp)) hkd, div_pos (hk c (by simp)) hkd, ?_⟩
    · rw [← List.nodup_ofFn]
      simpa [List.ofFn_succ] using ⟨⟨hab, hac, had⟩, ⟨hcb.symm, hbd⟩, hcd⟩
    · rw [holdPair]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨((hold _ (hcard hab.symm hcb.symm hac)).2 (.inl rfl)).1,
        ((hold _ (hcard had.symm hcd.symm hac)).2 (.inr rfl)).1⟩
    · ext s
      rw [holdPair, hnewPair]
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hs : s.card = 3
      · rw [hnew3 s hs, ← hold s hs]
        exact or_congr_left (and_congr_right fun h => by rw [and_iff_right h])
      · refine iff_of_false (fun h => hs (h3' s h)) ?_
        rintro (⟨h, -⟩ | rfl | rfl)
        exacts [hs (h3 s h), hs (hcard hab had hbd), hs (hcard hcb hcd hbd)]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hd : w d = (k d)⁻¹ • (k a • w a + k c • w c - k b • w b) := by
        rw [← e, add_sub_cancel_left, inv_smul_smul₀ hkd.ne']
      rw [hd]
      module

end Published2.Links.VectorConfiguration
