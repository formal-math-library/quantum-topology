import Canon.Lemmas.Links2.VectorConfiguration.Triangulation
import Canon.Published2.VectorConfiguration.Flip
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Flips preserve triangulations

In terms of coefficients, a set of cells is a triangulation when every vector of the cone has
exactly one expression with non-negative coefficients whose support is a cell. A flip on a circuit
moves these expressions along the linear relation of the circuit.
-/

namespace Published2.VectorConfiguration

open PointedCone Finsupp

variable {𝕜 J V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] {v : J → V} {A : Set J} {T T' : Set (Finset J)} {x : V}

theorem mem_hull_finset_iff {C : Finset J} : x ∈ hull 𝕜 (v '' C) ↔
    ∃ g : J →₀ 𝕜, (∀ j, 0 ≤ g j) ∧ g.support ⊆ C ∧ linearCombination 𝕜 v g = x := by
  classical
  rw [mem_hull_image_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨indicator C fun j _ ↦ c j, fun j ↦ ?_, support_indicator_subset C _, ?_⟩
    · rw [indicator_apply]
      split_ifs with h
      exacts [hc j h, le_rfl]
    · rw [linearCombination_apply,
        sum_of_support_subset _ (support_indicator_subset C _) _ (by simp)]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [indicator_of_mem hj]
  · rintro ⟨g, hg, hC, rfl⟩
    refine ⟨g, fun j _ ↦ hg j, ?_⟩
    rw [linearCombination_apply, sum_of_support_subset _ hC _ (by simp)]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem eq_of_linearIndepOn {C : Finset J} (hC : LinearIndepOn 𝕜 v (C : Set J)) {f g : J →₀ 𝕜}
    (hf : f.support ⊆ C) (hg : g.support ⊆ C)
    (h : linearCombination 𝕜 v f = linearCombination 𝕜 v g) : f = g :=
  sub_eq_zero.1 (linearIndepOn_iff.1 hC (f - g) (Submodule.sub_mem _
    ((mem_supported _ _).2 (Finset.coe_subset.2 hf))
    ((mem_supported _ _).2 (Finset.coe_subset.2 hg)))
    (by rw [map_sub, h, sub_self]))

/-- A triangulation gives every vector of the cone a unique expression. -/
theorem isTriangulation_iff_existsUnique : IsTriangulation 𝕜 v A T ↔
    T.Finite ∧ (∀ C ∈ T, (C : Set J) ⊆ A ∧ ∀ D ⊆ C, D ∈ T) ∧ ∀ x ∈ hull 𝕜 (v '' A),
      ∃! g : J →₀ 𝕜, (∀ j, 0 ≤ g j) ∧ g.support ∈ T ∧ linearCombination 𝕜 v g = x := by
  constructor
  · intro h
    refine ⟨h.finite, fun C hC ↦ ⟨h.subset C hC, h.mem_of_subset C hC⟩, fun x hx ↦ ?_⟩
    obtain ⟨C, hC, hxC⟩ := h.cover x hx
    obtain ⟨g, hg, hgC, rfl⟩ := mem_hull_finset_iff.1 hxC
    refine ⟨g, ⟨hg, h.mem_of_subset C hC _ hgC, rfl⟩, ?_⟩
    rintro f ⟨hf, hfT, hfg⟩
    have := h.inter _ hfT C hC ⟨mem_hull_finset_iff.2 ⟨f, hf, subset_rfl, hfg⟩, hxC⟩
    classical
    rw [← Finset.coe_inter] at this
    obtain ⟨e, he, heC, heg⟩ := mem_hull_finset_iff.1 this
    rw [eq_of_linearIndepOn (h.linearIndepOn _ hfT) subset_rfl (heC.trans Finset.inter_subset_left)
      (hfg.trans heg.symm)]
    exact eq_of_linearIndepOn (h.linearIndepOn C hC) (heC.trans Finset.inter_subset_right) hgC heg
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, fun C hC ↦ (h₂ C hC).1, fun C hC ↦ ?_, fun C hC ↦ (h₂ C hC).2, fun x hx ↦ ?_,
      fun C hC D hD x hx ↦ ?_⟩
    · refine linearIndepOn_iff.2 fun l hl hl0 ↦ ?_
      have hlC : l.support ⊆ C := Finset.coe_subset.1 ((mem_supported _ _).1 hl)
      let g : J →₀ 𝕜 := l.mapRange (|·|) abs_zero
      have hgC : g.support ⊆ C := (support_mapRange (hf := abs_zero)).trans hlC
      classical
      have := (h₃ (linearCombination 𝕜 v g) (Submodule.span_mono (Set.image_mono (h₂ C hC).1)
        (mem_hull_finset_iff.2 ⟨g, fun j ↦ abs_nonneg _, hgC, rfl⟩))).unique
        (y₁ := g + l) (y₂ := g) ⟨fun j ↦ ?_, (h₂ C hC).2 _
          (support_add.trans (Finset.union_subset hgC hlC)), by rw [map_add, hl0, add_zero]⟩
        ⟨fun j ↦ abs_nonneg _, (h₂ C hC).2 _ hgC, rfl⟩
      · exact add_eq_left.1 this
      · rw [add_apply, mapRange_apply]
        exact neg_le_iff_add_nonneg.1 (neg_le_abs _)
    · obtain ⟨g, ⟨hg, hgT, rfl⟩, -⟩ := h₃ x hx
      exact ⟨_, hgT, mem_hull_finset_iff.2 ⟨g, hg, subset_rfl, rfl⟩⟩
    · obtain ⟨hxC, hxD⟩ := hx
      obtain ⟨g, hg, hgC, rfl⟩ := mem_hull_finset_iff.1 hxC
      obtain ⟨f, hf, hfD, hfg⟩ := mem_hull_finset_iff.1 hxD
      have := (h₃ _ (Submodule.span_mono (Set.image_mono (h₂ C hC).1) hxC)).unique
        ⟨hf, (h₂ D hD).2 _ hfD, hfg⟩ ⟨hg, (h₂ C hC).2 _ hgC, rfl⟩
      classical
      rw [← Finset.coe_inter]
      exact mem_hull_finset_iff.2 ⟨g, hg, Finset.subset_inter hgC (this ▸ hfD), rfl⟩

variable [DecidableEq J] {P N : Finset J} {L : Set (Finset J)}

/-- The linear relation of a circuit. -/
theorem IsCircuit.exists_relation (h : IsCircuit 𝕜 v P N) : ∃ r : J →₀ 𝕜,
    linearCombination 𝕜 v r = 0 ∧ (∀ j ∈ P, 0 < r j) ∧ (∀ j ∈ N, r j < 0) ∧
      ∀ j ∉ P ∪ N, r j = 0 := by
  obtain ⟨c, hc, hPN⟩ := h.exists_sum_eq
  refine ⟨indicator P (fun j _ ↦ c j) - indicator N fun j _ ↦ c j, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩
  · have key (C : Finset J) : linearCombination 𝕜 v (indicator C fun j _ ↦ c j) =
        ∑ j ∈ C, c j • v j := by
      rw [linearCombination_apply,
        sum_of_support_subset _ (support_indicator_subset C _) _ (by simp)]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [indicator_of_mem hj]
    rw [map_sub, key, key, hPN, sub_self]
  · rw [sub_apply, indicator_of_mem hj, indicator_of_notMem (Finset.disjoint_left.1 h.disjoint hj),
      sub_zero]
    exact hc j (Finset.mem_union_left _ hj)
  · rw [sub_apply, indicator_of_mem hj, indicator_of_notMem (Finset.disjoint_right.1 h.disjoint hj),
      zero_sub, neg_lt_zero]
    exact hc j (Finset.mem_union_right _ hj)
  · rw [Finset.mem_union, not_or] at hj
    rw [sub_apply, indicator_of_notMem hj.1, indicator_of_notMem hj.2, sub_zero]

/-- The two parts of a circuit are not both cells of a triangulation. -/
theorem IsCircuit.notMem (h : IsCircuit 𝕜 v P N) (hN : N.Nonempty) (hT : IsTriangulation 𝕜 v A T)
    (hPT : P ∈ T) : N ∉ T := by
  intro hNT
  obtain ⟨c, hc, hPN⟩ := h.exists_sum_eq
  have hx : ∑ j ∈ N, c j • v j ∈ hull 𝕜 (v '' N) :=
    mem_hull_image_iff.2 ⟨c, fun j hj ↦ (hc j (Finset.mem_union_right _ hj)).le, rfl⟩
  have hx' : ∑ j ∈ N, c j • v j ∈ hull 𝕜 (v '' P) :=
    mem_hull_image_iff.2 ⟨c, fun j hj ↦ (hc j (Finset.mem_union_left _ hj)).le, hPN⟩
  have := subset_of_pos_mem_hull (h := hT.inter P hPT N hNT ⟨hx', hx⟩) (hT.linearIndepOn N hNT)
    subset_rfl Set.inter_subset_right fun j hj ↦ hc j (Finset.mem_union_right _ hj)
  obtain ⟨n, hn⟩ := hN
  exact Finset.disjoint_left.1 h.disjoint (this hn).1 hn

/-- Coefficients can be moved along a relation until one of them vanishes. -/
theorem exists_shift (hN : N.Nonempty) {r g : J →₀ 𝕜} (hr : ∀ j ∈ N, r j < 0)
    (hr' : ∀ j ∉ N, 0 ≤ r j) (hg : ∀ j, 0 ≤ g j) (hgN : ∀ j ∈ N, 0 < g j) :
    ∃ s : 𝕜, 0 < s ∧ (∀ j, 0 ≤ (g + s • r) j) ∧ ∃ n ∈ N, (g + s • r) n = 0 := by
  obtain ⟨n, hn, hmin⟩ := N.exists_min_image (fun j ↦ g j / -r j) hN
  have hrn := neg_pos.2 (hr n hn)
  have hs : 0 < g n / -r n := div_pos (hgN n hn) hrn
  refine ⟨g n / -r n, hs, fun j ↦ ?_, n, hn, ?_⟩
  · rw [add_apply, smul_apply, smul_eq_mul]
    by_cases hj : j ∈ N
    · have := (le_div_iff₀ (neg_pos.2 (hr j hj))).1 (hmin j hj)
      linarith
    · exact add_nonneg (hg j) (mul_nonneg hs.le (hr' j hj))
  · rw [add_apply, smul_apply, smul_eq_mul]
    have := div_mul_cancel₀ (g n) hrn.ne'
    linarith

theorem support_shift {E Q : Finset J} {r g : J →₀ 𝕜} {s : 𝕜} (hr : ∀ j ∈ P, 0 < r j)
    (hr' : ∀ j ∉ P ∪ N, r j = 0) (hg : ∀ j, 0 ≤ g j) (hE : Disjoint E (P ∪ N)) (hQ : Q ⊆ P)
    (hgs : g.support = N ∪ Q ∪ E) (hs : 0 < s) :
    (g + s • r).support = P ∪ N.filter (fun j ↦ (g + s • r) j ≠ 0) ∪ E := by
  ext j
  rw [mem_support_iff]
  simp only [Finset.mem_union, Finset.mem_filter]
  have hE' : j ∈ E → ¬(j ∈ P ∨ j ∈ N) := fun hj ↦ by
    simpa using Finset.disjoint_left.1 hE hj
  by_cases hjP : j ∈ P
  · simp only [hjP, true_or, iff_true]
    rw [add_apply, smul_apply, smul_eq_mul]
    exact (add_pos_of_nonneg_of_pos (hg j) (mul_pos hs (hr j hjP))).ne'
  by_cases hjN : j ∈ N
  · have : j ∉ E := fun h ↦ hE' h (.inr hjN)
    simp [hjP, hjN, this]
  · have h := hr' j (by simp [hjP, hjN])
    have hjQ : j ∉ Q := fun h ↦ hjP (hQ h)
    have : g j ≠ 0 ↔ j ∈ E := by
      rw [← mem_support_iff, hgs]
      simp [hjN, hjQ]
    simp [hjP, hjN, h, this]

/-- **A flip of a triangulation is a triangulation.** -/
theorem IsFlip.isTriangulation (h : IsFlip 𝕜 v T T') (hT : IsTriangulation 𝕜 v A T)
    (hA : ∀ C ∈ T', (C : Set J) ⊆ A) : IsTriangulation 𝕜 v A T' := by
  obtain ⟨P, N, L, hc, hN, hNT, hL, h₁, rfl⟩ := h
  obtain ⟨r, hr0, hrP, hrN, hr⟩ := hc.exists_relation
  obtain ⟨hfin, hsub, hT'⟩ := isTriangulation_iff_existsUnique.1 hT
  have hL' {E} (hE : E ∈ L) {Q} (hQ : Q ⊂ P) : N ∪ Q ∪ E ∈ T :=
    (h₁.symm ▸ ⟨Q, hQ, E, hE, rfl⟩ : N ∪ Q ∪ E ∈ {C ∈ T | N ⊆ C}).1
  have hNn {M E} (hM : M ⊂ N) (hE : E ∈ L) : ¬N ⊆ P ∪ M ∪ E := fun h ↦ by
    refine hM.2 fun j hj ↦ ?_
    have h := h hj
    simp only [Finset.mem_union] at h
    obtain (h | h) | h := h
    exacts [(Finset.disjoint_left.1 hc.disjoint h hj).elim, h,
      (Finset.disjoint_left.1 (hL E hE) h (Finset.mem_union_right _ hj)).elim]
  have hP : ∅ ⊂ P := by
    obtain ⟨Q, hQ, -⟩ := (h₁ ▸ ⟨hNT, subset_rfl⟩ :
      N ∈ {C | ∃ Q ⊂ P, ∃ E ∈ L, C = N ∪ Q ∪ E})
    exact (Finset.empty_subset Q).trans_ssubset hQ
  have hLsub {E E'} (hE : E ∈ L) (h : E' ⊆ E) : E' ∈ L := by
    have h' : N ∪ E' ∈ T := hsub _ (hL' hE hP) |>.2 _ (by
      rw [Finset.union_empty]
      exact Finset.union_subset_union_right h)
    obtain ⟨Q, hQ, E'', hE'', h''⟩ := (h₁ ▸ ⟨h', Finset.subset_union_left⟩ :
      N ∪ E' ∈ {C | ∃ Q ⊂ P, ∃ E ∈ L, C = N ∪ Q ∪ E})
    suffices E' = E'' by rwa [this]
    ext j
    have k := Finset.ext_iff.1 h'' j
    simp only [Finset.mem_union] at k
    have k₁ : j ∈ E' → ¬(j ∈ P ∨ j ∈ N) := fun hj ↦ by
      simpa using Finset.disjoint_left.1 (hL E hE) (h hj)
    have k₂ : j ∈ E'' → ¬(j ∈ P ∨ j ∈ N) := fun hj ↦ by
      simpa using Finset.disjoint_left.1 (hL E'' hE'') hj
    have k₃ : j ∈ Q → j ∈ P := fun h ↦ hQ.1 h
    tauto
  refine isTriangulation_iff_existsUnique.2 ⟨?_, fun C hC ↦ ⟨hA C hC, ?_⟩, fun x hx ↦ ?_⟩
  · refine (hfin.subset (Set.sep_subset _ _)).union ?_
    have hLfin : L.Finite := (hfin.image (· \ N)).subset fun E hE ↦
      ⟨N ∪ ∅ ∪ E, hL' hE hP, by
        change (N ∪ ∅ ∪ E) \ N = E
        rw [Finset.union_empty, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint
          ((hL E hE).mono_right Finset.subset_union_right)]⟩
    refine (Set.Finite.image2 (fun M E ↦ P ∪ M ∪ E) N.powerset.finite_toSet hLfin).subset ?_
    rintro _ ⟨M, hM, E, hE, rfl⟩
    exact ⟨M, Finset.mem_coe.2 (Finset.mem_powerset.2 hM.1), E, hE, rfl⟩
  · obtain ⟨hC, hNC⟩ | ⟨M, hM, E, hE, rfl⟩ := hC
    · exact fun D hD ↦ .inl ⟨(hsub C hC).2 D hD, fun h ↦ hNC (h.trans hD)⟩
    · intro D hD
      by_cases hPD : P ⊆ D
      · refine .inr ⟨D ∩ M, (Finset.inter_subset_right).trans_ssubset hM, D ∩ E,
          hLsub hE Finset.inter_subset_right, ?_⟩
        rw [Finset.union_assoc, ← Finset.inter_union_distrib_left]
        ext j
        have h₁ : j ∈ P → j ∈ D := fun h ↦ hPD h
        have h₂ := fun h : j ∈ D ↦ hD h
        simp only [Finset.mem_union, Finset.mem_inter] at h₂ ⊢
        tauto
      · refine .inl ⟨(hsub _ (hL' hE (Q := D ∩ P) ⟨Finset.inter_subset_right, fun h ↦
          hPD (h.trans Finset.inter_subset_left)⟩)).2 D fun j hj ↦ ?_,
          fun h ↦ hNn hM hE (h.trans hD)⟩
        have h₂ := hD hj
        have h₃ : j ∈ M → j ∈ N := fun h ↦ hM.1 h
        simp only [Finset.mem_union, Finset.mem_inter] at h₂ ⊢
        tauto
  · have hr' : ∀ j ∉ N, 0 ≤ r j := fun j hj ↦ by
      by_cases hjP : j ∈ P
      exacts [(hrP j hjP).le, (hr j (by simp [hj, hjP])).ge]
    have hr'' : ∀ j ∉ P, 0 ≤ (-r) j := fun j hj ↦ by
      rw [neg_apply]
      by_cases hjN : j ∈ N
      exacts [(neg_pos.2 (hrN j hjN)).le, by rw [hr j (by simp [hj, hjN]), neg_zero]]
    have hfilter {C : Finset J} {f : J →₀ 𝕜} (h : ∃ n ∈ C, f n = 0) :
        C.filter (fun j ↦ f j ≠ 0) ⊂ C := by
      obtain ⟨n, hn, h⟩ := h
      exact Finset.filter_ssubset.2 ⟨n, hn, by simpa using h⟩
    have back {f : J →₀ 𝕜} (hf : ∀ j, 0 ≤ f j) (hfT : f.support ∈ {C ∈ T | ¬N ⊆ C} ∪
        {C | ∃ M ⊂ N, ∃ E ∈ L, C = P ∪ M ∪ E}) : ∃ s : 𝕜, 0 ≤ s ∧
          (∀ j, 0 ≤ (f + s • -r) j) ∧ (f + s • -r).support ∈ T ∧ ∃ n ∈ N, f n = 0 := by
      obtain ⟨hC, hNC⟩ | ⟨M, hM, E, hE, hC⟩ := hfT
      · refine ⟨0, le_rfl, by simpa using hf, by simpa using hC, ?_⟩
        simpa [Finset.subset_iff] using hNC
      · obtain ⟨s, hs, h, h'⟩ := exists_shift (N := P) (r := -r) (g := f)
          (Finset.empty_ssubset.1 hP) (fun j hj ↦ neg_neg_of_pos (hrP j hj)) hr'' hf fun j hj ↦
            (hf j).lt_of_ne' (mem_support_iff.1 (hC ▸ by simp [hj]))
        refine ⟨s, hs.le, h, ?_, ?_⟩
        · rw [support_shift (P := N) (N := P) (Q := M) (E := E) (fun j hj ↦ neg_pos.2 (hrN j hj))
            (fun j hj ↦ by rw [neg_apply, hr j (by rwa [Finset.union_comm]), neg_zero]) hf
            (by rw [Finset.union_comm]; exact hL E hE) hM.1 hC hs]
          exact hL' hE (hfilter h')
        · have := hNn hM hE
          rw [← hC] at this
          simpa [Finset.subset_iff] using this
    obtain ⟨g, ⟨hg, hgT, rfl⟩, huniq⟩ := hT' x hx
    obtain ⟨f, hf, hfT, hfx⟩ : ∃ f : J →₀ 𝕜, (∀ j, 0 ≤ f j) ∧ f.support ∈ {C ∈ T | ¬N ⊆ C} ∪
        {C | ∃ M ⊂ N, ∃ E ∈ L, C = P ∪ M ∪ E} ∧
          linearCombination 𝕜 v f = linearCombination 𝕜 v g := by
      by_cases hNg : N ⊆ g.support
      · obtain ⟨Q, hQ, E, hE, hC⟩ := (h₁ ▸ ⟨hgT, hNg⟩ :
          g.support ∈ {C | ∃ Q ⊂ P, ∃ E ∈ L, C = N ∪ Q ∪ E})
        obtain ⟨s, hs, h, h'⟩ := exists_shift hN hrN hr' hg fun j hj ↦
          (hg j).lt_of_ne' (mem_support_iff.1 (hNg hj))
        refine ⟨g + s • r, h, .inr ⟨_, hfilter h', E, hE,
          support_shift hrP hr hg (hL E hE) hQ.1 hC hs⟩, ?_⟩
        rw [map_add, map_smul, hr0, smul_zero, add_zero]
      · exact ⟨g, hg, .inl ⟨hgT, hNg⟩, rfl⟩
    refine ⟨f, ⟨hf, hfT, hfx⟩, ?_⟩
    rintro f' ⟨hf', hfT', hfx'⟩
    obtain ⟨s, hs, k₁, k₂, n, hn, hfn⟩ := back hf hfT
    obtain ⟨s', hs', k₁', k₂', n', hn', hfn'⟩ := back hf' hfT'
    have e := huniq (f + s • -r) ⟨k₁, k₂, by rw [map_add, map_smul, map_neg, hr0]; simpa using hfx⟩
    have e' := huniq (f' + s' • -r)
      ⟨k₁', k₂', by rw [map_add, map_smul, map_neg, hr0]; simpa using hfx'⟩
    have key (j) : f j - s * r j = f' j - s' * r j := by
      have := DFunLike.congr_fun (e.trans e'.symm) j
      simpa [sub_eq_add_neg] using this
    have hss : s = s' := by
      have h₁ := key n
      have h₂ := key n'
      rw [hfn] at h₁
      rw [hfn'] at h₂
      have h₃ := hf' n
      have h₄ := hf n'
      refine le_antisymm ?_ ?_
      · by_contra! h
        have := mul_neg_of_pos_of_neg (sub_pos.2 h) (hrN n' hn')
        linarith
      · by_contra! h
        have := mul_neg_of_pos_of_neg (sub_pos.2 h) (hrN n hn)
        linarith
    subst hss
    ext j
    have := key j
    linarith

end Published2.VectorConfiguration
