/-
Graded modules with a differential and a filtration that is bounded below in each degree.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Graded filtered differential modules

The hypotheses under which a filtered complex over a field splits: a grading by the integers, an
increasing filtration by graded submodules which in each degree is exhaustive and starts at zero,
and a differential of degree `-1` that respects the levels.

## Main results

* `GridConcordance.GradedFiltered`: the bundle of hypotheses.
* `GridConcordance.GradedFiltered.le_graded_boundaries_of_acyclic`: if every level is acyclic, so
  is the associated graded complex.
* `GridConcordance.linearIndependent_of_adapted`, `GridConcordance.level_inf_grade_le_span`: a
  family that gives a basis of every piece of the associated graded module is a basis adapted to
  grading and filtration.
* `GridConcordance.GradedFiltered.of_basis`: the hypotheses read off from a basis.
-/

namespace GridConcordance

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- The data `(P, F, d)` form a graded complex with an increasing filtration by graded
subcomplexes that in each degree is exhaustive and is zero at some level. -/
structure GradedFiltered (P F : ℤ → Submodule k M) (d : M →ₗ[k] M) : Prop where
  /-- The module is the direct sum of its pieces. -/
  isInternal : DirectSum.IsInternal P
  /-- The filtration increases. -/
  mono : Monotone F
  /-- The levels are graded submodules. -/
  homogeneous : ∀ m, F m ≤ ⨆ e, F m ⊓ P e
  /-- The differential lowers the degree by one. -/
  d_grade : ∀ e, ∀ x ∈ P e, d x ∈ P (e - 1)
  /-- The differential respects the filtration. -/
  d_level : ∀ m, ∀ x ∈ F m, d x ∈ F m
  /-- The differential squares to zero. -/
  d_d : ∀ x, d (d x) = 0
  /-- In each degree some level is zero. -/
  exists_bot : ∀ e, ∃ a, F a ⊓ P e = ⊥
  /-- In each degree the filtration is exhaustive. -/
  exists_mem : ∀ e, ∀ x ∈ P e, ∃ m, x ∈ F m

namespace GradedFiltered

variable {P F : ℤ → Submodule k M} {d : M →ₗ[k] M}

/-- Two elements, one of degree `e` and one in the sum of the other degrees, that are equal
vanish. -/
theorem eq_zero_of_mem_others (h : GradedFiltered P F d) {e : ℤ} {x : M} (hx : x ∈ P e)
    (hx' : x ∈ ⨆ (j : ℤ) (_ : j ≠ e), P j) : x = 0 :=
  Submodule.disjoint_def.1 (h.isInternal.submodule_iSupIndep e) x hx hx'

/-- The differential carries the degree `e + 1` into the degree `e`. -/
theorem d_mem_grade_of_succ (h : GradedFiltered P F d) {e : ℤ} {x : M} (hx : x ∈ P (e + 1)) :
    d x ∈ P e := by
  have := h.d_grade _ x hx
  rwa [add_sub_cancel_right] at this

/-- If every level is acyclic in every degree, the associated graded complex is acyclic: an
element of degree `e` and level `m` whose boundary has level `m - 1` is, up to level `m - 1`, the
boundary of an element of degree `e + 1` and level `m`. -/
theorem le_graded_boundaries_of_acyclic (h : GradedFiltered P F d)
    (hac : ∀ m e, ∀ z ∈ F m ⊓ P e, d z = 0 → ∃ v ∈ F m ⊓ P (e + 1), d v = z) (e m : ℤ) :
    F m ⊓ P e ⊓ (F (m - 1)).comap d ≤ F (m - 1) ⊓ P e ⊔ (F m ⊓ P (e + 1)).map d := by
  rintro z ⟨⟨hzF, hzP⟩, hdz⟩
  obtain ⟨w, ⟨hwF, hwP⟩, hdw⟩ := hac (m - 1) (e - 1) (d z) ⟨hdz, h.d_grade e z hzP⟩ (h.d_d z)
  rw [sub_add_cancel] at hwP
  obtain ⟨v, hv, hdv⟩ := hac m e (z - w) ⟨sub_mem hzF (h.mono (by omega) hwF), sub_mem hzP hwP⟩
    (by rw [map_sub, hdw, sub_self])
  exact Submodule.mem_sup.2
    ⟨w, ⟨hwF, hwP⟩, d v, Submodule.mem_map_of_mem hv, by rw [hdv, add_sub_cancel]⟩

end GradedFiltered

/-! ### Adapted families -/

variable {P F : ℤ → Submodule k M} {d : M →ₗ[k] M} {J : Type*} (v : J → M) (deg lev : J → ℤ)

/-- A family that spans every piece of the associated graded module spans, in each degree, every
level by its members of at most that level. -/
theorem level_inf_grade_le_span (h : GradedFiltered P F d)
    (hspan : ∀ e m, F m ⊓ P e ≤
      Submodule.span k (v '' {j | deg j = e ∧ lev j = m}) ⊔ (F (m - 1) ⊓ P e)) (e m : ℤ) :
    F m ⊓ P e ≤ Submodule.span k (v '' {j | deg j = e ∧ lev j ≤ m}) := by
  obtain ⟨a, ha⟩ := h.exists_bot e
  rcases le_total m a with hm | hm
  · exact (inf_le_inf_right _ (h.mono hm)).trans (ha.le.trans bot_le)
  · induction m, hm using Int.leInduction with
    | base => exact ha.le.trans bot_le
    | succ n _ ih =>
      refine (hspan e (n + 1)).trans (sup_le (Submodule.span_mono (Set.image_mono ?_)) ?_)
      · rintro j ⟨h1, h2⟩
        exact ⟨h1, h2.le⟩
      · rw [add_sub_cancel_right]
        refine ih.trans (Submodule.span_mono (Set.image_mono ?_))
        rintro j ⟨h1, h2⟩
        exact ⟨h1, h2.trans (by omega)⟩

/-- A family that spans every piece of the associated graded module spans every level by its
members of at most that level. -/
theorem level_eq_span (h : GradedFiltered P F d) (hmem : ∀ j, v j ∈ F (lev j) ⊓ P (deg j))
    (hspan : ∀ e m, F m ⊓ P e ≤
      Submodule.span k (v '' {j | deg j = e ∧ lev j = m}) ⊔ (F (m - 1) ⊓ P e)) (m : ℤ) :
    F m = Submodule.span k (v '' {j | lev j ≤ m}) := by
  refine le_antisymm ((h.homogeneous m).trans (iSup_le fun e => ?_)) (Submodule.span_le.2 ?_)
  · exact (level_inf_grade_le_span v deg lev h hspan e m).trans
      (Submodule.span_mono (Set.image_mono fun j hj => hj.2))
  · rintro _ ⟨j, hj, rfl⟩
    exact h.mono hj (hmem j).1

/-- A family that spans every piece of the associated graded module spans each degree by its
members of that degree. -/
theorem grade_eq_span (h : GradedFiltered P F d) (hmem : ∀ j, v j ∈ F (lev j) ⊓ P (deg j))
    (hspan : ∀ e m, F m ⊓ P e ≤
      Submodule.span k (v '' {j | deg j = e ∧ lev j = m}) ⊔ (F (m - 1) ⊓ P e)) (e : ℤ) :
    P e = Submodule.span k (v '' {j | deg j = e}) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨m, hm⟩ := h.exists_mem e x hx
    exact Submodule.span_mono (Set.image_mono fun j hj => hj.1)
      (level_inf_grade_le_span v deg lev h hspan e m ⟨hm, hx⟩)
  · rintro _ ⟨j, hj, rfl⟩
    exact hj ▸ (hmem j).2

/-- A family whose members of each degree and level are independent modulo the level below is
linearly independent. -/
theorem linearIndependent_of_adapted (h : GradedFiltered P F d)
    (hmem : ∀ j, v j ∈ F (lev j) ⊓ P (deg j))
    (hind : ∀ e m, ∀ (s : Finset J) (c : J → k), (∀ j ∈ s, deg j = e ∧ lev j = m) →
      ∑ j ∈ s, c j • v j ∈ F (m - 1) → ∀ j ∈ s, c j = 0) :
    LinearIndependent k v := by
  classical
  refine linearIndependent_iff'.2 fun s c hsum j₀ hj₀ => by_contra fun hne => ?_
  set t := s.filter fun j => deg j = deg j₀ with ht
  have htsum : ∑ j ∈ t, c j • v j = 0 := by
    refine h.eq_zero_of_mem_others (e := deg j₀) (sum_mem fun j hj => ?_) ?_
    · exact Submodule.smul_mem _ _ ((Finset.mem_filter.1 hj).2 ▸ (hmem j).2)
    · rw [← Finset.sum_filter_add_sum_filter_not s (fun j => deg j = deg j₀)] at hsum
      rw [ht, eq_neg_of_add_eq_zero_left hsum]
      refine neg_mem (sum_mem fun j hj => Submodule.smul_mem _ _ ?_)
      exact le_iSup₂ (f := fun (i : ℤ) (_ : i ≠ deg j₀) => P i) (deg j) (Finset.mem_filter.1 hj).2
        (hmem j).2
  set u := t.filter fun j => c j ≠ 0 with hu
  have hune : u.Nonempty := ⟨j₀, by simp [hu, ht, hj₀, hne]⟩
  obtain ⟨j₁, hj₁, hmax⟩ := u.exists_max_image lev hune
  have husum : ∑ j ∈ u, c j • v j = 0 := by
    rw [← htsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hju => ?_
    rw [hu, Finset.mem_filter, not_and, not_not] at hju
    rw [hju hj, zero_smul]
  have hlow : ∑ j ∈ u.filter (fun j => lev j = lev j₁), c j • v j ∈ F (lev j₁ - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not u (fun j => lev j = lev j₁)] at husum
    rw [eq_neg_of_add_eq_zero_left husum]
    refine neg_mem (sum_mem fun j hj => Submodule.smul_mem _ _ ?_)
    rw [Finset.mem_filter] at hj
    have hle := hmax j hj.1
    exact h.mono (by omega) (hmem j).1
  have hzero := hind (deg j₀) (lev j₁) _ c (fun j hj => by
    rw [hu, ht] at hj
    simp only [Finset.mem_filter] at hj
    exact ⟨hj.1.1.2, hj.2⟩) hlow j₁ (Finset.mem_filter.2 ⟨hj₁, rfl⟩)
  exact (Finset.mem_filter.1 hj₁).2 hzero

/-- A module with a basis whose vectors have degrees and levels, each degree having its levels
bounded below, and a differential that lowers the degree of every basis vector by one without
raising its level, gives a graded filtered complex. -/
theorem GradedFiltered.of_basis (b : Module.Basis J k M) (d : M →ₗ[k] M)
    (hd : ∀ j, d (b j) ∈ Submodule.span k (b '' {i | deg i = deg j - 1 ∧ lev i ≤ lev j}))
    (hdd : ∀ j, d (d (b j)) = 0) (hbdd : ∀ e, ∃ a, ∀ j, deg j = e → a < lev j) :
    GradedFiltered (fun e => Submodule.span k (b '' {j | deg j = e}))
      (fun m => Submodule.span k (b '' {j | lev j ≤ m})) d := by
  classical
  refine ⟨?_, fun m m' hm => Submodule.span_mono (Set.image_mono fun j hj => le_trans hj hm),
    fun m => ?_, fun e x hx => ?_, fun m x hx => ?_, fun x => ?_, fun e => ?_, fun e x hx => ?_⟩
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun e => ?_) ?_
    · refine (b.linearIndependent.disjoint_span_image (s := {j | deg j = e})
        (t := {j | deg j ≠ e}) ?_).mono_right (iSup₂_le fun e' he' => ?_)
      · exact Set.disjoint_left.2 fun j hj hj' => hj' hj
      · refine Submodule.span_mono (Set.image_mono fun j hj => ?_)
        change deg j ≠ e
        rw [show deg j = e' from hj]
        exact he'
    · rw [← Submodule.span_iUnion, ← Set.image_iUnion, eq_top_iff, ← b.span_eq]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j, Set.mem_iUnion.2 ⟨deg j, rfl⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_iSup_of_mem (deg j)
      ⟨Submodule.subset_span ⟨j, hj, rfl⟩, Submodule.subset_span ⟨j, rfl, rfl⟩⟩
  · revert x hx
    change _ ≤ (Submodule.span k (b '' {j | deg j = e - 1})).comap d
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine Submodule.span_mono (Set.image_mono fun i hi => ?_) (hd j)
    change deg i = e - 1
    rw [hi.1, show deg j = e from hj]
  · revert x hx
    change _ ≤ (Submodule.span k (b '' {j | lev j ≤ m})).comap d
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    have hsub : {i | deg i = deg j - 1 ∧ lev i ≤ lev j} ⊆ {i | lev i ≤ m} :=
      fun i hi => le_trans hi.2 hj
    exact Submodule.span_mono (Set.image_mono hsub) (hd j)
  · have h0 : d ∘ₗ d = 0 := b.ext fun j => by
      rw [LinearMap.comp_apply, LinearMap.zero_apply, hdd j]
    exact LinearMap.congr_fun h0 x
  · obtain ⟨a, ha⟩ := hbdd e
    refine ⟨a, disjoint_iff.1 (b.linearIndependent.disjoint_span_image ?_)⟩
    exact Set.disjoint_left.2 fun j hj hj' => (ha j hj').not_ge hj
  · obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 hx
    obtain ⟨m, hm⟩ := (c.support.image lev).bddAbove
    refine ⟨m, (Finsupp.mem_span_image_iff_linearCombination k).2 ⟨c, ?_, rfl⟩⟩
    rw [Finsupp.mem_supported]
    exact fun j hj => hm (Finset.mem_coe.2 (Finset.mem_image_of_mem lev hj))

end GridConcordance
