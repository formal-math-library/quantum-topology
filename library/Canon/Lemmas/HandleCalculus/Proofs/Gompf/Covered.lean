/-
Sets covered by countably many smooth images of a space of small dimension.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ThinSet

/-!
# Sets of small dimension

A subset of a manifold which is covered by countably many smooth images of open sets of a vector
space `P` has a dense complement if the codimension is positive, and a complement that does not
disconnect connected open sets if it is at least two.

## Main definitions

* `HandleCalculus.Gompf.IsCoveredBy`: such sets; the thin sets are covered by the line.

## Main results

* `HandleCalculus.Gompf.IsCoveredBy.isPreconnected_sdiff`: the complement is connected.
* `HandleCalculus.Gompf.IsCoveredBy.nonempty_sdiff`: the complement is dense.
* `HandleCalculus.Gompf.IsCoveredBy.of_forall_mem_nhds`: the notion is local.
-/

open Set Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

variable (P I) in
/-- A set which is covered by countably many smooth images of open sets of the vector space `P`. -/
def IsCoveredBy (S : Set M) : Prop :=
  ∃ C : Set (Set P × (P → M)), C.Countable ∧
    (∀ c ∈ C, IsOpen c.1 ∧ ContMDiffOn 𝓘(ℝ, P) I ∞ c.2 c.1) ∧ S ⊆ ⋃ c ∈ C, c.2 '' c.1

/-- Thin sets are covered by the line. -/
theorem IsThin.isCoveredBy {S : Set M} (hS : IsThin I S) : IsCoveredBy ℝ I S := by
  obtain ⟨C, hC, hCs, hS⟩ := hS
  refine ⟨Prod.mk univ '' C, hC.image _, ?_, fun x hx => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨isOpen_univ, (hCs c hc).contMDiffOn⟩
  · obtain ⟨c, hc, t, ht⟩ := mem_iUnion₂.1 (hS hx)
    exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hc, t, trivial, ht⟩

namespace IsCoveredBy

variable {S V : Set M}

/-- A subset of a covered set is covered. -/
theorem mono {T : Set M} (hT : IsCoveredBy P I T) (h : S ⊆ T) : IsCoveredBy P I S :=
  let ⟨C, hC, hCs, hT⟩ := hT
  ⟨C, hC, hCs, h.trans hT⟩

/-- A countable union of covered sets is covered. -/
theorem iUnion {ι : Sort*} [Countable ι] {S : ι → Set M} (h : ∀ i, IsCoveredBy P I (S i)) :
    IsCoveredBy P I (⋃ i, S i) := by
  choose C hC hCs hS using h
  refine ⟨⋃ i, C i, countable_iUnion hC, fun c hc => ?_, iUnion_subset fun i => (hS i).trans ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact hCs i c hi
  · exact biUnion_subset_biUnion_left (subset_iUnion C i)

/-- The union of two covered sets is covered. -/
theorem union {T : Set M} (hS : IsCoveredBy P I S) (hT : IsCoveredBy P I T) :
    IsCoveredBy P I (S ∪ T) := by
  rw [union_eq_iUnion]
  exact iUnion fun b => by cases b <;> assumption

/-- A countable set is covered. -/
theorem of_countable (hS : S.Countable) : IsCoveredBy P I S :=
  ⟨(fun x => (univ, fun _ => x)) '' S, hS.image _, by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨isOpen_univ, contMDiffOn_const⟩,
    fun x hx => mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hx, 0, trivial, rfl⟩⟩

/-- The range of a smooth map is covered. -/
theorem range {c : P → M} (hc : ContMDiff 𝓘(ℝ, P) I ∞ c) : IsCoveredBy P I (range c) :=
  ⟨{(univ, c)}, countable_singleton _, by
    rintro _ rfl
    exact ⟨isOpen_univ, hc.contMDiffOn⟩, by simp⟩

/-- The image of a covered set under a smooth map of an open set is covered. -/
theorem image {S U : Set N} (hS : IsCoveredBy P J S) (hU : IsOpen U) {f : N → M}
    (hf : ContMDiffOn J I ∞ f U) : IsCoveredBy P I (f '' (S ∩ U)) := by
  obtain ⟨C, hC, hCs, hS⟩ := hS
  refine ⟨(fun c => (c.1 ∩ c.2 ⁻¹' U, f ∘ c.2)) '' C, hC.image _, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨(hCs c hc).2.continuousOn.isOpen_inter_preimage (hCs c hc).1 hU,
      hf.comp ((hCs c hc).2.mono inter_subset_left) fun _ h => h.2⟩
  · rintro _ ⟨x, ⟨hx, hxU⟩, rfl⟩
    obtain ⟨c, hc, t, ht, rfl⟩ := mem_iUnion₂.1 (hS hx)
    exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hc, t, ⟨ht, hxU⟩, rfl⟩

/-- **The notion is local**, for compact sets. -/
theorem of_forall_mem_nhds (hS : IsCompact S)
    (h : ∀ x ∈ S, ∃ W ∈ 𝓝 x, IsCoveredBy P I (W ∩ S)) : IsCoveredBy P I S := by
  choose! W hW hWS using h
  obtain ⟨t, ht, hcov⟩ := hS.elim_nhds_subcover W hW
  have : IsCoveredBy P I (⋃ x : t, W x ∩ S) := .iUnion fun x => hWS x (ht x x.2)
  refine this.mono fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy, hx⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- **The complement is dense** in codimension one. -/
theorem nonempty_sdiff (hS : IsCoveredBy P I S) (hd : finrank ℝ P < finrank ℝ E) (hV : IsOpen V)
    (hVi : ∀ x ∈ V, I.IsInteriorPoint x) (hne : V.Nonempty) : (V \ S).Nonempty := by
  obtain ⟨C, hC, hCs, hS⟩ := hS
  have : Countable C := hC
  obtain ⟨z, hz⟩ := hne
  rw [biUnion_eq_iUnion] at hS
  exact mem_closure_iff.1 (Goldman.CompactErgodicity.mem_closure_compl_of_subset_iUnion_image hd
    (fun c : C => (hCs c c.2).1) (fun c : C => (hCs c c.2).2.of_le (by simp)) hS (hVi z hz)) V hV hz

/-- **The complement is connected** in codimension two. -/
theorem isPreconnected_sdiff (hS : IsCoveredBy P I S) (hd : finrank ℝ P + 1 < finrank ℝ E)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVi : ∀ x ∈ V, I.IsInteriorPoint x) :
    IsPreconnected (V \ S) := by
  obtain ⟨C, hC, hCs, hS⟩ := hS
  have : Countable C := hC
  rw [biUnion_eq_iUnion] at hS
  exact Goldman.CompactErgodicity.isPreconnected_sdiff_of_subset_iUnion_image hd hV hVc hVi
    (fun c : C => (hCs c c.2).1) (fun c : C => (hCs c c.2).2.of_le (by simp))
    (inter_subset_left.trans hS)

end IsCoveredBy

end HandleCalculus.Gompf
