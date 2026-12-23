/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.HalfSpace
import Canon.Lemmas.KTheory.Sections.Invariance
import Canon.Lemmas.KTheory.Sections.WallSigns
import Mathlib.Topology.LocalAtTarget

/-!
# Extensions from a finite disjoint union

A class of a union of finitely many disjoint open parts, extended by zero to the whole base, is
the sum of the extensions of its restrictions to the parts.

## Main results

* `KTheory.CompactOperatorBundle.isProperMap_inclusion_of_disjoint`: a part is closed in the union.
* `KTheory.CompactOperatorBundle.pushTop_eq_sum`: the sum.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_pushTop_eq_sum`: the pull-back of an
  extended class to a space over which its part is such a union.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  {κ : Type*} {T : κ → SubMulAction G X} (hT : ∀ i, IsOpen (T i : Set X))
  (hdisj : Pairwise fun i j => Disjoint (T i : Set X) (T j))

omit [TopologicalSpace G] [ContinuousSMul G X] in
include hT hdisj in
/-- A part is closed in a union of some of the parts. -/
theorem isProperMap_inclusion_of_disjoint {s : Finset κ} {U : SubMulAction G X}
    (hU : ∀ x, x ∈ U ↔ ∃ i ∈ s, x ∈ T i) {i : κ} (hi : i ∈ s) :
    IsProperMap (Set.inclusion (show (T i : Set X) ⊆ U from fun _ hx => (hU _).2 ⟨i, hi, hx⟩)) := by
  refine (IsClosedEmbedding.inclusion _ ?_).isProperMap
  refine ⟨?_⟩
  convert (isOpen_biUnion (s := {k | k ∈ s ∧ k ≠ i}) fun k _ => hT k).preimage
    (continuous_subtype_val (p := fun x => x ∈ (U : Set X))) using 1
  ext ⟨x, hx⟩
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hn
    obtain ⟨k, hk, hxk⟩ := (hU x).1 hx
    exact ⟨k, ⟨hk, fun e => hn (e ▸ hxk)⟩, hxk⟩
  · rintro ⟨k, ⟨-, hki⟩, hxk⟩ hn
    exact Set.disjoint_left.1 (hdisj hki) hxk hn

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [LocallyCompactSpace X]

/-- **The extension of a class of a disjoint union is the sum over the parts.** -/
theorem pushTop_eq_sum (j : ℕ) (s : Finset κ) {U : SubMulAction G X} (hUo : IsOpen (U : Set X))
    (hU : ∀ x, x ∈ U ↔ ∃ i ∈ s, x ∈ T i) (y : τ.PartK U j) :
    τ.pushTop hUo j y = ∑ i ∈ s.attach, τ.pushTop (hT i.1) j
      (τ.isBundleMap_id.pullK
        (show Set.MapsTo id (T i.1 : Set X) U from fun _ hx => (hU _).2 ⟨i.1, i.2, hx⟩)
        (isProperMap_inclusion_of_disjoint hT hdisj hU i.2) j y) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [partK_eq_zero_of_forall_not_mem (fun x hx => by simpa using (hU x).1 hx) y, map_zero,
      Finset.attach_empty, Finset.sum_empty]
  | @insert a t ha ih =>
    let U' : SubMulAction G X :=
      { carrier := ⋃ i ∈ t, (T i : Set X)
        smul_mem' := fun g x hx => by
          simp only [Set.mem_iUnion] at hx ⊢
          obtain ⟨i, hi, hx⟩ := hx
          exact ⟨i, hi, (T i).smul_mem g hx⟩ }
    have hU' : ∀ x, x ∈ U' ↔ ∃ i ∈ t, x ∈ T i := fun x =>
      (Set.mem_iUnion₂ (s := fun i (_ : i ∈ t) => (T i : Set X))).trans (by simp)
    have hU'o : IsOpen (U' : Set X) := isOpen_biUnion fun i _ => hT i
    have hd : Disjoint (T a : Set X) U' := Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨i, hi, hxi⟩ := (hU' x).1 hx'
      exact Set.disjoint_left.1 (hdisj fun e => ha (by rwa [e])) hx hxi
    have hsub : (T a : Set X) ⊆ U := fun x hx => (hU x).2 ⟨a, Finset.mem_insert_self a t, hx⟩
    have hsub' : (U' : Set X) ⊆ U := fun x hx => by
      obtain ⟨i, hi, hxi⟩ := (hU' x).1 hx
      exact (hU x).2 ⟨i, Finset.mem_insert_of_mem hi, hxi⟩
    have hcov : (U : Set X) ⊆ T a ∪ U' := fun x hx => by
      obtain ⟨i, hi, hxi⟩ := (hU x).1 hx
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [Or.inl hxi, Or.inr ((hU' x).2 ⟨i, hi, hxi⟩)]
    have h : IsCut (T a) U U' :=
      ⟨hsub, hsub', hcov, hd,
        IsOpenEmbedding.inclusion hsub ((hT a).preimage continuous_subtype_val),
        isClosedEmbedding_inclusion_of_cover hsub' (hT a) hd.symm
          (hcov.trans (Set.union_comm _ _).subset)⟩
    have h' : IsCut U' U (T a) :=
      ⟨hsub', hsub, hcov.trans (Set.union_comm _ _).subset, hd.symm,
        IsOpenEmbedding.inclusion hsub' (hU'o.preimage continuous_subtype_val),
        isClosedEmbedding_inclusion_of_cover hsub hU'o hd hcov⟩
    have : LocallyCompactSpace U := hUo.locallyCompactSpace
    have e₁ : τ.pushTop hUo j (h.push j (h'.pull j y)) = τ.pushTop (hT a) j (h'.pull j y) :=
      τ.isBundleMap_id.pushK_pushK τ.isBundleMap_id _ _ h.left_subset h.isOpenEmbedding _ j _
    have e₂ : τ.pushTop hUo j (h'.push j (h.pull j y)) = τ.pushTop hU'o j (h.pull j y) :=
      τ.isBundleMap_id.pushK_pushK τ.isBundleMap_id _ _ h'.left_subset h'.isOpenEmbedding _ j _
    have hsplit := congrArg (τ.pushTop hUo j) (h.push_pull_add h' j y)
    rw [map_add, e₁, e₂, ih hU'o hU'] at hsplit
    rw [← hsplit, Finset.attach_insert, Finset.sum_insert, Finset.sum_image]
    · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ =>
        congrArg (τ.pushTop (hT i.1) j) ?_)
      exact τ.isBundleMap_id.pullK_pullK τ.isBundleMap_id h.right_subset _ _ _
        (isProperMap_inclusion_of_disjoint hT hdisj hU (Finset.mem_insert_of_mem i.2)) j y
    · intro i _ i' _ e
      exact Subtype.ext (congrArg Subtype.val e :)
    · intro hm
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
      obtain rfl : i.1 = a := congrArg Subtype.val hi
      exact ha i.2

omit τ [LocallyCompactSpace X] in
variable {τ : CompactOperatorBundle G X H P} in
/-- **The pull-back of an extended class** is the sum of the extensions of its pull-backs to the
disjoint open parts that make up the preimage of its part. -/
theorem IsBundleMapAlong.pullK_pushTop_eq_sum {K X' P' : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TopologicalSpace X'] [MulAction K X']
    [ContinuousSMul K X'] [T2Space X'] [LocallyCompactSpace X'] [TopologicalSpace P']
    [MulAction K P'] {τ' : CompactOperatorBundle K X' H P'} {φ : K →* G} {f : X' → X} {F : P' → P}
    (hb : IsBundleMapAlong φ τ' τ f F) (hφ : Continuous φ) (hf : IsClosedEmbedding f)
    (htop : Set.MapsTo f (⊤ : SubMulAction K X') (⊤ : SubMulAction G X))
    (hptop : IsProperMap (htop.restrict f _ _)) {S : SubMulAction G X} (hS : IsOpen (S : Set X))
    {κ' : Type*} [Fintype κ'] {T' : κ' → SubMulAction K X'} (hT' : ∀ i, IsOpen (T' i : Set X'))
    (hd : Pairwise fun i j => Disjoint (T' i : Set X') (T' j))
    (hmem : ∀ x, f x ∈ S ↔ ∃ i, x ∈ T' i) (h : ∀ i, Set.MapsTo f (T' i) S)
    (hp : ∀ i, IsProperMap ((h i).restrict f _ _)) (j : ℕ) (x : τ.PartK S j) :
    hb.pullK hφ htop hptop j (τ.pushTop hS j x) =
      ∑ i, τ'.pushTop (hT' i) j (hb.pullK hφ (h i) (hp i) j x) := by
  let U : SubMulAction K X' :=
    { carrier := f ⁻¹' (S : Set X)
      smul_mem' := fun k y hy => by
        obtain ⟨i, hi⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨i, (T' i).smul_mem k hi⟩ }
  have hU : ∀ y, y ∈ U ↔ ∃ i ∈ Finset.univ, y ∈ T' i := fun y => (hmem y).trans (by simp)
  have hUo : IsOpen (U : Set X') := hS.preimage hf.continuous
  have hUS : Set.MapsTo f (U : Set X') S := fun _ hy => hy
  have hpU : IsProperMap (hUS.restrict f _ _) :=
    (Set.restrictPreimage_isClosedEmbedding (S : Set X) hf).isProperMap
  have e : hb.pullK hφ htop hptop j (τ.pushTop hS j x) =
      τ'.pushTop hUo j (hb.pullK hφ hUS hpU j x) :=
    hb.pullK_pushK hφ _ _ _ _ _ _ _ _ (fun _ _ hy => hy) j x
  rw [e, τ'.pushTop_eq_sum hT' hd j Finset.univ hUo hU,
    ← Finset.sum_attach (Finset.univ : Finset κ')]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg _ (hb.pullK_id_pullK hφ _ hpU _ _ _ (hp i.1) j x)

end KTheory.CompactOperatorBundle
