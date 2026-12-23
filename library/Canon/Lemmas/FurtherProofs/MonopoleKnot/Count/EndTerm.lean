/-
Families of perturbations of the Seiberg-Witten equations which are given on the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Families over given ends

On each end of a four-manifold the perturbation of its slices acts from the time two on.  The other
perturbations of slices in a family act on necks of finite length, all of them at disjoint places.
Two such families differ in a compact part only.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.endTerm`: the perturbation of an end.
* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.IsInner`: the perturbation acts during an
  interval of the times of a neck of finite length.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver P W`: the family `P` has the perturbations
  of the ends `W`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.isAdapted`: far out on the ends the
  perturbations are those of the slices.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J}

/-- Parts of an end are closed if their times are closed and positive. -/
theorem IsEndSystem.isClosed_image (h : IsEndSystem τ Φ) (k : κ) {C : Set ℝ} (hC : IsClosed C)
    {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ t ∈ C, δ ≤ (Φ k).sign * t) :
    IsClosed ((Φ k).map '' (C ×ˢ univ)) := by
  have hs {p : ℝ × (Φ k).Slice} (hp : p.1 ∈ C) : p ∈ (Φ k).map.source :=
    ((Φ k).mem_source_map p).2 (hδ.trans_le (h0 _ hp))
  have h1 : {x | δ ≤ τ x} ∩ (⋃ l ∈ {l | l ≠ k}, (Φ l).map.target)ᶜ ⊆ (Φ k).map.target := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨l, p, hp, rfl⟩ := h.exists_map_eq (hδ.trans_le hx)
    obtain rfl : l = k := by
      by_contra hl
      exact hx' (mem_biUnion (show l ∈ {l | l ≠ k} from hl) ((Φ l).map.map_source hp))
    exact (Φ l).map.map_source hp
  convert ((Φ k).map.continuousOn_symm.mono h1).preimage_isClosed_of_isClosed
    ((isClosed_le continuous_const h.contMDiff.continuous).inter
      (isOpen_biUnion fun l _ => (Φ l).map.open_target).isClosed_compl)
        (hC.preimage continuous_fst) using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨(h0 _ hp.1).trans (h.apply_map k p (hs hp.1)).ge, fun hx => ?_⟩, ?_⟩
    · obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 (h.disjoint hl) hx ((Φ k).map.map_source (hs hp.1))
    · rw [mem_preimage, mem_preimage, (Φ k).map.left_inv (hs hp.1)]
      exact hp.1
  · rintro ⟨hx, hx'⟩
    exact ⟨_, ⟨hx', trivial⟩, (Φ k).map.right_inv (h1 hx)⟩

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

namespace Ends

variable (W : S.Ends N ε) (k : κ)

private theorem one_le_of_mem_tsupport {t : ℝ}
    (ht : t ∈ tsupport fun t => Real.smoothTransition (ε k * t - 1)) : 1 ≤ ε k * t := by
  refine closure_minimal (t := {t | 1 ≤ ε k * t}) (fun t ht => ?_)
    (isClosed_le continuous_const (by fun_prop)) ht
  by_contra h
  exact ht (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (le_of_not_ge h)))

/-- The perturbation of the slices of the end `k`, from the time two on. -/
def endTerm : S.NeckTerm where
  toNeck := (W.toEnd k).toNeck
  weight t := Real.smoothTransition (ε k * t - 1)
  contDiff_weight := Real.smoothTransition.contDiff.comp (by fun_prop)
  tsupport_weight_subset _ ht :=
    ((W.toEnd k).mem_times _).2 (zero_lt_one.trans_le (one_le_of_mem_tsupport k ht))
  isClosed_image := W.isEndSystem.isClosed_image k (isClosed_tsupport _) zero_lt_one
    fun _ ht => one_le_of_mem_tsupport k ht

theorem nonempty_support_endTerm : (W.endTerm k).support.Nonempty := by
  obtain ⟨y⟩ : Nonempty (N k).Slice := inferInstance
  refine ⟨_, (2 * ε k, y), ⟨subset_tsupport _ ?_, mem_univ _⟩, rfl⟩
  refine (Real.smoothTransition.pos_of_pos ?_).ne'
  rw [mul_left_comm, W.sign_mul_self]
  norm_num

variable {W k}

/-- The perturbation acts on the end, from the time one on. -/
theorem mem_of_mem_support_endTerm {x : M} (hx : x ∈ (W.endTerm k).support) :
    x ∈ (W.map k).target ∧ 1 ≤ W.time x := by
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
  have h1 : 1 ≤ ε k * p.1 := one_le_of_mem_tsupport k hp
  have h2 : p ∈ (W.map k).source := (W.mem_source_map k p).2 (zero_lt_one.trans_le h1)
  exact ⟨(W.map k).map_source h2, h1.trans_eq (W.isEndSystem.apply_map k p h2).symm⟩

end Ends

/-- The perturbation acts during an interval of the times of a neck of finite length. -/
structure NeckTerm.IsInner (Q : S.NeckTerm) : Prop where
  isBounded_times : Bornology.IsBounded Q.times
  ordConnected : (tsupport Q.weight).OrdConnected

/-- The family `P` has the perturbations of the ends `W`, and its other perturbations of slices act
on inner necks, all of them at disjoint places.  Its metrics are given by positive symmetric
matrices. -/
structure Family.IsOver (P : S.Family Λ) (W : S.Ends N ε) : Prop where
  posDef (l : Λ) (x : M) : ((P.metric l).toFun x).PosDef
  exists_endTerm (k : κ) : ∃ m, P.neckTerm m = W.endTerm k ∧ P.coefficient m = 1
  isInner (m : P.Index) : (∀ k, P.neckTerm m ≠ W.endTerm k) → (P.neckTerm m).IsInner
  disjoint : Pairwise (Function.onFun Disjoint fun m => (P.neckTerm m).support)

namespace Family.IsOver

variable {W : S.Ends N ε} {P : S.Family Λ} (h : P.IsOver W)
include h

theorem coefficient_eq_one {m : P.Index} {k : κ} (hm : P.neckTerm m = W.endTerm k) :
    P.coefficient m = 1 := by
  obtain ⟨m', h1, h2⟩ := h.exists_endTerm k
  rcases eq_or_ne m m' with rfl | h3
  · exact h2
  · have h4 := h.disjoint h3
    rw [Function.onFun, hm, h1, disjoint_self] at h4
    exact absurd h4 (W.nonempty_support_endTerm k).ne_empty

/-- **Far out on the ends the perturbations are those of the slices.** -/
theorem isAdapted : P.IsAdapted W.toEnd := by
  obtain ⟨R, hR⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max R 2, fun k l v t y ht => ?_⟩
  obtain ⟨h1, h2⟩ : R < ε k * t ∧ 2 < ε k * t := max_lt_iff.1 ht
  have hs : (t, y) ∈ (W.map k).source := (W.mem_source_map k _).2 (zero_lt_two.trans h2)
  have h3 : Real.smoothTransition (ε k * t - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.2 (le_trans (by norm_num) h2.le))
  obtain ⟨m, hm, hm1⟩ := h.exists_endTerm k
  have hx : W.map k (t, y) ∈ (P.neckTerm m).support :=
    hm ▸ ⟨(t, y), ⟨subset_tsupport _ (h3.trans_ne one_ne_zero), mem_univ _⟩, rfl⟩
  refine (congrArg₂ (· + ·) (P.form_eq_zero l fun hc => h1.not_ge
    ((W.isEndSystem.apply_map k (t, y) hs).symm.le.trans (hR ⟨_, hc, rfl⟩)))
      (Finset.sum_eq_single m (fun m' _ hm' => ?_) fun h => absurd (Finset.mem_univ _) h)).trans
        ((zero_add _).trans ?_)
  · exact smul_eq_zero_of_right _
      ((P.neckTerm m').term_eq_zero v (disjoint_left.1 (h.disjoint hm'.symm) hx))
  · rw [hm, hm1, Pi.one_apply, one_smul]
    have hx' : W.map k (t, y) ∈ (W.map k).target := (W.map k).map_source hs
    refine (if_pos hx').trans (Eq.trans (congrArg (· • _) ?_) (if_pos hx').symm)
    exact (congrArg (fun p : ℝ × (N k).Slice => Real.smoothTransition (ε k * p.1 - 1))
      ((W.map k).left_inv hs)).trans h3

end Family.IsOver

end FurtherProofs.MonopoleKnot.SpincBundle
