/-
Smooth changes of the times on the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Basic

/-!
# Changes of the times

A smooth family of changes of the times on disjoint half-cylinders in a manifold, which keeps the
small times, gives a smooth homotopy of the manifold.  So a bordism can be pushed into its compact
part, and its ends can be pushed off each compact set.

## Main results

* `FurtherProofs.InstantonKnot.exists_timeChange`: the homotopy.
* `FurtherProofs.InstantonKnot.Bordism.exists_pushIn`,
  `FurtherProofs.InstantonKnot.Bordism.exists_pushOut`: bordisms.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {ε : κ → ℝ}
  {S : κ → Type*} [∀ k, TopologicalSpace (S k)] [∀ k, ChartedSpace H' (S k)]
  {j : ∀ k, OpenPartialHomeomorph (ℝ × S k) M}

variable (I J ε j) in
/-- The maps `j k` are diffeomorphisms of half-cylinders onto disjoint parts of the manifold which
are closed from the time one on. -/
structure AreHalfCylinders : Prop where
  mul_self k : ε k * ε k = 1
  contMDiffOn k : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ (j k) (j k).source
  contMDiffOn_symm k : ContMDiffOn I (𝓘(ℝ, ℝ).prod J) ∞ (j k).symm (j k).target
  disjoint : Pairwise (onFun Disjoint fun k => (j k).target)
  mem_source k p : p ∈ (j k).source ↔ 0 < ε k * p.1
  isClosed k : IsClosed (j k '' {p | 1 ≤ ε k * p.1})

namespace AreHalfCylinders

variable (h : AreHalfCylinders I J ε j)
include h

/-- The half-cylinders are closed from each positive time on. -/
theorem isClosed_image_of_le [T2Space M] (k : κ) [CompactSpace (S k)] {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : IsClosed (j k '' {p | δ ≤ ε k * p.1}) := by
  have hc : Continuous fun p : ℝ × S k => ε k * p.1 := continuous_const.mul continuous_fst
  have h1 : {p : ℝ × S k | δ ≤ ε k * p.1} =
      {p | 1 ≤ ε k * p.1} ∪ {p | δ ≤ ε k * p.1 ∧ ε k * p.1 ≤ 1} := by
    ext p
    exact ⟨fun h => (le_total 1 (ε k * p.1)).imp id fun h' => ⟨h, h'⟩,
      fun h => h.elim hδ1.trans And.left⟩
  have h2 : IsCompact {p : ℝ × S k | δ ≤ ε k * p.1 ∧ ε k * p.1 ≤ 1} := by
    refine ((isCompact_Icc (a := -1) (b := 1)).prod (isCompact_univ (X := S k))).of_isClosed_subset
      ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
        fun p hp => ⟨abs_le.1 ?_, mem_univ _⟩
    have h3 : |ε k| = 1 := by
      have h4 := abs_mul_abs_self (ε k)
      have h5 := h.mul_self k
      nlinarith [abs_nonneg (ε k)]
    have h4 : |p.1| = |ε k * p.1| := by rw [abs_mul, h3, one_mul]
    rw [h4, abs_of_pos (hδ.trans_le hp.1)]
    exact hp.2
  rw [h1, image_union]
  exact (h.isClosed k).union (h2.image_of_continuousOn ((j k).continuousOn.mono fun p hp =>
    (h.mem_source k p).2 (hδ.trans_le hp.1))).isClosed

/-- **The times on disjoint half-cylinders** in a manifold can be changed smoothly. -/
theorem exists_timeChange [Finite κ] [T2Space M] [∀ k, CompactSpace (S k)] {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t s, 0 < t → 0 < ρ (t, s))
    (hρδ : ∀ t s, t ≤ δ → ρ (t, s) = t) :
    ∃ ψ : M × ℝ → M, ContMDiff (I.prod 𝓘(ℝ)) I ∞ ψ ∧
      (∀ k p s, 0 < ε k * p.1 → ψ (j k p, s) = j k (ε k * ρ (ε k * p.1, s), p.2)) ∧
        ∀ x s, (∀ k, x ∉ (j k).target) → ψ (x, s) = x := by
  classical
  let g (k : κ) (q : M × ℝ) : M :=
    j k (ε k * ρ (ε k * ((j k).symm q.1).1, q.2), ((j k).symm q.1).2)
  have hmem (k : κ) {x : M} (hx : x ∈ (j k).target) (s : ℝ) :
      (ε k * ρ (ε k * ((j k).symm x).1, s), ((j k).symm x).2) ∈ (j k).source := by
    rw [h.mem_source, ← mul_assoc, h.mul_self, one_mul]
    exact hρ0 _ _ ((h.mem_source k _).1 ((j k).map_target hx))
  have hex (q : M × ℝ) : ∃ y, (∀ k, q.1 ∈ (j k).target → y = g k q) ∧
      ((∀ k, q.1 ∉ (j k).target) → y = q.1) := by
    by_cases hq : ∃ k, q.1 ∈ (j k).target
    · obtain ⟨k, hk⟩ := hq
      refine ⟨g k q, fun l hl => ?_, fun h => absurd hk (h k)⟩
      rw [h.disjoint.eq (not_disjoint_iff.2 ⟨q.1, hk, hl⟩)]
    · exact ⟨q.1, fun k hk => absurd ⟨k, hk⟩ hq, fun _ => rfl⟩
  choose ψ hψ hψ' using hex
  refine ⟨ψ, fun q => ?_, fun k p s hp => ?_, fun x s => hψ' (x, s)⟩
  · by_cases hq : ∃ k, q.1 ∈ (j k).target
    · obtain ⟨k, hk⟩ := hq
      have h1 : ContMDiffAt (I.prod 𝓘(ℝ)) (𝓘(ℝ, ℝ).prod J) ∞ (fun q : M × ℝ => (j k).symm q.1) q :=
        ((h.contMDiffOn_symm k).contMDiffAt ((j k).open_target.mem_nhds hk)).comp q contMDiffAt_fst
      have h2 : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun q : M × ℝ => ε k * ρ (ε k * ((j k).symm q.1).1, q.2)) q :=
        contMDiffAt_const.mul (hρ.contMDiff.contMDiffAt.comp q
          ((contMDiffAt_const.mul (contMDiffAt_fst.comp q h1)).prodMk_space contMDiffAt_snd))
      refine ContMDiffAt.congr_of_eventuallyEq (f := g k) (((h.contMDiffOn k).contMDiffAt
        ((j k).open_source.mem_nhds (hmem k hk q.2))).comp q
          (h2.prodMk (contMDiffAt_snd.comp q h1))) ?_
      filter_upwards [((j k).open_target.preimage continuous_fst).mem_nhds hk] with q' hq'
        using hψ q' k hq'
    · push Not at hq
      refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      have h1 : q.1 ∉ ⋃ k, j k '' {p | δ ≤ ε k * p.1} := by
        simp only [mem_iUnion, not_exists]
        rintro k ⟨p, hp, hpq⟩
        exact hq k (hpq ▸ (j k).map_source ((h.mem_source k p).2 (hδ.trans_le hp)))
      filter_upwards [((isClosed_iUnion_of_finite fun k => h.isClosed_image_of_le k hδ
        hδ1).isOpen_compl.preimage continuous_fst).mem_nhds h1] with q' hq'
      by_cases hk : ∃ k, q'.1 ∈ (j k).target
      · obtain ⟨k, hk⟩ := hk
        have h2 : ε k * ((j k).symm q'.1).1 ≤ δ := by
          by_contra! h3
          exact hq' (mem_iUnion.2 ⟨k, _, h3.le, (j k).right_inv hk⟩)
        rw [hψ q' k hk]
        simp only [g]
        rw [hρδ _ _ h2, ← mul_assoc, h.mul_self, one_mul]
        exact (j k).right_inv hk
      · exact hψ' q' (not_exists.1 hk)
  · have hp' := (h.mem_source k p).2 hp
    rw [hψ _ k ((j k).map_source hp')]
    simp only [g]
    rw [(j k).left_inv hp']

/-- The late points of a half-cylinder do not belong to a given compact set. -/
theorem exists_forall_notMem (k : κ) {K : Set M} (hK : IsCompact K) :
    ∃ R, ∀ p, R < ε k * p.1 → j k p ∉ K := by
  have h1 : IsCompact (K ∩ j k '' {p | 1 ≤ ε k * p.1}) := hK.inter_right (h.isClosed k)
  have h2 : ContinuousOn (fun x => ε k * ((j k).symm x).1)
      (K ∩ j k '' {p | 1 ≤ ε k * p.1}) := by
    refine continuousOn_const.mul
      (continuous_fst.comp_continuousOn ((j k).symm.continuousOn.mono ?_))
    rintro _ ⟨-, p, hp, rfl⟩
    exact (j k).map_source ((h.mem_source k p).2 (one_pos.trans_le hp))
  obtain ⟨R, hR⟩ := h1.bddAbove_image h2
  refine ⟨max R 1, fun p hp hpK => ?_⟩
  have hp1 : 1 < ε k * p.1 := (le_max_right R 1).trans_lt hp
  have h3 := hR (mem_image_of_mem _ ⟨hpK, mem_image_of_mem (j k) hp1.le⟩)
  rw [(j k).left_inv ((h.mem_source k p).2 (one_pos.trans hp1))] at h3
  exact ((le_max_left R 1).trans_lt hp).not_ge h3

/-- A change of the times which moves the times from `1 / 2` on by `ρ`. -/
private theorem exists_push [Finite κ] [T2Space M] [∀ k, CompactSpace (S k)] {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, 0 < t → 0 < ρ t) :
    ∃ ψ : M × ℝ → M, ContMDiff (I.prod 𝓘(ℝ)) I ∞ ψ ∧ (∀ x, ψ (x, 1) = x) ∧
      (∀ k p, 0 < ε k * p.1 → ∃ r ∈ Icc (0 : ℝ) 1, (1 / 2 ≤ ε k * p.1 → r = 1) ∧
        ψ (j k p, 0) = j k (ε k * ((1 - r) * (ε k * p.1) + r * ρ (ε k * p.1)), p.2)) ∧
          ∀ x, (∀ k, x ∉ (j k).target) → ψ (x, 0) = x := by
  let χ (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)
  let r (q : ℝ × ℝ) : ℝ := (1 - Real.smoothTransition q.2) * χ q.1
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hr : ContDiff ℝ ∞ r := (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    contDiff_snd)).mul (hχ.comp contDiff_fst)
  have hr0 (q : ℝ × ℝ) : 0 ≤ r q := mul_nonneg
    (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
  have hr1 (q : ℝ × ℝ) : r q ≤ 1 := mul_le_one₀
    (sub_le_self _ (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  obtain ⟨ψ, hψ, h1, h2⟩ := h.exists_timeChange (δ := 1 / 4) (by norm_num) (by norm_num)
    (ρ := fun q => (1 - r q) * q.1 + r q * ρ q.1)
    (((contDiff_const.sub hr).mul contDiff_fst).add (hr.mul (hρ.comp contDiff_fst)))
    (fun t s ht => by
      obtain h3 | h3 := (hr0 (t, s)).eq_or_lt
      · rw [← h3]
        simpa using ht
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hr1 _)) ht.le)
          (mul_pos h3 (hρ0 t ht)))
    fun t s ht => by
      have h3 : r (t, s) = 0 := mul_eq_zero_of_right _
        (Real.smoothTransition.zero_of_nonpos (by linarith))
      simp only [h3, sub_zero, one_mul, zero_mul, add_zero]
  refine ⟨ψ, hψ, fun x => ?_, fun k p hp => ⟨r (ε k * p.1, 0), ⟨hr0 _, hr1 _⟩, fun hp' => ?_,
    h1 k p 0 hp⟩, fun x => h2 x 0⟩
  · by_cases hx : ∃ k, x ∈ (j k).target
    · obtain ⟨k, hk⟩ := hx
      have h3 := (j k).map_target hk
      have h4 := h1 k _ 1 ((h.mem_source k _).1 h3)
      have h5 : r (ε k * ((j k).symm x).1, 1) = 0 := by
        simp only [r, Real.smoothTransition.one, sub_self, zero_mul]
      simp only [h5, sub_zero, one_mul, zero_mul, add_zero] at h4
      rwa [← mul_assoc, h.mul_self, one_mul, (j k).right_inv hk] at h4
    · exact h2 x 1 (not_exists.1 hx)
  · simp only [r, χ, Real.smoothTransition.zero, sub_zero, one_mul]
    exact Real.smoothTransition.one_of_one_le (by linarith)

/-- **The manifold can be pushed off the late parts** of the half-cylinders. -/
theorem exists_pushIn [Finite κ] [T2Space M] [∀ k, CompactSpace (S k)] :
    ∃ ψ : M × ℝ → M, ContMDiff (I.prod 𝓘(ℝ)) I ∞ ψ ∧ (∀ x, ψ (x, 1) = x) ∧
      ∀ x k, ψ (x, 0) ∉ j k '' {p | 1 ≤ ε k * p.1} := by
  obtain ⟨ψ, hψ, h1, h2, h3⟩ := h.exists_push (ρ := fun _ => 1 / 2) contDiff_const
    fun _ _ => by norm_num
  refine ⟨ψ, hψ, h1, fun x k => ?_⟩
  rintro ⟨p, hp, hpx⟩
  have hp0 := (h.mem_source k p).2 (one_pos.trans_le hp)
  by_cases hx : ∃ l, x ∈ (j l).target
  · obtain ⟨l, hl⟩ := hx
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (j l).source, j l q = x :=
      ⟨_, (j l).map_target hl, (j l).right_inv hl⟩
    have ht := (h.mem_source l q).1 hq
    obtain ⟨r, hr, hr1, h4⟩ := h2 l q ht
    have h5 : (1 - r) * (ε l * q.1) + r * (1 / 2) ≤ 1 / 2 := by
      rcases le_total (1 / 2) (ε l * q.1) with h6 | h6
      · rw [hr1 h6]
        norm_num
      · nlinarith [hr.1, hr.2]
    have h6 : 0 < (1 - r) * (ε l * q.1) + r * (1 / 2) := by
      obtain h7 | h7 := hr.1.eq_or_lt
      · rw [← h7]
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hr.2) ht.le]
    have h7 := (h.mem_source l (ε l * ((1 - r) * (ε l * q.1) + r * (1 / 2)), q.2)).2 <| by
      rwa [← mul_assoc, h.mul_self, one_mul]
    rw [h4] at hpx
    obtain rfl : k = l := h.disjoint.eq (not_disjoint_iff.2
      ⟨_, (j k).map_source hp0, hpx ▸ (j l).map_source h7⟩)
    have h8 := congrArg Prod.fst ((j k).injOn hp0 h7 hpx)
    have h9 : 1 ≤ ε k * p.1 := hp
    rw [h8, ← mul_assoc, h.mul_self, one_mul] at h9
    linarith
  · rw [h3 x (not_exists.1 hx)] at hpx
    exact hx ⟨k, hpx ▸ (j k).map_source hp0⟩

/-- **The half-cylinders can be pushed off a compact set** from the time `1 / 2` on. -/
theorem exists_pushOut [Finite κ] [T2Space M] [∀ k, CompactSpace (S k)] {K : Set M}
    (hK : IsCompact K) : ∃ ψ : M × ℝ → M, ContMDiff (I.prod 𝓘(ℝ)) I ∞ ψ ∧ (∀ x, ψ (x, 1) = x) ∧
      ∀ k p, 1 / 2 ≤ ε k * p.1 → ψ (j k p, 0) ∉ K := by
  choose R hR using fun k => h.exists_forall_notMem k hK
  obtain ⟨B, hB⟩ := Set.finite_range R |>.bddAbove
  obtain ⟨ψ, hψ, h1, h2, -⟩ := h.exists_push (ρ := fun t => t + max B 0)
    (contDiff_id.add contDiff_const) fun t ht => add_pos_of_pos_of_nonneg ht (le_max_right _ _)
  refine ⟨ψ, hψ, h1, fun k p hp => ?_⟩
  obtain ⟨r, -, hr, h3⟩ := h2 k p (by linarith)
  rw [h3, hr hp]
  refine hR k _ ?_
  show R k < ε k * (ε k * _)
  rw [← mul_assoc, h.mul_self]
  have h4 := hB (mem_range_self k)
  have h5 := le_max_left B 0
  linarith

end AreHalfCylinders

end

/-- The ends of a bordism are half-cylinders. -/
theorem Bordism.areHalfCylinders {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    (X : Bordism N N') : AreHalfCylinders (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3)
      (Sum.elim (fun _ => -1) fun _ => 1) (S := fun e => (Sum.elim N N' e).Space)
      (Sum.rec X.incoming X.outgoing) where
  mul_self e := by rcases e with i | k <;> simp
  contMDiffOn := Sum.rec (fun i => (X.agreesAlong_incoming i).isPositive.contMDiffOn)
    fun k => (X.agreesAlong_outgoing k).isPositive.contMDiffOn
  contMDiffOn_symm := Sum.rec (fun i => (X.agreesAlong_incoming i).isPositive.contMDiffOn_symm)
    fun k => (X.agreesAlong_outgoing k).isPositive.contMDiffOn_symm
  disjoint := by
    rintro (i | k) (i' | k') h
    all_goals exact X.disjoint h
  mem_source e p := by
    rcases e with i | k
    · exact (iff_of_eq (congrArg (p ∈ ·) (X.source_incoming i))).trans
        (show p.1 < 0 ↔ 0 < -1 * p.1 by simp)
    · exact (iff_of_eq (congrArg (p ∈ ·) (X.source_outgoing k))).trans
        (show 0 < p.1 ↔ 0 < 1 * p.1 by simp)
  isClosed e := by
    rcases e with i | k
    · show IsClosed (X.incoming i '' {p | 1 ≤ -1 * p.1})
      simpa only [neg_one_mul, le_neg] using X.isClosed_incoming i
    · show IsClosed (X.outgoing k '' {p | 1 ≤ 1 * p.1})
      simpa only [one_mul] using X.isClosed_outgoing k

end FurtherProofs.InstantonKnot
