/-
The common points of fixed curves on a surface with a family of moving curves, in blocks.
-/
import Canon.Trisection.Proofs.Loose.Lift

/-!
# Stable blocks of common points

Let disjoint curves on a surface, the upper ones, move in a smooth family, and let the lower ones be
the cores of disjoint bands. Near every member of the family whose curves do not fill a lower curve,
the common points of upper and lower curves lie in finitely many blocks: an interval of an upper
curve over an interval of a lower curve, on which the upper curve has no vertical tangent for all
members, or no horizontal one, and at the ends of which it is off the lower curve. No generic
position is asked of the family. The curves are read from starting points off the other ones.

The blocks are those of `Canon.CodeValue.exists_stableIntervals`.

## Main definitions

* `StableBlocks f B U c u K`: blocks for the members `B p` with `p` in `U`.

## Main results

* `exists_stableBlocks`: they exist near every member.
-/

open Set Function Module Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {m m' : ℕ} {P : Type*}

/-- Blocks `k` in `K` which contain the common points of the cores of the bands `f j` and the
curves `B p i`, for all `p` in `U`. The lower curves are read from the angles `c j`, the upper ones
from the parameters `u i`. -/
structure StableBlocks (f : Fin m → ℝ × ℝ → F) (B : P → Fin m' → SimpleClosedCurve (𝓡 2) F)
    (U : Set P) (c : Fin m → ℝ) (u : Fin m' → ℝ) (K : Type) where
  /-- The upper curve of a block. -/
  upper : K → Fin m'
  /-- The lower curve of a block. -/
  lower : K → Fin m
  /-- The start of the interval on the upper curve. -/
  left : K → ℝ
  /-- The end of the interval on the upper curve. -/
  right : K → ℝ
  /-- The start of the interval on the lower curve. -/
  low : K → ℝ
  /-- The end of the interval on the lower curve. -/
  high : K → ℝ
  left_lt_right : ∀ k, left k < right k
  lt_left : ∀ k, u (upper k) < left k
  right_lt : ∀ k, right k < u (upper k) + 1
  le_low : ∀ k, c (lower k) ≤ low k
  high_le : ∀ k, high k ≤ c (lower k) + 1
  /-- The intervals on an upper curve are disjoint. -/
  upper_sep : ∀ k k', upper k = upper k' → k ≠ k' → right k < left k' ∨ right k' < left k
  /-- The intervals on a lower curve are disjoint. -/
  lower_sep : ∀ k k', lower k = lower k' → k ≠ k' → high k ≤ low k' ∨ high k' ≤ low k
  /-- The upper curve runs in the band over the interval of the lower curve. -/
  mem : ∀ p ∈ U, ∀ k, ∀ t ∈ Icc (left k) (right k), B p (upper k) t ∈ range (f (lower k)) ∧
    bandAngle (f (lower k)) (c (lower k)) (B p (upper k) t) ∈ Ioo (low k) (high k)
  /-- The angle grows or falls, or the height has a derivative without zeros. -/
  deriv_ne_zero : ∀ k,
    (∀ p ∈ U, ∀ t ∈ Icc (left k) (right k),
      0 < deriv (fun s => bandAngle (f (lower k)) (c (lower k)) (B p (upper k) s)) t) ∨
    (∀ p ∈ U, ∀ t ∈ Icc (left k) (right k),
      deriv (fun s => bandAngle (f (lower k)) (c (lower k)) (B p (upper k) s)) t < 0) ∨
    ∀ p ∈ U, ∀ t ∈ Icc (left k) (right k),
      deriv (fun s => bandHeight (f (lower k)) (B p (upper k) s)) t ≠ 0
  /-- The ends of the upper interval are off the lower curve. -/
  height_ne_zero : ∀ p ∈ U, ∀ k, bandHeight (f (lower k)) (B p (upper k) (left k)) ≠ 0 ∧
    bandHeight (f (lower k)) (B p (upper k) (right k)) ≠ 0
  /-- The side on which an end lies is the same for all members. -/
  signOf_eq : ∀ p ∈ U, ∀ q ∈ U, ∀ k,
    signOf (bandHeight (f (lower k)) (B p (upper k) (left k))) =
        signOf (bandHeight (f (lower k)) (B q (upper k) (left k))) ∧
      signOf (bandHeight (f (lower k)) (B p (upper k) (right k))) =
        signOf (bandHeight (f (lower k)) (B q (upper k) (right k)))
  /-- Every common point lies in a block. -/
  cover : ∀ p ∈ U, ∀ i j s t, B p i t = f j (s, 0) → ∃ k, upper k = i ∧ lower k = j ∧
    ∃ z : ℤ, t + z ∈ Ioo (left k) (right k)

variable [T2Space F] [NormedAddCommGroup P] [NormedSpace ℝ P] {f : Fin m → ℝ × ℝ → F}

/-- **Near every member of a smooth family of disjoint curves the common points with the cores of
disjoint bands lie in stable blocks**, if no core is filled by the curves of this member and the
starting points of the curves are off the bands. -/
theorem exists_stableBlocks (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    (hdisj : Pairwise fun j j' => Disjoint (range (f j)) (range (f j')))
    (B : P → Fin m' → SimpleClosedCurve (𝓡 2) F)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun z : P × ℝ => B z.1 i z.2) (p₀ : P)
    (hb : Pairwise fun i i' => Disjoint (B p₀ i).range (B p₀ i').range)
    (hno : ∀ j, ¬((hf j).parallel 0).range ⊆ ⋃ i, (B p₀ i).range) (u : Fin m' → ℝ)
    (hu : ∀ i j, B p₀ i (u i) ∉ range (f j)) :
    ∃ c : Fin m → ℝ, (∀ j, f j (c j, 0) ∉ ⋃ i, (B p₀ i).range) ∧
      ∃ (K : Type) (_ : Finite K), ∃ U ∈ 𝓝 p₀, Nonempty (StableBlocks f B U c u K) := by
  classical
  set C := ⋃ i, (B p₀ i).range
  have hband : ∀ {j j' x}, x ∈ range (f j) → x ∈ range (f j') → j = j' := fun {j j' x} h h' =>
    by_contra fun hne => disjoint_left.1 (hdisj hne) h h'
  have hpieces := fun j => exists_stableIntervals (hf j) (B p₀) hb (hno j)
  choose cut S hS hSdis hScov using hpieces
  let K := Σ j : Fin m, {q : ℝ × ℝ // q ∈ S j}
  choose iK lK rK hK using fun k : K => (hS k.1 k.2.1 k.2.2).2.2.2
  have hqI : ∀ k : K, cut k.1 ≤ k.2.1.1 ∧ k.2.1.1 < k.2.1.2 ∧ k.2.1.2 ≤ cut k.1 + 1 := fun k =>
    ⟨(hS k.1 k.2.1 k.2.2).1, (hS k.1 k.2.1 k.2.2).2.1, (hS k.1 k.2.1 k.2.2).2.2.1⟩
  have hcut : ∀ j, f j (cut j, 0) ∉ C := fun j h => by
    obtain ⟨q, hq, z, hz⟩ := hScov j _ h
    obtain ⟨h₁, -, h₂⟩ := hqI ⟨j, q, hq⟩
    have h₃ : (0 : ℝ) < z := by linarith [hz.1]
    have h₄ : (z : ℝ) < 1 := by linarith [hz.2]
    have h₅ : 0 < z := by exact_mod_cast h₃
    have h₆ : z < 1 := by exact_mod_cast h₄
    omega
  refine ⟨cut, hcut, K, inferInstance, ?_⟩
  -- the intervals between the starting points
  let zK : K → ℤ := fun k => -⌊lK k - u (iK k)⌋
  set l : K → ℝ := fun k => lK k + zK k
  set r : K → ℝ := fun k => rK k + zK k
  have hT : ∀ k : K, IsStableInterval (f k.1) (cut k.1) C (B p₀ (iK k)) (l k) (r k)
      k.2.1.1 k.2.1.2 := fun k => (hK k).translate (zK k)
  have hstart : ∀ (k : K) (z : ℤ), u (iK k) + z ∉ Icc (l k) (r k) := fun k z hz => by
    have := ((hT k).mem _ hz).1
    rw [apply_add_int] at this
    exact hu _ _ this
  have hl : ∀ k, u (iK k) < l k := fun k => by
    have h₁ : u (iK k) ≤ l k := by
      have := Int.floor_le (lK k - u (iK k))
      simp only [l, zK]
      push_cast
      linarith
    refine h₁.lt_of_ne fun h => hstart k 0 ?_
    rw [Int.cast_zero, add_zero, h]
    exact left_mem_Icc.2 (hT k).lt.le
  have hr : ∀ k, r k < u (iK k) + 1 := fun k => by
    by_contra hge
    refine hstart k 1 ?_
    rw [Int.cast_one]
    refine ⟨?_, not_lt.1 hge⟩
    have := Int.lt_floor_add_one (lK k - u (iK k))
    simp only [l, zK]
    push_cast
    linarith
  -- conditions near the member
  have hsmA : ∀ {i j c} {p : P} {t : ℝ}, B p i t ∈ range (f j) →
      bandAngle (f j) c (B p i t) ≠ c →
      ContDiffAt ℝ ∞ (fun w : P × ℝ => bandAngle (f j) c (B w.1 i w.2)) (p, t) :=
    fun {i j c p t} h h' => contDiffAt_bandAngle_comp (hf j) (hB i (p, t)) h h'
  have hsmH : ∀ {i j} {p : P} {t : ℝ}, B p i t ∈ range (f j) →
      ContDiffAt ℝ ∞ (fun w : P × ℝ => bandHeight (f j) (B w.1 i w.2)) (p, t) :=
    fun {i j p t} h => contDiffAt_bandHeight_comp (hf j) (hB i (p, t)) h
  have hevR : ∀ {i j} {p : P} {t : ℝ}, B p i t ∈ range (f j) →
      ∀ᶠ w : P × ℝ in 𝓝 (p, t), B w.1 i w.2 ∈ range (f j) := fun {i j p t} h =>
    (hB i).continuous.continuousAt.eventually ((hf j).isOpen_range.mem_nhds h)
  have E1 : ∀ᶠ p in 𝓝 p₀, ∀ k : K, ∀ t ∈ Icc (l k) (r k), B p (iK k) t ∈ range (f k.1) ∧
      bandAngle (f k.1) (cut k.1) (B p (iK k) t) ∈ Ioo k.2.1.1 k.2.1.2 := by
    refine eventually_all.2 fun k => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht => ?_
    obtain ⟨h₁, h₂⟩ := (hT k).mem t ht
    exact (hevR h₁).and ((hsmA h₁ ((hqI k).1.trans_lt h₂.1).ne').continuousAt.eventually
      (isOpen_Ioo.mem_nhds h₂))
  let Q₁ : K → P → Prop := fun k p => ∀ t ∈ Icc (l k) (r k),
    0 < deriv (fun s => bandAngle (f k.1) (cut k.1) (B p (iK k) s)) t
  let Q₂ : K → P → Prop := fun k p => ∀ t ∈ Icc (l k) (r k),
    deriv (fun s => bandAngle (f k.1) (cut k.1) (B p (iK k) s)) t < 0
  let Q₃ : K → P → Prop := fun k p => ∀ t ∈ Icc (l k) (r k),
    deriv (fun s => bandHeight (f k.1) (B p (iK k) s)) t ≠ 0
  have E2 : ∀ k : K, (∀ᶠ p in 𝓝 p₀, Q₁ k p) ∨ (∀ᶠ p in 𝓝 p₀, Q₂ k p) ∨ ∀ᶠ p in 𝓝 p₀, Q₃ k p := by
    intro k
    have hA : ∀ t ∈ Icc (l k) (r k), ContinuousAt (fun v : P × ℝ =>
        deriv (fun s => bandAngle (f k.1) (cut k.1) (B v.1 (iK k) s)) v.2) (p₀, t) := fun t ht =>
      continuousAt_deriv_snd (hsmA ((hT k).mem t ht).1
        ((hqI k).1.trans_lt ((hT k).mem t ht).2.1).ne')
    rcases (hT k).deriv_ne_zero with h | h
    · rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (l k) (r k))
        (fun t ht => (differentiableAt_of_deriv_ne_zero (h t ht)).hasDerivAt.hasDerivWithinAt) h
        with h' | h'
      · exact .inr (.inl (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
          (hA t ht).eventually (gt_mem_nhds (h' t ht))))
      · exact .inl (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
          (hA t ht).eventually (lt_mem_nhds (h' t ht)))
    · exact .inr (.inr (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        (continuousAt_deriv_snd (hsmH ((hT k).mem t ht).1)).eventually_ne (h t ht)))
  have hE2 : ∀ Q : K → P → Prop, ∀ᶠ p in 𝓝 p₀, ∀ k, (∀ᶠ p in 𝓝 p₀, Q k p) → Q k p := fun Q =>
    eventually_all.2 fun k => eventually_imp_distrib_left.2 fun h => h
  have E3 : ∀ᶠ p in 𝓝 p₀, ∀ k : K, ∀ t ∈ ({l k, r k} : Finset ℝ),
      bandHeight (f k.1) (B p (iK k) t) ≠ 0 ∧
        signOf (bandHeight (f k.1) (B p (iK k) t)) =
          signOf (bandHeight (f k.1) (B p₀ (iK k) t)) := by
    refine eventually_all.2 fun k =>
      (eventually_all_finite (Finset.finite_toSet _)).2 fun t ht => ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ht
    have hmem : t ∈ Icc (l k) (r k) ∧ bandHeight (f k.1) (B p₀ (iK k) t) ≠ 0 := by
      rcases ht with rfl | rfl
      · exact ⟨left_mem_Icc.2 (hT k).lt.le, (hT k).height_left⟩
      · exact ⟨right_mem_Icc.2 (hT k).lt.le, (hT k).height_right⟩
    have hc : ContinuousAt (fun p => bandHeight (f k.1) (B p (iK k) t)) p₀ :=
      (hsmH ((hT k).mem t hmem.1).1).continuousAt.comp
        (f := fun p : P => (p, t)) (continuous_id.prodMk continuous_const).continuousAt
    rcases hmem.2.lt_or_gt with h | h
    · exact (hc.eventually (gt_mem_nhds h)).mono fun p hp => ⟨hp.ne, by
        simp [signOf, hp.not_gt, h.not_gt]⟩
    · exact (hc.eventually (lt_mem_nhds h)).mono fun p hp => ⟨hp.ne', by simp [signOf, hp, h]⟩
  let Cov : Fin m' → Fin m → ℝ → Prop := fun i j t =>
    ∃ k : K, iK k = i ∧ k.1 = j ∧ ∃ z : ℤ, t + z ∈ Ioo (l k) (r k)
  have E5 : ∀ᶠ p in 𝓝 p₀, ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, B p i t ∈ ((hf j).parallel 0).range →
      Cov i j t := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    by_cases hin : B p₀ i t ∈ ((hf j).parallel 0).range
    · obtain ⟨x, hx⟩ := hin
      obtain ⟨q, hq, z, hz⟩ := hScov j x (mem_iUnion.2 ⟨i, t, hx.symm⟩)
      set k : K := ⟨j, q, hq⟩
      obtain ⟨t', ht', htx⟩ := (hT k).complete (x + z) (Ioo_subset_Icc_self hz) (by
        show f j (x + z, 0) ∈ C
        rw [(hf j).apply_add_int]
        exact mem_iUnion.2 ⟨i, t, hx.symm⟩)
      have htx' : B p₀ (iK k) t' = B p₀ i t := by
        rw [htx, show f k.1 (x + z, 0) = f j (x, 0) from (hf j).apply_add_int x 0 z]
        exact hx
      have hi : iK k = i :=
        by_contra fun hne => disjoint_left.1 (hb hne) ⟨t', htx'⟩ ⟨t, rfl⟩
      rw [hi] at htx'
      obtain ⟨z', hz'⟩ := (B p₀ i).injective_mod _ _ htx'.symm
      have hev : ∀ᶠ w : P × ℝ in 𝓝 (p₀, t), w.2 + z' ∈ Ioo (l k) (r k) :=
        (continuous_snd.add continuous_const).continuousAt.eventually
          (isOpen_Ioo.mem_nhds (show t + (z' : ℝ) ∈ _ from hz'.symm ▸ ht'))
      exact hev.mono fun w hw _ => ⟨k, hi, rfl, z', hw⟩
    · have hout : ∀ᶠ w : P × ℝ in 𝓝 (p₀, t), B w.1 i w.2 ∈ ((hf j).parallel 0).rangeᶜ :=
        (hB i).continuous.continuousAt.eventually
          (((hf j).parallel 0).isCompact_range.isClosed.isOpen_compl.mem_nhds
            (x := B p₀ i t) hin)
      exact hout.mono fun w hw h => absurd h hw
  obtain ⟨U, hU, hUE⟩ :=
    (E1.and ((hE2 Q₁).and ((hE2 Q₂).and ((hE2 Q₃).and (E3.and E5))))).exists_mem
  refine ⟨U, hU, ⟨{
    upper := iK
    lower := fun k => k.1
    left := l
    right := r
    low := fun k => k.2.1.1
    high := fun k => k.2.1.2
    left_lt_right := fun k => (hT k).lt
    lt_left := hl
    right_lt := hr
    le_low := fun k => (hqI k).1
    high_le := fun k => (hqI k).2.2
    upper_sep := ?_
    lower_sep := ?_
    mem := fun p hp => (hUE p hp).1
    deriv_ne_zero := fun k => (E2 k).imp (fun h p hp => (hUE p hp).2.1 k h)
      (Or.imp (fun h p hp => (hUE p hp).2.2.1 k h) fun h p hp => (hUE p hp).2.2.2.1 k h)
    height_ne_zero := fun p hp k => ⟨((hUE p hp).2.2.2.2.1 k (l k) (by simp)).1,
      ((hUE p hp).2.2.2.2.1 k (r k) (by simp)).1⟩
    signOf_eq := fun p hp q hq k => ⟨((hUE p hp).2.2.2.2.1 k (l k) (by simp)).2.trans
        ((hUE q hq).2.2.2.2.1 k (l k) (by simp)).2.symm,
      ((hUE p hp).2.2.2.2.1 k (r k) (by simp)).2.trans
        ((hUE q hq).2.2.2.2.1 k (r k) (by simp)).2.symm⟩
    cover := ?_ }⟩⟩
  · -- two intervals on one upper curve
    intro k k' hkk hne
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    obtain ⟨t, ht, ht'⟩ : ∃ t, t ∈ Icc (l k) (r k) ∧ t ∈ Icc (l k') (r k') := by
      rcases le_total (l k) (l k') with h | h
      · exact ⟨l k', ⟨h, hcon.1⟩, left_mem_Icc.2 (hT k').lt.le⟩
      · exact ⟨l k, left_mem_Icc.2 (hT k).lt.le, ⟨h, hcon.2⟩⟩
    have h₁ := (hT k).mem t ht
    have h₂ := (hT k').mem t ht'
    rw [← hkk] at h₂
    obtain ⟨j, q, hq⟩ := k
    obtain ⟨j', q', hq'⟩ := k'
    obtain rfl : j = j' := hband h₁.1 h₂.1
    have hne' : q ≠ q' := fun h => hne (by subst h; rfl)
    rcases hSdis j q hq q' hq' hne' with h | h <;>
      linarith [h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2]
  · rintro ⟨j, q, hq⟩ ⟨j', q', hq'⟩ hjj hne
    obtain rfl : j = j' := hjj
    exact hSdis j q hq q' hq' fun h => hne (by subst h; rfl)
  · intro p hp i j s t hst
    have hfr : B p i (Int.fract t) ∈ ((hf j).parallel 0).range := by
      refine ⟨s, ?_⟩
      rw [← apply_add_int (B p i) (Int.fract t) ⌊t⌋, Int.fract_add_floor]
      exact hst.symm
    obtain ⟨k, hi, hj, z, hz⟩ := (hUE p hp).2.2.2.2.2 i j _
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ hfr
    refine ⟨k, hi, hj, z - ⌊t⌋, ?_⟩
    rw [Int.fract] at hz
    push_cast
    rwa [show t + ((z : ℝ) - ⌊t⌋) = t - ⌊t⌋ + z by ring]

end FurtherProofs.KuperbergFramed
