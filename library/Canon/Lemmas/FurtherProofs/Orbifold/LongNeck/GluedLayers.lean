/-
Overlapping products in four-orbifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LayeredData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LongerFamily
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Products

/-!
# Layered data on longer necks over orbifolds

Let the halves of a long neck be covered by open sets and products which may overlap, among which
are the ends that are joined.  Then the whole is covered by an open set and such products.  If the
terms of an equation only depend on the slices of the products on the halves, this is so on the
whole, for each length of the neck.

## Main results

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.mem_layeredData`: the data on the whole.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.longerFamily_mem_layeredData`: longer necks.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.PropertyP (FormSpace contDiff_lateTime lateTime lateTime_lt_iff lateTime_of_ge
  lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R]

section Parts

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I₁ L n} {T'' : MetricFrame I₂ R n}
  {s : L → ℝ} {s' : R → ℝ} {r b δ : ℝ}

/-- The product `N` in the whole is the part before the time `b` of the product `N'` in a half. -/
private structure IsPart (j : OpenPartialHomeomorph L M) (s : L → ℝ) (b : ℝ) (t' : L → ℝ)
    (N' : Set L) (J' : Set ℝ) (t : M → ℝ) (N : Set M) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  ordConnected : J.OrdConnected
  subset : J ⊆ J'
  mem_iff {x : L} : x ∈ N' → (t' x ∈ J ↔ s x < b)
  image_eq : j '' (N' ∩ t' ⁻¹' J) = N
  apply_eq {x : L} : x ∈ N' → t' x ∈ J → t (j x) = t' x

namespace IsPart

variable {j : OpenPartialHomeomorph L M} {t' : L → ℝ} {N' : Set L} {J' : Set ℝ} {t : M → ℝ}
  {N : Set M} {J : Set ℝ} (h : IsPart j s b t' N' J' t N J)
include h

private theorem exists_eq {y : M} (hy : y ∈ N) : ∃ x ∈ N', s x < b ∧ j x = y ∧ t y = t' x := by
  obtain ⟨x, hx, rfl⟩ := h.image_eq.superset hy
  exact ⟨x, hx.1, (h.mem_iff hx.1).1 hx.2, rfl, h.apply_eq hx.1 hx.2⟩

private theorem mem {x : L} (hx : x ∈ N') (hxb : s x < b) : j x ∈ N :=
  h.image_eq.subset ⟨x, ⟨hx, (h.mem_iff hx).2 hxb⟩, rfl⟩

variable (hj : ∀ x, s x < b → x ∈ j.source)

/-- The part of a set which is full slices of the product on the half. -/
private theorem exists_inter_eq {A : Set M} {A' : Set L} (hA : ∀ x, s x < b → (j x ∈ A ↔ x ∈ A'))
    (h1 : ∃ O, IsOpen O ∧ N' ∩ A' = N' ∩ t' ⁻¹' O) : ∃ O, IsOpen O ∧ N ∩ A = N ∩ t ⁻¹' O := by
  obtain ⟨O, hO, h2⟩ := h1
  refine ⟨O, hO, ?_⟩
  ext y
  refine and_congr_right fun hy => ?_
  obtain ⟨x, hx, hxb, rfl, hxt⟩ := h.exists_eq hy
  rw [hA x hxb, mem_preimage, hxt]
  exact ⟨fun h3 => (h2.subset ⟨hx, h3⟩).2, fun h3 => (h2.superset ⟨hx, h3⟩).2⟩

include hj

private theorem mem_iff_mem {x : L} (hx : s x < b) : j x ∈ N ↔ x ∈ N' := by
  refine ⟨fun hy => ?_, fun h1 => h.mem h1 hx⟩
  obtain ⟨z, hz, hzb, hzx, -⟩ := h.exists_eq hy
  exact j.injOn (hj z hzb) (hj x hx) hzx ▸ hz

/-- Two products on the half. -/
private theorem eq_iff_eq {u' : L → ℝ} {Q' : Set L} {K' : Set ℝ} {u : M → ℝ} {Q : Set M}
    {K : Set ℝ} (h' : IsPart j s b u' Q' K' u Q K)
    (h1 : ∀ {x y}, x ∈ N' ∩ Q' → y ∈ N' ∩ Q' → (t' y = t' x ↔ u' y = u' x)) {x y : M}
    (hx : x ∈ N ∩ Q) (hy : y ∈ N ∩ Q) : t y = t x ↔ u y = u x := by
  obtain ⟨z, hz, hzb, rfl, hzt⟩ := h.exists_eq hx.1
  obtain ⟨w, hw, hwb, rfl, hwt⟩ := h.exists_eq hy.1
  have hz' := (h'.mem_iff_mem hj hzb).1 hx.2
  have hw' := (h'.mem_iff_mem hj hwb).1 hy.2
  rw [hzt, hwt, h'.apply_eq hz' ((h'.mem_iff hz').2 hzb), h'.apply_eq hw' ((h'.mem_iff hw').2 hwb)]
  exact h1 ⟨hz, hz'⟩ ⟨hw, hw'⟩

private theorem isProduct [I.Boundaryless] (h1 : T'.IsProduct t' N' J')
    (hid : T'.IsIdentification T j) : T.IsProduct t N J := by
  have h2 {x : L} (hx : x ∈ N' ∩ t' ⁻¹' J) : x ∈ j.source := hj x ((h.mem_iff hx.1).1 hx.2)
  have h3 := (h1.inter_preimage h.isOpen h.ordConnected h.subset).image hid fun _ => h2
  rw [h.image_eq] at h3
  refine h3.congr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := h.image_eq.superset hy
  rw [Function.comp_apply, j.left_inv (h2 hx), h.apply_eq hx.1 hx.2]

private theorem isPreconnected {O : Set ℝ} (hO : O ⊆ J) (h1 : IsPreconnected (N' ∩ t' ⁻¹' O)) :
    IsPreconnected (N ∩ t ⁻¹' O) := by
  have h2 : N ∩ t ⁻¹' O = j '' (N' ∩ t' ⁻¹' O) := by
    ext y
    constructor
    · rintro ⟨hy, hyO⟩
      obtain ⟨x, hx, -, rfl, hxt⟩ := h.exists_eq hy
      exact ⟨x, ⟨hx, by rwa [mem_preimage, ← hxt]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨h.image_eq.subset ⟨x, ⟨hx.1, hO hx.2⟩, rfl⟩, ?_⟩
      rw [mem_preimage, h.apply_eq hx.1 (hO hx.2)]
      exact hx.2
  rw [h2]
  exact h1.image _ (j.continuousOn.mono fun x hx => hj x ((h.mem_iff hx.1).1 (hO hx.2)))

end IsPart

namespace LongNeck

variable {X : LongNeck T' s T'' s' T r}

/-- The times of a point which belongs to both halves. -/
private theorem add_eq {x : L} {z : R} (hx : s x < 2 * r) (hz : s' z < 2 * r)
    (h : X.left x = X.right z) : s x + s' z = 2 * r := by
  have h1 := X.isNeckHalf_left.apply_eq x hx
  have h2 := X.isNeckHalf_right.apply_eq z hz
  rw [h] at h1
  linarith

private theorem mem_source_left (hb : b ≤ 2 * r) {x : L} (hx : s x < b) : x ∈ X.left.source := by
  rw [X.isNeckHalf_left.source_eq]
  exact hx.trans_le hb

/-- Open sets of both halves. -/
private theorem mem_union_image {Ω₁ : Set L} {Ω₂ : Set R} (h₁ : ∀ x ∈ Ω₁, s x ≤ 0)
    (h₂ : ∀ x ∈ Ω₂, s' x ≤ 0) {x : L} (hx : s x < 2 * r) :
    X.left x ∈ X.left '' Ω₁ ∪ X.right '' Ω₂ ↔ x ∈ Ω₁ := by
  have hr := X.pos
  refine ⟨?_, fun h => .inl ⟨x, h, rfl⟩⟩
  rintro (⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩)
  · exact X.left.injOn (mem_source_left le_rfl (by linarith [h₁ z hz]))
      (mem_source_left le_rfl hx) hzx ▸ hz
  · linarith [h₂ z hz, add_eq hx (by linarith [h₂ z hz]) hzx.symm]

/-- The product `N'` in the left half is joined in the neck to the product `N''` in the right half.
The times on `N'` have the sign `δ`. -/
private structure IsJoined (X : LongNeck T' s T'' s' T r) (δ : ℝ) (t' : L → ℝ) (N' : Set L)
    (N'' : Set R) : Prop where
  exists_eq {x : L} : x ∈ N' → 0 < s x → s x < 2 * r →
    ∃ z ∈ N'', s' z < 2 * r ∧ X.right z = X.left x
  apply_eq {x : L} : x ∈ N' → s x = lateTime (δ * t' x - 1)

/-- The products `N'` and `N''` in both halves are joined, or they do not meet. -/
private def AreJoined (X : LongNeck T' s T'' s' T r) (t' : L → ℝ) (N' : Set L) (t'' : R → ℝ)
    (N'' : Set R) : Prop :=
  X.IsJoined 1 t' N' N'' ∧ X.swap.IsJoined (-1) t'' N'' N' ∨
    ∀ x ∈ N', ∀ z ∈ N'', s x < 2 * r → s' z < 2 * r → X.left x ≠ X.right z

section Joined

variable {t' : L → ℝ} {N' : Set L} {J' : Set ℝ} {t'' : R → ℝ} {N'' : Set R} {J'' : Set ℝ}
  {t u : M → ℝ} {N Q : Set M} {J K : Set ℝ}

private theorem IsJoined.exists_inter_eq (hd : X.IsJoined δ t' N' N'')
    (h : IsPart X.left s b t' N' J' t N J) (h' : IsPart X.right s' b t'' N'' J'' u Q K)
    (hb : b ≤ 2 * r) : ∃ O, IsOpen O ∧ N ∩ Q = N ∩ t ⁻¹' O := by
  refine ⟨{v | 2 * r - b < lateTime (δ * v - 1)}, isOpen_lt continuous_const
    (contDiff_lateTime.continuous.comp (by fun_prop)), ?_⟩
  ext y
  refine and_congr_right fun hy => ?_
  obtain ⟨x, hx, hxb, rfl, hxt⟩ := h.exists_eq hy
  rw [mem_preimage, mem_ofPred_eq, hxt, ← hd.apply_eq hx]
  constructor
  · intro h1
    obtain ⟨z, hz, hzb, hzx, -⟩ := h'.exists_eq h1
    linarith [add_eq (hxb.trans_le hb) (hzb.trans_le hb) hzx.symm]
  · intro h1
    obtain ⟨z, hz, hzr, hzx⟩ := hd.exists_eq hx (by linarith) (hxb.trans_le hb)
    rw [← hzx]
    exact h'.mem hz (by linarith [add_eq (hxb.trans_le hb) hzr hzx.symm])

/-- The time on the neck. -/
private theorem IsJoined.time_eq (hd : X.IsJoined δ t' N' N'')
    (h : IsPart X.left s b t' N' J' t N J) (hb : b ≤ 2 * r) {y : M} (hy : y ∈ N)
    (h0 : -r < X.time y) : X.time y = δ * t y - 3 - r := by
  obtain ⟨x, hx, hxb, rfl, hxt⟩ := h.exists_eq hy
  have h1 := X.isNeckHalf_left.apply_eq x (hxb.trans_le hb)
  have h2 := hd.apply_eq hx
  have h3 : 2 < δ * t' x - 1 := lateTime_pos_iff.1 (by linarith)
  rw [lateTime_of_ge h3.le] at h2
  rw [h1, hxt]
  linarith

/-- Products in different halves meet in full slices. -/
private theorem AreJoined.exists_inter_eq (hd : X.AreJoined t' N' t'' N'')
    (h : IsPart X.left s b t' N' J' t N J) (h' : IsPart X.right s' b t'' N'' J'' u Q K)
    (hb : b ≤ 2 * r) : (∃ O, IsOpen O ∧ N ∩ Q = N ∩ t ⁻¹' O) ∧
      (∃ O, IsOpen O ∧ Q ∩ N = Q ∩ u ⁻¹' O) ∧
        ∀ {x y}, x ∈ N ∩ Q → y ∈ N ∩ Q → (t y = t x ↔ u y = u x) := by
  obtain ⟨h1, h2⟩ | h1 := hd
  · refine ⟨h1.exists_inter_eq h h' hb, h2.exists_inter_eq h' h hb, fun {x y} hx hy => ?_⟩
    have h3 {y} (hy : y ∈ N ∩ Q) : -r < X.time y ∧ -r < X.swap.time y := by
      obtain ⟨x, -, hxb, rfl, -⟩ := h.exists_eq hy.1
      obtain ⟨z, -, hzb, hzx, -⟩ := h'.exists_eq hy.2
      have h4 := add_eq (hxb.trans_le hb) (hzb.trans_le hb) hzx.symm
      have h5 := X.isNeckHalf_left.apply_eq x (hxb.trans_le hb)
      rw [swap_time]
      constructor <;> linarith
    have h4 := h1.time_eq h hb hx.1 (h3 hx).1
    have h5 := h1.time_eq h hb hy.1 (h3 hy).1
    have h6 := h2.time_eq h' hb hx.2 (h3 hx).2
    have h7 := h2.time_eq h' hb hy.2 (h3 hy).2
    rw [swap_time] at h6 h7
    constructor <;> intro <;> linarith
  · have h2 (y) (hy : y ∈ N) (hy' : y ∈ Q) : False := by
      obtain ⟨x, hx, hxb, rfl, -⟩ := h.exists_eq hy
      obtain ⟨z, hz, hzb, hzx, -⟩ := h'.exists_eq hy'
      exact h1 x hx z hz (hxb.trans_le hb) (hzb.trans_le hb) hzx.symm
    exact ⟨⟨∅, isOpen_empty, by ext y; simpa using h2 y⟩,
      ⟨∅, isOpen_empty, by ext y; simpa using fun h3 h4 => h2 y h4 h3⟩,
      fun hx => (h2 _ hx.1 hx.2).elim⟩

end Joined

section Layers

variable {ι ι₁ ι₂ : Type*} {Ω₁ : Set L} {t₁ : ι₁ → L → ℝ} {N₁ : ι₁ → Set L} {J₁ : ι₁ → Set ℝ}
  {Ω₂ : Set R} {t₂ : ι₂ → R → ℝ} {N₂ : ι₂ → Set R} {J₂ : ι₂ → Set ℝ} {t : ι → M → ℝ}
  {N : ι → Set M} {J : ι → Set ℝ}

/-- Up to the middle of the neck the whole is covered. -/
private theorem mem_or_exists_mem (h₁ : ∀ x, x ∈ Ω₁ ∨ ∃ i, x ∈ N₁ i) (hb : r < b)
    (h : ∀ i, ∃ k, IsPart X.left s b (t₁ i) (N₁ i) (J₁ i) (t k) (N k) (J k)) {y : M}
    (hy : X.time y ≤ 0) : y ∈ X.left '' Ω₁ ∨ ∃ k, y ∈ N k := by
  obtain ⟨h1, h2⟩ := X.apply_left_symm (y := y) (hy.trans_lt X.pos)
  refine (h₁ (X.left.symm y)).imp (fun h3 => ⟨_, h3, X.left.right_inv h1⟩) fun ⟨i, hi⟩ => ?_
  obtain ⟨k, hk⟩ := h i
  exact ⟨k, X.left.right_inv h1 ▸ hk.mem hi (by linarith)⟩

/-- **Parts of layers** on the halves cover the whole. -/
private theorem isLayered [I.Boundaryless] (h₁ : T'.IsLayered Ω₁ t₁ N₁ J₁)
    (h₂ : T''.IsLayered Ω₂ t₂ N₂ J₂) (hΩ₁ : ∀ x ∈ Ω₁, s x ≤ 0) (hΩ₂ : ∀ x ∈ Ω₂, s' x ≤ 0)
    (hr : r < b) (hb : b ≤ 2 * r) (hd : ∀ i j, X.AreJoined (t₁ i) (N₁ i) (t₂ j) (N₂ j))
    (h : ∀ k, (∃ i, IsPart X.left s b (t₁ i) (N₁ i) (J₁ i) (t k) (N k) (J k)) ∨
      ∃ i, IsPart X.right s' b (t₂ i) (N₂ i) (J₂ i) (t k) (N k) (J k))
    (h' : ∀ i, ∃ k, IsPart X.left s b (t₁ i) (N₁ i) (J₁ i) (t k) (N k) (J k))
    (h'' : ∀ i, ∃ k, IsPart X.right s' b (t₂ i) (N₂ i) (J₂ i) (t k) (N k) (J k)) :
    T.IsLayered (X.left '' Ω₁ ∪ X.right '' Ω₂) t N J := by
  have hl (x) (hx : s x < b) : x ∈ X.left.source := mem_source_left hb hx
  have hl' (x) (hx : s' x < b) : x ∈ X.right.source := mem_source_left (X := X.swap) hb hx
  have h0 := X.pos
  refine ⟨?_, fun k => ?_, fun y => ?_, fun k => ?_, fun k l => ?_, fun {k l x y} hx hy => ?_,
    fun k O hO hO' hOJ => ?_⟩
  · exact (X.left.isOpen_image_of_subset_source h₁.isOpen fun x hx =>
      hl x (by linarith [hΩ₁ x hx])).union (X.right.isOpen_image_of_subset_source h₂.isOpen
        fun x hx => hl' x (by linarith [hΩ₂ x hx]))
  · obtain ⟨i, hi⟩ | ⟨i, hi⟩ := h k
    · exact hi.isProduct hl (h₁.isProduct i) X.isNeckHalf_left.toIsIdentification
    · exact hi.isProduct hl' (h₂.isProduct i) X.isNeckHalf_right.toIsIdentification
  · rcases le_total (X.time y) 0 with hy | hy
    · exact (mem_or_exists_mem h₁.mem_or_exists_mem hr h' hy).imp_left .inl
    · exact (mem_or_exists_mem (X := X.swap) h₂.mem_or_exists_mem hr h''
        (neg_nonpos.2 hy)).imp_left .inr
  · obtain ⟨i, hi⟩ | ⟨i, hi⟩ := h k
    · exact hi.exists_inter_eq (fun x hx => mem_union_image hΩ₁ hΩ₂ (hx.trans_le hb))
        (h₁.exists_inter_eq i)
    · exact hi.exists_inter_eq (fun x hx => by
        rw [union_comm]
        exact mem_union_image (X := X.swap) hΩ₂ hΩ₁ (hx.trans_le hb)) (h₂.exists_inter_eq i)
  · obtain ⟨i, hi⟩ | ⟨i, hi⟩ := h k <;> obtain ⟨j, hj⟩ | ⟨j, hj⟩ := h l
    · exact hi.exists_inter_eq (fun x => hj.mem_iff_mem hl) (h₁.exists_inter_eq' i j)
    · exact ((hd i j).exists_inter_eq hi hj hb).1
    · exact ((hd j i).exists_inter_eq hj hi hb).2.1
    · exact hi.exists_inter_eq (fun x => hj.mem_iff_mem hl') (h₂.exists_inter_eq' i j)
  · obtain ⟨i, hi⟩ | ⟨i, hi⟩ := h k <;> obtain ⟨j, hj⟩ | ⟨j, hj⟩ := h l
    · exact hi.eq_iff_eq hl hj (h₁.eq_iff_eq (k := i) (l := j)) hx hy
    · exact ((hd i j).exists_inter_eq hi hj hb).2.2 hx hy
    · exact (((hd j i).exists_inter_eq hj hi hb).2.2 hx.symm hy.symm).symm
    · exact hi.eq_iff_eq hl' hj (h₂.eq_iff_eq (k := i) (l := j)) hx hy
  · obtain ⟨i, hi⟩ | ⟨i, hi⟩ := h k
    · exact hi.isPreconnected hl hOJ (h₁.isPreconnected i O hO hO' (hOJ.trans hi.subset))
    · exact hi.isPreconnected hl' hOJ (h₂.isPreconnected i O hO hO' (hOJ.trans hi.subset))

end Layers

end LongNeck

end Parts

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r b c ρ σ σ' : ℝ} {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

section Half

variable {V : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
  (hs : IsEndTime (fun k => (V.toEnd (.inl k)).toEnd) s) {j : OpenPartialHomeomorph L M}
  {η' : Type} {Ω' : Set L} {t' : η' → L → ℝ} {P' : η' → Set L} {J' : η' → Set ℝ}

private theorem isOpen_times (δ : ℝ) : IsOpen {u : ℝ | 0 < δ * u} :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

private theorem ordConnected_times (δ : ℝ) : {u : ℝ | 0 < δ * u}.OrdConnected :=
  (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul δ) 0).ordConnected

include hs

private theorem IsEndTime.nonpos {x : L} (hx : V.time x < 3) : s x ≤ 0 := by
  by_contra! h
  exact (hs.lt_of_lt h (by linarith)).false

private theorem IsEndTime.eq_of_mem {k : κ} {x : L} (hx : x ∈ (V.endAt (.inr k)).map.target) :
    s x = -1 := by
  have h1 := hs.apply_inr k
    (((V.endAt (.inr k)).mem_source_map _).1 ((V.endAt (.inr k)).map.map_target hx))
  rwa [(V.endAt (.inr k)).map.right_inv hx] at h1

/-- The ends on the neck and the other products on a half have parts in the whole. -/
private theorem exists_isPart (h : V.IsLayerSystem ρ Ω' t' P' J') (hρ : ρ ≤ 3) (hb : 0 < b)
    (hj : ∀ x, s x < b → x ∈ j.source) (i : η ⊕ η') :
    ∃ (t : M → ℝ) (P : Set M) (J₀ : Set ℝ), IsPart j s b
      (Sum.elim (fun k x => ((V.endAt k).map.symm x).1) t' (i.map .inl id))
      (Sum.elim (fun k => (V.endAt k).map.target) P' (i.map .inl id))
      (Sum.elim (fun k => {u | 0 < Sum.elim (fun _ => σ) ε k * u}) J' (i.map .inl id)) t P J₀ := by
  suffices h1 : ∃ J₀ : Set ℝ, IsOpen J₀ ∧ J₀.OrdConnected ∧
      J₀ ⊆ Sum.elim (fun k => {u | 0 < Sum.elim (fun _ => σ) ε k * u}) J' (i.map .inl id) ∧
        ∀ {x}, x ∈ Sum.elim (fun k => (V.endAt k).map.target) P' (i.map .inl id) →
          (Sum.elim (fun k x => ((V.endAt k).map.symm x).1) t' (i.map .inl id) x ∈ J₀ ↔
            s x < b) by
    obtain ⟨J₀, h1, h2, h3, h4⟩ := h1
    exact ⟨_ ∘ j.symm, _, J₀, h1, h2, h3, h4, rfl, fun {x} hx hx' => by
      rw [Function.comp_apply, j.left_inv (hj x ((h4 hx).1 hx'))]⟩
  rcases i with m | i
  · refine ⟨{u | 0 < σ * u} ∩ {u | σ * u < b + 3}, (isOpen_times σ).inter (isOpen_lt
      (continuous_const.mul continuous_id) continuous_const), (ordConnected_times σ).inter
        (convex_halfSpace_lt (IsLinearMap.isLinearMap_smul σ) _).ordConnected, inter_subset_left,
          fun {x} hx => ?_⟩
    have h1 := ((V.endAt (.inl m)).mem_source_map _).1 ((V.endAt (.inl m)).map.map_target hx)
    have h2 := hs.apply_inl m h1
    rw [(V.endAt (.inl m)).map.right_inv hx] at h2
    rw [h2, lateTime_lt_iff hb]
    refine ⟨fun h3 => ?_, fun h3 => ⟨h1, ?_⟩⟩
    · have h4 : σ * ((V.endAt (.inl m)).map.symm x).1 < b + 3 := h3.2
      linarith
    · show σ * ((V.endAt (.inl m)).map.symm x).1 < b + 3
      linarith
  · have h1 := h.isLayered.isProduct (.inr i)
    exact ⟨_, h1.isOpen_times, h1.ordConnected, subset_rfl, fun {x} hx =>
      iff_of_true (h1.mapsTo hx) ((hs.nonpos ((h.time_lt_of_mem hx).trans_le hρ)).trans_lt hb)⟩

/-- The outer ends of a half. -/
private theorem isPart_outer (hb : 0 < b) {k : κ} {e : F.EndAt (N k) (ε k)}
    (he : ∀ p : ℝ × (N k).Slice, 0 < ε k * p.1 → e.map p = j ((V.endAt (.inr k)).map p)) :
    IsPart j s b (fun x => ((V.endAt (.inr k)).map.symm x).1) (V.endAt (.inr k)).map.target
      {u | 0 < ε k * u} (fun x => (e.map.symm x).1) e.map.target {u | 0 < ε k * u} := by
  have h1 {x : L} (hx : x ∈ (V.endAt (.inr k)).map.target) :
      ∃ p : ℝ × (N k).Slice, 0 < ε k * p.1 ∧ (V.endAt (.inr k)).map p = x :=
    ⟨_, ((V.endAt (.inr k)).mem_source_map _).1 ((V.endAt (.inr k)).map.map_target hx),
      (V.endAt (.inr k)).map.right_inv hx⟩
  have h2 {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : p ∈ (V.endAt (.inr k)).map.source :=
    ((V.endAt (.inr k)).mem_source_map p).2 hp
  refine ⟨isOpen_times _, ordConnected_times _, subset_rfl, fun {x} hx => ?_, Subset.antisymm ?_
    fun y hy => ?_, fun {x} hx _ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := h1 hx
    rw [(V.endAt (.inr k)).map.left_inv (h2 hp), hs.apply_inr k hp]
    exact iff_of_true hp (by linarith)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := h1 hx.1
    exact he p hp ▸ e.map.map_source ((e.mem_source_map p).2 hp)
  · have h3 := (e.mem_source_map _).1 (e.map.map_target hy)
    refine ⟨_, ⟨(V.endAt (.inr k)).map.map_source (h2 h3), ?_⟩, (he _ h3).symm.trans
      (e.map.right_inv hy)⟩
    rw [mem_preimage, (V.endAt (.inr k)).map.left_inv (h2 h3)]
    exact h3
  · obtain ⟨p, hp, rfl⟩ := h1 hx
    rw [(V.endAt (.inr k)).map.left_inv (h2 hp), ← he p hp,
      e.map.left_inv ((e.mem_source_map p).2 hp)]

end Half

namespace LongNeck

variable {X : LongNeck T' s T'' s' T r}

section Times

variable {V : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
  {V' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => σ') ε')}

/-- The time of the outer ends on a half, off its outer ends. -/
private theorem time_lt (hs : IsEndTime (fun k => (V.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (V'.toEnd (.inl k)).toEnd) s') {τ : M → ℝ}
    (h : ∀ {y}, 0 < τ y →
      (∃ k, ∃ x ∈ (V.endAt (.inr k)).map.target, X.left x = y ∧ V.time x = τ y) ∨
        ∃ k, ∃ x ∈ (V'.endAt (.inr k)).map.target, X.right x = y ∧ V'.time x = τ y) (h0 : 0 < ρ)
    {x : L} (hx : s x < 2 * r) (hx' : V.time x < ρ ∨ ∃ m, x ∈ (V.endAt (.inl m)).map.target) :
    τ (X.left x) < ρ := by
  have hr := X.pos
  by_contra! h1
  obtain ⟨k, z, hz, hzx, hzt⟩ | ⟨k, z, hz, hzx, -⟩ := h (h0.trans_le h1)
  · have h2 := hs.eq_of_mem hz
    obtain rfl := X.left.injOn (mem_source_left le_rfl (by linarith)) (mem_source_left le_rfl hx)
      hzx
    obtain h3 | ⟨m, hm⟩ := hx'
    · linarith
    · exact disjoint_left.1 (V.isEndSystem.disjoint Sum.inl_ne_inr) hm hz
  · have h2 := hs'.eq_of_mem hz
    linarith [add_eq hx (by linarith) hzx.symm]

end Times

variable {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

/-- Points on the outer ends. -/
private theorem HasOuterEnds.exists_eq (hW : X.HasOuterEnds W' W'' W) {y : M} (hy : 0 < W.time y) :
    (∃ k, ∃ x ∈ (W'.endAt (.inr k)).map.target, X.left x = y ∧ W'.time x = W.time y) ∨
      ∃ k, ∃ x ∈ (W''.endAt (.inr k)).map.target, X.right x = y ∧ W''.time x = W.time y := by
  obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hy
  · have h1 := ((W.endAt (.inl k)).mem_source_map p).1 hp
    exact .inl ⟨k, _, (W'.endAt (.inr k)).map.map_source
      (((W'.endAt (.inr k)).mem_source_map p).2 h1), (hW.apply_left k p h1).symm,
        (W'.time_map (.inr k) h1).trans (W.time_map (.inl k) h1).symm⟩
  · have h1 := ((W.endAt (.inr k)).mem_source_map p).1 hp
    exact .inr ⟨k, _, (W''.endAt (.inr k)).map.map_source
      (((W''.endAt (.inr k)).mem_source_map p).2 h1), (hW.apply_right k p h1).symm,
        (W''.time_map (.inr k) h1).trans (W.time_map (.inr k) h1).symm⟩

variable (hX : X.JoinsEnds F W' W'')
include hX

/-- An end of the left half on the neck. -/
private theorem JoinsEnds.isJoined_left (m : η) :
    X.IsJoined 1 (fun x => ((W'.endAt (.inl m)).map.symm x).1) (W'.endAt (.inl m)).map.target
      (W''.endAt (.inl m)).map.target where
  exists_eq {x} hx h0 hr := by
    obtain ⟨p, hp, rfl⟩ := (W'.endAt (.inl m)).map.image_source_eq_target.superset hx
    have h1 : 0 < 1 * p.1 := ((W'.endAt (.inl m)).mem_source_map p).1 hp
    rw [hX.isEndTime_left.apply_inl m h1] at h0 hr
    have h2 := lateTime_pos_iff.1 h0
    have h3 := (lateTime_lt_iff (by linarith [X.pos])).1 hr
    have h4 : 0 < -1 * (p.1 - (2 * r + 6)) := by linarith
    refine ⟨_, (W''.endAt (.inl m)).map.map_source
      (((W''.endAt (.inl m)).mem_source_map (p.1 - (2 * r + 6), p.2)).2 h4), ?_,
        (hX.apply_neck m p.1 p.2 ⟨by linarith, by linarith⟩).symm⟩
    refine (hX.isEndTime_right.apply_inl m (p := (p.1 - (2 * r + 6), p.2)) h4).trans_lt
      ((lateTime_lt_iff (by linarith [X.pos])).2 ?_)
    show -1 * (p.1 - (2 * r + 6)) - 1 < 2 * r + 2
    linarith
  apply_eq {x} hx := by
    have h1 := hX.isEndTime_left.apply_inl m (((W'.endAt (.inl m)).mem_source_map _).1
      ((W'.endAt (.inl m)).map.map_target hx))
    rwa [(W'.endAt (.inl m)).map.right_inv hx] at h1

/-- An end of the right half on the neck. -/
private theorem JoinsEnds.isJoined_right (m : η) :
    X.swap.IsJoined (-1) (fun x => ((W''.endAt (.inl m)).map.symm x).1)
      (W''.endAt (.inl m)).map.target (W'.endAt (.inl m)).map.target where
  exists_eq {x} hx h0 hr := by
    obtain ⟨p, hp, rfl⟩ := (W''.endAt (.inl m)).map.image_source_eq_target.superset hx
    have h1 : 0 < -1 * p.1 := ((W''.endAt (.inl m)).mem_source_map p).1 hp
    rw [hX.isEndTime_right.apply_inl m h1] at h0 hr
    have h2 := lateTime_pos_iff.1 h0
    have h3 := (lateTime_lt_iff (by linarith [X.pos])).1 hr
    have h4 : 0 < 1 * (p.1 + (2 * r + 6)) := by linarith
    have h5 := hX.apply_neck m (p.1 + (2 * r + 6)) p.2 ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_right] at h5
    refine ⟨_, (W'.endAt (.inl m)).map.map_source
      (((W'.endAt (.inl m)).mem_source_map (p.1 + (2 * r + 6), p.2)).2 h4), ?_, h5⟩
    refine (hX.isEndTime_left.apply_inl m (p := (p.1 + (2 * r + 6), p.2)) h4).trans_lt
      ((lateTime_lt_iff (by linarith [X.pos])).2 ?_)
    show 1 * (p.1 + (2 * r + 6)) - 1 < 2 * r + 2
    linarith
  apply_eq {x} hx := by
    have h1 := hX.isEndTime_right.apply_inl m (((W''.endAt (.inl m)).mem_source_map _).1
      ((W''.endAt (.inl m)).map.map_target hx))
    rwa [(W''.endAt (.inl m)).map.right_inv hx] at h1

variable {η' η'' : Type} {Ω' : Set L} {t' : η' → L → ℝ} {P' : η' → Set L} {J' : η' → Set ℝ}
  {Ω'' : Set R} {t'' : η'' → R → ℝ} {P'' : η'' → Set R} {J'' : η'' → Set ℝ}

/-- The products on both halves are joined, or they do not meet. -/
private theorem JoinsEnds.areJoined (hρ : ρ ≤ 3) (h' : W'.IsLayerSystem ρ Ω' t' P' J')
    (h'' : W''.IsLayerSystem ρ Ω'' t'' P'' J'') (i : (η ⊕ κ) ⊕ η') (j : (η ⊕ κ') ⊕ η'') :
    X.AreJoined (Sum.elim (fun k x => ((W'.endAt k).map.symm x).1) t' i)
      (Sum.elim (fun k => (W'.endAt k).map.target) P' i)
      (Sum.elim (fun k x => ((W''.endAt k).map.symm x).1) t'' j)
      (Sum.elim (fun k => (W''.endAt k).map.target) P'' j) := by
  have hr := X.pos
  suffices h1 : (∀ x ∈ Sum.elim (fun k => (W'.endAt k).map.target) P' i, s x ≤ 0) ∨
      (∀ x ∈ Sum.elim (fun k => (W''.endAt k).map.target) P'' j, s' x ≤ 0) ∨
        ∃ m m', i = .inl (.inl m) ∧ j = .inl (.inl m') by
    obtain h1 | h1 | ⟨m, m', rfl, rfl⟩ := h1
    · exact .inr fun x hx z hz hxr hzr hxz => by linarith [h1 x hx, add_eq hxr hzr hxz]
    · exact .inr fun x hx z hz hxr hzr hxz => by linarith [h1 z hz, add_eq hxr hzr hxz]
    by_cases hm : m = m'
    · subst hm
      exact .inl ⟨hX.isJoined_left m, hX.isJoined_right m⟩
    refine .inr fun x hx z hz hxr hzr hxz => ?_
    obtain ⟨w, hw, hwr, hwx⟩ :=
      (hX.isJoined_left m).exists_eq hx (by linarith [add_eq hxr hzr hxz]) hxr
    obtain rfl := X.right.injOn (mem_source_left (X := X.swap) le_rfl hwr)
      (mem_source_left (X := X.swap) le_rfl hzr) (hwx.trans hxz)
    exact disjoint_left.1 (W''.isEndSystem.disjoint (Sum.inl_injective.ne hm)) hw hz
  rcases i with (m | k) | i
  · rcases j with (m' | k) | j
    · exact .inr (.inr ⟨m, m', rfl, rfl⟩)
    · exact .inr (.inl fun x hx => by linarith [hX.isEndTime_right.eq_of_mem hx])
    · exact .inr (.inl fun x hx =>
        hX.isEndTime_right.nonpos ((h''.time_lt_of_mem hx).trans_le hρ))
  · exact .inl fun x hx => by linarith [hX.isEndTime_left.eq_of_mem hx]
  · exact .inl fun x hx => hX.isEndTime_left.nonpos ((h'.time_lt_of_mem hx).trans_le hρ)

/-- **Layers on the halves** of a neck have parts which are layers on the whole. -/
private theorem JoinsEnds.exists_isPart [I.Boundaryless] (hW : X.HasOuterEnds W' W'' W) (h0 : 0 < ρ)
    (hρ : ρ ≤ 3) (hrb : r < b) (hb : b ≤ 2 * r) (h' : W'.IsLayerSystem ρ Ω' t' P' J')
    (h'' : W''.IsLayerSystem ρ Ω'' t'' P'' J'') :
    ∃ (ι : Type) (t : ι → M → ℝ) (P : ι → Set M) (J₀ : ι → Set ℝ),
      W.IsLayerSystem ρ (X.left '' Ω' ∪ X.right '' Ω'') t P J₀ ∧
      ∀ k, (∃ i J₁ J₂, IsPart X.left s b (Sum.elim (fun k x => ((W'.endAt k).map.symm x).1) t' i)
          (Sum.elim (fun k => (W'.endAt k).map.target) P' i) J₁
          (Sum.elim (fun k x => ((W.endAt k).map.symm x).1) t k)
          (Sum.elim (fun k => (W.endAt k).map.target) P k) J₂) ∨
        ∃ i J₁ J₂, IsPart X.right s' b (Sum.elim (fun k x => ((W''.endAt k).map.symm x).1) t'' i)
          (Sum.elim (fun k => (W''.endAt k).map.target) P'' i) J₁
          (Sum.elim (fun k x => ((W.endAt k).map.symm x).1) t k)
          (Sum.elim (fun k => (W.endAt k).map.target) P k) J₂ := by
  have hr := X.pos
  have hb0 : 0 < b := hr.trans hrb
  choose t₁ P₁ J₁ h1 using Orbifold.exists_isPart (j := X.left) hX.isEndTime_left h' hρ hb0
    fun x => mem_source_left hb
  choose t₂ P₂ J₂ h2 using Orbifold.exists_isPart (j := X.right) hX.isEndTime_right h'' hρ hb0
    fun x => mem_source_left (X := X.swap) hb
  have h3 k := isPart_outer hX.isEndTime_left hb0 (hW.apply_left k)
  have h4 k := isPart_outer hX.isEndTime_right hb0 (hW.apply_right k)
  have h5 {x} (hx : x ∈ Ω') : s x ≤ 0 := hX.isEndTime_left.nonpos ((h'.time_lt hx).trans_le hρ)
  have h6 {x} (hx : x ∈ Ω'') : s' x ≤ 0 := hX.isEndTime_right.nonpos ((h''.time_lt hx).trans_le hρ)
  refine ⟨(η ⊕ η') ⊕ (η ⊕ η''), Sum.elim t₁ t₂, Sum.elim P₁ P₂, Sum.elim J₁ J₂,
    ⟨isLayered h'.isLayered h''.isLayered (fun _ => h5) (fun _ => h6) hrb hb
      (hX.areJoined hρ h' h'') ?_ ?_ ?_, ?_, ?_⟩, ?_⟩
  · rintro ((k | k) | (i | i))
    exacts [.inl ⟨.inl (.inr k), h3 k⟩, .inr ⟨.inl (.inr k), h4 k⟩, .inl ⟨_, h1 i⟩, .inr ⟨_, h2 i⟩]
  · rintro ((m | k) | i)
    exacts [⟨.inr (.inl (.inl m)), h1 (.inl m)⟩, ⟨.inl (.inl k), h3 k⟩,
      ⟨.inr (.inl (.inr i)), h1 (.inr i)⟩]
  · rintro ((m | k) | i)
    exacts [⟨.inr (.inr (.inl m)), h2 (.inl m)⟩, ⟨.inl (.inr k), h4 k⟩,
      ⟨.inr (.inr (.inr i)), h2 (.inr i)⟩]
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact time_lt hX.isEndTime_left hX.isEndTime_right hW.exists_eq h0 (by linarith [h5 hx])
        (.inl (h'.time_lt hx))
    · exact time_lt (X := X.swap) hX.isEndTime_right hX.isEndTime_left
        (fun hy => (hW.exists_eq hy).symm) h0 (by linarith [h6 hx]) (.inl (h''.time_lt hx))
  · rintro (i | i) y hy
    · obtain ⟨x, hx, hxb, rfl, -⟩ := (h1 i).exists_eq hy
      refine time_lt hX.isEndTime_left hX.isEndTime_right hW.exists_eq h0 (hxb.trans_le hb) ?_
      rcases i with m | i
      exacts [.inr ⟨m, hx⟩, .inl (h'.time_lt_of_mem hx)]
    · obtain ⟨x, hx, hxb, rfl, -⟩ := (h2 i).exists_eq hy
      refine time_lt (X := X.swap) hX.isEndTime_right hX.isEndTime_left
        (fun hy => (hW.exists_eq hy).symm) h0 (hxb.trans_le hb) ?_
      rcases i with m | i
      exacts [.inr ⟨m, hx⟩, .inl (h''.time_lt_of_mem hx)]
  · rintro ((k | k) | (i | i))
    exacts [.inl ⟨.inl (.inr k), _, _, h3 k⟩, .inr ⟨.inl (.inr k), _, _, h4 k⟩,
      .inl ⟨_, _, _, h1 i⟩, .inr ⟨_, _, _, h2 i⟩]

omit hX

section Families

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E₁]
  [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [I.Boundaryless] [I₁.Boundaryless] [T2Space L]
  {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : Family F Λ} {l : Λ}
  {Q : Family F' Λ'} {l' : Λ'}

/-- The term on the left half, up to a part of the neck. -/
private theorem IsHalfAt.exists_term_eq (h : X.IsHalfAt c P l Q l')
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) (hcb : c ≤ b)
    (hb : b ≤ 2 * r - c) (hbr : b < 2 * r) {A : M → FormSpace} (hA : F.IsConnection A) :
    ∃ A', F'.IsConnection A' ∧ (∀ x, s x < b → A (X.left x) = A' x) ∧
      ∀ x, s x < b → P.term l A (X.left x) = Q.term l' A' x := by
  obtain ⟨A', hA', h1⟩ := exists_isConnection hl hA hbr
  exact ⟨A', hA', fun x hx => h1 x hx.le, fun x hx => h.term_eq hA hA' (hx.trans_le hb) fun z hz =>
    h1 z ((le_max_right _ _).trans (hz.trans_le (max_le hcb hx.le)))⟩

/-- The term on the left half only depends on the slices of a product. -/
private theorem IsHalfAt.eq_of_slice (h : X.IsHalfAt c P l Q l')
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) (hcb : c ≤ b)
    (hb : b ≤ 2 * r - c) (hbr : b < 2 * r) {t' : L → ℝ} {N' : Set L} {J' J₀ : Set ℝ} {t : M → ℝ}
    {N : Set M} (hp : IsPart X.left s b t' N' J' t N J₀)
    (hQ : ∀ {A B x}, F'.IsConnection A → F'.IsConnection B → x ∈ N' →
      (∀ z ∈ N', t' z = t' x → A z = B z) → Q.term l' A x = Q.term l' B x) {A B : M → FormSpace}
    {y : M} (hA : F.IsConnection A) (hB : F.IsConnection B) (hy : y ∈ N)
    (hAB : ∀ z ∈ N, t z = t y → A z = B z) : P.term l A y = P.term l B y := by
  obtain ⟨A', hA', h1, h2⟩ := h.exists_term_eq hl hcb hb hbr hA
  obtain ⟨B', hB', h3, h4⟩ := h.exists_term_eq hl hcb hb hbr hB
  obtain ⟨x, hx, hxb, rfl, hxt⟩ := hp.exists_eq hy
  rw [h2 x hxb, h4 x hxb]
  refine hQ hA' hB' hx fun z hz hzx => ?_
  have h5 : t' z ∈ J₀ := hzx ▸ (hp.mem_iff hx).2 hxb
  have hzb := (hp.mem_iff hz).1 h5
  rw [← h1 z hzb, ← h3 z hzb]
  exact hAB _ (hp.mem hz hzb) ((hp.apply_eq hz h5).trans (hzx.trans hxt.symm))

variable [I₂.Boundaryless] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [T2Space R] {Q'' : Family F'' Λ''} {l'' : Λ''}

/-- **Layered data** on both halves of a neck are layered on the whole. -/
theorem JoinsEnds.mem_layeredData (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hc : 0 ≤ c) (hcr : c < r) (h' : X.IsHalfAt c P l Q l') (h'' : X.swap.IsHalfAt c P l Q'' l'')
    (h0 : 0 < ρ) (hρ : ρ ≤ 3) (hQ : (Q.metric l', Q.term l') ∈ W'.layeredData ρ)
    (hQ'' : (Q''.metric l'', Q''.term l'') ∈ W''.layeredData ρ) :
    (P.metric l, P.term l) ∈ W.layeredData ρ := by
  obtain ⟨b, hrb, hb, hbr⟩ : ∃ b, r < b ∧ b ≤ 2 * r - c ∧ b < 2 * r :=
    ⟨(3 * r - c) / 2, by linarith, by linarith, by linarith⟩
  have hcb : c ≤ b := by linarith
  obtain ⟨h1, η', Ω', t', P', J', h2, h3⟩ := hQ
  obtain ⟨h1', η'', Ω'', t'', P'', J'', h2', h3'⟩ := hQ''
  obtain ⟨ι, t, P₀, J₀, h4, h5⟩ := hX.exists_isPart hW h0 hρ hrb hbr.le h2 h2'
  refine ⟨fun y hy => ?_, ι, _, t, P₀, J₀, h4, fun {A y} hA hy => ?_,
    fun k {A B y} hA hB hy hAB => ?_⟩
  · obtain ⟨k, x, hx, rfl, hxy⟩ | ⟨k, x, hx, rfl, hxy⟩ := hW.exists_eq hy
    · exact (h'.metric_eq (by linarith [hX.isEndTime_left.eq_of_mem hx])).trans
        (h1 x (hy.trans_eq hxy.symm))
    · exact (h''.metric_eq (by linarith [hX.isEndTime_right.eq_of_mem hx])).trans
        (h1' x (hy.trans_eq hxy.symm))
  · obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := hy
    · obtain ⟨A', hA', -, h6⟩ := h'.exists_term_eq hX.isIdentification_left hcb hb hbr hA
      exact (h6 x (by linarith [hX.isEndTime_left.nonpos ((h2.time_lt hx).trans_le hρ)])).trans
        (h3.eq_zero hA' hx)
    · obtain ⟨A', hA', -, h6⟩ := h''.exists_term_eq hX.isIdentification_right hcb hb hbr hA
      exact (h6 x (by linarith [hX.isEndTime_right.nonpos ((h2'.time_lt hx).trans_le hρ)])).trans
        (h3'.eq_zero hA' hx)
  · obtain ⟨i, J₁, J₂, hi⟩ | ⟨i, J₁, J₂, hi⟩ := h5 k
    · exact h'.eq_of_slice hX.isIdentification_left hcb hb hbr hi (h3.eq_of_slice i) hA hB hy hAB
    · exact h''.eq_of_slice hX.isIdentification_right hcb hb hbr hi (h3'.eq_of_slice i) hA hB hy hAB

/-- **Layered data** on a longer neck. -/
theorem JoinsEnds.longerFamily_mem_layeredData (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) {S : Slab r} {a : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hcr : c < r)
    (h' : X.IsHalfAt c P l Q l') (h'' : X.swap.IsHalfAt c P l Q'' l'') (h0 : 0 < ρ) (hρ : ρ ≤ 3)
    (hQ : (Q.metric l', Q.term l') ∈ W'.layeredData ρ)
    (hQ'' : (Q''.metric l'', Q''.term l'') ∈ W''.layeredData ρ) :
    ((hX.longerFamily hW S ha P).metric l, (hX.longerFamily hW S ha P).term l) ∈
      W.layeredData ρ := by
  obtain ⟨h1, h2⟩ := hX.mem_layeredData hW hc hcr h' h'' h0 hρ hQ hQ''
  exact ⟨fun x hx => (congrArg₂ (· * ·) (hX.longer_eq_one_of_time_pos S ha hW x hx)
    (h1 x hx)).trans (one_mul _), h2⟩

end Families

end LongNeck

end FurtherProofs.Orbifold
