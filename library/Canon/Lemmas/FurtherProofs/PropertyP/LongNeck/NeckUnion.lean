/-
Necks of slicings on both halves of a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Family
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckImage

/-!
# Necks across a long neck

Slicings of the halves of a manifold with a long neck consist of necks which contain the ends of
the halves, and of necks which do not meet them.  The latter are carried to the manifold.  The
necks of the ends of both halves correspond to each other, and their unions are necks of the
manifold.

## Main definition

* `FurtherProofs.PropertyP.Slicing.IsEnd S s Φ n`: the end runs in the necks `n`.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.neck_eq_of_neck_eq`: the necks correspond.
* `FurtherProofs.PropertyP.IsLongNeck.isNeck_union`: the union of two necks.
* `FurtherProofs.PropertyP.IsLongNeck.isPreconnected_union`: its slices are connected modulo the
  group.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {e'' : Fin 4 → (x : R) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {he'' : IsLocalFrameOn I E ∞ e'' univ} {i : OpenPartialHomeomorph L M}
  {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ} {σ : M → ℝ} {T : ℝ}
  {N : Type*} {Φ : ℝ × N → L} {Ψ : ℝ × N → R}

/-- The product end with the time `s` and the coordinates `Φ` is the end of necks of the slicing:
the half line over `y` runs in the neck `n y`. -/
structure Slicing.IsEnd {τ : L → ℝ} {r : ℝ} (S : Slicing G he' τ r) (s : L → ℝ) (Φ : ℝ × N → L)
    (n : N → S.index) : Prop where
  mem_neck {t : ℝ} (y : N) : 0 < t → Φ (t, y) ∈ S.neck (n y)
  time_eq {t : ℝ} (y : N) : 0 < t → S.time (n y) (Φ (t, y)) = t
  pos {x : L} (y : N) : x ∈ S.neck (n y) → 0 < S.time (n y) x → 0 < s x
  Ioi_subset (y : N) : Ioi 0 ⊆ S.times (n y)

variable {τ₁ : L → ℝ} {τ₂ : R → ℝ} {r₁ r₂ : ℝ} {S₁ : Slicing G he' τ₁ r₁}
  {S₂ : Slicing G he'' τ₂ r₂} {n₁ : N → S₁.index} {n₂ : N → S₂.index}

namespace Slicing.IsEnd

variable (h₁ : S₁.IsEnd s Φ n₁) (hΦ : IsNeckEnd s Φ)
include h₁ hΦ

/-- The points of a neck on the end. -/
theorem exists_eq {l : S₁.index} {x : L} (hx : x ∈ S₁.neck l) (hs : 0 < s x) :
    ∃ y, Φ (s x, y) = x ∧ n₁ y = l ∧ S₁.time l x = s x := by
  obtain ⟨y, hy⟩ := hΦ.exists_eq x hs
  have h1 := h₁.mem_neck y hs
  rw [hy] at h1
  obtain rfl := S₁.isNeckSystem.eq_of_mem _ _ _ h1 hx
  exact ⟨y, hy, rfl, by conv_lhs => rw [← hy, h₁.time_eq y hs]⟩

/-- The time on the necks of the end. -/
theorem lt_iff {y : N} {x : L} (hx : x ∈ S₁.neck (n₁ y)) {r : ℝ} (hr : 0 < r) :
    s x < r ↔ S₁.time (n₁ y) x < r := by
  rcases lt_or_ge 0 (s x) with h1 | h1
  · obtain ⟨-, -, -, h2⟩ := h₁.exists_eq hΦ hx h1
    rw [h2]
  · exact iff_of_true (h1.trans_lt hr)
      ((not_lt.1 fun h2 => h1.not_gt (h₁.pos y hx h2)).trans_lt hr)

/-- The other necks do not meet the end. -/
theorem le_zero {l : S₁.index} (hl : l ∉ range n₁) {x : L} (hx : x ∈ S₁.neck l) : s x ≤ 0 :=
  not_lt.1 fun h3 =>
    let ⟨y, _, hy, _⟩ := h₁.exists_eq hΦ hx h3
    hl ⟨y, hy⟩

end Slicing.IsEnd

/-! ### One half -/

namespace IsNeckHalf

variable (h : IsNeckHalf G e' e i s σ T)
include h

omit [IsManifold I ∞ L] in
theorem mem_source_iff {x : L} : x ∈ i.source ↔ s x < 2 * T := by
  rw [h.source_eq]
  rfl

variable (hs : IsNeckTimeFunction G e' s)
include hs

omit [IsManifold I ∞ L] in
/-- The identification of a half respects the action. -/
theorem smul_mem_source (g : G) {x : L} (hx : x ∈ i.source) :
    g • x ∈ i.source ∧ i (g • x) = g • i x := by
  rw [h.mem_source_iff] at hx ⊢
  exact ⟨(hs.smul g x).trans_lt hx, h.map_smul g x hx⟩

variable (hT : 0 < T) (hΦ : IsNeckEnd s Φ) (h₁ : S₁.IsEnd s Φ n₁)
include hT hΦ h₁

/-- The images of the slices of a neck are connected modulo the group. -/
theorem isPreconnected_image_end (y : N) {O : Set ℝ} (hO : IsOpen O) (hO' : O.OrdConnected)
    (hOT : O ∩ Iio (2 * T) ⊆ S₁.times (n₁ y)) :
    IsPreconnected (Quotient.mk (MulAction.orbitRel G M) ''
      (i '' (S₁.neck (n₁ y) ∩ i.source ∩ S₁.time (n₁ y) ⁻¹' O))) := by
  have h5 : S₁.neck (n₁ y) ∩ i.source ∩ S₁.time (n₁ y) ⁻¹' O =
      S₁.neck (n₁ y) ∩ S₁.time (n₁ y) ⁻¹' (O ∩ Iio (2 * T)) := by
    rw [inter_assoc]
    refine ext fun x => and_congr_right fun hx => ?_
    rw [inter_comm]
    exact and_congr_right fun _ => h.mem_source_iff.trans (h₁.lt_iff hΦ hx (by linarith))
  refine isPreconnected_image_mk_image ?_ (fun g x => h.smul_mem_source hs g)
    (inter_subset_left.trans inter_subset_right)
  rw [h5]
  exact S₁.isNeckSystem.isPreconnected _ _ (hO.inter isOpen_Iio) (hO'.inter ordConnected_Iio) hOT

omit hs in
theorem neck_subset {l : S₁.index} (hl : l ∉ range n₁) : S₁.neck l ⊆ i.source := fun x hx =>
  h.mem_source_iff.2 ((h₁.le_zero hΦ hl hx).trans_lt (by linarith))

/-- The slices of the images of the other necks are connected modulo the group. -/
theorem isPreconnected_image {l : S₁.index} (hl : l ∉ range n₁) {O : Set ℝ} (hO : IsOpen O)
    (hO' : O.OrdConnected) (hOT : O ⊆ S₁.times l) :
    IsPreconnected (Quotient.mk (MulAction.orbitRel G M) ''
      (i '' S₁.neck l ∩ (fun z => S₁.time l (i.symm z)) ⁻¹' O)) := by
  have hn := h.neck_subset hT hΦ h₁ hl
  have h5 : i '' S₁.neck l ∩ (fun z => S₁.time l (i.symm z)) ⁻¹' O =
      i '' (S₁.neck l ∩ S₁.time l ⁻¹' O) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hxO⟩
      exact ⟨x, ⟨hx, (congrArg (S₁.time l · ∈ O) (i.left_inv (hn hx))).mp hxO⟩, rfl⟩
    · rintro _ ⟨x, ⟨hx, hxO⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (congrArg (S₁.time l · ∈ O) (i.left_inv (hn hx))).mpr hxO⟩
  rw [h5]
  exact isPreconnected_image_mk_image (S₁.isNeckSystem.isPreconnected l O hO hO' hOT)
    (fun g x => h.smul_mem_source hs g) (inter_subset_left.trans hn)

omit hs in
/-- The images of the other necks. -/
theorem isNeck_image [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [T2Space L] [SigmaCompactSpace L] {he : IsLocalFrameOn I E ∞ e univ} {l : S₁.index}
    (hl : l ∉ range n₁) :
    IsNeck he (fun z => S₁.time l (i.symm z)) (i '' S₁.neck l) (S₁.times l) := by
  have hn := h.neck_subset hT hΦ h₁ hl
  refine (S₁.isNeckSystem.isNeck l).image (c := 0) h.identification hn (.inl rfl)
    (fun x hx => ?_) fun r => ?_
  · rw [i.left_inv (hn hx), one_mul, add_zero]
  · rw [one_mul, sub_zero]

end IsNeckHalf

/-! ### Both halves -/

/-- The identification of the ends from the other side. -/
private theorem apply_eq_apply
    (hik : ∀ t y, 0 < t → t < 2 * T → i (Φ (t, y)) = k (Ψ (2 * T - t, y))) (t : ℝ) (y : N)
    (h1 : 0 < t) (h2 : t < 2 * T) : k (Ψ (t, y)) = i (Φ (2 * T - t, y)) := by
  rw [hik _ y (by linarith) (by linarith), sub_sub_cancel]

namespace IsLongNeck

variable (h : IsLongNeck G e' e'' e i k s s' σ T)
include h

omit [IsManifold I ∞ L] [IsManifold I ∞ R] in
/-- The halves in the other order. -/
theorem symm : IsLongNeck G e'' e' e k i s' s (fun y => -σ y) T where
  left := h.right
  right := by simpa only [neg_neg] using h.left
  time := h.time.neg
  time_left := h.time_right
  time_right := h.time_left

variable (hΦ : IsNeckEnd s Φ)
include hΦ

/-- The free part of the necks which do not meet the end. -/
theorem exists_image_inter_eq (hT : 1 ≤ T) (h₁ : S₁.IsEnd s Φ n₁) {l : S₁.index}
    (hl : l ∉ range n₁) : ∃ O, IsOpen O ∧
      i '' S₁.neck l ∩ (i '' (S₁.free ∩ {x | s x < 1}) ∪ k '' (S₂.free ∩ {x | s' x < 1})) =
        i '' S₁.neck l ∩ (fun z => S₁.time l (i.symm z)) ⁻¹' O := by
  obtain ⟨O, hO, h5⟩ := S₁.isNeckSystem.exists_inter_eq l
  refine ⟨O, hO, ext fun z => and_congr_right ?_⟩
  rintro ⟨x, hx, rfl⟩
  have hxi := h.left.neck_subset (by linarith) hΦ h₁ hl hx
  have hxs := h₁.le_zero hΦ hl hx
  rw [mem_preimage, i.left_inv hxi]
  constructor
  · rintro (⟨v, ⟨hv, hv1 : s v < 1⟩, hvx⟩ | ⟨v, ⟨hv, hv1 : s' v < 1⟩, hvx⟩)
    · obtain rfl := i.injOn (h.left.mem_source_iff.2 (by linarith)) hxi hvx
      exact (h5.subset ⟨hx, hv⟩).2
    · have h6 := h.left.apply_eq x (by linarith)
      have h7 := h.right.apply_eq v (by linarith)
      rw [hvx] at h7
      linarith
  · exact fun hx' => Or.inl ⟨x, ⟨(h5.superset ⟨hx, hx'⟩).2, hxs.trans_lt one_pos⟩, rfl⟩

variable (hΨ : IsNeckEnd s' Ψ)
  (hik : ∀ t y, 0 < t → t < 2 * T → i (Φ (t, y)) = k (Ψ (2 * T - t, y)))
include hΨ hik

omit [IsManifold I ∞ L] [IsManifold I ∞ R] in
/-- Points of the neck on both halves. -/
theorem exists_eq_of_apply_eq {x : L} {w : R} (hx : x ∈ i.source) (hw : w ∈ k.source)
    (hxw : i x = k w) :
    0 < s x ∧ 0 < s' w ∧ s x + s' w = 2 * T ∧ ∃ v, Φ (s x, v) = x ∧ Ψ (s' w, v) = w := by
  have h1 := h.left.mem_source_iff.1 hx
  have h2 := h.right.mem_source_iff.1 hw
  have h3 := h.left.apply_eq x h1
  have h4 := h.right.apply_eq w h2
  rw [← hxw] at h4
  have h5 : 0 < s x := by linarith
  obtain ⟨v, hv⟩ := hΦ.exists_eq x h5
  have h6 := hik _ v h5 h1
  rw [hv, hxw, show 2 * T - s x = s' w by linarith] at h6
  exact ⟨h5, by linarith, by linarith, v, hv, (k.injOn hw (h.right.mem_source_iff.2
    ((hΨ.time_eq _ v (by linarith)).trans_lt h2)) h6).symm⟩

variable (hT : 0 < T) (h₁ : S₁.IsEnd s Φ n₁) (h₂ : S₂.IsEnd s' Ψ n₂)
include hT h₁ h₂

/-- **The necks of the two slicings correspond.** -/
theorem neck_eq_of_neck_eq {y z : N} (hyz : n₁ y = n₁ z) : n₂ y = n₂ z := by
  set U : Set S₂.index → Set L := fun B => i.source ∩ i ⁻¹' (k '' (k.source ∩ ⋃ m ∈ B, S₂.neck m))
  have hU : ∀ B, IsOpen (U B) := fun B => i.isOpen_inter_preimage
    (k.isOpen_image_of_subset_source (k.open_source.inter
      (isOpen_biUnion fun m _ => (S₂.isNeckSystem.isNeck m).isOpen)) inter_subset_left)
  have hUG : ∀ B (g : G), ∀ x ∈ U B, g • x ∈ U B := by
    rintro B g x ⟨hx, w, ⟨hw, hwB⟩, hwx⟩
    obtain ⟨h1, h2⟩ := h.left.smul_mem_source h.time_left g hx
    obtain ⟨h3, h4⟩ := h.right.smul_mem_source h.time_right g hw
    obtain ⟨m, hm, hwm⟩ := mem_iUnion₂.1 hwB
    refine ⟨h1, g • w, ⟨h3, mem_iUnion₂.2 ⟨m, hm, S₂.isNeckSystem.smul_mem_neck m g w hwm⟩⟩, ?_⟩
    rw [h4, hwx, h2]
  have hmem : ∀ (w : N) {t : ℝ}, 0 < t → t < 2 * T → ∀ {B}, n₂ w ∈ B → Φ (t, w) ∈ U B :=
    fun w t h1 h2 B hB => ⟨h.left.mem_source_iff.2 ((hΦ.time_eq _ w h1).trans_lt h2),
      Ψ (2 * T - t, w), ⟨h.right.mem_source_iff.2 ((hΨ.time_eq _ w (by linarith)).trans_lt
        (by linarith)), mem_iUnion₂.2 ⟨_, hB, h₂.mem_neck w (by linarith)⟩⟩, (hik t w h1 h2).symm⟩
  by_contra hne
  have hA : ∀ w, n₁ w = n₁ z → Φ (T, w) ∈ S₁.neck (n₁ z) ∩ S₁.time (n₁ z) ⁻¹' Ioo 0 (2 * T) :=
    fun w hw => by
      rw [← hw]
      exact ⟨h₁.mem_neck w hT, by
        rw [mem_preimage, h₁.time_eq w hT]
        exact ⟨hT, by linarith⟩⟩
  have hA' : S₁.neck (n₁ z) ∩ S₁.time (n₁ z) ⁻¹' Ioo 0 (2 * T) ⊆ U {n₂ z} ∪ U {n₂ z}ᶜ := by
    intro x hx
    have h1 : 0 < s x := h₁.pos z hx.1 hx.2.1
    obtain ⟨w, hw, -, h2⟩ := h₁.exists_eq hΦ hx.1 h1
    have h3 : s x < 2 * T := h2 ▸ hx.2.2
    rw [← hw]
    exact (em (n₂ w = n₂ z)).imp (fun h4 => hmem w h1 h3 h4) fun h4 => hmem w h1 h3 h4
  obtain ⟨x, -, ⟨hx, w, ⟨hw, hwm⟩, hwx⟩, -, w', ⟨hw', hwm'⟩, hwx'⟩ := isPreconnected_image_mk_iff.1
    (S₁.isNeckSystem.isPreconnected (n₁ z) (Ioo 0 (2 * T)) isOpen_Ioo ordConnected_Ioo
      (Ioo_subset_Ioi_self.trans (h₁.Ioi_subset z))) _ _ (hU _) (hU _) (hUG _) (hUG _) hA'
    ⟨_, hA z rfl, hmem z hT (by linarith) rfl⟩ ⟨_, hA y hyz, hmem y hT (by linarith) hne⟩
  obtain rfl := k.injOn hw hw' (hwx.trans hwx'.symm)
  obtain ⟨m, hm, h1⟩ := mem_iUnion₂.1 hwm
  obtain ⟨m', hm', h2⟩ := mem_iUnion₂.1 hwm'
  exact hm' (S₂.isNeckSystem.eq_of_mem _ _ _ h2 h1 ▸ hm)

/-- The same point on the necks of both slicings. -/
theorem mem_neck_of_mem_neck {y : N} {x : L} {w : R} (hx : x ∈ i.source) (hw : w ∈ k.source)
    (hxw : i x = k w) (hxy : x ∈ S₁.neck (n₁ y)) :
    w ∈ S₂.neck (n₂ y) ∧ S₁.time (n₁ y) x + S₂.time (n₂ y) w = 2 * T := by
  obtain ⟨h3, h4, h5, v, hv, hv'⟩ := h.exists_eq_of_apply_eq hΦ hΨ hik hx hw hxw
  have h6 := h₁.mem_neck v h3
  rw [hv] at h6
  have h7 := S₁.isNeckSystem.eq_of_mem _ _ _ h6 hxy
  have h8 := h.neck_eq_of_neck_eq hΦ hΨ hik hT h₁ h₂ h7
  rw [← h7, ← h8, ← h5]
  refine ⟨hv' ▸ h₂.mem_neck v h4, congrArg₂ (· + ·) ?_ ?_⟩
  · conv_lhs => rw [← hv, h₁.time_eq v h3]
  · conv_lhs => rw [← hv', h₂.time_eq v h4]

/-- Points of a neck on the other half. -/
theorem apply_mem_image {y : N} {x : L} (hx : x ∈ S₁.neck (n₁ y) ∩ i.source)
    (ht : 0 < S₁.time (n₁ y) x) : i x ∈ k '' (S₂.neck (n₂ y) ∩ k.source) := by
  have h2 := h₁.pos y hx.1 ht
  have h3 : i x ∈ k.target := by
    rw [h.right.target_eq]
    show -σ (i x) < T
    rw [h.left.apply_eq x (h.left.mem_source_iff.1 hx.2)]
    linarith
  exact ⟨k.symm (i x), ⟨(h.mem_neck_of_mem_neck hΦ hΨ hik hT h₁ h₂ hx.2 (k.map_target h3)
    (k.right_inv h3).symm hx.1).1, k.map_target h3⟩, k.right_inv h3⟩

/-- Points of the left half on the union of two necks. -/
theorem apply_mem_union_iff {y : N} {x : L} (hx : x ∈ i.source) :
    i x ∈ i '' (S₁.neck (n₁ y) ∩ i.source) ∪ k '' (S₂.neck (n₂ y) ∩ k.source) ↔
      x ∈ S₁.neck (n₁ y) := by
  constructor
  · rintro (⟨x', hx', hxx⟩ | ⟨w, hw, hwx⟩)
    · exact i.injOn hx'.2 hx hxx ▸ hx'.1
    · exact (h.symm.mem_neck_of_mem_neck hΨ hΦ (apply_eq_apply hik) hT h₂ h₁ hw.2 hx hwx hw.1).1
  · exact fun h3 => Or.inl ⟨x, ⟨h3, hx⟩, rfl⟩

/-- **The time on the union of two necks.** -/
theorem neckGlue_time (y : N) :
    (∀ x ∈ S₁.neck (n₁ y) ∩ i.source, neckGlue i k σ (fun x => S₁.time (n₁ y) x - T)
      (fun w => T - S₂.time (n₂ y) w) (i x) = S₁.time (n₁ y) x - T) ∧
    ∀ w ∈ S₂.neck (n₂ y) ∩ k.source, neckGlue i k σ (fun x => S₁.time (n₁ y) x - T)
      (fun w => T - S₂.time (n₂ y) w) (k w) = T - S₂.time (n₂ y) w := by
  refine ⟨fun x hx => ?_, fun w hw => ?_⟩ <;> rw [neckGlue] <;> split_ifs with h3
  · rw [i.left_inv hx.2]
  · have h4 : i x ∈ k.target := by
      rw [h.right.target_eq]
      show -σ (i x) < T
      linarith
    have h5 := (h.mem_neck_of_mem_neck hΦ hΨ hik hT h₁ h₂ hx.2 (k.map_target h4)
      (k.right_inv h4).symm hx.1).2
    linarith
  · have h4 : k w ∈ i.target := by
      rw [h.left.target_eq]
      show σ (k w) < T
      linarith
    have h5 := (h.symm.mem_neck_of_mem_neck hΨ hΦ (apply_eq_apply hik) hT h₂ h₁ hw.2
      (i.map_target h4) (i.right_inv h4).symm hw.1).2
    linarith
  · rw [k.left_inv hw.2]

/-- The free part of the union of two necks. -/
theorem exists_union_inter_eq (hT' : 1 ≤ T) (y : N) : ∃ O, IsOpen O ∧
    (i '' (S₁.neck (n₁ y) ∩ i.source) ∪ k '' (S₂.neck (n₂ y) ∩ k.source)) ∩
        (i '' (S₁.free ∩ {x | s x < 1}) ∪ k '' (S₂.free ∩ {x | s' x < 1})) =
      (i '' (S₁.neck (n₁ y) ∩ i.source) ∪ k '' (S₂.neck (n₂ y) ∩ k.source)) ∩
        neckGlue i k σ (fun x => S₁.time (n₁ y) x - T) (fun w => T - S₂.time (n₂ y) w) ⁻¹' O := by
  obtain ⟨h3, h4⟩ := h.neckGlue_time hΦ hΨ hik hT h₁ h₂ y
  obtain ⟨O₁, hO₁, h5⟩ := S₁.isNeckSystem.exists_inter_eq (n₁ y)
  obtain ⟨O₂, hO₂, h6⟩ := S₂.isNeckSystem.exists_inter_eq (n₂ y)
  have hi : ∀ {x}, s x < 1 → x ∈ i.source := fun {x} hx => by
    rw [h.left.source_eq]
    show s x < 2 * T
    linarith
  have hk : ∀ {x}, s' x < 1 → x ∈ k.source := fun {x} hx => by
    rw [h.right.source_eq]
    show s' x < 2 * T
    linarith
  have hD : ∀ {w}, w ∈ k.source → (k w ∈ i '' (S₁.neck (n₁ y) ∩ i.source) ∪
      k '' (S₂.neck (n₂ y) ∩ k.source) ↔ w ∈ S₂.neck (n₂ y)) := fun hw => by
    rw [union_comm]
    exact h.symm.apply_mem_union_iff hΨ hΦ (apply_eq_apply hik) hT h₂ h₁ hw
  refine ⟨{t | t + T ∈ O₁ ∩ Iio 1} ∪ {t | T - t ∈ O₂ ∩ Iio 1},
    ((hO₁.inter isOpen_Iio).preimage (by fun_prop)).union
      ((hO₂.inter isOpen_Iio).preimage (by fun_prop)),
    ext fun z => and_congr_right fun hz => ⟨?_, ?_⟩⟩
  · rintro (⟨x, ⟨hx, hx1⟩, rfl⟩ | ⟨x, ⟨hx, hx1⟩, rfl⟩)
    · have h7 := (h.apply_mem_union_iff hΦ hΨ hik hT h₁ h₂ (hi hx1)).1 hz
      refine Or.inl ?_
      show _ + T ∈ O₁ ∩ Iio 1
      rw [h3 x ⟨h7, hi hx1⟩, sub_add_cancel]
      exact ⟨(h5.subset ⟨h7, hx⟩).2, (h₁.lt_iff hΦ h7 one_pos).1 hx1⟩
    · have h7 := (hD (hk hx1)).1 hz
      refine Or.inr ?_
      show T - _ ∈ O₂ ∩ Iio 1
      rw [h4 x ⟨h7, hk hx1⟩, sub_sub_cancel]
      exact ⟨(h6.subset ⟨h7, hx⟩).2, (h₂.lt_iff hΨ h7 one_pos).1 hx1⟩
  · rintro (h7 | h7)
    · have h8 : z ∈ i '' (S₁.neck (n₁ y) ∩ i.source) := hz.elim id (by
        rintro ⟨x, hx, rfl⟩
        have h9 : _ + T < 1 := h7.2
        rw [h4 x hx] at h9
        exact h.symm.apply_mem_image hΨ hΦ (apply_eq_apply hik) hT h₂ h₁ hx (by linarith))
      obtain ⟨x, hx, rfl⟩ := h8
      replace h7 : _ + T ∈ O₁ ∩ Iio 1 := h7
      rw [h3 x hx, sub_add_cancel] at h7
      exact Or.inl ⟨x, ⟨(h5.superset ⟨hx.1, h7.1⟩).2, (h₁.lt_iff hΦ hx.1 one_pos).2 h7.2⟩, rfl⟩
    · have h8 : z ∈ k '' (S₂.neck (n₂ y) ∩ k.source) := hz.elim (by
        rintro ⟨x, hx, rfl⟩
        have h9 : T - _ < 1 := h7.2
        rw [h3 x hx] at h9
        exact h.apply_mem_image hΦ hΨ hik hT h₁ h₂ hx (by linarith)) id
      obtain ⟨x, hx, rfl⟩ := h8
      replace h7 : T - _ ∈ O₂ ∩ Iio 1 := h7
      rw [h4 x hx, sub_sub_cancel] at h7
      exact Or.inr ⟨x, ⟨(h6.superset ⟨hx.1, h7.1⟩).2, (h₂.lt_iff hΨ hx.1 one_pos).2 h7.2⟩, rfl⟩

/-- The slices of the union of two necks are connected modulo the group. -/
theorem isPreconnected_union (y : N) {O : Set ℝ} (hO : IsOpen O) (hO' : O.OrdConnected)
    (hOT : O ⊆ {t | t + T ∈ S₁.times (n₁ y) ∩ Iio (2 * T)} ∪
      {t | T - t ∈ S₂.times (n₂ y) ∩ Iio (2 * T)}) :
    IsPreconnected (Quotient.mk (MulAction.orbitRel G M) ''
      ((i '' (S₁.neck (n₁ y) ∩ i.source) ∪ k '' (S₂.neck (n₂ y) ∩ k.source)) ∩
        neckGlue i k σ (fun x => S₁.time (n₁ y) x - T) (fun w => T - S₂.time (n₂ y) w) ⁻¹' O)) := by
  obtain ⟨h3, h4⟩ := h.neckGlue_time hΦ hΨ hik hT h₁ h₂ y
  set θ : M → ℝ := neckGlue i k σ (fun x => S₁.time (n₁ y) x - T) fun w => T - S₂.time (n₂ y) w
  have h5 : i '' (S₁.neck (n₁ y) ∩ i.source) ∩ θ ⁻¹' O =
      i '' (S₁.neck (n₁ y) ∩ i.source ∩ S₁.time (n₁ y) ⁻¹' {t | t - T ∈ O}) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hxO⟩
      exact ⟨x, ⟨hx, (congrArg (· ∈ O) (h3 x hx)).mp hxO⟩, rfl⟩
    · rintro _ ⟨x, ⟨hx, hxO⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (congrArg (· ∈ O) (h3 x hx)).mpr hxO⟩
  have h6 : k '' (S₂.neck (n₂ y) ∩ k.source) ∩ θ ⁻¹' O =
      k '' (S₂.neck (n₂ y) ∩ k.source ∩ S₂.time (n₂ y) ⁻¹' {t | T - t ∈ O}) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hxO⟩
      exact ⟨x, ⟨hx, (congrArg (· ∈ O) (h4 x hx)).mp hxO⟩, rfl⟩
    · rintro _ ⟨x, ⟨hx, hxO⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (congrArg (· ∈ O) (h4 x hx)).mpr hxO⟩
  have h7 := h.left.isPreconnected_image_end h.time_left hT hΦ h₁ y (O := {t | t - T ∈ O})
    (hO.preimage (by fun_prop)) (hO'.preimage_mono fun a b hab => sub_le_sub_right hab T)
    fun t ht => by
      rcases hOT ht.1 with h8 | h8
      · exact sub_add_cancel t T ▸ h8.1
      · have h9 : T - (t - T) < 2 * T := h8.2
        exact h₁.Ioi_subset y (show 0 < t by linarith)
  have h8 := h.right.isPreconnected_image_end h.time_right hT hΨ h₂ y (O := {t | T - t ∈ O})
    (hO.preimage (by fun_prop)) (hO'.preimage_anti fun a b hab => sub_le_sub_left hab T)
    fun t ht => by
      rcases hOT ht.1 with h9 | h9
      · have h10 : T - t + T < 2 * T := h9.2
        exact h₂.Ioi_subset y (show 0 < t by linarith)
      · exact sub_sub_cancel T t ▸ h9.1
  rw [union_inter_distrib_right, image_union]
  rcases (i '' (S₁.neck (n₁ y) ∩ i.source) ∩ θ ⁻¹' O).eq_empty_or_nonempty with h9 | ⟨z, hz⟩
  · rwa [h9, image_empty, empty_union, h6]
  rcases (k '' (S₂.neck (n₂ y) ∩ k.source) ∩ θ ⁻¹' O).eq_empty_or_nonempty with h9 | ⟨w, hw⟩
  · rwa [h9, image_empty, union_empty, h5]
  -- a common slice
  obtain ⟨t, ht, htT, htT'⟩ : ∃ t ∈ O, -T < t ∧ t < T := by
    obtain ⟨⟨x, hx, rfl⟩, hxO⟩ := hz
    obtain ⟨⟨v, hv, rfl⟩, hvO⟩ := hw
    have h9 := (h₁.lt_iff hΦ hx.1 (r := 2 * T) (by linarith)).1 (h.left.source_eq.subset hx.2)
    have h10 := (h₂.lt_iff hΨ hv.1 (r := 2 * T) (by linarith)).1 (h.right.source_eq.subset hv.2)
    rcases lt_or_ge (-T) (θ (i x)) with h11 | h11
    · exact ⟨_, hxO, h11, by linarith [h3 x hx]⟩
    rcases lt_or_ge (θ (k v)) T with h12 | h12
    · exact ⟨_, hvO, by linarith [h4 v hv], h12⟩
    · exact ⟨0, hO'.out hxO hvO ⟨by linarith, by linarith⟩, by linarith, hT⟩
  have h9 : Φ (t + T, y) ∈ S₁.neck (n₁ y) ∩ i.source := ⟨h₁.mem_neck y (by linarith), by
    rw [h.left.source_eq]
    exact (hΦ.time_eq _ y (by linarith)).trans_lt (by linarith)⟩
  have h10 : Ψ (2 * T - (t + T), y) ∈ S₂.neck (n₂ y) ∩ k.source := ⟨h₂.mem_neck y (by linarith), by
    rw [h.right.source_eq]
    exact (hΨ.time_eq _ y (by linarith)).trans_lt (by linarith)⟩
  have h11 : i (Φ (t + T, y)) ∈ θ ⁻¹' O := by
    rw [mem_preimage, h3 _ h9, h₁.time_eq y (by linarith), add_sub_cancel_right]
    exact ht
  rw [← h5] at h7
  rw [← h6] at h8
  refine h7.union' ⟨Quotient.mk _ (i (Φ (t + T, y))), mem_image_of_mem _ ⟨⟨_, h9, rfl⟩, h11⟩,
    mem_image_of_mem _ ⟨?_, h11⟩⟩ h8
  rw [hik _ y (by linarith) (by linarith)]
  exact ⟨_, h10, rfl⟩

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [T2Space L]
  [SigmaCompactSpace L] [T2Space R] [SigmaCompactSpace R] {he : IsLocalFrameOn I E ∞ e univ}

/-- **The union of two necks** is a neck. -/
theorem isNeck_union (y : N) :
    IsNeck he (neckGlue i k σ (fun x => S₁.time (n₁ y) x - T) fun w => T - S₂.time (n₂ y) w)
      (i '' (S₁.neck (n₁ y) ∩ i.source) ∪ k '' (S₂.neck (n₂ y) ∩ k.source))
      ({t | t + T ∈ S₁.times (n₁ y) ∩ Iio (2 * T)} ∪
        {t | T - t ∈ S₂.times (n₂ y) ∩ Iio (2 * T)}) := by
  have hT' : 0 < 2 * T := by linarith
  obtain ⟨h3, h4⟩ := h.neckGlue_time hΦ hΨ hik hT h₁ h₂ y
  have h5 : S₁.neck (n₁ y) ∩ i.source = S₁.neck (n₁ y) ∩ S₁.time (n₁ y) ⁻¹' Iio (2 * T) := by
    rw [h.left.source_eq]
    exact ext fun x => and_congr_right fun hx => h₁.lt_iff hΦ hx hT'
  have h6 : S₂.neck (n₂ y) ∩ k.source = S₂.neck (n₂ y) ∩ S₂.time (n₂ y) ⁻¹' Iio (2 * T) := by
    rw [h.right.source_eq]
    exact ext fun x => and_congr_right fun hx => h₂.lt_iff hΨ hx hT'
  have h7 := ((S₁.isNeckSystem.isNeck (n₁ y)).inter_preimage isOpen_Iio ordConnected_Iio
    (O := Iio (2 * T))).image (he := he) h.left.identification (h5 ▸ inter_subset_right) (.inl rfl)
      (c := -T) (fun x hx => (h3 x (h5 ▸ hx)).trans (by rw [one_mul, sub_eq_add_neg]))
      (T' := {t | t + T ∈ S₁.times (n₁ y) ∩ Iio (2 * T)}) fun r => by
        rw [one_mul, sub_neg_eq_add]
        rfl
  have h8 := ((S₂.isNeckSystem.isNeck (n₂ y)).inter_preimage isOpen_Iio ordConnected_Iio
    (O := Iio (2 * T))).image (he := he) h.right.identification (h6 ▸ inter_subset_right) (.inr rfl)
      (c := T) (fun x hx => (h4 x (h6 ▸ hx)).trans (by ring))
      (T' := {t | T - t ∈ S₂.times (n₂ y) ∩ Iio (2 * T)}) fun r => by
        rw [neg_one_mul, neg_sub]
        rfl
  rw [h5, h6]
  refine h7.union h8 ⟨0, ⟨h₁.Ioi_subset y (by simpa using hT), ?_⟩, h₂.Ioi_subset y
    (by simpa using hT), ?_⟩ ?_ ?_
  · show 0 + T < 2 * T
    linarith
  · show T - 0 < 2 * T
    linarith
  · rintro _ ⟨x, hx, rfl⟩ hx'
    rw [← h5] at hx
    rw [← h6]
    have h9 : T - _ < 2 * T := hx'.2
    rw [h3 x hx] at h9
    exact h.apply_mem_image hΦ hΨ hik hT h₁ h₂ hx (by linarith)
  · rintro _ ⟨x, hx, rfl⟩ hx'
    rw [← h6] at hx
    rw [← h5]
    have h9 : _ + T < 2 * T := hx'.2
    rw [h4 x hx] at h9
    exact h.symm.apply_mem_image hΨ hΦ (apply_eq_apply hik) hT h₂ h₁ hx (by linarith)

end IsLongNeck

end FurtherProofs.PropertyP
