/-
The Euler characteristic of a straight cap.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FilledChildren

/-!
# The Euler characteristic of a capped sheet

A straight cap adds one disc for each circle parallel to the filled suture.  The circles are the
levels of the angle on the cylinder of the handle.

## Main results

* `FurtherTheorems.ZeroSurgery.ncard_components_biUnion`
* `FurtherTheorems.ZeroSurgery.ncard_levels`
* `FurtherTheorems.ZeroSurgery.eulerCharacteristic_sheet_of_isStraightCap`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- A union of finitely many disjoint closed connected sets has as many components. -/
theorem ncard_components_biUnion {X I : Type*} [TopologicalSpace X] {s : Set I} (hs : s.Finite)
    {A : I → Set X} (hA : ∀ i ∈ s, IsClosed (A i)) (hc : ∀ i ∈ s, IsConnected (A i))
    (hd : s.PairwiseDisjoint A) :
    (connectedComponentIn (⋃ i ∈ s, A i) '' ⋃ i ∈ s, A i).ncard = s.ncard := by
  have key {i : I} (hi : i ∈ s) {x : X} (hx : x ∈ A i) :
      connectedComponentIn (⋃ i ∈ s, A i) x = A i := by
    refine Subset.antisymm ?_ ((hc i hi).isPreconnected.subset_connectedComponentIn hx
      (subset_biUnion_of_mem hi))
    have hxU : x ∈ ⋃ i ∈ s, A i := mem_biUnion hi hx
    have hdis : Disjoint (A i) (⋃ j ∈ s \ {i}, A j) := disjoint_iUnion₂_right.2 fun j hj =>
      hd hi hj.1 fun h => hj.2 h.symm
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      (A i) (⋃ j ∈ s \ {i}, A j) (hA i hi) ((hs.subset sdiff_subset).isClosed_biUnion
        fun j hj => hA j hj.1) (fun y hy => ?_) (by rw [hdis.inter_eq, inter_empty])).resolve_right
          fun h => disjoint_left.1 hdis hx (h (mem_connectedComponentIn hxU))
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hy)
    obtain rfl | hne := eq_or_ne j i
    exacts [.inl hy, .inr (mem_biUnion ⟨hj, hne⟩ hy)]
  have himage : connectedComponentIn (⋃ i ∈ s, A i) '' (⋃ i ∈ s, A i) = A '' s := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact ⟨i, hi, (key hi hxi).symm⟩
    · rintro _ ⟨i, hi, rfl⟩
      obtain ⟨x, hx⟩ := (hc i hi).nonempty
      exact ⟨x, mem_biUnion hi hx, key hi hx⟩
  rw [himage, InjOn.ncard_image]
  intro i hi j hj h
  by_contra hne
  obtain ⟨x, hx⟩ := (hc i hi).nonempty
  exact disjoint_left.1 (hd hi hj hne) hx (h ▸ hx)

/-- A straight angle climbs strictly in the middle. -/
private theorem strictMonoOn_middle {θ : ℝ → ℝ} (hθ : IsStraightAngle θ) :
    StrictMonoOn θ (Icc (-(1 / 2)) (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hθ.contDiff.continuous.continuousOn fun t ht =>
    hθ.deriv_pos t (by rwa [interior_Icc] at ht)

/-- A straight angle has finitely many levels. -/
theorem finite_levels {θ : ℝ → ℝ} (hθ : IsStraightAngle θ) :
    {t : ℝ | Circle.exp (θ t) = 1}.Finite := by
  have hsub : {t : ℝ | Circle.exp (θ t) = 1} ⊆ Icc (-(1 / 2)) (1 / 2) := fun t ht =>
    abs_le.1 (hθ.abs_lt_of_exp_eq_one ht).le
  have hm := (strictMonoOn_middle hθ).monotoneOn
  refine Set.Finite.of_finite_image (f := θ) (((finite_Icc ⌈θ (-(1 / 2)) / (2 * π)⌉
    ⌊θ (1 / 2) / (2 * π)⌋).image fun n : ℤ => n * (2 * π)).subset ?_)
      ((strictMonoOn_middle hθ).injOn.mono hsub)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 ht
  have hI := hsub ht
  refine ⟨n, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, hn.symm⟩
  · rw [div_le_iff₀ (by positivity), ← hn]
    exact hm ⟨le_rfl, by norm_num⟩ hI hI.1
  · rw [le_div_iff₀ (by positivity), ← hn]
    exact hm hI ⟨by norm_num, le_rfl⟩ hI.2

/-- The number of levels of a straight angle is read off its ends. -/
theorem ncard_levels {θ : ℝ → ℝ} (hθ : IsStraightAngle θ) {k : ℕ}
    (hl : θ (-(1 / 2)) ∈ Ioo 0 (2 * π)) (hr : θ (1 / 2) - 2 * π * k ∈ Ioo 0 (2 * π)) :
    {t : ℝ | Circle.exp (θ t) = 1}.ncard = k := by
  have hsub : {t : ℝ | Circle.exp (θ t) = 1} ⊆ Icc (-(1 / 2)) (1 / 2) := fun t ht =>
    abs_le.1 (hθ.abs_lt_of_exp_eq_one ht).le
  have hm := (strictMonoOn_middle hθ).monotoneOn
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have himage : θ '' {t : ℝ | Circle.exp (θ t) = 1} =
      (fun n : ℕ => ((n : ℝ) + 1) * (2 * π)) '' (Finset.range k : Set ℕ) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 ht
      have hI := hsub ht
      have h1 := hm ⟨le_rfl, by norm_num⟩ hI hI.1
      have h2 := hm hI ⟨by norm_num, le_rfl⟩ hI.2
      rw [hn] at h1 h2
      have h3 : ((0 : ℤ) : ℝ) < n := by
        push_cast
        exact pos_of_mul_pos_left (hl.1.trans_le h1) hπ.le
      have h4 : (n : ℝ) < ((k + 1 : ℤ) : ℝ) := by
        push_cast
        exact lt_of_mul_lt_mul_right (h2.trans_lt (by linarith [hr.2])) hπ.le
      have h3' := Int.cast_lt.1 h3
      have h4' := Int.cast_lt.1 h4
      refine ⟨(n - 1).toNat, by simp; omega, ?_⟩
      have : (((n - 1).toNat : ℤ) : ℝ) = n - 1 := by
        rw [Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      simp only [hn]
      rw [show (((n - 1).toNat : ℕ) : ℝ) = n - 1 from mod_cast this]
      ring
    · rintro _ ⟨n, hn, rfl⟩
      have hn' : (n : ℝ) + 1 ≤ k := by
        have : n < k := by simpa using hn
        exact_mod_cast this
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)
        hθ.contDiff.continuous.continuousOn (show ((n : ℝ) + 1) * (2 * π) ∈ Icc _ _ from
          ⟨by nlinarith [hl.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by nlinarith [hr.1]⟩)
      exact ⟨t, Circle.exp_eq_one.2 ⟨n + 1, by rw [ht]; push_cast; ring⟩, ht⟩
  rw [← ((strictMonoOn_middle hθ).injOn.mono hsub).ncard_image, himage, InjOn.ncard_image,
    ncard_coe_finset, Finset.card_range]
  intro a _ b _ h
  have := mul_right_cancel₀ hπ.ne' h
  exact_mod_cast add_right_cancel this

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M} {ψ : M → ℂ}

/-- A closed set with discs that meet it and each other just in their rims. -/
private theorem hasEulerChar_union_discs {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hA : IsClosed A) {a : ℤ} (ha : HasEulerChar A a) {f : ℝ → ℂ → X} (s : Finset ℝ)
    (hf : ∀ t ∈ s, ContinuousOn (f t) (closedBall 0 1))
    (hi : ∀ t ∈ s, ∀ t' ∈ s, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
      f t z = f t' w → t = t' ∧ z = w)
    (hfA : ∀ t ∈ s, ∀ z ∈ closedBall (0 : ℂ) 1, f t z ∈ A ↔ ‖z‖ = 1) :
    HasEulerChar ↥(A ∪ ⋃ t ∈ s, f t '' closedBall 0 1) (a + s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.cast_zero, add_zero]
    exact ha.of_homeomorph (Homeomorph.setCongr (by simp))
  | insert t s ht ih =>
    have hs {u : ℝ} (hu : u ∈ s) : u ∈ insert t s := Finset.mem_insert_of_mem hu
    have h := ih (fun u hu => hf u (hs hu)) (fun u hu v hv => hi u (hs hu) v (hs hv))
      fun u hu => hfA u (hs hu)
    have htt := Finset.mem_insert_self t s
    have h' := h.union_disc (f := f t) (hA.union (isClosed_biUnion_finset fun u hu =>
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hf u (hs hu))).isClosed))
      (hf t htt) (fun z hz w hw hzw => (hi t htt t htt z hz w hw hzw).2) fun z hz => by
        refine ⟨?_, fun h => .inl ((hfA t htt z hz).2 h)⟩
        rintro (h | h)
        · exact (hfA t htt z hz).1 h
        · obtain ⟨u, hu, w, hw, hwz⟩ := mem_iUnion₂.1 h
          exact (ht ((hi u (hs hu) t htt w hw z hz hwz).1 ▸ hu)).elim
    rw [Finset.card_insert_of_notMem ht, Nat.cast_succ, ← add_assoc]
    exact h'.of_homeomorph (Homeomorph.setCongr (by
      rw [Finset.set_biUnion_insert, union_comm (f t '' closedBall 0 1), ← union_assoc]))

/-- A straight cap of a piece with one filled suture adds a disc for each circle parallel to the
suture. -/
theorem eulerCharacteristic_sheet_of_isStraightCap [T2Space M] [T2Space N] [SigmaCompactSpace N]
    [IsManifold (𝓡 3) ∞ N] (hN : IsOrientableManifold 3 N) (h : IsStraightCap ι γ P φ Q ψ)
    (hf : IsConnected P.filled) :
    eulerCharacteristic (Q.sheet ψ) = eulerCharacteristic (P.sheet φ) +
      (connectedComponentIn (ι '' {y | P.IsParallelToFilled φ y}) ''
        (ι '' {y | P.IsParallelToFilled φ y})).ncard := by
  obtain ⟨e, τ, θ, C, -, hch, hconst, -, hcov, -, hpar⟩ := h.exists_charts
  obtain ⟨x, hx⟩ := hf.nonempty
  have he (y) (hy : y ∈ P.filled) : e y = e x :=
    (hconst x hx y (hf.isPreconnected.subset_connectedComponentIn hx subset_rfl hy)).1
  obtain ⟨hchx, hθ, hsm, hopen, -, hspec⟩ := hch x hx
  have hT := finite_levels hθ
  set T : Set ℝ := {t | Circle.exp (θ x t) = 1}
  have hT2 {t : ℝ} (ht : t ∈ T) : |t| < 1 / 2 := hθ.abs_lt_of_exp_eq_one ht
  have hbox {z : ℂ} (hz : ‖z‖ ≤ 1) {t : ℝ} (ht : t ∈ T) : (z, t) ∈ wideBox :=
    ⟨mem_ball_zero_iff.2 (by linarith), abs_lt.1 ((hT2 ht).trans (by norm_num))⟩
  have hinj : InjOn (e x) wideBox := injOn_iff_injective.2 hopen.injective
  have hsl {t : ℝ} (ht : t ∈ T) : ContinuousOn (fun z : ℂ => e x (z, t)) (closedBall 0 1) :=
    hsm.continuousOn.comp (Continuous.prodMk_left t).continuousOn fun z hz =>
      hbox (mem_closedBall_zero_iff.1 hz) ht
  obtain ⟨U, -, hPU, hU, hUs, -⟩ := h.isFilling.exists_nhds
  have hιc : ContinuousOn ι (P.sheet φ) := hUs.continuousOn.mono fun y hy => hPU hy.1
  have hιi : InjOn ι (P.sheet φ) := (injOn_iff_injective.2 hU.injective).mono fun y hy => hPU hy.1
  have hSc := h.isSheet_piece.isCompact_sheet
  obtain ⟨χ, hχ⟩ := h.isSheet_piece.exists_hasEulerChar hN
  have hχι : HasEulerChar ↥(ι '' P.sheet φ) χ := by
    have := isCompact_iff_compactSpace.1 hSc
    have hg : IsClosedEmbedding fun y : P.sheet φ => ι y :=
      (continuousOn_iff_continuous_domRestrict.1 hιc).isClosedEmbedding fun y z hyz =>
        Subtype.ext (hιi y.2 z.2 hyz)
    exact hχ.of_homeomorph (hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr
      (image_eq_range _ _).symm))
  have hrim {z : ℂ} (hz : ‖z‖ ≤ 1) {t : ℝ} (ht : t ∈ T) :
      e x (z, t) ∈ ι '' P.sheet φ ↔ ‖z‖ = 1 := by
    obtain ⟨h₁, -, -, h₂, -⟩ := hspec _ (hbox hz ht)
    refine ⟨fun ⟨y, hy, hye⟩ => hz.antisymm (h₁.1 ⟨y, hy.1, hye⟩), fun hz => ?_⟩
    obtain ⟨y, hy, hye⟩ := h₁.2 hz.ge
    exact ⟨y, ⟨hy, by rw [← h.apply_image y hy, hye, h₂, ht, Circle.coe_one]⟩, hye⟩
  have hsheet : Q.sheet ψ = ι '' P.sheet φ ∪
      ⋃ t ∈ hT.toFinset, (fun z : ℂ => e x (z, t)) '' closedBall 0 1 := by
    refine Subset.antisymm (fun m hm => ?_) (union_subset ?_ (iUnion₂_subset fun t ht => ?_))
    · by_cases hmP : m ∈ ι '' P.side
      · obtain ⟨y, hy, rfl⟩ := hmP
        exact .inl ⟨y, ⟨hy, (h.apply_image y hy).symm.trans hm.2⟩, rfl⟩
      · obtain ⟨z, hz, p, hp, hpm⟩ := hcov m ⟨hm.1, hmP⟩
        rw [he z hz] at hpm
        subst hpm
        obtain ⟨h₁, -, -, h₂, -⟩ := hspec p hp
        refine .inr (mem_iUnion₂.2 ⟨p.2, hT.mem_toFinset.2 ?_, p.1,
          mem_closedBall_zero_iff.2 (not_le.1 fun h => hmP (h₁.2 h)).le, rfl⟩)
        exact Circle.coe_eq_one.1 (h₂.symm.trans hm.2)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨h.isFilling.subset (mem_image_of_mem ι hy.1), (h.apply_image y hy.1).trans hy.2⟩
    · rintro _ ⟨z, hz, rfl⟩
      have ht := hT.mem_toFinset.1 ht
      obtain ⟨-, h₁, -, h₂, -⟩ := hspec _ (hbox (mem_closedBall_zero_iff.1 hz) ht)
      refine ⟨?_, by rw [h₂, show Circle.exp (θ x t) = 1 from ht, Circle.coe_one]⟩
      rw [h₁]
      exact (cappedHeight_pos hchx.isHandleProfile ((hT2 ht).le.trans (by norm_num))).le
  have hcirc : ι '' {y | P.IsParallelToFilled φ y} =
      ⋃ t ∈ T, (fun z : ℂ => e x (z, t)) '' sphere 0 1 := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun t ht => ?_)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, p, hp, hpm⟩ := (hpar y hy.1).1 hy
      rw [he z hz] at hpm
      obtain ⟨-, -, -, h₂, h₃⟩ := hspec p hp
      have hys : y ∈ P.side := hy.1.1.ge
      have h0 := (h₃ y hys hpm.symm).1
      rw [hy.1.1] at h0
      refine mem_iUnion₂.2 ⟨p.2, ?_, p.1, mem_sphere_zero_iff_norm.2 ?_, hpm⟩
      · rw [hpm, h.apply_image y hys, hy.1.2] at h₂
        exact Circle.coe_eq_one.1 h₂.symm
      · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
    · rintro _ ⟨z, hz, rfl⟩
      have hz := mem_sphere_zero_iff_norm.1 hz
      obtain ⟨y, hy, hye⟩ := (hrim hz.le ht).2 hz
      obtain ⟨-, -, -, -, h₃⟩ := hspec _ (hbox hz.le ht)
      have h0 : P.height y = 0 := by
        rw [(h₃ y hy.1 hye).1, hz]
        norm_num
      exact ⟨y, (hpar y ⟨h0, hy.2⟩).2 ⟨x, hx, _, hbox hz.le ht, hye.symm⟩, hye⟩
  have hE := hasEulerChar_union_discs (hSc.image_of_continuousOn hιc).isClosed hχι
    (f := fun t z => e x (z, t)) hT.toFinset (fun t ht => hsl (hT.mem_toFinset.1 ht))
    (fun t ht u hu z hz w hw hzw => by
      have := hinj (hbox (mem_closedBall_zero_iff.1 hz) (hT.mem_toFinset.1 ht))
        (hbox (mem_closedBall_zero_iff.1 hw) (hT.mem_toFinset.1 hu)) hzw
      exact ⟨congrArg Prod.snd this, congrArg Prod.fst this⟩)
    fun t ht z hz => hrim (mem_closedBall_zero_iff.1 hz) (hT.mem_toFinset.1 ht)
  have hss : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  rw [hsheet, hE.eulerCharacteristic_eq, hχ.eulerCharacteristic_eq, hcirc, ncard_components_biUnion
    hT (fun t ht => ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      ((hsl ht).mono hss)).isClosed) (fun t ht => (isConnected_sphere (by simp) (0 : ℂ)
        zero_le_one).image _ ((hsl ht).mono hss)), ncard_eq_toFinset_card T hT]
  intro t ht u hu htu
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  exact htu (congrArg Prod.snd (hinj (hbox (mem_closedBall_zero_iff.1 (hss hw)) hu)
    (hbox (mem_closedBall_zero_iff.1 (hss hz)) ht) hwz)).symm

end FurtherTheorems.ZeroSurgery

end
