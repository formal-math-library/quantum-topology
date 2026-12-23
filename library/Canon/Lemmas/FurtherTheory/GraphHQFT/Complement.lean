/-
The complement of a ribbon graph is connected.
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# The complement of a ribbon graph

Points off a ribbon graph in one component of the manifold can be joined off the graph: near a
point of the graph, what is off the graph lies on one of the two sides of a stratum, and the two
parallel copies of a stratum are joined around its edge.  So every stratum has a track.

## Main results

* `FurtherTheory.GraphHQFT.joinedIn_compl_of_local`: closed sets that do not separate locally.
* `FurtherTheory.GraphHQFT.RibbonGraph.joinedIn_compl`: the complement of a ribbon graph.
* `FurtherTheory.GraphHQFT.GGraph.exists_track`: tracks exist.
-/

open Set Filter TensorCat RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

section Topology

variable {W : Type*} [TopologicalSpace W] [LocallyPathConnectedSpace W]

/-- A closed set with dense complement that does not separate locally does not separate a connected
open set. -/
theorem joinedIn_compl_of_local {S O : Set W} (hS : IsClosed S) (hO : IsPreconnected O)
    (hd : O ⊆ closure Sᶜ)
    (h : ∀ w ∈ O ∩ S, ∃ V, IsOpen V ∧ w ∈ V ∧ ∀ a ∈ V \ S, ∀ b ∈ V \ S, JoinedIn Sᶜ a b)
    {a b : W} (ha : a ∈ O \ S) (hb : b ∈ O \ S) : JoinedIn Sᶜ a b := by
  have h' : ∀ w ∈ O, ∃ V, IsOpen V ∧ w ∈ V ∧ ∀ a ∈ V \ S, ∀ b ∈ V \ S, JoinedIn Sᶜ a b := by
    intro w hw
    by_cases hwS : w ∈ S
    · exact h w ⟨hw, hwS⟩
    obtain ⟨V, ⟨hV, hVp⟩, hVS⟩ := (path_connected_basis w).mem_iff.1 (hS.isOpen_compl.mem_nhds hwS)
    refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV, fun a ha b hb => ?_⟩
    exact (hVp.joinedIn a (interior_subset ha.1) b (interior_subset hb.1)).mono hVS
  by_contra hab
  set u : Set W := ⋃₀ {V | IsOpen V ∧ ∀ v ∈ V \ S, JoinedIn Sᶜ a v} with hu
  set v : Set W := ⋃₀ {V | IsOpen V ∧ ∀ v ∈ V \ S, ¬ JoinedIn Sᶜ a v} with hv
  have hcover : O ⊆ u ∪ v := by
    intro w hw
    obtain ⟨V, hV, hwV, hVS⟩ := h' w hw
    by_cases hj : ∃ c ∈ V \ S, JoinedIn Sᶜ a c
    · obtain ⟨c, hc, hac⟩ := hj
      exact .inl ⟨V, ⟨hV, fun d hd => hac.trans (hVS c hc d hd)⟩, hwV⟩
    · exact .inr ⟨V, ⟨hV, fun d hd hj' => hj ⟨d, hd, hj'⟩⟩, hwV⟩
  have hmem : ∀ {c}, c ∈ O \ S → (JoinedIn Sᶜ a c → c ∈ u) ∧ (¬ JoinedIn Sᶜ a c → c ∈ v) := by
    intro c hc
    obtain ⟨V, hV, hcV, hVS⟩ := h' c hc.1
    refine ⟨fun hj => ⟨V, ⟨hV, fun d hd => hj.trans (hVS c ⟨hcV, hc.2⟩ d hd)⟩, hcV⟩,
      fun hj => ⟨V, ⟨hV, fun d hd hj' => hj (hj'.trans (hVS d hd c ⟨hcV, hc.2⟩))⟩, hcV⟩⟩
  obtain ⟨z, hzO, ⟨V, ⟨hV, hVu⟩, hzV⟩, ⟨V', ⟨hV', hVv⟩, hzV'⟩⟩ := hO u v
    (isOpen_sUnion fun V hV => hV.1) (isOpen_sUnion fun V hV => hV.1) hcover
    ⟨a, ha.1, (hmem ha).1 (JoinedIn.refl ha.2)⟩ ⟨b, hb.1, (hmem hb).2 hab⟩
  obtain ⟨y, ⟨hyV, hyV'⟩, hyS⟩ := mem_closure_iff.1 (hd hzO) _ (hV.inter hV') ⟨hzV, hzV'⟩
  exact hVv y ⟨hyV', hyS⟩ (hVu y ⟨hyV, hyS⟩)

end Topology

/-- Interior points in one component of a manifold with boundary are joined in the interior. -/
theorem joinedIn_interior {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {a b : M}
    (ha : a ∈ (𝓡∂ n).interior M) (hb : b ∈ (𝓡∂ n).interior M) (hab : b ∈ connectedComponent a) :
    JoinedIn ((𝓡∂ n).interior M) a b := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace n) M
  have hi : ((𝓡∂ n).boundary M)ᶜ = (𝓡∂ n).interior M := ModelWithCorners.compl_boundary
  rw [← hi] at ha hb ⊢
  refine joinedIn_compl_of_local (O := connectedComponent a)
    ((𝓡∂ n).isClosed_boundary (M := M) (n := ∞) (by simp)) isPreconnected_connectedComponent ?_
    (fun w _ => ?_) ⟨mem_connectedComponent, ha⟩ ⟨hab, hb⟩
  · rw [hi, (ModelWithCorners.dense_interior (I := 𝓡∂ n)).closure_eq]
    exact subset_univ _
  · obtain ⟨B, hB, hwB, -, hBi⟩ :=
      Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := n) w univ_mem
    refine ⟨B, hB, hwB, fun c hc d hd => ?_⟩
    rw [sdiff_eq, hi] at hc hd
    rw [hi]
    have hp := (hB.inter ((𝓡∂ n).isOpen_interior (M := M) (n := ∞)
      (by simp))).isConnected_iff_isPathConnected.1 ⟨⟨c, hc⟩, hBi⟩
    exact (hp.joinedIn c hc d hd).mono inter_subset_right

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

theorem isCompact_image (e : Γ.Stratum) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hb : K ⊆ box) :
    IsCompact (Γ.thick e '' K) :=
  hK.image_of_continuousOn ((Γ.continuousOn_thick e).mono hb)

theorem isCompact_square : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)

theorem isCompact_line : IsCompact (({1 / 2} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) :=
  isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)

theorem square_subset : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ box := by
  rintro ⟨s, t, z⟩ ⟨hs, ht, rfl : z = 0⟩
  exact ⟨hs, ht, by norm_num⟩

theorem line_subset : ({1 / 2} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ box := by
  rintro ⟨s, t, z⟩ ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩
  exact ⟨by norm_num, ht, by norm_num⟩

theorem isClosed_support : IsClosed Γ.support :=
  (isClosed_iUnion_of_finite fun c =>
    (Γ.isCompact_image (.inr c) isCompact_square square_subset).isClosed).union
  (isClosed_iUnion_of_finite fun r =>
    (Γ.isCompact_image (.inl r) isCompact_line line_subset).isClosed)

theorem joinedIn_of_segment {f : ℝ × ℝ × ℝ → W.W} {A : Set (ℝ × ℝ × ℝ)} (hf : ContinuousOn f A)
    {p q : ℝ × ℝ × ℝ} (h : segment ℝ p q ⊆ A) (hS : ∀ y ∈ segment ℝ p q, f y ∈ Γ.supportᶜ) :
    JoinedIn Γ.supportᶜ (f p) (f q) :=
  ((((convex_segment p q).isPathConnected ⟨p, left_mem_segment ℝ p q⟩).image'
    (hf.mono h)).joinedIn _ (mem_image_of_mem _ (left_mem_segment ℝ p q)) _
    (mem_image_of_mem _ (right_mem_segment ℝ p q))).mono (image_subset_iff.2 hS)

theorem convex_box : Convex ℝ box :=
  (convex_Icc 0 1).prod ((convex_Icc 0 1).prod (convex_Icc _ _))

/-- Points of a box on the same side of the graph are joined. -/
theorem joinedIn_side (e : Γ.Stratum) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : 0 < p.2.2 * q.2.2) : JoinedIn Γ.supportᶜ (Γ.thick e p) (Γ.thick e q) := by
  refine Γ.joinedIn_of_segment (Γ.continuousOn_thick e) (convex_box.segment_subset hp hq)
    fun y hy => Γ.thick_notMem e (convex_box.segment_subset hp hq hy) ?_
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  change a * p.2.2 + b * q.2.2 ≠ 0
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases ha.eq_or_lt with rfl | ha
    · have : 0 < b := by linarith
      positivity
    · positivity
  · rcases ha.eq_or_lt with rfl | ha
    · have : 0 < b := by linarith
      nlinarith [mul_pos this (neg_pos.2 h₂)]
    · nlinarith [mul_pos ha (neg_pos.2 h₁), mul_nonneg hb (neg_pos.2 h₂).le]

theorem mem_segment_iff {a b c d e f : ℝ} {y : ℝ × ℝ × ℝ} (hy : y ∈ segment ℝ (a, b, c) (d, e, f)) :
    ∃ t ∈ Icc (0 : ℝ) 1, y = (a + t * (d - a), b + t * (e - b), c + t * (f - c)) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hy
  refine ⟨v, ⟨hv, by linarith⟩, ?_⟩
  obtain rfl : u = 1 - v := by linarith
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The two parallel copies of an arc are joined. -/
theorem joinedIn_arc (r : Fin Γ.arcs) :
    JoinedIn Γ.supportᶜ (Γ.arc r (1 / 2, 1 / 2, 1)) (Γ.arc r (1 / 2, 1 / 2, -1)) := by
  have hb : ∀ {s z : ℝ}, s ∈ Icc (0 : ℝ) 1 → z ∈ Icc (-1 : ℝ) 1 → (s, (1 / 2 : ℝ), z) ∈ box :=
    fun hs hz => ⟨hs, by norm_num, hz⟩
  have h₁ : JoinedIn Γ.supportᶜ (Γ.arc r (1 / 2, 1 / 2, 1)) (Γ.arc r (0, 1 / 2, 1)) :=
    Γ.joinedIn_side (.inl r) (hb (by norm_num) (by norm_num)) (hb (by norm_num) (by norm_num))
      (by norm_num)
  have h₂ : JoinedIn Γ.supportᶜ (Γ.arc r (0, 1 / 2, -1)) (Γ.arc r (1 / 2, 1 / 2, -1)) :=
    Γ.joinedIn_side (.inl r) (hb (by norm_num) (by norm_num)) (hb (by norm_num) (by norm_num))
      (by norm_num)
  refine h₁.trans (JoinedIn.trans ?_ h₂)
  have hseg := convex_box.segment_subset (hb (s := 0) (z := 1) (by norm_num) (by norm_num))
    (hb (s := 0) (z := -1) (by norm_num) (by norm_num))
  refine Γ.joinedIn_of_segment (Γ.continuousOn_thick (.inl r)) hseg fun y hy => ?_
  have hy' := hseg hy
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := mem_segment_iff hy
  refine Γ.arc_notMem r hy' (by norm_num) fun h => ?_
  norm_num at h

/-- The two parallel copies of a coupon are joined, around its left edge. -/
theorem joinedIn_coupon (c : Fin Γ.coupons) :
    JoinedIn Γ.supportᶜ (Γ.coupon c (1 / 2, 1 / 2, 1)) (Γ.coupon c (1 / 2, 1 / 2, -1)) := by
  obtain ⟨U, hU, hbU, hs, hi, -⟩ := Γ.isThick_coupon c
  have hw : within ∅ = univ := by simp [within]
  rw [hw, inter_univ] at hs hi
  have hb : ∀ {s z : ℝ}, s ∈ Icc (0 : ℝ) 1 → z ∈ Icc (-1 : ℝ) 1 → (s, (1 / 2 : ℝ), z) ∈ box :=
    fun hs hz => ⟨hs, by norm_num, hz⟩
  set T : Set W.W := (⋃ c' : {c' // c' ≠ c}, Γ.coupon c' '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) ∪
    ⋃ r, Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) with hT
  have hTc : IsClosed T := (isClosed_iUnion_of_finite fun c' : {c' // c' ≠ c} =>
      (Γ.isCompact_image (.inr c'.1) isCompact_square square_subset).isClosed).union
    (isClosed_iUnion_of_finite fun r =>
      (Γ.isCompact_image (.inl r) isCompact_line line_subset).isClosed)
  have hTs : ∀ {p}, p ∈ U → (p.1 ∉ Icc (0 : ℝ) 1 ∨ p.2.2 ≠ 0) → Γ.coupon c p ∉ T →
      Γ.coupon c p ∈ Γ.supportᶜ := by
    rintro p hp hp' hpT (h | h)
    · obtain ⟨c', q, hq, hqp⟩ := mem_iUnion.1 h
      by_cases hc : c' = c
      · subst hc
        obtain rfl := hi (hbU (square_subset hq)) hp hqp
        exact hp'.elim (fun h => h hq.1) fun h => h hq.2.2
      · exact hpT (.inl (mem_iUnion.2 ⟨⟨c', hc⟩, q, hq, hqp⟩))
    · exact hpT (.inr h)
  have hN : IsOpen (U ∩ Γ.coupon c ⁻¹' Tᶜ) :=
    hs.continuousOn.isOpen_inter_preimage hU hTc.isOpen_compl
  have hK : ({0} : Set ℝ) ×ˢ ({1 / 2} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ U ∩ Γ.coupon c ⁻¹' Tᶜ := by
    rintro ⟨s, t, z⟩ ⟨rfl : s = 0, rfl : t = 1 / 2, hz⟩
    have hp := hb (s := 0) (by norm_num) hz
    refine ⟨hbU hp, ?_⟩
    rintro (h | h)
    · obtain ⟨c', q, hq, hqp⟩ := mem_iUnion.1 h
      exact (Γ.coupon_disjoint c' c c'.2).ne_of_mem (mem_image_of_mem _ (square_subset hq))
        (mem_image_of_mem _ hp) hqp
    · obtain ⟨r, q, hq, hqp⟩ := mem_iUnion.1 h
      obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c q (line_subset hq) _ hp hqp
      obtain ⟨i, hi'⟩ := List.get_of_mem hm
      have hl := Γ.arc_level c top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
      obtain ⟨s', t', z'⟩ := q
      obtain ⟨rfl : s' = 1 / 2, -, rfl : z' = 0⟩ := hq
      obtain rfl : t' = level e := he
      rw [hi', hqp] at hl
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
        (hi (hbU hp) (hbU (joint_mem i e top (by norm_num) (by norm_num))) hl)
      revert this
      unfold joint
      split_ifs <;> cases top <;> norm_num [level]
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_singleton.prod
    (isCompact_singleton.prod isCompact_Icc)).exists_thickening_subset_open hN hK
  have hδ' : ∀ {s z : ℝ}, |s| < δ → z ∈ Icc (-1 : ℝ) 1 →
      ((s, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ U ∩ Γ.coupon c ⁻¹' Tᶜ := fun {s z} hs hz =>
    hδN (Metric.mem_thickening_iff.2 ⟨(0, 1 / 2, z), ⟨rfl, rfl, hz⟩, by
      simpa [Prod.dist_eq, Real.dist_eq, hδ] using hs⟩)
  have hj : ∀ z ∈ Icc (-1 : ℝ) 1, z ≠ 0 →
      JoinedIn Γ.supportᶜ (Γ.coupon c (0, 1 / 2, z)) (Γ.coupon c (-(δ / 2), 1 / 2, z)) := by
    intro z hz hz0
    have hseg : segment ℝ ((0, 1 / 2, z) : ℝ × ℝ × ℝ) (-(δ / 2), 1 / 2, z) ⊆
        U ∩ Γ.coupon c ⁻¹' Tᶜ ∩ {p | p.2.2 ≠ 0} := by
      intro y hy
      obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := mem_segment_iff hy
      refine ⟨?_, by simpa using hz0⟩
      have h := hδ' (s := 0 + t * (-(δ / 2) - 0)) (z := z)
        (by rw [abs_lt]; constructor <;> nlinarith) hz
      simpa using h
    exact Γ.joinedIn_of_segment hs.continuousOn (fun y hy => (hseg hy).1.1)
      fun y hy => hTs (hseg hy).1.1 (.inr (hseg hy).2) (hseg hy).1.2
  have h₁ : JoinedIn Γ.supportᶜ (Γ.coupon c (1 / 2, 1 / 2, 1)) (Γ.coupon c (0, 1 / 2, 1)) :=
    Γ.joinedIn_side (.inr c) (hb (by norm_num) (by norm_num)) (hb (by norm_num) (by norm_num))
      (by norm_num)
  have h₂ : JoinedIn Γ.supportᶜ (Γ.coupon c (0, 1 / 2, -1)) (Γ.coupon c (1 / 2, 1 / 2, -1)) :=
    Γ.joinedIn_side (.inr c) (hb (by norm_num) (by norm_num)) (hb (by norm_num) (by norm_num))
      (by norm_num)
  refine (h₁.trans (hj 1 (by norm_num) one_ne_zero)).trans (JoinedIn.trans ?_
    ((hj (-1) (by norm_num) (by norm_num)).symm.trans h₂))
  have hseg : segment ℝ ((-(δ / 2), 1 / 2, 1) : ℝ × ℝ × ℝ) (-(δ / 2), 1 / 2, -1) ⊆
      U ∩ Γ.coupon c ⁻¹' Tᶜ ∩ {p | p.1 < 0} := by
    intro y hy
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := mem_segment_iff hy
    refine ⟨?_, show -(δ / 2) + t * (-(δ / 2) - -(δ / 2)) < 0 by ring_nf; linarith⟩
    have h := hδ' (s := -(δ / 2)) (z := 1 + t * (-1 - 1)) (by rw [abs_lt]; constructor <;> linarith)
      ⟨by linarith, by linarith⟩
    simpa using h
  exact Γ.joinedIn_of_segment hs.continuousOn (fun y hy => (hseg hy).1.1)
    fun y hy => hTs (hseg hy).1.1 (.inl fun h => (hseg hy).2.not_ge h.1) (hseg hy).1.2

/-- The two parallel copies of a stratum are joined. -/
theorem joinedIn_thick (e : Γ.Stratum) :
    JoinedIn Γ.supportᶜ (Γ.thick e (1 / 2, 1 / 2, 1)) (Γ.thick e (1 / 2, 1 / 2, -1)) := by
  cases e with
  | inl r => exact Γ.joinedIn_arc r
  | inr c => exact Γ.joinedIn_coupon c

/-- The graph does not separate near a point about which it is flat. -/
theorem exists_isOpen_of_flat (e : Γ.Stratum) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (hq0 : q.2.2 = 0)
    {B₀ : Set (ℝ × ℝ × ℝ)} (hB₀ : B₀ ∈ 𝓝 q) (hs : ContinuousOn (Γ.thick e) B₀)
    (ho : ∀ B ∈ 𝓝 q, Γ.thick e '' B ∈ 𝓝 (Γ.thick e q))
    (h0 : ∀ p ∈ B₀, Γ.thick e p ∈ Γ.support → p.2.2 = 0) :
    ∃ V, IsOpen V ∧ Γ.thick e q ∈ V ∧
      ∀ a ∈ V \ Γ.support, ∀ b ∈ V \ Γ.support, JoinedIn Γ.supportᶜ a b := by
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB₀
  set r := min ε 1 with hr
  have hrpos : 0 < r := lt_min hε one_pos
  have hrB : Metric.ball q r ⊆ B₀ := (Metric.ball_subset_ball (min_le_left _ _)).trans hεB
  have hmem : ∀ {s t z : ℝ}, (s, t, z) ∈ Metric.ball q r ↔
      |s - q.1| < r ∧ |t - q.2.1| < r ∧ |z| < r := by
    intro s t z
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq,
      Real.dist_eq, Real.dist_eq, hq0, sub_zero]
  have hseg : ∀ {p p' : ℝ × ℝ × ℝ}, p ∈ Metric.ball q r → p' ∈ Metric.ball q r →
      (∀ y ∈ segment ℝ p p', y.2.2 = 0 → Γ.thick e y ∉ Γ.support) →
      JoinedIn Γ.supportᶜ (Γ.thick e p) (Γ.thick e p') := fun {p p'} hp hp' h =>
    Γ.joinedIn_of_segment hs (((convex_ball q r).segment_subset hp hp').trans hrB) fun y hy hyS =>
      h y hy (h0 y (hrB ((convex_ball q r).segment_subset hp hp' hy)) hyS) hyS
  have key : ∀ {s t z : ℝ}, (s, t, z) ∈ Metric.ball q r → z ≠ 0 →
      JoinedIn Γ.supportᶜ (Γ.thick e (s, t, z)) (Γ.thick e (1 / 2, 1 / 2, 1)) := by
    intro s t z hp hz
    obtain ⟨h₁, h₂, h₃⟩ := hmem.1 hp
    have hz1 := abs_lt.1 (h₃.trans_le (min_le_right _ _))
    have hp' : ((q.1, q.2.1, z) : ℝ × ℝ × ℝ) ∈ Metric.ball q r :=
      hmem.2 ⟨by simpa using hrpos, by simpa using hrpos, h₃⟩
    have hb : ((q.1, q.2.1, z) : ℝ × ℝ × ℝ) ∈ box := ⟨hq.1, hq.2.1, hz1.1.le, hz1.2.le⟩
    refine (hseg hp hp' fun y hy h => ?_).trans ?_
    · obtain ⟨u, -, rfl⟩ := mem_segment_iff hy
      exact absurd (by simpa using h) hz
    have hc : ∀ {z : ℝ}, z ∈ Icc (-1 : ℝ) 1 → ((1 / 2, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ box :=
      fun hz => ⟨by norm_num, by norm_num, hz⟩
    rcases hz.lt_or_gt with hz | hz
    · exact (Γ.joinedIn_side e hb (hc (z := -1) (by norm_num)) (by simpa using hz)).trans
        (Γ.joinedIn_thick e).symm
    · exact Γ.joinedIn_side e hb (hc (z := 1) (by norm_num)) (by simpa using hz)
  have key' : ∀ a ∈ interior (Γ.thick e '' Metric.ball q r) \ Γ.support,
      JoinedIn Γ.supportᶜ a (Γ.thick e (1 / 2, 1 / 2, 1)) := by
    rintro a ⟨ha, haS⟩
    obtain ⟨⟨s, t, z⟩, hp, rfl⟩ := interior_subset ha
    by_cases hz : z = 0
    · subst hz
      obtain ⟨h₁, h₂, -⟩ := hmem.1 hp
      have hp' : ((s, t, r / 2) : ℝ × ℝ × ℝ) ∈ Metric.ball q r :=
        hmem.2 ⟨h₁, h₂, by rw [abs_of_pos (by positivity)]; linarith⟩
      refine (hseg hp hp' fun y hy h => ?_).trans (key hp' (by positivity))
      obtain ⟨u, -, rfl⟩ := mem_segment_iff hy
      obtain rfl : u = 0 := by
        have h : 0 + u * (r / 2 - 0) = 0 := h
        have : u * r = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hrpos.ne'
      simpa using haS
    · exact key hp hz
  exact ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.2 (ho _ (Metric.ball_mem_nhds q hrpos)),
    fun a ha b hb => (key' a ha).trans (key' b hb).symm⟩

/-- A thickened stratum covers a neighbourhood of its points off the boundary. -/
theorem image_mem_nhds {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (h : IsThick W F f)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (hF : ∀ e ∈ F, q.2.1 ≠ level e) {B : Set (ℝ × ℝ × ℝ)}
    (hB : B ∈ 𝓝 q) : f '' B ∈ 𝓝 (f q) := by
  obtain ⟨U, hU, hbU, hs, -, H⟩ := h
  have hc : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := by fun_prop
  have hw : within F ∈ 𝓝 q := by
    refine inter_mem (s := {p : ℝ × ℝ × ℝ | false ∈ F → 0 ≤ p.2.1})
      (t := {p : ℝ × ℝ × ℝ | true ∈ F → p.2.1 ≤ 1}) ?_ ?_
    · by_cases hf : false ∈ F
      · have h0 : 0 < q.2.1 := lt_of_le_of_ne hq.2.1.1 (hF _ hf).symm
        exact mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds h0) fun p hp _ => le_of_lt hp
      · exact mem_of_superset univ_mem fun p _ h => absurd h hf
    · by_cases hf : true ∈ F
      · have h1 : q.2.1 < 1 := lt_of_le_of_ne hq.2.1.2 (hF _ hf)
        exact mem_of_superset ((isOpen_Iio.preimage hc).mem_nhds h1) fun p hp _ => le_of_lt hp
      · exact mem_of_superset univ_mem fun p _ h => absurd h hf
  have hN : U ∩ within F ∈ 𝓝 q := inter_mem (hU.mem_nhds (hbU hq)) hw
  obtain ⟨-, hb, ho⟩ := H q (mem_of_mem_nhds hN)
  have hi : f q ∈ (𝓡∂ (2 + 1)).interior W.W := by
    rw [← ModelWithCorners.compl_boundary]
    intro h
    obtain ⟨e, he, hqe⟩ := hb.1 h
    exact hF e he hqe
  have hd := (ho hi).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (interior_mem_nhds.2 hN) fun z hz =>
      hs.contMDiffAt (mem_interior_iff_mem_nhds.1 hz))
  rw [← hd.map_nhds_eq']
  exact image_mem_map hB

theorem within_empty : within ∅ = univ := by
  simp [within]

/-- The graph does not separate near a coupon. -/
theorem exists_isOpen_coupon (c : Fin Γ.coupons) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) :
    ∃ V, IsOpen V ∧ Γ.coupon c q ∈ V ∧
      ∀ a ∈ V \ Γ.support, ∀ b ∈ V \ Γ.support, JoinedIn Γ.supportᶜ a b := by
  obtain ⟨U, hU, hbU, hs, hi, -⟩ := Γ.isThick_coupon c
  rw [within_empty, inter_univ] at hs hi
  have hqb := square_subset hq
  let J : Type := (top : Bool) × Fin (Γ.legs c top).length
  let leg : J → Fin Γ.arcs × Bool := fun j => (Γ.legs c j.1).get j.2
  obtain ⟨δ, hδ, hJ⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ j : J,
      Γ.arc (leg j).1 (1 / 2, level (leg j).2 + t, 0) =
        Γ.coupon c (joint (Γ.legs c j.1).length j.2 (leg j).2 j.1 (1 / 2) t 0) ∧
      joint (Γ.legs c j.1).length j.2 (leg j).2 j.1 (1 / 2) t 0 ∈ U := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : J,
        Γ.arc (leg j).1 (1 / 2, level (leg j).2 + t, 0) =
          Γ.coupon c (joint (Γ.legs c j.1).length j.2 (leg j).2 j.1 (1 / 2) t 0) ∧
        joint (Γ.legs c j.1).length j.2 (leg j).2 j.1 (1 / 2) t 0 ∈ U := by
      refine eventually_all.2 fun j => ?_
      obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c j.1 j.2
      refine Eventually.and ?_ ?_
      · exact Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht => H _ (by norm_num) 0 (by norm_num) t
          (by simpa [Real.dist_eq] using ht)⟩
      · have hc : Continuous fun t : ℝ =>
            joint (Γ.legs c j.1).length j.2 (leg j).2 j.1 (1 / 2) t 0 := by
          unfold joint
          split_ifs <;> fun_prop
        exact hc.continuousAt.eventually_mem
          (hU.mem_nhds (hbU (joint_mem j.2 _ _ (by norm_num) (by norm_num))))
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨δ, hδ, fun t ht => H (by simpa [Real.dist_eq] using ht)⟩
  let far : Fin Γ.arcs → Set ℝ := fun r =>
    Icc 0 1 ∩ ⋂ j : J, ⋂ _ : (leg j).1 = r, {τ | δ ≤ |τ - level (leg j).2|}
  have hfar : ∀ r, ({1 / 2} : Set ℝ) ×ˢ far r ×ˢ ({0} : Set ℝ) ⊆
      ({1 / 2} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := fun r =>
    prod_mono_right (prod_mono_left inter_subset_left)
  set T : Set W.W := (⋃ c' : {c' // c' ≠ c}, Γ.coupon c' '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) ∪
    ⋃ r, Γ.arc r '' ({1 / 2} ×ˢ far r ×ˢ {0}) with hT
  have hTc : IsClosed T := by
    refine (isClosed_iUnion_of_finite fun c' : {c' // c' ≠ c} =>
      (Γ.isCompact_image (.inr c'.1) isCompact_square square_subset).isClosed).union
      (isClosed_iUnion_of_finite fun r => (Γ.isCompact_image (.inl r) (isCompact_singleton.prod
        (IsCompact.prod (isCompact_Icc.inter_right (isClosed_iInter fun j => isClosed_iInter
          fun _ => isClosed_le continuous_const (by fun_prop))) isCompact_singleton))
          ((hfar r).trans line_subset)).isClosed)
  have hqT : Γ.coupon c q ∉ T := by
    rintro (h | h)
    · obtain ⟨c', p, hp, hpq⟩ := mem_iUnion.1 h
      exact (Γ.coupon_disjoint c' c c'.2).ne_of_mem (mem_image_of_mem _ (square_subset hp))
        (mem_image_of_mem _ hqb) hpq
    · obtain ⟨r, p, hp, hpq⟩ := mem_iUnion.1 h
      obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c p (line_subset (hfar r hp)) _ hqb hpq
      obtain ⟨i, hi'⟩ := List.get_of_mem hm
      have h : δ ≤ |p.2.1 - level ((Γ.legs c top).get i).2| :=
        mem_iInter₂.1 hp.2.1.2 (⟨top, i⟩ : J) (congrArg Prod.fst hi')
      rw [hi', he, sub_self, abs_zero] at h
      exact h.not_gt hδ
  have hN : IsOpen (U ∩ Γ.coupon c ⁻¹' Tᶜ) :=
    hs.continuousOn.isOpen_inter_preimage hU hTc.isOpen_compl
  refine Γ.exists_isOpen_of_flat (.inr c) hqb hq.2.2 (hN.mem_nhds ⟨hbU hqb, hqT⟩)
    (hs.continuousOn.mono inter_subset_left)
    (fun B hB => image_mem_nhds (Γ.isThick_coupon c) hqb (by simp) hB) ?_
  rintro p ⟨hpU, hpT⟩ (h | h)
  · obtain ⟨c', p', hp', hpp⟩ := mem_iUnion.1 h
    by_cases hc : c' = c
    · subst hc
      exact hi (hbU (square_subset hp')) hpU hpp ▸ hp'.2.2
    · exact absurd (.inl (mem_iUnion.2 ⟨⟨c', hc⟩, p', hp', hpp⟩)) hpT
  · obtain ⟨r, ⟨s, τ, z⟩, ⟨rfl : s = 1 / 2, hτ, rfl : z = 0⟩, hpp⟩ := mem_iUnion.1 h
    by_cases hf : τ ∈ far r
    · exact absurd (.inr (mem_iUnion.2 ⟨r, (1 / 2, τ, 0), ⟨rfl, hf, rfl⟩, hpp⟩)) hpT
    have : ∃ j : J, (leg j).1 = r ∧ |τ - level (leg j).2| < δ := by
      by_contra! H
      exact hf ⟨hτ, mem_iInter₂.2 H⟩
    obtain ⟨j, rfl, hj⟩ := this
    obtain ⟨h₁, h₂⟩ := hJ _ hj j
    rw [add_sub_cancel] at h₁
    rw [← hi h₂ hpU (h₁.symm.trans hpp)]
    unfold joint
    split_ifs <;> rfl

/-- The graph does not separate near an arc between its ends. -/
theorem exists_isOpen_arc (r : Fin Γ.arcs) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ V, IsOpen V ∧ Γ.arc r (1 / 2, t, 0) ∈ V ∧
      ∀ a ∈ V \ Γ.support, ∀ b ∈ V \ Γ.support, JoinedIn Γ.supportᶜ a b := by
  have hI := Γ.isThick_arc r
  set F : Set Bool := {e | ∀ c top, (r, e) ∉ Γ.legs c top}
  obtain ⟨U, hU, hbU, hs, hi, -⟩ := id hI
  have hqb : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := line_subset ⟨rfl, Ioo_subset_Icc_self ht, rfl⟩
  have hlev : ∀ e, t ≠ level e := by
    rintro (_ | _) h
    · exact ht.1.ne' h
    · exact ht.2.ne h
  have hw : box ⊆ U ∩ within F := fun p hp => ⟨hbU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩
  set O : Set (ℝ × ℝ × ℝ) := U ∩ {p | p.2.1 ∈ Ioo (0 : ℝ) 1}
  have hO : IsOpen O := hU.inter (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
  have hOw : O ⊆ U ∩ within F := fun p hp => ⟨hp.1, fun _ => hp.2.1.le, fun _ => hp.2.2.le⟩
  set T : Set W.W := (⋃ c, Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) ∪
    ⋃ r' : {r' // r' ≠ r}, Γ.arc r' '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) with hT
  have hTc : IsClosed T := (isClosed_iUnion_of_finite fun c =>
      (Γ.isCompact_image (.inr c) isCompact_square square_subset).isClosed).union
    (isClosed_iUnion_of_finite fun r' : {r' // r' ≠ r} =>
      (Γ.isCompact_image (.inl r'.1) isCompact_line line_subset).isClosed)
  have hqT : Γ.arc r (1 / 2, t, 0) ∉ T := by
    rintro (h | h)
    · obtain ⟨c, p, hp, hpq⟩ := mem_iUnion.1 h
      obtain ⟨e, top, -, he⟩ := Γ.arc_coupon r c _ hqb p (square_subset hp) hpq.symm
      exact hlev e he
    · obtain ⟨r', p, hp, hpq⟩ := mem_iUnion.1 h
      exact (Γ.arc_disjoint r' r r'.2).ne_of_mem (mem_image_of_mem _ (line_subset hp))
        (mem_image_of_mem _ hqb) hpq
  have hN : IsOpen (O ∩ Γ.arc r ⁻¹' Tᶜ) :=
    (hs.continuousOn.mono hOw).isOpen_inter_preimage hO hTc.isOpen_compl
  refine Γ.exists_isOpen_of_flat (.inl r) hqb rfl (hN.mem_nhds ⟨⟨hbU hqb, ht⟩, hqT⟩)
    ((hs.continuousOn.mono hOw).mono inter_subset_left)
    (fun B hB => image_mem_nhds hI hqb (fun e _ => hlev e) hB) ?_
  rintro p ⟨hpO, hpT⟩ (h | h)
  · exact absurd (.inl h) hpT
  · obtain ⟨r', p', hp', hpp⟩ := mem_iUnion.1 h
    by_cases hr : r' = r
    · subst hr
      exact hi (hw (line_subset hp')) (hOw hpO) hpp ▸ hp'.2.2
    · exact absurd (.inr (mem_iUnion.2 ⟨⟨r', hr⟩, p', hp', hpp⟩)) hpT

/-- A free end of an arc is on the boundary. -/
theorem end_mem_boundary {r : Fin Γ.arcs} {e : Bool} (h : ∀ c top, (r, e) ∉ Γ.legs c top)
    {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ.arc r (s, level e, z) ∈ (𝓡∂ (2 + 1)).boundary W.W := by
  obtain ⟨U, -, hbU, -, -, H⟩ := Γ.isThick_arc r
  have hp : ((s, level e, z) : ℝ × ℝ × ℝ) ∈ box := ⟨hs, level_mem e, hz⟩
  exact (H _ ⟨hbU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).2.1.2 ⟨e, h, rfl⟩

/-- The graph does not separate near its interior points. -/
theorem exists_isOpen_joinedIn {w : W.W} (hw : w ∈ Γ.support)
    (hi : w ∈ (𝓡∂ (2 + 1)).interior W.W) :
    ∃ V, IsOpen V ∧ w ∈ V ∧ ∀ a ∈ V \ Γ.support, ∀ b ∈ V \ Γ.support, JoinedIn Γ.supportᶜ a b := by
  rcases hw with h | h
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
    exact Γ.exists_isOpen_coupon c hq
  obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 h
  by_cases hl : ∃ e, t = level e
  · obtain ⟨e, rfl⟩ := hl
    by_cases hf : ∀ c top, (r, e) ∉ Γ.legs c top
    · rw [← ModelWithCorners.compl_boundary] at hi
      exact absurd (Γ.end_mem_boundary hf (by norm_num) (by norm_num)) hi
    push Not at hf
    obtain ⟨c, top, hm⟩ := hf
    obtain ⟨i, hi'⟩ := List.get_of_mem hm
    have hl := Γ.arc_level c top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
    rw [hi'] at hl
    rw [hl]
    have hj := joint_mem i e top (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
    refine Γ.exists_isOpen_coupon c ⟨hj.1, hj.2.1, ?_⟩
    unfold joint
    split_ifs <;> rfl
  · push Not at hl
    exact Γ.exists_isOpen_arc r ⟨lt_of_le_of_ne ht.1 (hl false).symm, lt_of_le_of_ne ht.2 (hl true)⟩

/-- A ribbon graph has no interior points. -/
theorem dense_compl_support : Dense Γ.supportᶜ := by
  intro w
  by_cases hw : w ∉ Γ.support
  · exact subset_closure hw
  obtain ⟨e, q, hq, hq0, rfl⟩ : ∃ e, ∃ q ∈ box, q.2.2 = 0 ∧ Γ.thick e q = w := by
    rcases not_not.1 hw with h | h
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
      exact ⟨.inr c, q, square_subset hq, hq.2.2, rfl⟩
    · obtain ⟨r, q, hq, rfl⟩ := mem_iUnion.1 h
      exact ⟨.inl r, q, line_subset hq, hq.2.2, rfl⟩
  have hb : ∀ z ∈ Ioc (0 : ℝ) 1, ((q.1, q.2.1, z) : ℝ × ℝ × ℝ) ∈ box :=
    fun z hz => ⟨hq.1, hq.2.1, by linarith [hz.1], hz.2⟩
  have ht : Tendsto (fun z : ℝ => ((q.1, q.2.1, z) : ℝ × ℝ × ℝ)) (𝓝[>] 0) (𝓝[box] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun z : ℝ => ((q.1, q.2.1, z) : ℝ × ℝ × ℝ) := by fun_prop
      have h' := h.tendsto 0
      rw [show ((q.1, q.2.1, (0 : ℝ)) : ℝ × ℝ × ℝ) = q by rw [← hq0]] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · exact mem_of_superset (Ioc_mem_nhdsGT one_pos) hb
  refine mem_closure_of_tendsto ((Γ.continuousOn_thick e q hq).tendsto.comp ht)
    (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun z hz => ?_)
  exact Γ.thick_notMem e (hb z hz) hz.1.ne'

/-- **The complement of a ribbon graph** in a component of the manifold is path connected. -/
theorem joinedIn_compl {a b : W.W} (ha : a ∉ Γ.support) (hb : b ∉ Γ.support)
    (hab : b ∈ connectedComponent a) : JoinedIn Γ.supportᶜ a b := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (2 + 1)) W.W
  have hcomp : ∀ {S : Set W.W} {c d : W.W}, JoinedIn S c d → d ∈ connectedComponent c := fun h =>
    pathComponent_subset_component _ h.joined
  have hint : ∀ a ∉ Γ.support, ∃ a' ∈ (𝓡∂ (2 + 1)).interior W.W, JoinedIn Γ.supportᶜ a a' := by
    intro a ha
    obtain ⟨V, ⟨hV, hVp⟩, hVS⟩ :=
      (path_connected_basis a).mem_iff.1 (Γ.isClosed_support.isOpen_compl.mem_nhds ha)
    obtain ⟨a', ha', haV⟩ := mem_closure_iff_nhds.1
      ((ModelWithCorners.dense_interior (𝓡∂ (2 + 1)) (M := W.W)) a) V hV
    exact ⟨a', haV, (hVp.joinedIn a (mem_of_mem_nhds hV) a' ha').mono hVS⟩
  obtain ⟨a', hai, haa⟩ := hint a ha
  obtain ⟨b', hbi, hbb⟩ := hint b hb
  refine haa.trans (JoinedIn.trans ?_ hbb.symm)
  have hO : IsPreconnected (connectedComponent a ∩ (𝓡∂ (2 + 1)).interior W.W) := by
    refine isPreconnected_of_forall_pair fun c hc d hd => ?_
    have hcd : d ∈ connectedComponent c := connectedComponent_eq hc.1 ▸ hd.1
    obtain ⟨γ, hγ⟩ := joinedIn_interior hc.2 hd.2 hcd
    refine ⟨range γ, ?_, ⟨0, γ.source⟩, ⟨1, γ.target⟩, isPreconnected_range γ.continuous⟩
    rintro _ ⟨t, rfl⟩
    refine ⟨?_, hγ t⟩
    rw [connectedComponent_eq hc.1]
    exact (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ ⟨t, rfl⟩
  refine joinedIn_compl_of_local Γ.isClosed_support hO
    (by rw [Γ.dense_compl_support.closure_eq]; exact subset_univ _)
    (fun w hw => Γ.exists_isOpen_joinedIn hw.2 hw.1.2)
    ⟨⟨hcomp haa, hai⟩, haa.target_mem⟩ ⟨⟨?_, hbi⟩, hbb.target_mem⟩
  rw [connectedComponent_eq hab]
  exact hcomp hbb

/-- The base points of the boundary are off the graph. -/
theorem boundaryPoint_notMem {p : W.W} (hp : p ∈ boundaryPoints W) : p ∉ Γ.support := by
  have hb : p ∈ (𝓡∂ (2 + 1)).boundary W.W := by
    rw [← W.range_union]
    exact hp.imp (fun ⟨m, _, h⟩ => ⟨m, h⟩) fun ⟨m, _, h⟩ => ⟨m, h⟩
  rintro (h | h)
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
    obtain ⟨U, -, hbU, -, -, H⟩ := Γ.isThick_coupon c
    obtain ⟨e, he, -⟩ := (H q ⟨hbU (square_subset hq), by simp [within]⟩).2.1.1 hb
    exact he
  · obtain ⟨r, ⟨s, t, z⟩, hq, rfl⟩ := mem_iUnion.1 h
    obtain ⟨U, -, hbU, -, -, H⟩ := Γ.isThick_arc r
    have hq' := line_subset hq
    obtain ⟨e, he, hl⟩ := (H _ ⟨hbU hq', fun _ => hq'.2.1.1, fun _ => hq'.2.1.2⟩).2.1.1 hb
    obtain ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩ := hq
    obtain rfl : t = level e := hl
    exact Γ.end_notMem r e he hp

end RibbonGraph

/-- A component of a cobordism that meets the boundary contains a base point of the boundary. -/
theorem exists_boundaryPoint {W : HQFT.Cobordism.{0} 2} {w : W.W}
    (h : ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W)) :
    ∃ p ∈ boundaryPoints W, p ∈ connectedComponent w := by
  obtain ⟨y, hy, hyb⟩ := not_disjoint_iff.1 h
  rw [← W.range_union] at hyb
  rw [connectedComponent_eq hy]
  rcases hyb with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨p, ⟨hp, hpm⟩, -⟩ := W.base₀.existsUnique_basepoint m
    exact ⟨_, .inl ⟨p, hp, rfl⟩, W.isClosedEmbedding₀.continuous.image_connectedComponent_subset m
      ⟨p, hpm, rfl⟩⟩
  · obtain ⟨p, ⟨hp, hpm⟩, -⟩ := W.base₁.existsUnique_basepoint m
    exact ⟨_, .inr ⟨p, hp, rfl⟩, W.isClosedEmbedding₁.continuous.image_connectedComponent_subset m
      ⟨p, hpm, rfl⟩⟩

/-- **Every stratum has a track.** -/
theorem GGraph.exists_track {X : Type*} [TopologicalSpace X] {x : X} (P : GGraph X x)
    (e : P.graph.Stratum) : ∃ p : P.Point, Nonempty (P.Track p e) := by
  obtain ⟨w, hw, hwe⟩ : ∃ w ∈ P.graph.support,
      w ∈ connectedComponent (P.graph.copy e : P.space.W) := by
    have hc := RibbonGraph.convex_box.isPreconnected.image _ (P.graph.continuousOn_thick e)
    have h₁ : ((1 / 2, 1 / 2, 1) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
    have h₀ : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
    refine ⟨P.graph.thick e (1 / 2, 1 / 2, 0), ?_,
      hc.subset_connectedComponent (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₀)⟩
    cases e with
    | inl r => exact .inr (mem_iUnion.2 ⟨r, (1 / 2, 1 / 2, 0), ⟨rfl, by norm_num, rfl⟩, rfl⟩)
    | inr c => exact .inl (mem_iUnion.2 ⟨c, (1 / 2, 1 / 2, 0),
        ⟨by norm_num, by norm_num, rfl⟩, rfl⟩)
  obtain ⟨p, hpS, hp, hpe⟩ : ∃ p ∉ P.graph.support, p ∈ boundaryPoints P.space ∪ P.points ∧
      p ∈ connectedComponent (P.graph.copy e : P.space.W) := by
    rw [connectedComponent_eq hwe]
    by_cases hd : Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.space.W)
    · obtain ⟨p, ⟨hp, hpw⟩, -⟩ := P.existsUnique_point w hw hd
      exact ⟨p, (P.point_mem p hp).1, .inr hp, hpw⟩
    · obtain ⟨p, hp, hpw⟩ := exists_boundaryPoint hd
      exact ⟨p, P.graph.boundaryPoint_notMem hp, .inl hp, hpw⟩
  have hj := (P.graph.joinedIn_compl (P.graph.copy e).2 hpS hpe).symm
  exact ⟨⟨⟨p, hpS⟩, hp⟩, ⟨.mk ((joinedIn_iff_joined hpS (P.graph.copy e).2).1 hj).somePath⟩⟩

end FurtherTheory.GraphHQFT
