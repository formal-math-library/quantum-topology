/-
Links in three-manifolds with several one-handles.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.RunsAlong
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Necks

/-!
# Links through several necks

One-handles are attached to a three-manifold at pairs of points of a link, and in each handle the
link is continued through the neck, twice.

## Main definitions

* `FurtherNotions.KnotFloer.IsLinkNecks`: a link in a three-manifold completed by necks.

## Main results

* `FurtherNotions.KnotFloer.IsLinkNecks.comp`, `FurtherNotions.KnotFloer.IsLinkNecks.exists_split`: handles
  one after another and all at once.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [TopologicalSpace N]
  [ChartedSpace V3 N] {ι : Type*}

/-- The first axis of a ball, in its own direction or against it. -/
noncomputable def axis (k : Bool) (s : ℝ) : V3 := EuclideanSpace.single 0 (bif k then s else -s)

theorem axis_zero (k : Bool) : axis k 0 = 0 := by cases k <;> simp [axis]

theorem contMDiff_axis (k : Bool) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (axis k) := by
  refine ContDiff.contMDiff (contDiff_euclidean.2 fun c => ?_)
  by_cases hc : c = 0 <;> cases k <;> simp [axis, hc] <;> fun_prop

theorem eventually_axis_mem_ball (k : Bool) : ∀ᶠ s in 𝓝 (0 : ℝ), axis k s ∈ ball (0 : V3) 1 :=
  (contMDiff_axis k).continuous.continuousAt.preimage_mem_nhds
    (by rw [axis_zero]; exact ball_mem_nhds 0 one_pos)

/-- The link `L'` in the manifold `N`, which is `M` completed by necks between pairs of balls, is
the link `L` in `M`, continued through the necks: in the balls `L` is the first axis, in its
direction in the first ball of each pair and against it in the second. -/
structure IsLinkNecks (i : N → M) (G : ι → ℝ × S2 → N) (b : ι → Bool → V3 → M) {l l' : ℕ}
    (L : Knot.Link (𝓡 3) M l) (L' : Knot.Link (𝓡 3) N l') : Prop extends IsNecks i G b where
  ball_mem_link : ∀ j k, ∀ y ∈ ball (0 : V3) 1, b j k y ∈ L.carrier ↔ y 1 = 0 ∧ y 2 = 0
  runsAlong_ball : ∀ j k, L.RunsAlong (fun s => b j k (axis k s)) 0
  carrier_eq : L'.carrier = closure (i ⁻¹' L.carrier \ middles G)
  runsAlong : ∀ c s, L' c s ∉ middles G → L.RunsAlong (i ∘ L' c) s

namespace IsLinkNecks

variable {i : N → M} {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M} {l l' : ℕ}
  {L : Knot.Link (𝓡 3) M l} {L' : Knot.Link (𝓡 3) N l'}

/-- Off the middle spheres the new link is the old one. -/
theorem mem_carrier_iff (h : IsLinkNecks i G b L L') {y : N} (hy : y ∉ middles G) :
    y ∈ L'.carrier ↔ i y ∈ L.carrier := by
  refine ⟨fun h' => ?_, fun h' => h.carrier_eq ▸ subset_closure ⟨h', hy⟩⟩
  obtain ⟨c, s, rfl⟩ := mem_iUnion.1 h'
  obtain ⟨a, φ, -, hφ⟩ := h.runsAlong c s hy
  exact mem_iUnion.2 ⟨a, _, hφ.self_of_nhds.symm⟩

/-- Smaller balls do as well. -/
theorem scale (h : IsLinkNecks i G b L L') {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {b' : ι → Bool → V3 → M}
    (hb' : ∀ j k, ∀ y ∈ ball (0 : V3) 1, b' j k y = b j k (r • y)) :
    IsLinkNecks i (fun j q => G j (r * q.1, q.2)) b' L L' := by
  have hr0 := hr.1
  refine ⟨h.toIsNecks.scale hr hb', fun j k y hy => ?_, fun j k => ?_, ?_, ?_⟩
  · rw [hb' j k y hy, h.ball_mem_link]
    · simp [hr0.ne']
    · rw [mem_ball_zero_iff] at hy ⊢
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg y, hr.2]
  · refine (Knot.Link.RunsAlong.comp_of_deriv_pos (σ := fun s => r * s) (s := 0)
      (by rw [mul_zero]; exact h.runsAlong_ball j k) (by simpa)).congr ?_
    filter_upwards [eventually_axis_mem_ball k] with s hs
    rw [hb' j k _ hs]
    refine congrArg (b j k) (PiLp.ext fun m => ?_)
    cases k <;> simp [axis]
  · rw [IsNecks.middles_scale]
    exact h.carrier_eq
  · rw [IsNecks.middles_scale]
    exact h.runsAlong

omit [TopologicalSpace N] [ChartedSpace V3 N] in
/-- The middle spheres of necks in another order. -/
theorem middles_reindex {ι' : Type*} (e : ι' ≃ ι) : (middles fun j => G (e j)) = middles G :=
  e.surjective.iUnion_comp fun j => G j '' ({0} ×ˢ univ)

/-- The necks in another order. -/
theorem reindex (h : IsLinkNecks i G b L L') {ι' : Type*} (e : ι' ≃ ι) :
    IsLinkNecks i (fun j => G (e j)) (fun j => b (e j)) L L' := by
  have hm := middles_reindex (G := G) e
  refine
    { isLocalDiffeomorphAt_neck := fun j => h.isLocalDiffeomorphAt_neck _
      eq_of_neck_eq := fun j j' q q' hq hq' e' =>
        (h.eq_of_neck_eq _ _ q q' hq hq' e').imp_left fun h => e.injective h
      isLocalDiffeomorphAt_ball := fun j => h.isLocalDiffeomorphAt_ball _
      eq_of_ball_eq := fun j j' k k' y hy y' hy' e' =>
        (h.eq_of_ball_eq _ _ k k' y hy y' hy' e').imp_left fun h => e.injective h
      isLocalDiffeomorphAt := hm ▸ h.isLocalDiffeomorphAt
      injOn := hm ▸ h.injOn
      image := ?_
      apply_neck := fun j => h.apply_neck _
      ball_mem_link := fun j => h.ball_mem_link _
      runsAlong_ball := fun j => h.runsAlong_ball _
      carrier_eq := hm ▸ h.carrier_eq
      runsAlong := hm ▸ h.runsAlong }
  rw [hm, h.image]
  exact congrArg compl ((e.prodCongr (Equiv.refl Bool)).surjective.range_comp
    fun p : ι × Bool => b p.1 p.2 0).symm

variable {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace V3 N₁] {ι₁ ι₂ : Type*} {l₁ : ℕ}
  {L₁ : Knot.Link (𝓡 3) N₁ l₁}

/-- Limits are carried back by a local diffeomorphism. -/
private theorem mem_closure_of_apply {f : N → N₁} {x : N}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) {A : Set N₁} {A' : Set N} (hx : f x ∈ closure A)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ A → y ∈ A') : x ∈ closure A' := by
  rw [mem_closure_iff_frequently, ← hf.map_nhds_eq', frequently_map] at hx
  exact mem_closure_iff_frequently.2 (hx.mp h)

/-- In the necks the link is the first axis. -/
theorem neck_mem_carrier_iff (h : IsLinkNecks i G b L L') {j : ι} {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (v : S2) : G j (s, v) ∈ L'.carrier ↔ v.1 1 = 0 ∧ v.1 2 = 0 := by
  have := L'.t2Space
  have hne : ∀ s ∈ Ioo (-1 : ℝ) 1, s ≠ 0 → ∀ v : S2,
      G j (s, v) ∈ L'.carrier ↔ v.1 1 = 0 ∧ v.1 2 = 0 := fun s hs hs0 v => by
    have hb : |s| • (v : V3) ∈ ball (0 : V3) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_abs_eq_norm]
      exact abs_lt.2 hs
    rw [h.mem_carrier_iff fun h' => hs0 ((h.notMem_middles hs).1 h'), h.apply_neck j s hs hs0,
      h.ball_mem_link j _ _ hb]
    simp [hs0]
  rcases ne_or_eq s 0 with hs0 | rfl
  · exact hne s hs hs0 v
  have hG := h.isLocalDiffeomorphAt_neck j (0, v) hs
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [h.carrier_eq, mem_closure_iff_frequently, ← hG.map_nhds_eq', frequently_map] at h1
    have h2 : IsClosed {q : ℝ × S2 | q.2.1 1 = 0 ∧ q.2.1 2 = 0} :=
      (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine h2.closure_subset (mem_closure_iff_frequently.2 ((h1.and_eventually
      (prod_mem_nhds (isOpen_Ioo.mem_nhds hs) univ_mem)).mono fun q hq => ?_))
    exact (hne q.1 hq.2.1 (fun h0 => hq.1.2 ((h.notMem_middles hq.2.1).2 h0)) q.2).1
      ((h.mem_carrier_iff hq.1.2).2 hq.1.1)
  · refine L'.isClosed_carrier.mem_of_tendsto ((hG.contMDiffAt.continuousAt.comp
      (f := fun s => (s, v)) (by fun_prop)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    exact (hne s ⟨by linarith [hs.1], hs.2⟩ hs.1.ne' v).2 h1

/-- The feet of handles moved by a diffeomorphism that carries the link to another. -/
theorem map {M' : Type*} [TopologicalSpace M'] [ChartedSpace V3 M'] {l'' : ℕ}
    {L'' : Knot.Link (𝓡 3) M' l''} (h : IsLinkNecks i G b L L') (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M')
    (hΦ : ∀ c s, L''.RunsAlong (Φ ∘ L c) s) (hΦL : ∀ x, Φ x ∈ L''.carrier ↔ x ∈ L.carrier) :
    IsLinkNecks (Φ ∘ i) G (fun j k => Φ ∘ b j k) L'' L' := by
  refine
    { isLocalDiffeomorphAt_neck := h.isLocalDiffeomorphAt_neck
      eq_of_neck_eq := h.eq_of_neck_eq
      isLocalDiffeomorphAt_ball := fun j k y hy =>
        (h.isLocalDiffeomorphAt_ball j k y hy).comp _ _ (Φ.isLocalDiffeomorph _)
      eq_of_ball_eq := fun j j' k k' y hy y' hy' e =>
        h.eq_of_ball_eq j j' k k' y hy y' hy' (Φ.injective e)
      isLocalDiffeomorphAt := fun x hx =>
        (h.isLocalDiffeomorphAt x hx).comp _ _ (Φ.isLocalDiffeomorph _)
      injOn := Φ.injective.comp_injOn h.injOn
      image := ?_
      apply_neck := fun j s hs hs0 v => congrArg Φ (h.apply_neck j s hs hs0 v)
      ball_mem_link := fun j k y hy => (hΦL _).trans (h.ball_mem_link j k y hy)
      runsAlong_ball := fun j k => (h.runsAlong_ball j k).comp fun c u _ => hΦ c u
      carrier_eq := h.carrier_eq.trans (congrArg (fun A => closure (A \ middles G))
        (ext fun y => (hΦL (i y)).symm))
      runsAlong := fun c s hs => (h.runsAlong c s hs).comp fun c u _ => hΦ c u }
  rw [image_comp, h.image]
  exact (image_compl_eq Φ.bijective).trans (congrArg compl (range_comp _ _).symm)

/-- **Handles on a manifold with handles.** -/
theorem comp [Finite ι₂] [Nonempty N] {i₁ : N₁ → M} {G₁ : ι₁ → ℝ × S2 → N₁}
    {b₁ : ι₁ → Bool → V3 → M} (h₁ : IsLinkNecks i₁ G₁ b₁ L L₁) {i₂ : N → N₁} {G₂ : ι₂ → ℝ × S2 → N}
    {b₂ : ι₂ → Bool → V3 → N₁} (h₂ : IsLinkNecks i₂ G₂ b₂ L₁ L')
    (hd : ∀ j k, ∀ y ∈ ball (0 : V3) 1, ∀ j' (q : ℝ × S2), q.1 ∈ Ioo (-1 : ℝ) 1 →
      b₂ j k y ≠ G₁ j' q) :
    ∃ G : ι₁ ⊕ ι₂ → ℝ × S2 → N,
      IsLinkNecks (i₁ ∘ i₂) G (Sum.elim b₁ fun j k => i₁ ∘ b₂ j k) L L' ∧
        ∀ y ∉ middles G, y ∉ middles G₂ ∧ i₂ y ∉ middles G₁ := by
  have := L'.t2Space
  obtain ⟨k₂, hk, hk'⟩ := h₂.exists_inverse inferInstance
  have h0 : (0 : V3) ∈ ball (0 : V3) 1 := mem_ball_self one_pos
  have hb : ∀ j k, ∀ y ∈ ball (0 : V3) 1, b₂ j k y ∉ middles G₁ := by
    intro j k y hy hm
    obtain ⟨j', ⟨t, w⟩, ⟨rfl, -⟩, e⟩ := mem_iUnion.1 hm
    exact hd j k y hy j' (0, w) (by simp) e.symm
  have h := h₁.toIsNecks.comp h₂.toIsNecks hd hk hk'
  have hm' := IsNecks.notMem_middles_comp hd hk hk'
  refine ⟨_, ⟨h, ?_, ?_, ?_, fun c s hs => ?_⟩, fun y => (hm' y).1⟩
  · rintro (j | j) k y hy
    · exact h₁.ball_mem_link j k y hy
    · exact (h₁.mem_carrier_iff (hb j k y hy)).symm.trans (h₂.ball_mem_link j k y hy)
  · rintro (j | j) k
    · exact h₁.runsAlong_ball j k
    · refine (h₂.runsAlong_ball j k).comp fun c u e => h₁.runsAlong c u ?_
      rw [e, axis_zero]
      exact hb j k 0 h0
  · rw [h₂.carrier_eq]
    refine subset_antisymm (closure_minimal (fun y hy => ?_) isClosed_closure)
      (closure_mono fun y hy => ?_)
    · by_cases hy' : i₂ y ∈ middles G₁
      · refine mem_closure_of_apply (h₂.isLocalDiffeomorphAt y hy.2) (h₁.carrier_eq ▸ hy.1) ?_
        filter_upwards [h₂.isClosed_middles.isOpen_compl.mem_nhds hy.2] with z hz hz'
        exact ⟨hz'.1, (hm' z).2 ⟨hz, hz'.2⟩⟩
      · exact subset_closure ⟨(h₁.mem_carrier_iff hy').1 hy.1, (hm' y).2 ⟨hy.2, hy'⟩⟩
    · obtain ⟨hy₁, hy₂⟩ := (hm' y).1 hy.2
      exact ⟨(h₁.mem_carrier_iff hy₂).2 hy.1, hy₁⟩
  · obtain ⟨hs₁, hs₂⟩ := (hm' _).1 hs
    exact (h₂.runsAlong c s hs₁).comp fun c' u e => h₁.runsAlong c' u (e ▸ hs₂)

/-- **The other handles.** If a link is continued through necks, and another one through some of
these necks, then the first is the second one, continued through the other necks. -/
theorem exists_split [Finite ι₁] [Finite ι₂] [Nonempty N₁] {G : ι₁ ⊕ ι₂ → ℝ × S2 → N}
    {b : ι₁ ⊕ ι₂ → Bool → V3 → M} (h : IsLinkNecks i G b L L') {i₁ : N₁ → M} {G₁ : ι₁ → ℝ × S2 → N₁}
    (h₁ : IsLinkNecks i₁ G₁ (fun j => b (.inl j)) L L₁) :
    ∃ (i₂ : N → N₁) (b₂ : ι₂ → Bool → V3 → N₁),
      IsLinkNecks i₂ (fun j => G (.inr j)) b₂ L₁ L' ∧
        (∀ y ∉ middles G, i₂ y ∉ middles G₁ ∧ i₁ (i₂ y) = i y) ∧
          ∀ j k, ∀ y ∈ ball (0 : V3) 1, b₂ j k y ∉ middles G₁ ∧ i₁ (b₂ j k y) = b (.inr j) k y := by
  have := L'.t2Space
  have := L₁.t2Space
  obtain ⟨k₁, hk, hk'⟩ := h₁.exists_inverse inferInstance
  obtain ⟨i₂, h₂, ho, hn⟩ := h.toIsNecks.exists_split h₁.toIsNecks hk hk'
  have h0 : (0 : V3) ∈ ball (0 : V3) 1 := mem_ball_self one_pos
  have hb : ∀ j k, ∀ y ∈ ball (0 : V3) 1,
      b (.inr j) k y ∉ centres fun j => b (.inl j : ι₁ ⊕ ι₂) := by
    rintro j k y hy ⟨p, hp⟩
    exact Sum.inl_ne_inr (h.eq_of_ball_eq _ _ _ _ 0 h0 y hy hp).1
  have hi : ∀ y ∉ middles G, i₂ y ∉ middles G₁ ∧ i₁ (i₂ y) = i y := fun y hy => by
    rw [ho y hy]
    refine (hk _ fun ⟨p, hp⟩ => ?_).2
    exact (h.image ▸ mem_image_of_mem i hy : i y ∈ (centres b)ᶜ) ⟨(.inl p.1, p.2), hp⟩
  have hm : ∀ y ∈ middles fun j => G (.inr j : ι₁ ⊕ ι₂), y ∈ middles G := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨_, hj⟩
  have hmem : ∀ y ∉ middles G, i₂ y ∈ L₁.carrier ↔ i y ∈ L.carrier := fun y hy =>
    (h₁.mem_carrier_iff (hi y hy).1).trans (by rw [(hi y hy).2])
  have hL' : ∀ y ∈ L'.carrier, y ∉ (middles fun j => G (.inr j : ι₁ ⊕ ι₂)) → i₂ y ∈ L₁.carrier := by
    intro y hy hy'
    rw [h.carrier_eq, mem_closure_iff_frequently] at hy
    exact L₁.isClosed_carrier.mem_of_frequently_of_tendsto
      (hy.mono fun z hz => (hmem z hz.2).2 hz.1)
      (h₂.isLocalDiffeomorphAt y hy').contMDiffAt.continuousAt
  have hreg : ∀ c t, L' c t ∉ (middles fun j => G (.inr j : ι₁ ⊕ ι₂)) →
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (i₂ ∘ L' c) t ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (i₂ ∘ L' c) t ≠ 0 := by
    intro c t ht
    have hd := h₂.isLocalDiffeomorphAt _ ht
    exact ⟨hd.contMDiffAt.comp t (L'.contMDiff c t), Knot.Link.mfderiv_comp_ne_zero hd
      ((L'.contMDiff c).mdifferentiableAt (by simp)) (L'.mfderiv_ne_zero c t)⟩
  have hev : ∀ c t, L' c t ∉ (middles fun j => G (.inr j : ι₁ ⊕ ι₂)) →
      ∀ᶠ u in 𝓝 t, L' c u ∉ (middles fun j => G (.inr j : ι₁ ⊕ ι₂)) := fun c t ht =>
    (L'.contMDiff c).continuous.continuousAt.preimage_mem_nhds
      (h₂.isClosed_middles.isOpen_compl.mem_nhds ht)
  have hrun : ∀ c t, L' c t ∉ middles G → L₁.RunsAlong (i₂ ∘ L' c) t := by
    intro c t ht
    have ht' := fun h' => ht (hm _ h')
    refine Knot.Link.RunsAlong.of_comp (i := i₁) ((h.runsAlong c t ht).congr ?_) (hreg c t ht').1 ?_
      fun c' u e => h₁.runsAlong c' u (e ▸ (hi _ ht).1)
    · filter_upwards [(L'.contMDiff c).continuous.continuousAt.preimage_mem_nhds
        (h.isClosed_middles.isOpen_compl.mem_nhds ht)] with u hu
      exact (hi _ hu).2
    · filter_upwards [hev c t ht'] with u hu
      exact hL' _ (mem_iUnion.2 ⟨c, u, rfl⟩) hu
  refine ⟨i₂, _, ⟨h₂, fun j k y hy => ?_, fun j k => ?_, ?_, fun c s hs => ?_⟩, hi,
    fun j k y hy => (hk _ (hb j k y hy)).2⟩
  · rw [comp_apply, h₁.mem_carrier_iff (hk _ (hb j k y hy)).2.1, (hk _ (hb j k y hy)).2.2]
    exact h.ball_mem_link _ k y hy
  · have hb0 := hk _ (hb j k 0 h0)
    have hbd := (h.isLocalDiffeomorphAt_ball (.inr j) k 0 h0).contMDiffAt
    have hball := eventually_axis_mem_ball k
    refine Knot.Link.RunsAlong.of_comp (i := i₁) ((h.runsAlong_ball (.inr j) k).congr ?_) ?_ ?_
      fun c' u e => h₁.runsAlong c' u ?_
    · filter_upwards [hball] with s hs
      exact (hk _ (hb j k _ hs)).2.2
    · refine ContMDiffAt.comp (g := k₁ ∘ b (.inr j) k) 0 ?_ (contMDiff_axis k).contMDiffAt
      rw [axis_zero]
      exact hb0.1.contMDiffAt.comp 0 hbd
    · filter_upwards [hball] with s hs
      rw [comp_apply, h₁.mem_carrier_iff (hk _ (hb j k _ hs)).2.1, (hk _ (hb j k _ hs)).2.2,
        h.ball_mem_link _ k _ hs]
      simp [axis]
    · rw [e, comp_apply, axis_zero]
      exact hb0.2.1
  · rw [h.carrier_eq]
    refine subset_antisymm
      (closure_mono fun y hy => ⟨(hmem y hy.2).2 hy.1, fun h' => hy.2 (hm y h')⟩)
      (closure_minimal (fun y hy => ?_) isClosed_closure)
    by_cases hy' : y ∈ middles G
    · refine mem_closure_of_apply (h₂.isLocalDiffeomorphAt y hy.2) (h₁.carrier_eq ▸ hy.1) ?_
      filter_upwards [h₂.isClosed_middles.isOpen_compl.mem_nhds hy.2] with z hz hz'
      have hzm : z ∉ middles G := fun h' => by
        obtain ⟨j | j, ⟨t, w⟩, ⟨rfl, -⟩, rfl⟩ := mem_iUnion.1 h'
        · exact hz'.2 (hn j (0, w) (by simp) ▸ IsNecks.mem_middles)
        · exact hz IsNecks.mem_middles
      exact ⟨(hmem z hzm).1 ((h₁.mem_carrier_iff hz'.2).2 hz'.1), hzm⟩
    · exact subset_closure ⟨(hmem y hy').1 hy.1, hy'⟩
  · obtain ⟨p, hp, hps, hpL⟩ := L'.exists_smoothParameter c s
    obtain ⟨ε, hε, hJ⟩ := eventually_nhds_iff_ball.1 (hev c s hs)
    have hs' : L' c s ∈ closure (i ⁻¹' L.carrier \ middles G) :=
      h.carrier_eq ▸ mem_iUnion.2 ⟨c, s, rfl⟩
    have hpc := hp.continuousAt.preimage_mem_nhds (t := ball s ε)
      (by rw [hps.self_of_nhds]; exact ball_mem_nhds s hε)
    obtain ⟨x, ⟨hxL, hxm⟩, hx₁, hx₂⟩ :=
      ((mem_closure_iff_frequently.1 hs').and_eventually (hpL.and hpc)).exists
    have hx := hx₁ ((h.mem_carrier_iff hxm).2 hxL)
    exact Knot.Link.RunsAlong.of_isPreconnected isOpen_ball (convex_ball s ε).isPreconnected
      (fun t ht => (hreg c t (hJ t ht)).1.contMDiffWithinAt) (fun t ht => (hreg c t (hJ t ht)).2)
      (fun t ht => hL' _ (mem_iUnion.2 ⟨c, t, rfl⟩) (hJ t ht)) hx₂ (mem_ball_self hε)
      (hrun c _ (hx.symm ▸ hxm))

end IsLinkNecks

end FurtherNotions.KnotFloer
