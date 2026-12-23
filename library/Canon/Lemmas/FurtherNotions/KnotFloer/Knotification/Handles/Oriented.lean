/-
Oriented three-manifolds and links completed by necks.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.CarriesPair
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.LinkNecks
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.NeckSphere

/-!
# Links through necks of oriented three-manifolds

An oriented three-manifold with a link is completed by necks, with orientations.

## Main definitions

* `FurtherNotions.KnotFloer.IsOrientedNecks`: links through necks, with orientations.

## Main results

* `FurtherNotions.KnotFloer.IsOrientedNecks.exists_comp`,
  `FurtherNotions.KnotFloer.IsOrientedNecks.exists_split`: handles one after another and all at once.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

variable {M N₁ N : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N₁] [ChartedSpace V3 N₁] [IsManifold (𝓡 3) ∞ N₁]
  [TopologicalSpace N] [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N] {l l₁ l' : ℕ} {ι ι₁ ι₂ : Type*}

/-- The link `L'` in the oriented three-manifold `N` is the link `L` in the oriented three-manifold
`M`, continued through necks, with orientations. -/
structure IsOrientedNecks (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M l)
    (o' : Manifold.Orientation (𝓡 3) N) (L' : Knot.Link (𝓡 3) N l') (i : N → M)
    (G : ι → ℝ × S2 → N) (b : ι → Bool → V3 → M) : Prop extends IsLinkNecks i G b L L' where
  preservesAt : ∀ x ∉ middles G, o'.PreservesAt o i x
  preservesAt_ball : ∀ j k, ∀ y ∈ ball (0 : V3) 1,
    (Manifold.Orientation.euclidean 3).PreservesAt (bif k then -o else o) (b j k) y

/-- Scaling keeps the unit ball. -/
theorem smul_mem_ball {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {y : V3} (hy : y ∈ ball (0 : V3) 1) :
    r • y ∈ ball (0 : V3) 1 := by
  rw [mem_ball_zero_iff] at hy ⊢
  rw [norm_smul, Real.norm_of_nonneg hr.1.le]
  nlinarith [norm_nonneg y, hr.1, hr.2]

namespace IsOrientedNecks

variable {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M l}
  {o₁ : Manifold.Orientation (𝓡 3) N₁} {L₁ : Knot.Link (𝓡 3) N₁ l₁}
  {o' : Manifold.Orientation (𝓡 3) N} {L' : Knot.Link (𝓡 3) N l'}

/-- Smaller balls do as well. -/
theorem scale {i : N → M} {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M}
    (h : IsOrientedNecks o L o' L' i G b) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {b' : ι → Bool → V3 → M}
    (hb' : ∀ j k, ∀ y ∈ ball (0 : V3) 1, b' j k y = b j k (r • y)) :
    IsOrientedNecks o L o' L' i (fun j q => G j (r * q.1, q.2)) b' := by
  refine ⟨h.toIsLinkNecks.scale hr hb', fun x hx => h.preservesAt x ?_, fun j k y hy => ?_⟩
  · rwa [IsNecks.middles_scale] at hx
  · refine ((h.preservesAt_ball j k _ (smul_mem_ball hr hy)).comp (preserves_smul hr.1 y)
      ((h.isLocalDiffeomorphAt_ball j k _ (smul_mem_ball hr hy)).mdifferentiableAt (by simp))
      (differentiableAt_fun_id.fun_const_smul _).mdifferentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact (hb' j k z hz).symm

/-- The necks in another order. -/
theorem reindex {i : N → M} {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M}
    (h : IsOrientedNecks o L o' L' i G b) (e : ι₁ ≃ ι) :
    IsOrientedNecks o L o' L' i (fun j => G (e j)) fun j => b (e j) :=
  ⟨h.toIsLinkNecks.reindex e, IsLinkNecks.middles_reindex (G := G) e ▸ h.preservesAt,
    fun j => h.preservesAt_ball (e j)⟩

/-- The necks of a link are those of its image. -/
theorem map {M' : Type*} [TopologicalSpace M'] [ChartedSpace V3 M'] [IsManifold (𝓡 3) ∞ M']
    {l'' : ℕ} {o'' : Manifold.Orientation (𝓡 3) M'} {L'' : Knot.Link (𝓡 3) M' l''} {i : N → M}
    {G : ι → ℝ × S2 → N} {b : ι → Bool → V3 → M} (h : IsOrientedNecks o L o' L' i G b)
    {Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'} (hΨ : CarriesPair o L o'' L'' Ψ) :
    IsOrientedNecks o'' L'' o' L' (Ψ ∘ i) G fun j k => Ψ ∘ b j k := by
  have hd := Ψ.contMDiff.mdifferentiable (by simp)
  refine ⟨h.toIsLinkNecks.map Ψ hΨ.runsAlong hΨ.mem_carrier_iff, fun x hx =>
    (hΨ.preserves _).comp (h.preservesAt x hx) (hd _)
      ((h.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)), fun j k y hy => ?_⟩
  have hb := (h.isLocalDiffeomorphAt_ball j k y hy).mdifferentiableAt (by simp)
  have hp := h.preservesAt_ball j k y hy
  cases k
  · exact (hΨ.preserves _).comp hp (hd _) hb
  · exact (hΨ.preserves _).neg.comp hp (hd _) hb

/-- **Handles on a manifold with handles**, if the feet of the former are off the latter. -/
theorem exists_comp [Finite ι₁] [Finite ι₂] [Nonempty N] {i₁ : N₁ → M} {G₁ : ι₁ → ℝ × S2 → N₁}
    {b₁ : ι₁ → Bool → V3 → M} (h₁ : IsOrientedNecks o L o₁ L₁ i₁ G₁ b₁) {i₂ : N → N₁}
    {G₂ : ι₂ → ℝ × S2 → N} {b₂ : ι₂ → Bool → V3 → N₁} (h₂ : IsOrientedNecks o₁ L₁ o' L' i₂ G₂ b₂)
    (hb₂ : ∀ j k, b₂ j k 0 ∉ middles G₁) : ∃ r ∈ Ioc (0 : ℝ) 1, ∃ G : ι₁ ⊕ ι₂ → ℝ × S2 → N,
      IsOrientedNecks o L o' L' (i₁ ∘ i₂) G
        (Sum.elim (fun j k y => b₁ j k (r • y)) fun j k y => i₁ (b₂ j k (r • y))) := by
  have := L₁.t2Space
  have key : ∀ j k j', ∀ᶠ p in 𝓝 (0 : ℝ × V3), ∀ v ∈ univ, b₂ j k p.2 ≠ G₁ j' (p.1, v) := by
    intro j k j'
    refine isCompact_univ.eventually_forall_of_forall_eventually fun v _ => ?_
    have hb : ContinuousAt (fun z : (ℝ × V3) × S2 => b₂ j k z.1.2) (0, v) :=
      ContinuousAt.comp_of_eq (h₂.isLocalDiffeomorphAt_ball j k 0
        (mem_ball_self one_pos)).contMDiffAt.continuousAt (by fun_prop) rfl
    have hG : ContinuousAt (fun z : (ℝ × V3) × S2 => G₁ j' (z.1.1, z.2)) (0, v) :=
      ContinuousAt.comp_of_eq (h₁.isLocalDiffeomorphAt_neck j' (0, v)
        (by simp)).contMDiffAt.continuousAt (by fun_prop) rfl
    exact (hb.ne_iff_eventually_ne hG).1 fun e : b₂ j k 0 = G₁ j' (0, v) =>
      hb₂ j k (e ▸ IsNecks.mem_middles)
  obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_ball.1
    (eventually_all.2 fun j => eventually_all.2 fun k => eventually_all.2 fun j' => key j k j')
  have hr : min δ 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hδ one_pos, min_le_right δ 1⟩
  have hrδ := min_le_left δ 1
  generalize min δ 1 = r at hr hrδ
  have h₁' := h₁.scale hr (b' := fun j k y => b₁ j k (r • y)) fun _ _ _ _ => rfl
  have h₂' := h₂.scale hr (b' := fun j k y => b₂ j k (r • y)) fun _ _ _ _ => rfl
  have hd : ∀ j k, ∀ y ∈ ball (0 : V3) 1, ∀ j' (q : ℝ × S2), q.1 ∈ Ioo (-1 : ℝ) 1 →
      b₂ j k (r • y) ≠ G₁ j' (r * q.1, q.2) := fun j k y hy j' q hq => by
    refine hball (r * q.1, r • y) ?_ j k j' q.2 (mem_univ _)
    rw [mem_ball_zero_iff] at hy ⊢
    rw [Prod.norm_mk, norm_smul, norm_mul, Real.norm_of_nonneg hr.1.le]
    have hq' : ‖q.1‖ < 1 := abs_lt.2 hq
    exact max_lt (by nlinarith [hr.1]) (by nlinarith [hr.1])
  obtain ⟨G, h, hG⟩ := h₁'.toIsLinkNecks.comp h₂'.toIsLinkNecks hd
  have hd₁ := fun x hx => (h₁'.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)
  refine ⟨r, hr, G, h, fun x hx => ?_, ?_⟩
  · obtain ⟨hx₂, hx₁⟩ := hG x hx
    exact (h₁'.preservesAt _ hx₁).comp (h₂'.preservesAt x hx₂) (hd₁ _ hx₁)
      ((h₂'.isLocalDiffeomorphAt x hx₂).mdifferentiableAt (by simp))
  · rintro (j | j) k y hy
    · exact h₁'.preservesAt_ball j k y hy
    · have hm : b₂ j k (r • y) ∉ middles fun j q => G₁ j (r * q.1, q.2) := fun hm => by
        obtain ⟨j', ⟨t, v⟩, ⟨rfl, -⟩, e⟩ := mem_iUnion.1 hm
        exact hd j k y hy j' (0, v) (by simp) e.symm
      refine Manifold.Orientation.PreservesAt.comp (o' := bif k then -o₁ else o₁) ?_
        (h₂'.preservesAt_ball j k y hy) (hd₁ _ hm)
        ((h₂'.isLocalDiffeomorphAt_ball j k y hy).mdifferentiableAt (by simp))
      cases k
      exacts [h₁'.preservesAt _ hm, (h₁'.preservesAt _ hm).neg]

/-- **The other handles.** If a link is continued through necks, and another one through some of
these necks, then the first is the second one, continued through the other necks. -/
theorem exists_split [Finite ι₁] [Finite ι₂] [Nonempty N₁] {i : N → M} {G : ι₁ ⊕ ι₂ → ℝ × S2 → N}
    {b : ι₁ ⊕ ι₂ → Bool → V3 → M} (h : IsOrientedNecks o L o' L' i G b) {i₁ : N₁ → M}
    {G₁ : ι₁ → ℝ × S2 → N₁} (h₁ : IsOrientedNecks o L o₁ L₁ i₁ G₁ fun j => b (.inl j)) :
    ∃ (i₂ : N → N₁) (b₂ : ι₂ → Bool → V3 → N₁),
      IsOrientedNecks o₁ L₁ o' L' i₂ (fun j => G (.inr j)) b₂ ∧
        (∀ y ∉ middles G, i₂ y ∉ middles G₁ ∧ i₁ (i₂ y) = i y) ∧
          ∀ j k, ∀ y ∈ ball (0 : V3) 1, b₂ j k y ∉ middles G₁ ∧ i₁ (b₂ j k y) = b (.inr j) k y := by
  have := L'.t2Space
  obtain ⟨i₂, b₂, h₂, hi₂, hb₂⟩ := h.toIsLinkNecks.exists_split h₁.toIsLinkNecks
  have hd₁ := fun x hx => (h₁.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)
  refine ⟨i₂, b₂, ⟨h₂, fun x hx => ?_, fun j k y hy => ?_⟩, hi₂, hb₂⟩
  · refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
      (h₂.isLocalDiffeomorphAt x hx) (closure_mono (fun y hy => ?_) (h.dense_compl_middles x))
    have hy₂ : y ∉ middles fun j => G (.inr j) := fun hy' =>
      let ⟨j, hj⟩ := mem_iUnion.1 hy'
      hy (mem_iUnion.2 ⟨.inr j, hj⟩)
    refine Manifold.Orientation.PreservesAt.of_comp_left (h₁.preservesAt _ (hi₂ y hy).1)
      ((h.preservesAt y hy).congr_of_eventuallyEq ?_) (hd₁ _ (hi₂ y hy).1)
      ((h₂.isLocalDiffeomorphAt y hy₂).mdifferentiableAt (by simp))
    filter_upwards [h.isClosed_middles.isOpen_compl.mem_nhds hy] with z hz
    exact (hi₂ z hz).2.symm
  · refine Manifold.Orientation.PreservesAt.of_comp_left (o'' := bif k then -o else o) ?_
      ((h.preservesAt_ball (.inr j) k y hy).congr_of_eventuallyEq ?_) (hd₁ _ (hb₂ j k y hy).1)
      ((h₂.isLocalDiffeomorphAt_ball j k y hy).mdifferentiableAt (by simp))
    · have h0 := h₁.preservesAt _ (hb₂ j k y hy).1
      cases k
      exacts [h0, h0.neg]
    · filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact (hb₂ j k z hz).2.symm

end IsOrientedNecks

end FurtherNotions.KnotFloer
