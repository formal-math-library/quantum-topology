/-
One-handles attached along framed zero-spheres as necks.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.LinkNecks
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.LinkNeck

/-!
# The necks of one-handles

One-handles attached to a three-manifold along disjoint framed zero-spheres on a link are necks
between the balls of these.

## Main results

* `FurtherNotions.KnotFloer.exists_isLinkNecks_of_isBeltSphere`.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M}
  {i : N → M}

omit [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N] in
/-- The points of a neck at times other than zero are dense in it. -/
private theorem neck_mem_closure {G : ℝ × S2 → N} {q : ℝ × S2} (hG : ContinuousAt G q)
    (hq : q.1 ∈ Ioo (-1 : ℝ) 1) : G q ∈ closure (G '' ((Ioo (-1) 1 \ {0}) ×ˢ univ)) := by
  refine hG.continuousWithinAt.mem_closure_image ?_
  rw [closure_prod_eq, closure_univ]
  exact ⟨(dense_compl_singleton (0 : ℝ)).open_subset_closure_inter isOpen_Ioo hq, mem_univ _⟩

/-- The first axis of a ball is regular. -/
private theorem mfderiv_axis_ne_zero (k : Bool) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (axis k) 0 ≠ 0 := by
  have h : axis k = fun s => s • axis k 1 := funext fun s => PiLp.ext fun m => by
    cases k <;> simp [axis]
  have hd := (hasDerivAt_id (0 : ℝ)).smul_const (axis k 1)
  rw [mfderiv_eq_fderiv, h]
  intro h0
  have h1 : (1 : ℝ) • axis k 1 = 0 := hd.deriv.symm.trans (congrArg (fun A : ℝ →L[ℝ] V3 => A 1) h0)
  cases k <;> simp [axis] at h1

/-- The link runs through the centres of the balls along the first axes. -/
private theorem runsAlong_of_isOnLink {l : ℕ} {L : Knot.Link (𝓡 3) M l}
    {S : Manifold.FramedSphere.Embedding o 0 3} (h : JoinsComponents.IsOnLink S L)
    {b : Bool → V3 → M}
    (hb : ∀ k, ∀ y ∈ ball (0 : V3) 1, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b k) y)
    (hS : ∀ k (w : closedBall (0 : V3) 1), b k w = S.toFun (pole k, w)) (k : Bool) :
    L.RunsAlong (fun s => b k (axis k s)) 0 := by
  obtain ⟨a, -, ha⟩ := h
  obtain ⟨hmem, s₀, hs₀, hev⟩ := ha (pole k)
  have hball := eventually_axis_mem_ball k
  have hb0 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b k) (axis k 0) := hb k _ hball.self_of_nhds
  have hL : ∀ᶠ s in 𝓝 (0 : ℝ), b k (axis k s) ∈ L.carrier := by
    filter_upwards [hball] with s hs
    rw [hS k ⟨_, ball_subset_closedBall hs⟩, hmem]
    simp [axis]
  have h0 : b k (axis k 0) = L (a (pole k)) s₀ := by
    rw [axis_zero, ← hs₀]
    exact hS k ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨φ, hφ, hφ0, hγφ⟩ :=
    L.exists_reparam_at (hb0.contMDiffAt.comp 0 (contMDiff_axis k).contMDiffAt) hL h0
  have hφd : DifferentiableAt ℝ φ 0 := hφ.differentiableAt (by simp)
  have hd : deriv φ 0 ≠ 0 := by
    refine L.deriv_reparam_ne_zero (Knot.Link.mfderiv_comp_ne_zero hb0
      ((contMDiff_axis k).mdifferentiableAt (by simp)) (mfderiv_axis_ne_zero k)) hφd hγφ
  refine ⟨a (pole k), φ, lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hd.symm, hγφ⟩
  have hgt : Tendsto φ (𝓝[<] 0) (𝓝[>] s₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hφ0 ▸ hφd.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    have hs := (hasDerivAt_iff_tendsto_slope.1 hφd.hasDerivAt).eventually_lt_const hneg
    filter_upwards [nhdsWithin_mono 0 (fun t ht => ne_of_lt ht) hs, self_mem_nhdsWithin]
      with t ht ht'
    rw [slope_def_field, div_neg_iff] at ht
    rcases ht with ht | ht
    · exact hφ0 ▸ sub_pos.1 ht.1
    · exact absurd (sub_pos.1 ht.2) ht'.not_gt
  obtain ⟨t, ⟨w, hw, hpos⟩, ⟨ht₁, ht₂⟩, ht₃⟩ := ((hgt.eventually hev).and
    (((hball.and hγφ).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hw' : (w : V3) = axis k t := congrArg (fun p => (p.2 : V3))
    (S.injective' (hw.trans (ht₂.symm.trans (hS k ⟨_, ball_subset_closedBall ht₁⟩))))
  rw [hw'] at hpos
  refine hpos.not_gt ?_
  have ht₃' : t < 0 := ht₃
  cases k <;> simpa [pole, axis] using ht₃'

/-- **One-handles attached along framed zero-spheres on a link** are necks. -/
theorem exists_isLinkNecks_of_isBeltSphere {ι : Type*}
    {S : ι → Manifold.FramedSphere.Embedding o 0 3} {B : ι → Set N} {l l' : ℕ}
    {L : Knot.Link (𝓡 3) M l} {L' : Knot.Link (𝓡 3) N l'}
    (hS : ∀ j, JoinsComponents.IsOnLink (S j) L ∧ (S j).IsBeltSphere i (B j))
    (hd : Pairwise (Disjoint on fun j => range (S j).toFun))
    (hi : ∀ x ∉ ⋃ j, B j, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i x) (hinj : InjOn i (⋃ j, B j)ᶜ)
    (him : i '' (⋃ j, B j)ᶜ = (⋃ j, (S j).core)ᶜ)
    (hL' : L'.carrier = closure (i ⁻¹' L.carrier \ ⋃ j, B j))
    (hrun : ∀ c s, L' c s ∉ ⋃ j, B j → L.RunsAlong (i ∘ L' c) s) :
    ∃ (G : ι → ℝ × S2 → N) (b : ι → Bool → V3 → M), IsLinkNecks i G b L L' ∧
      middles G = ⋃ j, B j ∧ ∀ j k, ∀ y ∈ ball (0 : V3) 1,
        (Manifold.Orientation.euclidean 3).PreservesAt (bif k then -o else o) (b j k) y := by
  choose G b hB hG hGi hb hbS hGb using fun j => exists_polar (S j) (hS j).2
  have hm : middles G = ⋃ j, B j := iUnion_congr fun j => (hB j).symm
  have hball : ball (0 : V3) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hbr : ∀ j k, ∀ y ∈ ball (0 : V3) 1, b j k y ∈ range (S j).toFun := fun j k y hy =>
    ⟨_, (hbS j k ⟨y, hball hy⟩).symm⟩
  have hneq : ∀ {j j'}, j ≠ j' → ∀ x ∈ range (S j).toFun, x ∉ range (S j').toFun :=
    fun h x hx hx' => disjoint_left.1 (hd h) hx hx'
  have happ : ∀ j, ∀ s ∈ Ioo (-1 : ℝ) 1, s ≠ 0 → ∀ v : S2,
      i (G j (s, v)) = b j (decide (0 < s)) (|s| • (v : V3)) := fun j s hs hs0 v => by
    rcases lt_or_gt_of_ne hs0 with h0 | h0
    · rw [decide_eq_false h0.not_gt, abs_of_neg h0, ← (hGb j (-s) ⟨by linarith, by
        linarith [hs.1]⟩ v).2, neg_neg]
    · rw [decide_eq_true h0, abs_of_pos h0, (hGb j s ⟨h0, hs.2⟩ v).1]
  let A : ι → Set N := fun j => G j '' ((Ioo (-1) 1 \ {0}) ×ˢ univ)
  have hA : ∀ j, IsOpen (A j) := fun j =>
    Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt
      ((isOpen_Ioo.sdiff isClosed_singleton).prod isOpen_univ) fun q hq => hG j q hq.1.1
  have hAr : ∀ j, ∀ x ∈ A j, i x ∈ range (S j).toFun := by
    rintro j _ ⟨⟨s, v⟩, ⟨⟨hs, hs0⟩, -⟩, rfl⟩
    rw [happ j s hs hs0 v]
    refine hbr j _ _ ?_
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_abs_eq_norm]
    exact abs_lt.2 hs
  refine ⟨G, b, ⟨⟨hG, fun j j' q q' hq hq' e => ?_, fun j k y hy => (hb j k y hy).1,
    fun j j' k k' y hy y' hy' e => ?_, hm ▸ hi, hm ▸ hinj, ?_, happ⟩, fun j k y hy => ?_,
    fun j k => runsAlong_of_isOnLink (hS j).1 (fun k y hy => (hb j k y hy).1) (hbS j) k, hm ▸ hL',
    hm ▸ hrun⟩, hm, fun j k y hy => (hb j k y hy).2⟩
  · by_cases hj : j = j'
    · subst hj
      exact ⟨rfl, hGi j ⟨hq, mem_univ _⟩ ⟨hq', mem_univ _⟩ e⟩
    · have hU : IsOpen (G j' '' (Ioo (-1) 1 ×ˢ univ)) :=
        Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt (isOpen_Ioo.prod isOpen_univ)
          fun q hq => hG j' q hq.1
      obtain ⟨_, ⟨p, hp, rfl⟩, hpA⟩ := mem_closure_iff.1
        (neck_mem_closure (hG j q hq).contMDiffAt.continuousAt hq) _ hU
        (e ▸ mem_image_of_mem _ ⟨hq', mem_univ _⟩)
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1
        (neck_mem_closure (hG j' p hp.1).contMDiffAt.continuousAt hp.1) _ (hA j) hpA
      exact (hneq hj _ (hAr j z hz) (hAr j' z hz')).elim
  · by_cases hj : j = j'
    · subst hj
      rw [hbS j k ⟨y, hball hy⟩, hbS j k' ⟨y', hball hy'⟩] at e
      have h := (S j).injective' e
      exact ⟨rfl, pole_bijective.1 (congrArg Prod.fst h), congrArg (fun x => x.2.1) h⟩
    · exact (hneq hj _ (hbr j k y hy) (e ▸ hbr j' k' y' hy')).elim
  · rw [hm, him, centres, range_eq_iUnion, iUnion_prod']
    refine congrArg compl (iUnion_congr fun j => ?_)
    rw [← range_eq_iUnion, Manifold.FramedSphere.Embedding.core, ← pole_bijective.2.range_comp]
    exact congrArg range (funext fun k => (hbS j k ⟨0, mem_closedBall_self zero_le_one⟩).symm)
  · obtain ⟨a, -, ha⟩ := (hS j).1
    rw [hbS j k ⟨y, hball hy⟩]
    exact (ha (pole k)).1 ⟨y, hball hy⟩

end FurtherNotions.KnotFloer
