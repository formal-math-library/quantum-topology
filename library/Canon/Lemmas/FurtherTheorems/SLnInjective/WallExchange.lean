/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LegBase
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowExchange
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowPosition
import Canon.Lemmas.Skein.SLnCut.PlugMove

/-!
# The heights of neighbouring strands at a wall

A web which shows straight strands at a wall is a web with level legs plugged in, and legs at other
heights give the web with the strands at these heights.  So the heights of two neighbouring strands
with the highest states may be exchanged, up to a unit.

## Main results

* `FurtherTheorems.SLnInjective.HasWallLegs.exists_plug`: the web with legs plugged in.
* `FurtherTheorems.SLnInjective.hasPicture_plug`: the heights of the legs.
* `FurtherTheorems.SLnInjective.HasWallLegs.exists_exchange`: the exchange of two heights.
-/

open scoped Manifold ContDiff Topology
open Set Real Filter Skein Skein.FramedWeb Skein.WallTangle Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

section Strands

variable {m n : ℕ} {y g g' : Fin m → ℝ} {w : Fin m → Bool}
  {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}

/-- The point of a framed point of a straight strand at a wall. -/
theorem fst_of_mem_wallStrand {a h t : ℝ} {v : ModelVec}
    (hx : x ∈ upPairs (wallStrandPoint a a h t) v) :
    x.1 = (halfPoint t a, h * smoothTransition (5 / 2 - t)) := by
  rw [fst_of_mem_upPairs hx]
  simp only [wallStrandPoint, sub_self, zero_mul, add_zero]
  rfl

/-- The framed points of straight strands at a wall. -/
theorem mem_iUnion_wallStrand_iff : x ∈ ⋃ i, oriented (w i) (wallStrand (y i) (y i) (g i)) ↔
    ∃ i t, 0 ≤ t ∧ x ∈ upPairs (wallStrandPoint (y i) (y i) (g i) t)
      ((bif w i then (1 : ℝ) else -1) • deriv (wallStrandPoint (y i) (y i) (g i)) t) := by
  simp only [oriented_wallStrand, mem_iUnion, exists_prop, mem_Ici]

/-- Beyond the distance `5 / 2` the heights of the ends do not matter. -/
theorem mem_iUnion_wallStrand_congr (hx : 5 / 2 < x.1.1.1 0)
    (h : x ∈ ⋃ i, oriented (w i) (wallStrand (y i) (y i) (g i))) :
    x ∈ ⋃ i, oriented (w i) (wallStrand (y i) (y i) (g' i)) := by
  obtain ⟨i, t, ht, hxt⟩ := mem_iUnion_wallStrand_iff.1 h
  have h1 : 5 / 2 < t := by
    rw [fst_of_mem_wallStrand hxt, coe_halfPoint ht] at hx
    exact hx
  have h2 : wallStrandPoint (y i) (y i) (g i) =ᶠ[𝓝 t] wallStrandPoint (y i) (y i) (g' i) := by
    filter_upwards [Ioi_mem_nhds h1] with s hs
    rw [wallStrandPoint, wallStrandPoint, smoothTransition.zero_of_nonpos (x := 5 / 2 - s)
      (by linarith [mem_Ioi.1 hs]), mul_zero, mul_zero]
  refine mem_iUnion_wallStrand_iff.2 ⟨i, t, ht, ?_⟩
  rwa [← h2.eq_of_nhds, ← h2.deriv_eq]

/-- The framed points of level legs are those of the straight strands up to the distance `4`. -/
theorem frames_levelTangle (side : Fin m → Bool) (st : Fin m → Fin n) :
    WallTangle.frames (levelTangle side y y g st) =
      (⋃ i, oriented (!side i) (wallStrand (y i) (y i) (g i))) ∩ pairsOver {p | p.1.1 0 ≤ 4} := by
  rw [levelTangle, frames_staged (fun _ => contDiff_const) fun _ => contDiff_const]
  have key : ∀ i t, upPairs (stagePoint (fun _ => y i) (fun _ => g i) (y i) t)
      ((bif side i then (-1 : ℝ) else 1) • stageVelocity (fun _ => y i) (fun _ => g i) (y i) t) =
      upPairs (wallStrandPoint (y i) (y i) (g i) t)
        ((bif !side i then (1 : ℝ) else -1) • deriv (wallStrandPoint (y i) (y i) (g i)) t) :=
    fun i t => by
    have h1 : deriv (wallStrandPoint (y i) (y i) (g i)) t =
        stageVelocity (fun _ => y i) (fun _ => g i) (y i) t :=
      (hasDerivAt_stagePoint contDiff_const contDiff_const (y i) t).deriv
    rw [h1]
    cases side i <;> rfl
  ext x
  have hx4 : ∀ {i t v}, 0 ≤ t → x ∈ upPairs (wallStrandPoint (y i) (y i) (g i) t) v →
      (x ∈ pairsOver {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 ≤ 4} ↔ t ≤ 4) := by
    intro i t v ht hx
    show x.1.1.1 0 ≤ 4 ↔ _
    rw [fst_of_mem_wallStrand hx, coe_halfPoint ht]
    rfl
  rw [mem_inter_iff, mem_iUnion_wallStrand_iff]
  simp only [key, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, t, ht, hx⟩
    exact ⟨⟨i, t, ht.1, hx⟩, (hx4 ht.1 hx).2 ht.2⟩
  · rintro ⟨⟨i, t, ht, hx⟩, h4⟩
    exact ⟨i, t, ⟨ht, (hx4 ht hx).1 h4⟩, hx⟩

end Strands

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m nC nE : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanHalfSpace 2 → S} {φ : ℝ → ℝ} {W : FramedWeb (𝓡∂ 2) S n}

section Plug

variable {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {loc : Fin m → Fin nE × Bool}
  {δ y g g' : Fin m → ℝ} {st : Fin m → Fin n}

/-- **The heights of level legs.**  If a web with level legs shows a picture of straight strands,
then the web with legs at other heights shows the picture with these heights, and it is the same
away from the wall. -/
theorem hasPicture_plug (hB : IsBase o ψ φ n c e loc δ y) (hψ : Function.Injective ψ)
    (s : Fin nE → Bool → Fin n) (hy : ∀ i, |y i| ≤ 3) (hg : ∀ i, |g i| ≤ 3)
    (hT : IsTangle (fun i => (loc i).2) y (levelTangle (fun i => (loc i).2) y y g st))
    (hT' : IsTangle (fun i => (loc i).2) y (levelTangle (fun i => (loc i).2) y y g' st))
    (h : (hB.plug s hT).HasPicture (Prod.map ψ φ) {p | p.1.1 0 < 5}
      (⋃ i, oriented (!(loc i).2) (wallStrand (y i) (y i) (g i))) ∅
      fun l => {p | ∃ i, st i = l ∧ p = (halfPoint 0 (y i), g i)}) :
    (hB.plug s hT').HasPicture (Prod.map ψ φ) {p | p.1.1 0 < 5}
      (⋃ i, oriented (!(loc i).2) (wallStrand (y i) (y i) (g' i))) ∅
      (fun l => {p | ∃ i, st i = l ∧ p = (halfPoint 0 (y i), g' i)}) ∧
    AgreeOutside (Prod.map ψ φ '' {p | p.1.1 0 < 3}) (hB.plug s hT) (hB.plug s hT') := by
  set P : EuclideanHalfSpace 2 × ℝ → S × ℝ := Prod.map ψ φ with hP
  have hPinj : Function.Injective P :=
    hψ.prodMap (strictMono_of_deriv_pos hB.height.2).injective
  have hin : ∀ {B : Set (EuclideanHalfSpace 2 × ℝ)} {p}, P p ∈ P '' B ↔ p ∈ B := fun {B p} =>
    hPinj.mem_set_image
  have hf : ∀ {g} (hT : IsTangle (fun i => (loc i).2) y
      (levelTangle (fun i => (loc i).2) y y g st)),
      (hB.plug s hT).frames = outerFrames c e loc δ ∪ tangentPairMap P ''
        ((⋃ i, oriented (!(loc i).2) (wallStrand (y i) (y i) (g i))) ∩
          pairsOver {p | p.1.1 0 ≤ 4}) := fun {g} hT => by
    rw [← frames_levelTangle]
    exact hB.webFrames_plug hT
  -- the web outside the windows does not come near the wall
  have hO : ∀ {q}, P q ∈ outerPoints c e loc δ → P q ∈ (hB.plug s hT).carrier → q.1.1 0 < 5 →
      ¬ q.1.1 0 < 3 := by
    rintro q hqO ⟨x, hx, hxq⟩ hq5 hq3
    obtain ⟨z, ⟨hz, -⟩, rfl⟩ := h.1.subset ⟨hx, q, hq5, hxq.symm⟩
    obtain rfl : z.1 = q := hPinj hxq
    obtain ⟨i, t, ht, hzt⟩ := mem_iUnion_wallStrand_iff.1 hz
    have h1 := fst_of_mem_upPairs hzt
    rw [fst_of_mem_wallStrand hzt, coe_halfPoint ht] at hq3
    have h2 := hB.eq_three_of_mem_outerPoints hT (x := wallStrandPoint (y i) (y i) (g i) t)
      (SubBox.wallStrandPoint_mem_box (hy i) (hy i) (hg i) ⟨ht, hq3.le⟩) (h1 ▸ hqO)
    exact hq3.ne h2
  have hsub : outerFrames c e loc δ ⊆ (hB.plug s hT).frames := hf hT ▸ subset_union_left
  have hOf : ∀ {x}, x ∈ outerFrames c e loc δ → x.1 ∉ P '' {p | p.1.1 0 < 3} := by
    rintro x hx ⟨q, hq, hqx⟩
    exact hO (hqx ▸ IsBase.fst_mem_outerPoints hx) (hqx ▸ ⟨x, hsub hx, rfl⟩)
      (lt_trans hq (by norm_num)) hq
  have hv : ∀ {g} (hT : IsTangle (fun i => (loc i).2) y
      (levelTangle (fun i => (loc i).2) y y g st)), (hB.plug s hT).vertices = outerVertices e loc :=
    fun {g} hT => vertices_plug hB hT vertices_staged
  have hs : ∀ {g} (hT : IsTangle (fun i => (loc i).2) y
      (levelTangle (fun i => (loc i).2) y y g st)) (l),
      (hB.plug s hT).states l = outerStates e s loc l ∪
        P '' {p | ∃ i, st i = l ∧ p = (halfPoint 0 (y i), g i)} := fun {g} hT l => by
    refine (hB.webStates_plug hT l).trans ?_
    rw [levelTangle, states_staged]
    rfl
  have hOs : ∀ {l q}, P q ∈ outerStates e s loc l → ¬ q.1.1 0 < 5 := by
    rintro l q hq hq5
    have h1 : P q ∈ (hB.plug s hT).states l := (hs hT l).superset (.inl hq)
    have h0 : q.1.1 0 = 0 := (hB.halfDisc.2.2.2 _).1 hq.1
    obtain ⟨hb, z, hz, hzq, -⟩ := hq
    exact hO (hzq ▸ hB.endFrame_mem_outerPoints hz) ((hB.plug s hT).states_subset h1).1 hq5
      (by rw [h0]; norm_num)
  refine ⟨⟨?_, ?_, fun l => ?_⟩, ?_, ?_, fun l => ?_⟩
  · rw [hf hT']
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx | ⟨z, hz, rfl⟩, hx5⟩
      · obtain ⟨z, ⟨hz, hz5⟩, rfl⟩ := h.1.subset ⟨hsub hx, hx5⟩
        exact ⟨z, ⟨mem_iUnion_wallStrand_congr (by
          have h1 : ¬ z.1.1.1 0 < 3 := fun h1 => hOf hx ⟨z.1, h1, rfl⟩
          linarith) hz, hz5⟩, rfl⟩
      · exact ⟨z, ⟨hz.1, hin.1 hx5⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hz5⟩, rfl⟩
      refine ⟨?_, z.1, hz5, rfl⟩
      rcases le_or_gt (z.1.1.1 0) 4 with h4 | h4
      · exact .inr ⟨z, ⟨hz, h4⟩, rfl⟩
      · have h1 := (h.1.superset ⟨z, ⟨mem_iUnion_wallStrand_congr (by linarith) hz, hz5⟩, rfl⟩).1
        rw [hf hT] at h1
        refine h1.imp id ?_
        rintro ⟨z', hz', he⟩
        obtain h2 : z'.1 = z.1 := hPinj (congrArg Sigma.fst he)
        exact absurd (h2 ▸ hz'.2 : z.1.1.1 0 ≤ 4) h4.not_ge
  · rw [hv hT', ← hv hT]
    exact h.2.1
  · rw [hs hT']
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hq | ⟨q, hq, rfl⟩, q', hq', he⟩
      · exact absurd hq' (hOs (he ▸ hq))
      · exact ⟨q, ⟨hq, hPinj he ▸ hq'⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, hq5⟩, rfl⟩
      exact ⟨.inr ⟨q, hq, rfl⟩, q, hq5, rfl⟩
  · rw [hf hT, hf hT']
    have key : ∀ {g g' : Fin m → ℝ} {x}, x ∈ outerFrames c e loc δ ∪ tangentPairMap P ''
        ((⋃ i, oriented (!(loc i).2) (wallStrand (y i) (y i) (g i))) ∩
          pairsOver {p | p.1.1 0 ≤ 4}) → x ∉ pairsOver (P '' {p | p.1.1 0 < 3}) →
        x ∈ outerFrames c e loc δ ∪ tangentPairMap P ''
          ((⋃ i, oriented (!(loc i).2) (wallStrand (y i) (y i) (g' i))) ∩
            pairsOver {p | p.1.1 0 ≤ 4}) := by
      rintro g g' x (hx | ⟨z, ⟨hz, hz4⟩, rfl⟩) hx3
      · exact .inl hx
      · have h1 : ¬ z.1.1.1 0 < 3 := fun h1 => hx3 ⟨z.1, h1, rfl⟩
        exact .inr ⟨z, ⟨mem_iUnion_wallStrand_congr (by linarith) hz, hz4⟩, rfl⟩
    exact Subset.antisymm (fun x hx => ⟨key hx.1 hx.2, hx.2⟩) fun x hx => ⟨key hx.1 hx.2, hx.2⟩
  · rw [hv hT, hv hT']
  · rw [hs hT, hs hT', union_sdiff_distrib, union_sdiff_distrib]
    have key : ∀ g : Fin m → ℝ, P '' {p | ∃ i, st i = l ∧ p = (halfPoint 0 (y i), g i)} \
        P '' {p | p.1.1 0 < 3} = ∅ := fun g => by
      refine sdiff_eq_empty.2 (image_mono ?_)
      rintro _ ⟨i, -, rfl⟩
      show (halfPoint 0 (y i)).1 0 < 3
      rw [coe_halfPoint le_rfl]
      exact three_pos
    rw [key, key]

end Plug

/-- The framed points of a level leg. -/
theorem framedPoints_legCurve_eq (hψ : IsOrientedHalfDisc o ψ) (hφ : IsHeightChange φ) (a h : ℝ)
    {T : ℝ} (hT : 0 < T) : framedPoints (legCurve ψ φ a h) (Icc 0 T) =
      framedPoints (upCurve (𝓡∂ 2) fun t =>
        (ψ (halfPoint t a), φ (h * smoothTransition (5 / 2 - t)))) (Icc 0 (4 * T)) := by
  have hP := contMDiff_wallChart hψ hφ
  have hd := mdifferentiableWithinAt_halfPoint (s := Icc (0 : ℝ) (4 * T)) (x := fun t => t)
    (y := fun _ => a) (h := fun t => h * smoothTransition (5 / 2 - t)) contDiffOn_id
    contDiffOn_const (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id))).contDiffOn fun t ht => ht.1
  have hI := uniqueDiffOn_Icc hT
  have h4 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 4 * u) 4 u := fun u => by
    simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
  refine framedPoints_eq_of_reparam (φ := fun u => 4 * u) hI
    (fun t ht => (hP.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt t (hd t ht))
    (fun u _ => (h4 u).differentiableAt.differentiableWithinAt) (fun u hu => ?_) ?_
    (fun u hu => ?_) fun u hu => ?_
  · rw [(h4 u).hasDerivWithinAt.derivWithin (hI u hu)]
    exact four_pos
  · ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · intro ht
      exact ⟨t / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  · exact (proj_legCurve a h u).symm
  · refine ⟨deriv φ (stagePoint (fun _ => a) (fun _ => h) a (4 * u)).2, hφ.2 _, ?_⟩
    refine (mfderiv_vertical (hP.mdifferentiableAt (by simp)) (fun _ => rfl)
      (hφ.1.differentiable (by simp) _).hasDerivAt).trans ?_
    exact Prod.ext (smul_zero _).symm (mul_one _).symm

/-- **A web with straight strands at a wall is a web with level legs plugged in.** -/
theorem HasWallLegs.exists_plug [T2Space S] {y g : Fin m → ℝ} {w : Fin m → Bool}
    {st : Fin m → Fin n} (h : HasWallLegs o ψ φ y g w st W) (hy : Function.Injective y)
    (hy3 : ∀ i, |y i| ≤ 3) (hg3 : ∀ i, |g i| ≤ 3) :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)
      (loc : Fin m → Fin nE × Bool) (δ : Fin m → ℝ) (hB : IsBase o ψ φ n c e loc δ y),
      (∀ i, w i = !(loc i).2) ∧
        ∀ hT : IsTangle (fun i => (loc i).2) y (levelTangle (fun i => (loc i).2) y y g st),
          hB.plug s hT = W := by
  set P : EuclideanHalfSpace 2 × ℝ → S × ℝ := Prod.map ψ φ with hP
  have hPinj : Function.Injective P := h.injective.prodMap
    (strictMono_of_deriv_pos h.height.2).injective
  have hD : ∀ {t : ℝ} (a b : ℝ), 0 ≤ t → ((halfPoint t a, b) ∈
      {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 < 5} ↔ t < 5) := fun a b ht => by
    show (halfPoint _ a).1 0 < 5 ↔ _
    rw [coe_halfPoint ht]
    rfl
  -- the ends of the strands
  have hz : ∀ i, P (halfPoint 0 (y i), g i) ∈ W.states (st i) := fun i =>
    ((h.picture.2.2 (st i)).superset ⟨_, ⟨⟨i, rfl, rfl⟩, (hD _ _ le_rfl).2 (by norm_num)⟩, rfl⟩).1
  obtain ⟨N, q, b, hq⟩ := exists_hasEnds W
  choose j hj using fun i => hq.exists_eq (W.states_subset (hz i)).1 (W.states_subset (hz i)).2
  have hjinj : Function.Injective j := fun i i' hii => hy (by
    have h1 := congrArg (fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 1)
      (hPinj ((hj i).symm.trans ((congrArg q hii).trans (hj i'))))
    simp only [coe_halfPoint le_rfl] at h1
    exact h1)
  let σ : Fin m ⊕ {k // ∀ i, j i ≠ k} ≃ Fin N := Equiv.ofBijective (Sum.elim j Subtype.val) (by
    refine ⟨hjinj.sumElim Subtype.val_injective fun i k => k.2 i, fun k => ?_⟩
    by_cases hk : ∃ i, j i = k
    · exact ⟨.inl hk.choose, hk.choose_spec⟩
    · exact ⟨.inr ⟨k, not_exists.1 hk⟩, rfl⟩)
  have hE := hq.comp σ
  have hEj : ∀ i, (q ∘ σ) (.inl i) = P (halfPoint 0 (y i), g i) := hj
  -- the strands
  have hγ : ∀ i, ∀ t ∈ Ici (0 : ℝ), MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t =>
      (ψ (halfPoint t (y i)), φ (g i * smoothTransition (5 / 2 - t)))) (Ici 0) t := fun i t ht =>
    ((contMDiff_wallChart h.halfDisc h.height).mdifferentiableAt (by simp))
      |>.comp_mdifferentiableWithinAt t (mdifferentiableWithinAt_halfPoint (s := Ici (0 : ℝ))
        (x := fun t => t) (y := fun _ => y i) (h := fun t => g i * smoothTransition (5 / 2 - t))
        contDiffOn_id contDiffOn_const (contDiff_const.mul (smoothTransition.contDiff.comp
          (contDiff_const.sub contDiff_id))).contDiffOn (fun t ht => ht) t ht)
  have hsub : ∀ i, ∀ T ∈ Ioo (0 : ℝ) 5, oriented (w i) (framedPoints (upCurve (𝓡∂ 2) fun t =>
      (ψ (halfPoint t (y i)), φ (g i * smoothTransition (5 / 2 - t)))) (Icc 0 T)) ⊆ W.frames := by
    intro i T hT
    have h3 := framedPoints_subset (G := upCurve (𝓡∂ 2) fun t =>
      (ψ (halfPoint t (y i)), φ (g i * smoothTransition (5 / 2 - t)))) (u := Icc (0 : ℝ) T)
      (s := Ico 0 5) (uniqueDiffOn_Icc hT.1) (fun t ht => (hγ i t ht.1).mono Ico_subset_Ici_self)
      fun t ht => ⟨ht.1, ht.2.trans_lt hT.2⟩
    have h4 : ∀ (b : Bool) {A B : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))}, A ⊆ B →
        oriented b A ⊆ oriented b B := fun b A B hAB => by
      cases b
      exacts [preimage_mono hAB, hAB]
    refine (h4 _ h3).trans ?_
    rw [← image_wallStrand h.halfDisc.1 h.height, ← image_oriented, ← oriented_inter_pairsOver]
    rintro _ ⟨x, ⟨hx, hxD⟩, rfl⟩
    exact (h.picture.1.superset ⟨x, ⟨mem_iUnion.2 ⟨i, hx⟩, hxD⟩, rfl⟩).1
  have hdir : ∀ i, (b ∘ σ) (.inl i) = w i := fun i =>
    hE.eq_of_strand ((hγ i 0 self_mem_Ici).mono Icc_subset_Ici_self) (by
      rw [sub_zero, smoothTransition.one_of_one_le (by norm_num), mul_one]
      exact (hEj i).symm) (hsub i 1 ⟨one_pos, by norm_num⟩)
  have hcar : ∀ p, P p ∈ W.carrier → p.1.1 0 < 5 → ∃ i t, 0 ≤ t ∧
      p = (halfPoint t (y i), g i * smoothTransition (5 / 2 - t)) := by
    rintro p ⟨x, hx, hxp⟩ hp
    obtain ⟨z, ⟨hz, -⟩, rfl⟩ := h.picture.1.subset ⟨hx, p, hp, hxp.symm⟩
    obtain ⟨i, t, ht, hzt⟩ := mem_iUnion_wallStrand_iff.1 hz
    exact ⟨i, t, ht, (hPinj hxp).symm.trans (fst_of_mem_wallStrand hzt)⟩
  obtain ⟨nC, nE, c, e, s, loc, δ, x, hB, h1, h2, h3, h4, h5, h6, h7⟩ := hE.exists_isBase h.halfDisc
    h.height hy3 hg3 (T := 9 / 8) (by norm_num) hEj
    (fun i => by
      rw [hdir, framedPoints_legCurve_eq h.halfDisc h.height _ _ (by norm_num)]
      exact hsub i _ ⟨by norm_num, by norm_num⟩)
    (fun i u hu huW => by
      rw [proj_legCurve] at huW
      obtain ⟨_, ⟨h1, -⟩, -⟩ := h.picture.2.1.subset ⟨huW, _, (hD _ _ (by linarith [hu.1])).2
        (by linarith [hu.2]), rfl⟩
      exact h1)
    (fun i i' u hu u' hu' he => hy (by
      rw [proj_legCurve, proj_legCurve] at he
      have h1 := congrArg (fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 1) (hPinj he)
      simp only [coe_halfPoint (show 0 ≤ 4 * u by linarith [hu.1]),
        coe_halfPoint (show 0 ≤ 4 * u' by linarith [hu'.1])] at h1
      exact h1))
    (fun p hp hpW => by
      have h0 : (modelPoint p).1.1 = p.1 := congrArg Prod.fst (coe_modelPoint hp.1)
      obtain ⟨i, t, ht, hpt⟩ := hcar _ hpW (by
        rw [h0]
        exact (le_abs_self _).trans_lt ((hp.2.1 0).trans_lt (by norm_num)))
      have h1 : p.1 0 = t := by
        rw [← h0, hpt, coe_halfPoint ht]
        rfl
      refine ⟨i, ?_⟩
      rw [proj_legCurve, mul_div_cancel₀ _ four_ne_zero, h1, ← hpt])
    fun k hk => by
      refine fun hφ => h.heights _ (hE.mem_carrier _) ?_ (hE.fst_mem_boundary _) hk
        (image_subset_range _ _ hφ)
      rintro ⟨p, hp, hpk⟩
      obtain ⟨i, t, ht, rfl⟩ := hcar p (by
        rw [show P p = _ from hpk]
        exact hE.mem_carrier _) hp
      have h1 : (halfPoint t (y i)).1 0 = 0 := (h.halfDisc.2.2.2 _).1 (by
        have h2 := hE.fst_mem_boundary (.inr k)
        rwa [← hpk] at h2)
      rw [coe_halfPoint ht] at h1
      obtain rfl : t = 0 := h1
      rw [sub_zero, smoothTransition.one_of_one_le (by norm_num), mul_one] at hpk
      exact k.2 i (hq.injective ((hj i).trans hpk))
  refine ⟨nC, nE, c, e, s, loc, δ, hB, fun i => (hdir i).symm.trans (h6 (.inl i)).2, fun hT => ?_⟩
  obtain ⟨h8, h9, h10⟩ := hB.plug_eq_of_eqOn (s := s) (s' := s) hT (h7 st) (fun i => by
    have h8 := W.existsUnique_states (W.states_subset (hz i)).1 (W.states_subset (hz i)).2
    refine h8.unique (hz i) ?_
    rw [h3]
    exact ⟨(W.states_subset (hz i)).2, loc i, (h6 (.inl i)).1.trans (hEj i), rfl⟩) fun _ _ => rfl
  exact FramedWeb.ext (h8.trans h1.symm) (h9.trans h2.symm) (h10.trans h3.symm)

/-- **The exchange of the heights of two neighbouring ends** with the highest states. -/
theorem HasWallLegs.exists_exchange [T2Space S] {R : Type*} [CommRing R] (v : Rˣ)
    {w : Fin 2 → Bool} {st : Fin 2 → Fin n}
    (h : HasWallLegs o ψ φ (strandPos 2) (fun i => -strandPos 2 i) w st W)
    (hst : ∀ i, (st i : ℕ) + 1 = n) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (u : Rˣ),
      HasWallLegs o ψ φ (strandPos 2) (strandPos 2) w st W' ∧
      AgreeOutside (Prod.map ψ φ '' {p | p.1.1 0 < 3}) W W' ∧
      StatedSLnSkein.mk o R v W = u • StatedSLnSkein.mk o R v W' := by
  have hl : ∀ i, |strandPos 2 i| ≤ 1 := fun i => (SLnTriangle.abs_strandPos_lt_one i).le
  have hl3 : ∀ i, |strandPos 2 i| ≤ 3 := fun i => (hl i).trans (by norm_num)
  have hg3 : ∀ i, |-strandPos 2 i| ≤ 3 := fun i => (abs_neg _).trans_le (hl3 i)
  have hlt : strandPos 2 0 < strandPos 2 1 := SLnTriangle.strandPos_lt Fin.zero_lt_one
  have hinj := injective_of_lt hlt
  obtain ⟨nC, nE, c, e, s, loc, δ, hB, hw, hW⟩ := h.exists_plug hinj hl3 hg3
  have hT : IsTangle (fun i => (loc i).2) (strandPos 2) (levelTangle (fun i => (loc i).2)
      (strandPos 2) (strandPos 2) (fun i => -strandPos 2 i) st) :=
    isTangle_level hl3 hinj hl3 hg3 (neg_injective.comp hinj)
  have hT' : IsTangle (fun i => (loc i).2) (strandPos 2) (levelTangle (fun i => (loc i).2)
      (strandPos 2) (strandPos 2) (strandPos 2) st) := isTangle_level hl3 hinj hl3 hl3 hinj
  obtain rfl := hW hT
  obtain rfl : w = fun i => !(loc i).2 := funext hw
  obtain ⟨hp, ha⟩ := hasPicture_plug hB h.injective s hl3 hg3 hT hT' h.picture
  have key : ∀ (g : Fin 2 → ℝ) (hT : IsTangle (fun i => (loc i).2) (strandPos 2)
      (levelTangle (fun i => (loc i).2) (strandPos 2) (strandPos 2) g st)),
      g = strandPos 2 ∘ Equiv.swap 0 1 → ∃ u : Rˣ, StatedSLnSkein.mk o R v (hB.plug s hT') =
        u • StatedSLnSkein.mk o R v (hB.plug s hT) := by
    rintro _ hT rfl
    exact exists_mk_plug_exchange v hB s (hst 0) (fun i => (hl i).trans one_le_two) hl3 hl3 hlt hlt
      hT' hT
  obtain ⟨u, hu⟩ := key _ hT (funext fun i => by fin_cases i <;> norm_num [strandPos])
  refine ⟨hB.plug s hT', u⁻¹, ⟨h.halfDisc, h.injective, h.height, hp, ?_⟩, ha, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hxD hb hc
    refine h.heights x.1 ⟨x, (ha.1.superset ⟨hx, fun h3 => hxD (image_mono (fun p hp => ?_) h3)⟩).1,
      rfl⟩ hxD hb hc
    exact lt_trans (show p.1.1 0 < 3 from hp) (by norm_num)
  · rw [hu, inv_smul_smul]

end FurtherTheorems.SLnInjective
