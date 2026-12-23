/-
Smooth normals along a family of curves in a thickened surface.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.IndependentVectors

/-!
# Normals along a family of curves

Smooth vectors along a smooth family of curves in `M × ℝ`, for an oriented surface `M`, with the
properties that the framing of a ribbon has: they are constant where the curves stay over a point,
they are on the front side of a moving square at which the curves end, and they close up along
closed curves.

## Main results

* `Published2.Links.RibbonGraph.exists_isSmoothAlongAt_const`: constant vectors.
* `Published2.Links.RibbonGraph.exists_isSmoothAlongAt_front`: normals of a moving square.
* `Published2.Links.RibbonGraph.exists_periodic_framing`: normals of closed curves.
-/

open Set Filter Function TopologicalSpace RibbonGraphB FurtherNotions.SurfaceDeformation
open Published2.Links.SkeinCategory
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.RibbonGraph

/-- The position of a moving point on a moving curve is continuous if it is unique. -/
theorem continuousOn_position {Z : Type*} [TopologicalSpace Z] [T2Space Z] {g : ℝ → Z}
    {k : ℝ × ℝ → Z} (hg : Continuous g) (hk : Continuous k) {x : ℝ → ℝ}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Icc (0 : ℝ) 1 ∧ g t = k (t, x t))
    (huniq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g t = k (t, y) → y = x t) :
    ContinuousOn x (Icc 0 1) := by
  intro t ht
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (eventually_nhdsWithin_of_forall fun s hs => (hx s hs).1) fun y hy hcl => huniq t ht y hy ?_
  obtain ⟨u, hu, huy⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hut : Tendsto id (u : Filter ℝ) (𝓝 t) := hu.trans nhdsWithin_le_nhds
  exact (isClosed_eq (hg.comp continuous_fst) hk).mem_of_tendsto (hut.prodMk_nhds huy)
    (hu (eventually_nhdsWithin_of_forall (s := Icc (0 : ℝ) 1) fun s hs => (hx s hs).2))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- The derivative of a chart at its centre is the identity. -/
theorem mapDeriv_chartAt_self (m : M) (v : ℝ × ℝ × ℝ) :
    mapDeriv (chartAt (ℝ × ℝ) m) m v = v := by
  have h : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (chartAt (ℝ × ℝ) m) m (v.1, v.2.1) : ℝ × ℝ) =
      (v.1, v.2.1) := by
    rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ m)]
    exact tangentCoordChange_self (I := 𝓘(ℝ, ℝ × ℝ)) (v := ((v.1, v.2.1) : ℝ × ℝ))
      (mem_extChartAt_source m)
  exact Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg Prod.snd h :) rfl)

/-- Along a map there are vectors that are smooth and constant where the map is over a point. -/
theorem exists_isSmoothAlongAt_const {f : ℝ × ℝ → M × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun z => (f z).1) (m : M) (v : ℝ × ℝ × ℝ) :
    ∃ W : ℝ × ℝ → ℝ × ℝ × ℝ, ∀ z, (f z).1 = m →
      (∀ᶠ y in 𝓝 z, IsSmoothAlongAt f W univ y) ∧ W z = v := by
  obtain ⟨W, hW⟩ := exists_isSmoothAlongAt_chart hf m fun _ => v
  refine ⟨W, fun z hz => ?_⟩
  have hm : (f z).1 ∈ (chartAt (ℝ × ℝ) m).source := hz ▸ mem_chart_source _ _
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.continuous.continuousAt ((chartAt (ℝ × ℝ) m).open_source.mem_nhds hm)]
      with y hy
    exact (hW y hy).2 contDiffAt_const
  · have h := (hW z hm).1
    rwa [hz, mapDeriv_chartAt_self] at h

/-- **Normals of a moving coupon at a moving end.** Let the end `f (t, l)` of a moving curve be the
point `k (t, x, l')` of a moving square, for exactly one `x`. There are smooth vectors along the
family of curves which at this end are on the front side of the square. -/
theorem exists_isSmoothAlongAt_front [T2Space M] [IsOrientedAtlas M] {f : ℝ × ℝ → M × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f) {k : ℝ × ℝ × ℝ → M × ℝ}
    (hk : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ k) {l l' : ℝ} {x : ℝ → ℝ}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Icc (0 : ℝ) 1 ∧ f (t, l) = k (t, x t, l'))
    (huniq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f (t, l) = k (t, y, l') → y = x t)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![spaceDeriv k (t, x t, l') (0, 1, 0), spaceDeriv k (t, x t, l') (0, 0, 1)]) :
    ∃ W : ℝ × ℝ → ℝ × ℝ × ℝ, (∀ z, IsSmoothAlongAt f W univ z) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      0 < det3 (spaceDeriv k (t, x t, l') (0, 1, 0)) (spaceDeriv k (t, x t, l') (0, 0, 1))
        (W (t, l)) := by
  have hxc : ContinuousOn x (Icc 0 1) := continuousOn_position (g := fun t => f (t, l))
    (k := fun q => k (q.1, q.2, l')) (hf.continuous.comp (by fun_prop))
    (hk.continuous.comp (by fun_prop)) hx huniq
  have hc : ∀ v : ℝ × ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ {l}, ContinuousWithinAt (fun y : ℝ × ℝ =>
      mapDeriv (chartAt (ℝ × ℝ) (f z).1) (f y).1 (spaceDeriv k (y.1, x y.1, l') v))
      (Icc (0 : ℝ) 1 ×ˢ {l}) z := by
    intro v z hz
    have hfk : ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ {l}, f y = k (y.1, x y.1, l') := fun y hy => by
      obtain ⟨t, s⟩ := y
      obtain rfl : s = l := hy.2
      exact (hx t hy.1).2
    have h1 : ContinuousWithinAt (fun y : ℝ × ℝ => (y.1, x y.1, l')) (Icc (0 : ℝ) 1 ×ˢ {l}) z :=
      continuous_fst.continuousWithinAt.prodMk (ContinuousWithinAt.prodMk
        ((hxc z.1 hz.1).comp continuous_fst.continuousWithinAt fun y hy => hy.1)
        continuousWithinAt_const)
    have h2 := continuousAt_mapDeriv (φ := fun w => (k w).1) (continuousAt_of_isSmoothAlongAt
      (isSmoothAlongAt_spaceDeriv (z₀ := (z.1, x z.1, l')) hk v))
    refine (h2.comp_continuousWithinAt (f := fun y : ℝ × ℝ => (y.1, x y.1, l')) (x := z) h1).congr
      (fun y hy => ?_) ?_
    · rw [hfk y hy, hfk z hz]
      rfl
    · rw [hfk z hz]
      rfl
  obtain ⟨W, hW, hpos, -⟩ := exists_isSmoothAlongAt_det3_pos (contMDiff_space_iff.1 hf).1
    (isClosed_Icc.prod isClosed_singleton) isClosed_empty (w := fun _ => 0) (hc (0, 1, 0))
    (hc (0, 0, 1)) (fun z hz => hi z.1 hz.1) (fun z hz => absurd hz (notMem_empty z))
    fun z hz => absurd hz.2 (notMem_empty z)
  exact ⟨W, hW, fun t ht => hpos (t, l) ⟨ht, rfl⟩⟩

/-- Smoothness of vectors along a map depends only on their values near the point. -/
theorem isSmoothAlongAt_congr {f f' : ℝ × ℝ → M × ℝ} {n n' : ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ)}
    {z : ℝ × ℝ} (h : IsSmoothAlongAt f n S z) (hz : z ∈ S)
    (he : ∀ᶠ y in 𝓝[S] z, f' y = f y ∧ n' y = n y) : IsSmoothAlongAt f' n' S z := by
  have hz' := he.self_of_nhdsWithin hz
  refine ⟨h.1.congr_of_eventuallyEq ?_ ?_, h.2.congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [he] with y hy
    rw [hy.1, hy.2]
  · rw [hz'.1, hz'.2]
  · filter_upwards [he] with y hy
    rw [hy.2]
  · rw [hz'.2]

/-- Along a family of closed curves smooth vectors can be moved once around the curves. -/
theorem exists_isSmoothAlongAt_shift {f : ℝ × ℝ → M × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f)
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, f (t, s - 1) = f (t, s)) {c : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hc : ∀ z, IsSmoothAlongAt f c univ z) :
    ∃ W : ℝ × ℝ → ℝ × ℝ × ℝ, (∀ z, IsSmoothAlongAt f W univ z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, W (t, s) = c (t, s - 1) := by
  have hf1 := (contMDiff_space_iff.1 hf).1
  refine (exists_isSmoothAlongAt_mem hf1
    (P := fun z => {x | z.1 ∈ Icc (0 : ℝ) 1 → x = c (z.1, z.2 - 1)})
    (fun z x hx y hy s t _ _ hst hz => ?_) fun z₀ => ?_).imp fun W hW =>
      ⟨fun z => (hW z).1, fun t ht s => (hW (t, s)).2 ht⟩
  · rw [hx hz, hy hz, ← add_smul, hst, one_smul]
  by_cases hz : z₀.1 ∈ Icc (0 : ℝ) 1
  · -- take the vectors with the coordinates of the moved ones in a chart
    have hsh : ContDiff ℝ ∞ fun y : ℝ × ℝ => (y.1, y.2 - 1) :=
      contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
    obtain ⟨n, hn⟩ := exists_isSmoothAlongAt_chart hf1 (f z₀).1 fun y =>
      mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f (y.1, y.2 - 1)).1 (c (y.1, y.2 - 1))
    have hx := mem_chart_source (ℝ × ℝ) (f z₀).1
    have e₀ : f (z₀.1, z₀.2 - 1) = f z₀ := hper z₀.1 hz z₀.2
    have h1 : ∀ᶠ y in 𝓝 z₀, (f y).1 ∈ (chartAt (ℝ × ℝ) (f z₀).1).source :=
      hf1.continuous.continuousAt ((chartAt (ℝ × ℝ) (f z₀).1).open_source.mem_nhds hx)
    have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 z₀,
        (f (y.1, y.2 - 1)).1 ∈ (chartAt (ℝ × ℝ) (f z₀).1).source :=
      (hf1.continuous.comp hsh.continuous).continuousAt
        ((chartAt (ℝ × ℝ) (f z₀).1).open_source.mem_nhds (by
          change (f (z₀.1, z₀.2 - 1)).1 ∈ _
          rwa [e₀]))
    refine ⟨n, ?_⟩
    filter_upwards [h1, h2] with y hy hy'
    refine ⟨(hn y hy).2 ?_, fun hyt => mapDeriv_chart_injective hy ((hn y hy).1.trans ?_)⟩
    · have h3 := (isSmoothAlongAt_iff (hf1 (y.1, y.2 - 1)).contMDiffWithinAt hy').1
        (hc (y.1, y.2 - 1))
      exact (contDiffWithinAt_univ.1 h3).comp y hsh.contDiffAt
    · rw [show f (y.1, y.2 - 1) = f y from hper y.1 hyt y.2]
  · refine ⟨c, ?_⟩
    filter_upwards [(isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds hz] with y hy
    exact ⟨hc y, fun h => absurd h hy⟩

/-- **Smooth normals along a family of closed curves.** -/
theorem exists_periodic_framing [IsOrientedAtlas M] {f : ℝ × ℝ → M × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f) {a : ℝ × ℝ → ℝ × ℝ × ℝ}
    (ha : ∀ z, IsSmoothAlongAt f a univ z) (h0 : ∀ z ∈ unitSquare, a z ≠ 0)
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, Periodic (fun s => f (t, s)) 1)
    (haper : ∀ t ∈ Icc (0 : ℝ) 1, Periodic (fun s => a (t, s)) 1) :
    ∃ ν : ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, IsSmoothAlongAt f ν (Icc 0 1 ×ˢ univ) z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Periodic (fun s => ν (t, s)) 1) ∧
      ∀ z ∈ unitSquare, LinearIndependent ℝ ![a z, ν z] := by
  have hf1 := (contMDiff_space_iff.1 hf).1
  have hac : ∀ {n : ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ)} {z}, IsSmoothAlongAt f n univ z →
      ContinuousWithinAt (fun y => mapDeriv (chartAt (ℝ × ℝ) (f z).1) (f y).1 (n y)) S z :=
    fun h => (continuousAt_mapDeriv (φ := fun z => (f z).1)
      (continuousAt_of_isSmoothAlongAt h)).continuousWithinAt
  -- smooth normals at the parameter zero
  obtain ⟨c, hc, hci⟩ : ∃ c : ℝ × ℝ → ℝ × ℝ × ℝ, (∀ z, IsSmoothAlongAt f c univ z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![a (t, 0), c (t, 0)] := by
    have h0' : ∀ t : unitInterval, a ((t : ℝ), 0) ≠ 0 := fun t => h0 _ ⟨t.2, le_rfl, zero_le_one⟩
    obtain ⟨v, hv⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (by simp) (h0' 0)
    let p₀ : IndependentVector (fun t : unitInterval => (f ((t : ℝ), 0)).1)
        fun t => a ((t : ℝ), 0) :=
      ⟨(0, tangentAt (f (((0 : unitInterval) : ℝ), 0)).1 v), rfl, hv⟩
    obtain ⟨H, -, hH⟩ := ContinuousMap.exists_lift_homotopy_of_forall_local (π := fun q => q.1.1)
      (exists_transport (φ := fun t : unitInterval => (f ((t : ℝ), 0)).1)
        (a := fun t => a ((t : ℝ), 0)) (continuous_iff_continuousAt.2 fun t =>
          (continuousAt_of_isSmoothAlongAt (ha _)).comp
            (f := fun t : unitInterval => ((t : ℝ), (0 : ℝ))) (by fun_prop)) h0')
      ⟨Prod.snd, continuous_snd⟩ (ContinuousMap.const _ p₀) fun _ => rfl
    let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
    have hP : ∀ t ∈ Icc (0 : ℝ) 1, (P t : ℝ) = t := fun t ht =>
      congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    have hH1 : ∀ t, (H (0, t)).1.1 = t := fun t => hH (0, t)
    let w : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => tangentCoords (H (0, P z.1)).1.2
    have hwc : Continuous fun z : ℝ × ℝ => tangentAt (f ((P z.1 : ℝ), 0)).1 (w z) := by
      have h : Continuous fun z : ℝ × ℝ => (H (0, P z.1)).1.2 :=
        (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk
          (continuous_projIcc.comp continuous_fst)))).snd
      refine h.congr fun z => ?_
      have h1 : (H (0, P z.1)).1.2.1.proj = (f ((P z.1 : ℝ), 0)).1 := (H (0, P z.1)).2.1.trans
        (congrArg (fun t : unitInterval => (f ((t : ℝ), 0)).1) (hH1 (P z.1)))
      rw [← h1]
      rfl
    have hS : ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}, ((P y.1 : ℝ), (0 : ℝ)) = y := fun y hy =>
      Prod.ext (hP y.1 hy.1) hy.2.symm
    obtain ⟨c, hc, hpos, -⟩ := exists_isSmoothAlongAt_det3_pos hf1
      (S := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (isClosed_Icc.prod isClosed_singleton) isClosed_empty
      (a := a) (b := w) (w := a) (fun z _ => hac (ha z)) (fun z hz => by
        have h := (continuousAt_mapDeriv (φ := fun y : ℝ × ℝ => (f ((P y.1 : ℝ), 0)).1)
          (z := z) hwc.continuousAt).continuousWithinAt (s := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)})
        simp only [hS z hz] at h
        exact h.congr (fun y hy => by rw [hS y hy]) (by rw [hS z hz])) (fun z hz => by
        have h := (H (0, P z.1)).2.2
        rw [hH1] at h
        have e : a ((P z.1 : ℝ), 0) = a z := congrArg a (hS z hz)
        exact e ▸ h) (fun z hz => absurd hz (notMem_empty z))
      fun z hz => absurd hz.2 (notMem_empty z)
    refine ⟨c, hc, fun t ht => LinearIndependent.pair_symm_iff.1
      (linearIndependent_of_det3 (w := w (t, 0)) ?_)⟩
    rw [← det3_rotate]
    exact (hpos (t, 0) ⟨ht, rfl⟩).ne'
  obtain ⟨W, hW, hWc⟩ := exists_isSmoothAlongAt_shift hf
    (fun t ht s => by simpa using (hper t ht (s - 1)).symm) hc
  obtain ⟨n, hn, hni, δ, hδ, hδn⟩ := exists_isSmoothAlongAt_independent hf1 ha h0
    (W := fun e => if e then W else c) (fun e t _ => by
      cases e
      · exact Eventually.of_forall hc
      · exact Eventually.of_forall hW) fun e t ht => by
      cases e
      · exact hci t ht
      · have h1 : a (t, 1) = a (t, 0) := by simpa using haper t ht 0
        have h2 : W (t, 1) = c (t, 0) := by simpa using hWc t ht 1
        simp only [level, if_true, h1, h2]
        exact hci t ht
  refine ⟨fun z => n (z.1, Int.fract z.2), fun z hz => ?_, fun t _ s => ?_, fun z hz => ?_⟩
  · obtain ⟨N, hN, k, hk⟩ : ∃ N : ℝ × ℝ → ℝ × ℝ × ℝ, (∀ z, IsSmoothAlongAt f N univ z) ∧
        ∃ k : ℤ, ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] z,
          n (y.1, Int.fract y.2) = N (y.1, y.2 - k) := by
      rcases (Int.floor_le z.2).eq_or_lt with h | h
      · refine ⟨c, hc, ⌊z.2⌋, ?_⟩
        have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.2 ∈ Ioo (z.2 - min δ 1) (z.2 + min δ 1) :=
          continuous_snd.continuousAt.eventually (Ioo_mem_nhds (by simp [hδ]) (by simp [hδ]))
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hyS
        rw [← h] at hy
        obtain ⟨hy1, hy2⟩ := hy
        have hm := min_le_left δ 1
        have hm' := min_le_right δ 1
        rcases le_or_gt (⌊z.2⌋ : ℝ) y.2 with hle | hlt
        · have e : ⌊y.2⌋ = ⌊z.2⌋ := Int.floor_eq_iff.2 ⟨hle, by linarith⟩
          rw [Int.fract, e]
          refine hδn false y.1 hyS.1 _ ?_
          simp only [level, Bool.false_eq_true, if_false, sub_zero]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · have e : ⌊y.2⌋ = ⌊z.2⌋ - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
            push_cast
            linarith⟩
          rw [Int.fract, e]
          refine (hδn true y.1 hyS.1 _ ?_).trans ((hWc y.1 hyS.1 _).trans ?_)
          · simp only [level, if_true]
            push_cast
            exact abs_le.2 ⟨by linarith, by linarith⟩
          · exact congrArg (fun x => c (y.1, x)) (by
              push_cast
              ring)
      · refine ⟨n, hn, ⌊z.2⌋, ?_⟩
        have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.2 ∈ Ioo (⌊z.2⌋ : ℝ) (⌊z.2⌋ + 1) :=
          continuous_snd.continuousAt.eventually (Ioo_mem_nhds h (Int.lt_floor_add_one z.2))
        filter_upwards [nhdsWithin_le_nhds h1] with y hy
        rw [Int.fract, Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩]
    have hg : ContDiff ℝ ∞ fun y : ℝ × ℝ => (y.1, y.2 - k) :=
      contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
    refine isSmoothAlongAt_congr ((hN (z.1, z.2 - k)).comp (g := fun y : ℝ × ℝ => (y.1, y.2 - k))
      hg.contDiffAt.contDiffWithinAt fun _ _ => mem_univ _) hz ?_
    filter_upwards [hk, self_mem_nhdsWithin] with y hy hyS
    exact ⟨by simpa using ((hper y.1 hyS.1).sub_int_mul_eq k (x := y.2)).symm, hy⟩
  · change n (t, Int.fract (s + 1)) = n (t, Int.fract s)
    rw [Int.fract_add_one]
  · obtain ⟨t, s⟩ := z
    rcases hz.2.2.eq_or_lt with h | h
    · obtain rfl : s = 1 := h
      have h1 : a (t, 1) = a (t, 0) := by simpa using haper t hz.1 0
      simp only [Int.fract_one, h1]
      exact hni (t, 0) ⟨hz.1, le_rfl, zero_le_one⟩
    · have h1 : Int.fract s = s := Int.fract_eq_self.2 ⟨hz.2.1, h⟩
      simp only [h1]
      exact hni (t, s) hz

end Published2.Links.RibbonGraph
