/-
A witness for circles serves their band sum along a path off it.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSumRegion
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.CutJump
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# Witnesses of band sums

The cut functions of a band sum are those of the circle and the copied one plus the indicator of
the region between, up to a factor and a continuous function.  So a witness for circles with
bands round them is one for their band sum along a path that avoids it.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsBandSum.isCircleWitness`: the witness.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {N : ℕ}
  {G : Fin N → ℝ × ℝ → S} {K B : Set S} {s j : Fin N} {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ}

open Classical in
/-- The cuts of the band sum before the change of cuts: those of the bands, with that of `s`
replaced by the sum with that of `j` and the indicator of the region. -/
def bandSumCut (G : Fin N → ℝ × ℝ → S) (s j : Fin N) (ψ : ℝ × ℝ → S) (g : ℝ → ℝ) (η : ℝ)
    (x : S) : ℝ :=
  bandCut G s x + bandCut G j x + if x ∈ bandSumRegion G j ψ g η then 1 else 0

variable {g : ℝ → ℝ} (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
  (hg : IsStrandWidth g ε η) (hεδ : ε < δ) (hη : 0 < η) (hηδ : η < δ)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The cut of a single band is that of the band in its family. -/
theorem bandCut_single (G : Fin N → ℝ × ℝ → S) (i : Fin N) :
    bandCut (fun _ : Unit => G i) () = bandCut G i := rfl

include hG hψ hg hεδ hη hηδ in
/-- The sum is continuous off the band sum. -/
theorem continuousOn_bandSumCut [T2Space S] :
    ContinuousOn (bandSumCut G s j ψ g η) (bandSumSet G s j ψ u₀ w₀ ε η g)ᶜ := by
  classical
  have hB := hG.isBandSystem
  have hδ1 : δ < 1 := by linarith [hψ.lt]
  have hε : 0 < ε := (clampWidth_mem hψ hg hηδ 0).1.trans_le (clampWidth_mem hψ hg hηδ 0).2
  -- in the band of one of the two circles, where the region is the positive side, it is the ramp
  have hband : ∀ k l : Fin N, k ≠ l → bandCut G s + bandCut G j = bandCut G k + bandCut G l →
      ∀ q₀ : ℝ × ℝ, q₀.2 = 0 →
      (∀ᶠ q in 𝓝 q₀, G k q ∈ bandSumRegion G j ψ g η ↔ 0 < q.2) →
      ContinuousAt (bandSumCut G s j ψ g η) (G k q₀) := by
    intro k l hkl hsum q₀ hq₀ hev U hU
    have hval : ∀ q : ℝ × ℝ, q ∈ bandStrip → (G k q ∈ bandSumRegion G j ψ g η ↔ 0 < q.2) →
        bandSumCut G s j ψ g η (G k q) = bandRamp q.2 := by
      intro q hq hmem
      have hl : bandCut G l (G k q) = 0 := bandCut_eq_zero fun ⟨p, hp, hpq⟩ =>
        hkl (hB.eq_of_apply_eq l k p q hp hq hpq).1.symm
      have h := congrFun hsum (G k q)
      simp only [Pi.add_apply, hl, bandCut_apply hB k hq] at h
      simp only [bandSumCut, h, hmem]
      ring
    have hq₀s : q₀ ∈ bandStrip := ⟨mem_univ _, by rw [hq₀]; norm_num⟩
    have h0 := hval q₀ hq₀s hev.self_of_nhds
    rw [h0] at hU
    obtain ⟨O, hO, hOo, hqO⟩ := mem_nhds_iff.1 (inter_mem (inter_mem
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hq₀s) hev)
      ((continuous_bandRamp.comp continuous_snd).continuousAt.preimage_mem_nhds hU))
    refine mem_map.2 (mem_of_superset ((hB.isOpen_image k O hOo fun q hq => (hO hq).1.1).mem_nhds
      (mem_image_of_mem _ hqO)) ?_)
    rintro _ ⟨q, hq, rfl⟩
    show bandSumCut G s j ψ g η (G k q) ∈ U
    rw [hval q (hO hq).1.1 (hO hq).1.2]
    exact (hO hq).2
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hfoot : p ∈ (fun x => G s (u₀ + x, 0)) '' Ioo (-ε) ε
  · obtain ⟨x, hx, rfl⟩ := hfoot
    exact hband s j hψ.ne rfl _ rfl (eventually_mem_region_foot hG hψ hg hεδ hη hηδ hx)
  by_cases hcore : p ∈ range fun w => G j (w, 0)
  · obtain ⟨w, rfl⟩ := hcore
    refine hband j s hψ.ne.symm (add_comm _ _) _ rfl ?_
    filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show |((w, (0 : ℝ)) : ℝ × ℝ).2| < η by simpa using hη))] with q hq
    exact mem_region_core_iff hG hψ hg hεδ hη hηδ hq
  have hs : p ∉ range fun w => G s (w, 0) := by
    rintro ⟨w, rfl⟩
    obtain ⟨v, hv, he⟩ := (show Periodic (fun u => G s (u, 0)) (2 * π) from
      fun u => (hG.isBand s).periodic u 0).exists_mem_Ico Real.two_pi_pos w (u₀ - ε)
    rcases lt_or_ge v (u₀ + ε) with h | h
    · rcases hv.1.eq_or_lt with h' | h'
      · refine hp (Or.inl (Or.inl ⟨v + 2 * π, ⟨?_, by linarith⟩, ?_⟩))
        · linarith [hψ.lt, Real.pi_gt_three]
        · show G s (v + 2 * π, 0) = G s (w, 0)
          rw [(hG.isBand s).periodic]
          exact he.symm
      · refine hfoot ⟨v - u₀, ⟨by linarith, by linarith⟩, ?_⟩
        show G s (u₀ + (v - u₀), 0) = G s (w, 0)
        rw [add_sub_cancel]
        exact he.symm
    · exact hp (Or.inl (Or.inl ⟨v, ⟨h, by linarith [hv.2]⟩, he.symm⟩))
  have hc : ∀ {k : Fin N}, p ∉ (range fun w => G k (w, 0)) → ContinuousAt (bandCut G k) p :=
    fun {k} hk => (isCutFunction_bandCut hB k).continuousOn.continuousAt
      ((isCutFunction_bandCut hB k).isClosed.isOpen_compl.mem_nhds hk)
  refine ((hc hs).add (hc hcore)).add ?_
  by_cases hR : p ∈ bandSumRegion G j ψ g η
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [(isOpen_bandSumRegion hG hψ hg hεδ hηδ).mem_nhds hR] with x hx
    rw [if_pos hx]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    have hcl : p ∉ closure (bandSumRegion G j ψ g η) := fun h => by
      rcases closure_bandSumRegion_subset hG hψ hg hεδ hη hηδ h with ((h | h) | h) | h
      exacts [hR h, hp h, hcore h, hfoot h]
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with x hx
    rw [if_neg fun h => hx (subset_closure h)]

variable {n m : ℕ} {b Q : Set S} {c : Fin N → Circle → S} {up : Fin m → Circle → S}

include hG hψ hg hεδ hη hηδ in
/-- The band sum and the region avoid a set that the bands and the rectangle avoid. -/
theorem disjoint_bandSumRegion (hK : Disjoint K (pathRect ψ δ 1)) :
    Disjoint K (bandSumRegion G j ψ g η ∪ bandSumSet G s j ψ u₀ w₀ ε η g) := by
  have hη1 : |η| < 1 := abs_lt.2 ⟨by linarith [hψ.pos], by linarith [hψ.lt]⟩
  have hδ1 : δ < 1 := by linarith [hψ.lt]
  have hrect : ∀ {X Y : ℝ}, |X| ≤ δ → Y ∈ Icc (0 : ℝ) 1 → ψ (X, Y) ∉ K := fun hX hY h =>
    disjoint_left.1 hK h ⟨_, ⟨abs_le.1 hX, hY⟩, rfl⟩
  refine disjoint_right.2 ?_
  rintro _ ((⟨⟨X, Y⟩, hp, rfl⟩ | ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩) |
    ((⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)))
  · obtain ⟨hX, hY⟩ := stripBetween_subset hψ hg hεδ hηδ hp
    exact hrect (abs_le.2 ⟨hX.1.le, hX.2.le⟩) (Ioo_subset_Icc_self hY)
  · exact hG.notMem j _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · exact hG.notMem s _ (by norm_num)
  · exact hG.notMem j _ hη1
  · exact hrect (by rw [abs_of_pos (hg.bound y hy).1]; linarith [(hg.bound y hy).2])
      ⟨hy.1, by linarith [hy.2]⟩
  · exact hrect (by rw [abs_neg, abs_of_pos (hg.bound y hy).1]; linarith [(hg.bound y hy).2])
      ⟨hy.1, by linarith [hy.2]⟩

include hψ hεδ hηδ in
/-- **A witness serves a band sum** along a path that avoids it. -/
theorem IsBandSum.isCircleWitness [RiemannSurface S] [CompactSpace S]
    (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hb : b.Finite) (hQ : Q.Finite)
    (hG : IsBandFamily (b ∪ Q) G) {a : Fin N → Circle → S}
    (hcore : ∀ k, range (a k) = range fun u => G k (u, 0))
    (hwit : IsCircleWitness b Q a up) (hψK : Disjoint (b ∪ Q) (pathRect ψ δ 1)) :
    IsCircleWitness b Q c up := by
  classical
  obtain ⟨⟨hε, hη⟩, hemb, hdis, hother, g, hgc, hg0, hg1, hgb, -, hrange⟩ := hc
  have hg : IsStrandWidth g ε η := ⟨hgc, hg0, hg1, hgb⟩
  have hrange' : range (c s) = bandSumSet G s j ψ u₀ w₀ ε η g := hrange
  obtain ⟨hd, F, U, hF, hU, hw⟩ := hwit
  have hB := hG.isBandSystem
  have hbB : ∀ k, ∀ x ∈ b ∪ Q, bandCut G k x = 0 := fun k x hx =>
    bandCut_eq_zero fun ⟨p, hp, he⟩ => hG.notMem k p (abs_lt.2 hp.2) (he ▸ hx)
  -- the cuts of the bands
  let FG : CutFamily S (Fin N) :=
    { curve := fun k => range fun u => G k (u, 0)
      cut := bandCut G
      isCut := fun k => isCutFunction_bandCut hB k
      disjoint := fun k l hkl => disjoint_left.2 fun _ ⟨u, hu⟩ ⟨v, hv⟩ =>
        hkl (hG.eq_of_apply_eq k l _ _ (by norm_num) (by norm_num) (hu.trans hv.symm))
      isConnected := fun k => isConnected_range
        ((hG.isBand k).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)) }
  have hFG : IsWitness FG U b Q := by
    have hsel : ∀ k, ∃ i, F.curve i = range fun u => G k (u, 0) := fun k => by
      have : (range fun u => G k (u, 0)) ∈ range F.curve := by
        rw [hF, ← hcore k]
        exact mem_range_self k
      exact this
    choose σ hσ using hsel
    have hσi : Injective σ := fun k l h => by
      by_contra hkl
      obtain ⟨x, hx⟩ := (F.isConnected (σ k)).nonempty
      exact disjoint_left.1 (FG.disjoint hkl) ((hσ k).subset hx) ((hσ l).subset (h ▸ hx))
    have hrel : ∀ k, ∃ (J : ℤ) (r : C(S, ℝ)), J ≠ 0 ∧
        (∀ x, ∃ z : ℤ, J * bandCut G k x - (F.cut (σ k) x + r x) = z) ∧
        ∀ x ∈ b ∪ Q, J * bandCut G k x = F.cut (σ k) x + r x := by
      intro k
      have hcurve : (⋃ _ : Unit, range fun u => G k (u, 0)) = F.curve (σ k) := by
        rw [iUnion_const, hσ k]
      obtain ⟨J, r, hr, hcoe⟩ := exists_eq_bandCut_add
        (isBandSystem (fun _ : Unit => hG.isBand k) fun _ _ _ _ _ _ _ => rfl)
        (a := F.cut (σ k)) (by rw [hcurve]; exact (F.isCut _).continuousOn)
        (F.isCut _).continuous_coe
      simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, bandCut_single,
        hcurve] at hr hcoe
      refine ⟨J (), -r, fun h0 => ?_, fun x => ?_, fun x hx => ?_⟩
      · have hq := (F.isConnected (σ k)).nonempty
        obtain ⟨q, hq⟩ := hq
        have hzero := F.eq_zero_of_tendsto_combo (Pi.single (σ k) 1) hq isClosed_empty
          (notMem_empty q) (L := r q) ?_
        · simp at hzero
        refine ((r.continuous.tendsto q).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hxc : x ∉ F.curve (σ k) := fun h => hx (Or.inl (F.mem_union.2 ⟨_, h⟩))
        rw [show F.combo (Pi.single (σ k) 1) x = F.cut (σ k) x by
          simp [CutFamily.combo, Pi.single_apply], hr x hxc, h0]
        simp
      · obtain ⟨z, hz⟩ := exists_int_of_coe_eq (hcoe x)
        exact ⟨-z, by simp only [ContinuousMap.neg_apply, Int.cast_neg]; linarith⟩
      · have hxc : x ∉ F.curve (σ k) := fun h => by
          rw [hσ k] at h
          obtain ⟨u, rfl⟩ := h
          exact hG.notMem k _ (by norm_num) hx
        rw [ContinuousMap.neg_apply, hr x hxc]
        ring
    choose J r hJ hmod hexact using hrel
    refine isWitness_of_relation hw hJ (M := fun k => Pi.single (σ k) 1) (r := r)
      (fun k x => ?_) (fun k x hx => ?_) fun u hu => funext fun k => ?_
    · simpa [CutFamily.combo, Pi.single_apply] using hmod k x
    · simpa [CutFamily.combo, Pi.single_apply] using hexact k x hx
    · have := hu (σ k)
      simpa [Pi.single_apply, hσi.eq_iff] using this
  -- a band round the band sum
  have hγ := (hemb s).comp_circleExp (by simp)
  obtain ⟨hsm, hper, hne, hinj⟩ := hγ
  have hKR := disjoint_bandSumRegion hG hψ hg hεδ hη hηδ hψK
  obtain ⟨H, hH, hH0, hHK, -⟩ := exists_isBand (γ := fun _ : Unit => c s ∘ Circle.exp)
    (fun _ => hsm) (fun _ => hper)
    (fun _ t ht => hne t (ContinuousLinearMap.ext_ring ht)) (fun _ => hinj)
    (fun k l hkl => (hkl (Subsingleton.elim k l)).elim) (hb.union hQ).isClosed fun _ => by
      rw [Circle.exp_surjective.range_comp, hrange']
      exact (hKR.mono_right subset_union_right).symm
  have hHs : IsBandSystem H := isBandSystem hH fun k l _ _ _ _ _ => Subsingleton.elim k l
  have hHc : (⋃ k : Unit, range fun u => H k (u, 0)) = bandSumSet G s j ψ u₀ w₀ ε η g := by
    rw [← hrange', ← Circle.exp_surjective.range_comp (c s)]
    ext x
    simp [hH0]
  set A := bandSumCut G s j ψ g η
  have hAcoe : Continuous fun x => (A x : AddCircle (1 : ℝ)) := by
    have : (fun x => (A x : AddCircle (1 : ℝ))) = fun x =>
        (bandCut G s x : AddCircle (1 : ℝ)) + (bandCut G j x : AddCircle (1 : ℝ)) :=
        funext fun x => by
      rw [← AddCircle.coe_add]
      refine coe_eq_of_sub_eq (k := if x ∈ bandSumRegion G j ψ g η then 1 else 0) ?_
      simp only [A, bandSumCut]
      push_cast
      ring
    rw [this]
    exact ((isCutFunction_bandCut hB s).continuous_coe).add
      ((isCutFunction_bandCut hB j).continuous_coe)
  obtain ⟨J, r, hr, hcoe⟩ := exists_eq_bandCut_add hHs (a := A)
    (hHc ▸ continuousOn_bandSumCut hG hψ hg hεδ hη hηδ) hAcoe
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hHc] at hr hcoe
  have hbA : ∀ x ∈ b ∪ Q, A x = 0 := fun x hx => by
    simp only [A, bandSumCut, hbB _ x hx, zero_add]
    exact if_neg fun h => disjoint_left.1 hKR hx (Or.inl h)
  have hbH : ∀ x ∈ b ∪ Q, bandCut H () x = 0 := fun x hx =>
    bandCut_eq_zero fun ⟨p, hp, he⟩ => hHK () p (abs_lt.2 hp.2) (he ▸ hx)
  have hoff : ∀ x ∈ b ∪ Q, x ∉ bandSumSet G s j ψ u₀ w₀ ε η g := fun x hx h =>
    disjoint_left.1 hKR hx (Or.inr h)
  have hJ : J () ≠ 0 := by
    intro h0
    set M : Fin N → ℤ := Pi.single s 1 + Pi.single j 1
    have hcombo : ∀ x, FG.combo M x = bandCut G s x + bandCut G j x := fun x => by
      show ∑ k, (M k : ℝ) * bandCut G k x = _
      simp only [M, Pi.add_apply, Pi.single_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
        Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    have hval : ∀ x, ∃ z : ℤ, r x - (FG.combo M x + U.combo 0 x) = z := fun x => by
      obtain ⟨z, hz⟩ := exists_int_of_coe_eq (hcoe x)
      refine ⟨(if x ∈ bandSumRegion G j ψ g η then 1 else 0) - z, ?_⟩
      simp only [hcombo, CutFamily.combo_zero, Pi.zero_apply, add_zero, A, bandSumCut, h0,
        Int.cast_zero, zero_mul, zero_add] at hz ⊢
      push_cast
      linarith
    have hzero : ∀ x ∈ b ∪ Q, r x - (FG.combo M x + U.combo 0 x) = 0 := fun x hx => by
      have := hr x (hoff x hx)
      rw [hbA x hx, h0] at this
      simp only [hcombo, CutFamily.combo_zero, Pi.zero_apply, add_zero, hbB _ x hx]
      simpa using this.symm
    have hM0 := (hFG M 0 r (isPeriodicLift_of_exists_int hval fun y hy => hzero y (Or.inl hy))
      fun q hq => (hzero q (Or.inr hq)).ge).1
    simpa [M, hψ.ne] using congrFun hM0 s
  -- the cuts of the band sum
  have hcurve : ∀ k, k ≠ s → range (c k) = range fun u => G k (u, 0) := hother
  let F' : CutFamily S (Fin N) :=
    { curve := fun k => range (c k)
      cut := fun k => if k = s then bandCut H () else bandCut G k
      isCut := fun k => by
        by_cases hk : k = s
        · subst hk
          rw [if_pos rfl, hrange', ← hHc, show (⋃ k : Unit, range fun u => H k (u, 0)) =
            range fun u => H () (u, 0) by ext; simp [Unique.exists_iff]]
          exact isCutFunction_bandCut hHs ()
        · rw [if_neg hk, hcurve k hk]
          exact isCutFunction_bandCut hB k
      disjoint := fun k l hkl => hdis hkl
      isConnected := fun k => isConnected_range (hemb k).contMDiff.continuous }
  refine ⟨disjoint_union_right.2 ⟨?_, (disjoint_union_right.1 hd).2⟩, F', U, rfl, hU, ?_⟩
  · refine disjoint_iUnion_right.2 fun k => ?_
    by_cases hk : k = s
    · rw [hk, hrange']
      exact hKR.mono_right subset_union_right
    · rw [hcurve k hk, ← hcore k]
      exact (disjoint_union_right.1 hd).1.mono_right (subset_iUnion (fun i => range (a i)) k)
  refine isWitness_of_relation hFG (N := fun k => if k = s then J () else 1)
    (fun k => by split_ifs <;> simp [hJ])
    (M := fun k => if k = s then Pi.single s 1 + Pi.single j 1 else Pi.single k 1)
    (r := fun k => if k = s then -r else 0) (fun k x => ?_) (fun k x hx => ?_) fun u hu => ?_
  · by_cases hk : k = s
    · obtain ⟨z, hz⟩ := exists_int_of_coe_eq (hcoe x)
      refine ⟨(if x ∈ bandSumRegion G j ψ g η then 1 else 0) - z, ?_⟩
      show _ * (if k = s then bandCut H () else bandCut G k) x - _ = _
      simp [hk, CutFamily.combo, FG, Pi.single_apply, A, bandSumCut, Finset.sum_add_distrib,
        add_mul] at hz ⊢
      linarith
    · exact ⟨0, by simp [F', FG, hk, CutFamily.combo, Pi.single_apply]⟩
  · by_cases hk : k = s
    · have := hr x (hoff x hx)
      rw [hbA x hx, hbH x hx] at this
      show _ * (if k = s then bandCut H () else bandCut G k) x = _
      simp [hk, CutFamily.combo, FG, Pi.single_apply, hbH x hx, hbB _ x hx] at this ⊢
      linarith
    · simp [F', FG, hk, CutFamily.combo, Pi.single_apply]
  · have hus : u s = 0 := by
      have := hu s
      rw [Finset.sum_eq_single s (fun k _ hk => by simp [hk, Ne.symm hk]) (by simp)] at this
      simpa [hψ.ne] using this
    funext k
    by_cases hk : k = s
    · rw [hk, hus]; rfl
    · have := hu k
      rw [Finset.sum_eq_single k (fun l _ hl => by
        by_cases hls : l = s
        · simp [hls, hus]
        · simp [hls, Ne.symm hl]) (by simp)] at this
      simpa [hk] using this

end FloerTheory.BorderedUniqueness.Lower

end
