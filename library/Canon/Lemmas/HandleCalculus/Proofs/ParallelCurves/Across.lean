/-
The far circle of a crossed annulus is carried next to the near one.
-/
import Canon.Bridge.Proofs.HandleCalculus.ParallelCurves.Annulus
import Canon.Bridge.Proofs.HandleCalculus.ParallelCurves.Keeping
import Canon.Bridge.Proofs.Waldhausen.DiagonalPairs

/-!
# Moving a curve across an annulus

Two annuli leave a curve on the same side, and a second curve meets the first one in one fibre.
Seen in the first annulus the circles of the second one near the common curve are graphs over the
angle.  A motion along the fibres carries such a graph to a parallel of the far circle of the first
annulus, and a motion along the fibres of a band about this circle carries the parallel to it.
Both keep the second curve and move no point of the common one.

## Main results

* `HandleCalculus.exists_isBandOn_of_crossing`: the band about a circle of the annulus;
* `HandleCalculus.exists_isotopy_across`: the motion.
-/

open Set Function Filter Module Metric Canon Canon.CodeValue
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus

/-- A curve in the plane which turns all the way and has period one up to the translation by one
is a graph over the first axis. -/
theorem exists_graph_eq {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφ1 : ∀ x, φ (x + 1) = φ x + 1) (hψ1 : Periodic ψ 1) (hd : ∀ x, 0 < deriv φ x) :
    ∃ f, ContDiff ℝ ∞ f ∧ Periodic f 1 ∧ ∀ x, f (φ x) = ψ x := by
  have hs := surjective_of_apply_add_one hφ1 hφ.continuous
  set Φ := (strictMono_of_deriv_pos hd).orderIsoOfSurjective φ hs
  have hΦ : ∀ x, Φ.symm (φ x) = x := Φ.symm_apply_apply
  refine ⟨ψ ∘ Φ.symm, hψ.comp (Φ.toHomeomorph.contDiff_symm_deriv (fun x => (hd x).ne')
    (fun x => (hφ.differentiable (by simp) x).hasDerivAt) hφ), fun y => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    rw [← hφ1, comp_apply, comp_apply, hΦ, hΦ, hψ1]
  · rw [comp_apply, hΦ]

variable {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {A A' : Circle × ℝ → F}

/-- Near its first circle an annulus is a band on a strip. -/
theorem exists_isBandOn_turnChart
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ IsBandOn (EuclideanSpace ℝ (Fin 2)) (turnChart A) w := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set Circle),
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (z, s) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun z _ => by
      obtain ⟨Φ, hΦ, he⟩ := hA ⟨(z, 0), mem_univ _, le_rfl, zero_le_one⟩
      have : ∀ᶠ p : ℝ × Circle in 𝓝 (0, z), (p.2, p.1) ∈ Φ.source :=
        continuous_swap.continuousAt.eventually (Φ.open_source.mem_nhds hΦ)
      filter_upwards [this] with p hp
      exact IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hp, he⟩
  obtain ⟨r, hr, hrA⟩ := Metric.eventually_nhds_iff.1 hev
  have hper : ∀ x s, turnChart A (x + 1, s) = turnChart A (x, s) := fun x s => by
    simp only [turnChart, mul_add, mul_one, Circle.periodic_exp (2 * π * x)]
  have hsm : ∀ q ∈ strip (min r 1), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (turnChart A) q :=
    fun q hq => by
    have h₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ)) ∞
        (Prod.map (fun s => Circle.exp (2 * π * s)) id : ℝ × ℝ → Circle × ℝ) :=
      (Manifold.isLocalDiffeomorph_circleExp_mul (by positivity)).contMDiff.prodMap contMDiff_id
    have h := ContMDiffAt.comp q (g := A)
      (hrA (by simpa [Real.dist_eq] using lt_of_lt_of_le hq (min_le_left r 1))
        (Circle.exp (2 * π * q.1)) (mem_univ _)) (h₁ q)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  obtain ⟨w, hw, hwr, hb⟩ := exists_isBandOn_of_core (lt_min hr one_pos) hper hsm
    (fun x y h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst
        (hAi ⟨mem_univ _, le_rfl, zero_le_one⟩ ⟨mem_univ _, le_rfl, zero_le_one⟩ h)).symm
      have h2 : (0 : ℝ) < 2 * π := by positivity
      exact ⟨m, by nlinarith⟩)
    fun x => bijective_differential_turnChart hA (q := (x, 0)) ⟨le_rfl, zero_le_one⟩
  exact ⟨w, hw, hwr.trans (min_le_right _ _), hb⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Between its two circles an annulus is a band on a strip. -/
theorem isBandOn_turnChart_add
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) :
    IsBandOn (EuclideanSpace ℝ (Fin 2)) (fun q => turnChart A (q + (0, 1 / 2))) (1 / 2) := by
  have hI : ∀ q ∈ strip (1 / 2), (q + (0, 1 / 2)).2 ∈ Icc (0 : ℝ) 1 := fun q hq => by
    have := abs_lt.1 (show |q.2| < 1 / 2 from hq)
    constructor <;> simp <;> linarith
  have ht : ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => q + (0, 1 / 2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := fun q => (hasFDerivAt_id q).add_const _
  refine ⟨by norm_num, fun q hq => ?_, fun x s => ?_, fun p hp q hq h => ?_, fun q hq => ?_⟩
  · exact ContMDiffAt.comp (g := turnChart A) (f := fun q : ℝ × ℝ => q + (0, 1 / 2)) q
      (isLocalDiffeomorphAt_turnChart hA (hI q hq)).contMDiffAt
      (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  · simp only [turnChart, Prod.mk_add_mk, add_zero, mul_add, mul_one,
      Circle.periodic_exp (2 * π * x)]
  · have h' := hAi ⟨mem_univ _, hI p hp⟩ ⟨mem_univ _, hI q hq⟩ h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h').symm
    have h2 : (0 : ℝ) < 2 * π := by positivity
    exact ⟨by simpa using congrArg Prod.snd h', m, by simp at hm; nlinarith⟩
  · change Bijective (mfderiv _ _ (turnChart A ∘ fun q : ℝ × ℝ => q + (0, 1 / 2)) q)
    rw [mfderiv_comp q ((isLocalDiffeomorphAt_turnChart hA (hI q hq)).mdifferentiableAt (by simp))
      (ht q).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (ht q).fderiv]
    exact bijective_differential_turnChart hA (hI q hq)

omit [T2Space F] in
/-- Two bands with one core whose fibres over zero have common points as near to the core as one
likes, on their positive sides, lie on the same side: the parallels of one of them near the core
are graphs above it in the other. -/
theorem exists_graph_of_isAnnularBand {e e' : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (he' : IsAnnularBand (𝓡 2) e')
    (hcore : range (fun x : ℝ => e' (x, 0)) = range fun x : ℝ => e (x, 0))
    (hdir : ∀ ε > 0, ∃ s ∈ Ioo 0 ε, ∃ s' > 0, e' (0, s) = e (0, s')) :
    ∃ r > 0, ∀ s ∈ Ioo 0 r, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Periodic f 1 ∧ (∀ x, 0 < f x) ∧
      range (fun x => e' (x, s)) = range fun x => e (x, f x) := by
  obtain ⟨σ, τ, hσ, hτ, f, δ, hδ, hfs, hef, hfp, hf0, hfx, hft⟩ :=
    he'.exists_oriented_transition he hcore
  have hop : IsOpen {q : ℝ × ℝ | |q.2| < δ} := isOpen_lt continuous_snd.abs continuous_const
  have hfc := hfs.continuousOn_fderiv_of_isOpen hop (by simp)
  have hper : ∀ q, fderiv ℝ f (q + (1, 0)) = fderiv ℝ f q := fun q => by
    rw [← fderiv_comp_add_right, show (fun q => f (q + (1, 0))) = fun q => f q + (1, 0) from
      funext hfp, fderiv_add_const]
  have hfr : ∀ x s, fderiv ℝ f (Int.fract x, s) = fderiv ℝ f (x, s) := fun x s => by
    have h := (show Periodic (fderiv ℝ f) ((1 : ℝ), (0 : ℝ)) from hper).zsmul (-⌊x⌋) (x, s)
    rw [← h]
    congr 1
    ext <;> simp [Int.fract, sub_eq_add_neg]
  obtain ⟨r, hr, hrW⟩ := exists_pos_forall_mem_strip
    (((hfc.clm_apply continuousOn_const).fst.prodMk
      (hfc.clm_apply continuousOn_const).snd).isOpen_inter_preimage hop
        (isOpen_Ioi.prod isOpen_Ioi : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))))
    (fun x s h => by simpa [hfr] using h)
    fun x => (⟨by simp [hδ], hfx x, hft x⟩ : ((x, 0) : ℝ × ℝ) ∈ {q : ℝ × ℝ | |q.2| < δ} ∩
      (fun q => ((fderiv ℝ f q (1, 0)).1, (fderiv ℝ f q (0, 1)).2)) ⁻¹' (Ioi 0 ×ˢ Ioi 0))
  have hfd : ∀ x s, |s| ≤ r → HasFDerivAt f (fderiv ℝ f (x, s)) (x, s) := fun x s hs =>
    ((hfs.contDiffAt (hop.mem_nhds (hrW x s hs).1)).differentiableAt (by simp)).hasFDerivAt
  have hdx : ∀ x s, |s| ≤ r → HasDerivAt (fun y => (f (y, s)).1) (fderiv ℝ f (x, s) (1, 0)).1 x :=
    fun x s hs => ((hfd x s hs).comp_hasDerivAt (f := fun y : ℝ => ((y, s) : ℝ × ℝ)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x s))).fst
  have hds : ∀ x s, |s| ≤ r → HasDerivAt (fun t => (f (x, t)).2) (fderiv ℝ f (x, s) (0, 1)).2 s :=
    fun x s hs => ((hfd x s hs).comp_hasDerivAt (f := fun t : ℝ => ((x, t) : ℝ × ℝ)) s
      ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))).snd
  have hmono : ∀ x, StrictMonoOn (fun t => (f (x, t)).2) (Icc (-r) r) := fun x =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hds x s (abs_le.2 hs)).continuousAt.continuousWithinAt) fun s hs => by
        have hs' : |s| ≤ r := abs_le.2 (interior_subset hs : s ∈ Icc (-r) r)
        rw [(hds x s hs').deriv]
        exact (hrW x s hs').2.2
  obtain rfl : τ = 1 := hτ.resolve_right fun h => by
    obtain ⟨s, hs, s', hs', h'⟩ := hdir r hr
    have h₁ := hef (0, -s) (hrW 0 (-s) (by rw [abs_neg, abs_of_pos hs.1]; exact hs.2.le)).1
    rw [h] at h₁
    simp only [mul_zero, neg_mul, one_mul, neg_neg] at h₁
    have h₂ : (f (0, -s)).2 = s' := (he.injective_mod _ _ (h₁.trans h')).1
    have h₃ := hmono 0 ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith, hr.le⟩
      (show -s < 0 by linarith [hs.1])
    simp only [hf0, h₂] at h₃
    linarith
  refine ⟨r, hr, fun s hs => ?_⟩
  have hs' : |s| ≤ r := by rw [abs_of_pos hs.1]; exact hs.2.le
  have hsm : ContDiff ℝ ∞ fun x => f (x, s) :=
    hfs.comp_contDiff (contDiff_id.prodMk contDiff_const) fun x => (hrW x s hs').1
  have hp : ∀ x, f (x + 1, s) = f (x, s) + (1, 0) := fun x => by
    rw [← hfp]
    congr 1
    ext <;> simp
  have hp1 : ∀ x, (f (x + 1, s)).1 = (f (x, s)).1 + 1 := fun x => by simp [hp]
  obtain ⟨g, hg, hg1, hgf⟩ := exists_graph_eq hsm.fst hsm.snd hp1 (fun x => by simp [hp])
    fun x => by rw [(hdx x s hs').deriv]; exact (hrW x s hs').2.1
  have hsurj := surjective_of_apply_add_one hp1 hsm.fst.continuous
  refine ⟨g, hg, hg1, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    have h := hmono x ⟨by linarith, hr.le⟩ ⟨by linarith [hs.1], hs.2.le⟩ hs.1
    simpa only [hf0, hgf] using h
  · have hσ' : Surjective fun x : ℝ => σ * x :=
      (Equiv.mulLeft₀ σ (by rcases hσ with rfl | rfl <;> norm_num)).surjective
    refine (hσ'.range_comp fun x => e' (x, s)).symm.trans
      ((congrArg range (funext fun x => ?_)).trans (hsurj.range_comp fun x => e (x, g x)))
    simpa only [comp_apply, hgf, one_mul] using (hef (x, s) (hrW x s hs').1).symm

omit [T2Space F] in
/-- The case of bands on strips. -/
theorem exists_graph_of_common_fibre {e e' : ℝ × ℝ → F} {w w' : ℝ}
    (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    (he' : IsBandOn (EuclideanSpace ℝ (Fin 2)) e' w')
    (hcore : range (fun x : ℝ => e' (x, 0)) = range fun x : ℝ => e (x, 0))
    (hdir : ∀ ε > 0, ∃ s ∈ Ioo 0 ε, ∃ s' ∈ Ioo 0 ε, e' (0, s) = e (0, s')) :
    ∃ r > 0, r ≤ w' ∧ ∀ s ∈ Ioo 0 r, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Periodic f 1 ∧
      (∀ x, f x ∈ Ioo 0 w) ∧ range (fun x => e' (x, s)) = range fun x => e (x, f x) := by
  have hpos : ∀ {v s : ℝ}, 0 < v → 0 < s → squeezeLine v s ∈ Ioo 0 v := fun {v s} hv hs =>
    ⟨squeezeLine_zero v ▸ strictMono_squeezeLine hv hs, (abs_lt.1 (abs_squeezeLine_lt hv s)).2⟩
  have hsq : ∀ {v h : ℝ}, 0 < v → h ∈ Ioo 0 v → ∃ s > 0, squeezeLine v s = h :=
    fun {v h} hv hh => by
    have hs := squeezeLine_tan hv (r := h) (by rw [abs_of_pos hh.1]; exact hh.2)
    exact ⟨_, (strictMono_squeezeLine hv).lt_iff_lt.1
      (by rw [squeezeLine_zero, hs]; exact hh.1), hs⟩
  obtain ⟨r, hr, hgraph⟩ := exists_graph_of_isAnnularBand he.isBand_squeezeLine.1
    he'.isBand_squeezeLine.1 (by simpa only [squeezeLine_zero] using hcore) fun ε hε => by
      obtain ⟨h, hh, h', hh', e⟩ := hdir _ (lt_min (hpos he'.pos hε).1 he.pos)
      have hε' := hh.2.trans_le (min_le_left _ _)
      obtain ⟨s, hs, rfl⟩ := hsq he'.pos ⟨hh.1, hε'.trans (hpos he'.pos hε).2⟩
      obtain ⟨s', hs', rfl⟩ := hsq he.pos ⟨hh'.1, hh'.2.trans_le (min_le_right _ _)⟩
      exact ⟨s, ⟨hs, (strictMono_squeezeLine he'.pos).lt_iff_lt.1 hε'⟩, s', hs', e⟩
  refine ⟨_, (hpos he'.pos hr).1, (hpos he'.pos hr).2.le, fun s hs => ?_⟩
  obtain ⟨s, hs0, rfl⟩ := hsq he'.pos ⟨hs.1, hs.2.trans (hpos he'.pos hr).2⟩
  obtain ⟨f, hf, hf1, hf0, hfr⟩ :=
    hgraph s ⟨hs0, (strictMono_squeezeLine he'.pos).lt_iff_lt.1 hs.2⟩
  exact ⟨_, (contDiff_squeezeLine w).comp hf, fun x => congrArg (squeezeLine w) (hf1 x),
    fun x => hpos he.pos (hf0 x), hfr⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- Through the crossing with the first circle of the annulus the curve runs into the annulus,
along its fibre, or out of it. -/
theorem exists_direction
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) {a : SimpleClosedCurve (𝓡 2) F}
    (ha : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1))
    (h0 : a 0 = A (1, 0)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ δ > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ h ∈ Ioo 0 δ, a (ε * s) = A (1, h) := by
  obtain ⟨t₀, t₁, H, hlt, hlt1, hHc, hmaps, hval, hends⟩ := exists_arcTimes hA hAi a ha
  have hA0 : ∀ h, turnChart A (0, h) = A (1, h) := fun h => by simp [turnChart]
  obtain ⟨ε, t, hε, ht, htI, hI⟩ : ∃ ε t : ℝ, (ε = 1 ∨ ε = -1) ∧ H t = 0 ∧ t ∈ Icc t₀ t₁ ∧
      ∀ s ∈ Ioo 0 (t₁ - t₀), t + ε * s ∈ Icc t₀ t₁ := by
    rcases hends with h | h
    · exact ⟨1, t₀, .inl rfl, h.1, left_mem_Icc.2 hlt.le, fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    · exact ⟨-1, t₁, .inr rfl, h.2, right_mem_Icc.2 hlt.le, fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  obtain ⟨m, hm⟩ := a.injective_mod 0 t (by rw [h0, ← hval t htI, ht, hA0])
  have hshift : ∀ s, a (t + ε * s) = a (ε * s) := fun s => by
    rw [hm, zero_add, add_comm]
    simpa using a.periodic.int_mul m (ε * s)
  have hev := Ioo_mem_nhdsGT (sub_pos.2 hlt)
  have hlim : Tendsto (fun s => H (t + ε * s)) (𝓝[>] 0) (𝓝 (H t)) :=
    (hHc t htI).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 t
        (by simp)).mono_left nhdsWithin_le_nhds, eventually_of_mem hev hI⟩)
  rw [ht] at hlim
  refine ⟨ε, hε, fun δ hδ => ?_⟩
  filter_upwards [hev, hlim.eventually (Iio_mem_nhds hδ)] with s hs hsδ
  have hs' := hval _ (hI s hs)
  rw [hA0, hshift] at hs'
  refine ⟨_, ⟨(hmaps (hI s hs)).1.lt_of_ne fun h => ?_, hsδ⟩, hs'.symm⟩
  rw [← h, ← h0] at hs'
  obtain ⟨n, hn⟩ := a.injective_mod _ _ hs'
  rw [zero_add] at hn
  have hn0 : n = 0 := int_eq_zero_of_abs_lt (by
    rw [← hn, abs_mul, abs_of_pos hs.1]
    rcases hε with rfl | rfl <;> simp <;> linarith [hs.2])
  rcases hε with rfl | rfl <;> simp [hn0, hs.1.ne'] at hn

/-- **A band across an annulus.**  The first circle of an annulus which the curve `a` meets in one
fibre is the core of a band whose fibre over zero runs along `a`, into the annulus on its positive
side. -/
theorem exists_isBandOn_of_crossing (o : ManifoldOrientation (𝓡 2) F)
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) {a : SimpleClosedCurve (𝓡 2) F}
    (ha : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1))
    {U : Set F} (hU : IsOpen U) (hAU : (range fun z => A (z, 0)) ⊆ U) :
    ∃ (e : ℝ × ℝ → F) (w : ℝ), IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧ e '' strip w ⊆ U ∧
      (∀ x, e (x, 0) = turnChart A (x, 0)) ∧
      a.range ∩ e '' strip w = (fun s => e (0, s)) '' Ioo (-w) w ∧
      ∀ δ > 0, ∃ s ∈ Ioo 0 δ, ∃ h ∈ Ioo 0 δ, e (0, s) = A (1, h) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨s₀, hs₀⟩ := (ha.ge ⟨(1, 0), ⟨rfl, h01⟩, rfl⟩).2
  obtain ⟨c, hc, hcr, -⟩ := a.exists_shift s₀
  have hc0 : c 0 = A (1, 0) := by rw [hc, zero_add]; exact hs₀
  obtain ⟨ε, hε, hdir⟩ := exists_direction hA hAi (hcr ▸ ha) hc0
  -- the curve, run through so that it enters the annulus
  have hu : SimpleClosedCurve.IsParameterChange fun t => ε * t := by
    refine ⟨contDiff_const.mul contDiff_id, fun t => ?_, ?_⟩
    · rw [deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
      rcases hε with rfl | rfl <;> norm_num
    · rcases hε with rfl | rfl
      · exact ⟨1, .inl rfl, fun t => by push_cast; ring⟩
      · exact ⟨-1, .inr rfl, fun t => by push_cast; ring⟩
  set y := c.reparam _ hu
  have hy : ∀ t, y t = c (ε * t) := fun t => rfl
  have hyr : y.range = a.range := (c.range_reparam hu).trans hcr
  obtain ⟨b, hb, hbv⟩ := exists_graphCurve hA hAi (φ := id) (η := fun _ => 0) contDiff_id
    contDiff_const (fun _ => rfl) (fun _ => rfl) (fun x => by simp) fun _ => h01
  obtain ⟨hyb, hone⟩ := isTransverse_graphCurve hA hAi (hyr ▸ ha) (φ := id) (η := fun _ => 0) rfl
    (fun _ => rfl) (fun x => by simp) (fun _ => h01) hb hbv
  have h0 : y 0 = b 0 := by rw [hy, hb, mul_zero, hc0]; simp [turnChart]
  obtain ⟨e, w, -, hf, hcore, heU⟩ := exists_isFibredBand o h0 hyb (fun s t h => by
      obtain ⟨m, rfl⟩ := hone s t h
      obtain ⟨n, hn⟩ := y.injective_mod 0 s
        (h0.trans (((by simpa using b.periodic.int_mul m 0) : b m = b 0).symm.trans h.symm))
      exact ⟨n, hn.trans (zero_add _)⟩) hU (by
      rintro _ ⟨x, rfl⟩
      exact hAU ⟨_, (hb x).symm⟩)
  refine ⟨e, w, hf.band, heU, fun x => (hcore x).trans (hb x), ?_, fun δ hδ => ?_⟩
  · rw [← hyr]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨t, rfl⟩, ht⟩
      obtain ⟨s, hs, hse⟩ := hf.exists_of_mem_strip ht
      exact ⟨s, abs_lt.1 hs, hse.symm⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨⟨s, (hf.fibre s (abs_lt.2 hs)).symm⟩, (0, s), abs_lt.2 hs, rfl⟩
  · obtain ⟨s, ⟨h, hh, hs⟩, hsw⟩ := ((hdir δ hδ).and
      (Ioo_mem_nhdsGT (lt_min hδ hf.band.pos))).exists
    refine ⟨s, ⟨hsw.1, hsw.2.trans_le (min_le_left _ _)⟩, h, hh, ?_⟩
    rw [hf.fibre s (by rw [abs_of_pos hsw.1]; exact hsw.2.trans_le (min_le_right _ _)), hy, hs]

/-- **The motion across an annulus.**  The annuli `A` and `A'` leave one curve on the same side,
and `A` meets the curve `a` in one fibre.  Then a circle of `A'` near the common curve is carried
to the far circle of `A` by a map isotopic to the identity which keeps `a` and the common
curve. -/
theorem exists_isotopy_across (o : ManifoldOrientation (𝓡 2) F)
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1))
    (hA' : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A' (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi' : InjOn A' (univ ×ˢ Icc (0 : ℝ) 1)) {a : SimpleClosedCurve (𝓡 2) F}
    (ha : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1))
    (hcore : range (fun z => A' (z, 0)) = range fun z => A (z, 0))
    (hdir : ∀ ε > 0, ∃ h ∈ Ioo 0 ε, ∃ h' ∈ Ioo 0 ε, A' (1, h) = A (1, h'))
    {U : Set F} (hU : IsOpen U) (hAU : A '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ U) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ h, IsIsotopicToIdIn (𝓡 2) (U \ range fun z => A (z, 0)) h ∧
      h '' range (fun z => A' (z, r)) = range (fun z => A (z, 1)) ∧ h '' a.range = a.range := by
  have hrange : ∀ (B : Circle × ℝ → F) (h : ℝ),
      range (fun x : ℝ => turnChart B (x, h)) = range fun z => B (z, h) := fun B h => by
    have hs : Surjective fun x : ℝ => Circle.exp (2 * π * x) := fun z => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective z
      exact ⟨x / (2 * π), congrArg Circle.exp (by field_simp)⟩
    exact hs.range_comp fun z => B (z, h)
  have h0 : ∀ (B : Circle × ℝ → F) (h : ℝ), turnChart B (0, h) = B (1, h) := fun B h => by
    simp [turnChart]
  -- the annulus from its far circle
  set B : Circle × ℝ → F := fun p => A (p.1, 1 - p.2) with hBdef
  have hI : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun {s} hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let ν : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := ⟨Equiv.subLeft 1, (contDiff_const.sub contDiff_id).contMDiff,
    (contDiff_neg.add contDiff_const).contMDiff⟩
  have hB : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ B (univ ×ˢ Icc (0 : ℝ) 1) := fun p =>
    (((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr ν).isLocalDiffeomorph p.1).comp (𝓡 2) F
      (hA ⟨(p.1.1, 1 - p.1.2), mem_univ _, hI p.2.2⟩)
  have hBi : InjOn B (univ ×ˢ Icc (0 : ℝ) 1) := fun p hp q hq h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hAi ⟨mem_univ _, hI hp.2⟩ ⟨mem_univ _, hI hq.2⟩ h)
    exact Prod.ext h₁ (sub_right_injective h₂)
  have hBim : ∀ S : Set Circle, B '' (S ×ˢ Icc (0 : ℝ) 1) = A '' (S ×ˢ Icc (0 : ℝ) 1) := fun S => by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, 1 - p.2), ⟨hp.1, hI hp.2⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, 1 - p.2), ⟨hp.1, hI hp.2⟩, by simp [hBdef]⟩
  obtain ⟨β, -, hβ, -⟩ := exists_circleCurve hA hAi (left_mem_Icc.2 zero_le_one) 1
  have hoff : ∀ z : Circle, ∀ t ∈ Ioc (0 : ℝ) 1, A (z, t) ∈ U \ range fun z => A (z, 0) :=
    fun z t ht => ⟨hAU ⟨_, ⟨mem_univ _, Ioc_subset_Icc_self ht⟩, rfl⟩, fun ⟨z', hz⟩ =>
      ht.1.ne (Prod.mk.inj (hAi ⟨mem_univ _, le_rfl, zero_le_one⟩
        ⟨mem_univ _, Ioc_subset_Icc_self ht⟩ hz)).2⟩
  obtain ⟨e, w₁, he, heU, hec, hea, hed⟩ := exists_isBandOn_of_crossing o hB hBi
    (by rw [hBim, hBim]; exact ha) (hU.sdiff (hβ ▸ β.isCompact_range.isClosed)) (by
      rintro _ ⟨z, rfl⟩
      exact hoff z _ (by simp))
  -- a parallel of the far circle and the circles near the common curve are graphs
  obtain ⟨w, -, hw1, hb⟩ := exists_isBandOn_turnChart hA hAi
  obtain ⟨w', -, -, hb'⟩ := exists_isBandOn_turnChart hA' hAi'
  obtain ⟨v, -, hv1, hbB⟩ := exists_isBandOn_turnChart hB hBi
  obtain ⟨r₁, hr₁, hr₁w, hgraph₁⟩ := exists_graph_of_common_fibre hbB he (by simp only [hec])
    fun ε hε => by simpa only [h0] using hed ε hε
  obtain ⟨r₀, hr₀, -, hgraph⟩ := exists_graph_of_common_fibre hb hb' (by rw [hrange, hrange, hcore])
    fun ε hε => by simpa only [h0] using hdir ε hε
  obtain ⟨s, hs⟩ := nonempty_Ioo.2 hr₁
  obtain ⟨g, hg, hg1, hgv, hgr⟩ := hgraph₁ s hs
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨f, hf, hf1, hfw, hfr⟩ := hgraph r hr
  -- the two motions
  have hb₀ := isBandOn_turnChart_add hA hAi
  obtain ⟨k, hk, hkm, hka⟩ := exists_isotopy_graph hb₀ (hf.sub (contDiff_const (c := 1 / 2)))
    ((contDiff_const (c := 1 / 2)).sub hg) (fun x => by simp only [hf1 x])
    (fun x => by simp only [hg1 x]) (fun x => abs_lt.2 ⟨by linarith [(hfw x).1], by
      linarith [(hfw x).2]⟩) (fun x => abs_lt.2 ⟨by linarith [(hgv x).2], by linarith [(hgv x).1]⟩)
    (S := a.range) (by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨t, ht⟩, q, hq, rfl⟩
        have hq' := abs_lt.1 (show |q.2| < 1 / 2 from hq)
        obtain ⟨m, hm⟩ := exists_int_of_apply_eq_turnChart hAi ha
          ⟨by simp; linarith, by simp; linarith⟩ ht
        have hm' : q.1 = 0 + m := by simpa using hm
        exact ⟨q.2, hq', (hb₀.apply_add_int 0 q.2 m).symm.trans (by rw [← hm'])⟩
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨?_, (0, t), abs_lt.2 ht, rfl⟩
        have := (ha.ge ⟨(1, t + 1 / 2), ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩).2
        rw [← h0 A] at this
        simpa using this)
  obtain ⟨l, hl, hlm, hla⟩ := exists_isotopy_graph he (f := fun _ => s) (g := fun _ => 0)
    contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
    (fun _ => by rw [abs_of_pos hs.1]; exact hs.2.trans_le hr₁w)
    (fun _ => by simpa using he.pos) hea
  refine ⟨l ∘ k, (hl.mono heU).comp (hk.mono ?_), ?_, by rw [image_comp, hka, hla]⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hq' := abs_lt.1 (show |q.2| < 1 / 2 from hq)
    exact hoff _ _ ⟨by simp; linarith, by simp; linarith⟩
  · have h₁ : ∀ x, k (turnChart A (x, f x)) = turnChart B (x, g x) := fun x => by
      have := hkm x
      simp only [Prod.mk_add_mk, add_zero, sub_add_cancel] at this
      rw [this]
      simp only [turnChart, hBdef]
      congr 2
      ring
    rw [← hrange, hfr, image_comp, ← range_comp]
    simp only [comp_def, h₁]
    rw [← hgr, ← range_comp]
    simp only [comp_def, hlm, hec, hrange, hBdef, sub_zero]

end HandleCalculus

end
