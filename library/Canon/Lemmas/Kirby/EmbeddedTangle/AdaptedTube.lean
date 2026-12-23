/-
Tubes around flat annuli that are adapted to disks.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.FlatDisks
import Canon.Lemmas.Kirby.EmbeddedTangle.Heights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.Lift

/-!
# Tubes adapted to disks

An annulus to which the blackboard framing is normal leads from a closed component of a Kirby tangle
to a parallel of it.  Where it meets the disks of the Kirby tangle, these become cross-sections of a
tube round the annulus.

## Main results

* `Kirby.exists_graph_disk`: a disk is a graph near a segment in it.
* `Kirby.CubeTangle.IsParallel.exists_tube`: **tubes adapted to disks**.
-/

open Set Function Filter Metric Topology Manifold
open FieldTheoryResults.Orbifold.Rigidity (exists_contDiff_eventuallyEq)
open scoped ContDiff

noncomputable section

namespace Kirby

/-- **A disk is a graph near a segment.**  In the coordinates `T` the disk `Δ` contains the segment
`t = t₀`, `0 ≤ u ≤ 1`, `w = 0`, along which it is transversal to the first coordinate.  Near the
segment it is the graph of a function over the last two coordinates. -/
theorem exists_graph_disk {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hT : ContDiff ℝ ∞ T)
    {Δ : ℂ → ℝ × ℝ × ℝ} (hΔ : ContDiff ℝ ∞ Δ) (hΔi : InjOn Δ (closedBall 0 1))
    (hΔd : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ Δ w)) {t₀ : ℝ}
    (hσ : ∀ u ∈ Icc (0 : ℝ) 1, ∃ w ∈ ball (0 : ℂ) 1, Δ w = T (t₀, u, 0) ∧
      fderiv ℝ T (t₀, u, 0) (1, 0, 0) ∉ range (fderiv ℝ Δ w)) :
    ∃ h : ℝ × ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ u ∈ Icc (0 : ℝ) 1, h (u, 0) = 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 (t₀, u, 0), T q ∈ Δ '' closedBall 0 1 ↔
        q.1 = t₀ + h q.2 := by
  let ι : ℂ →L[ℝ] ℝ × ℝ × ℝ := Complex.reCLM.prod (Complex.imCLM.prod 0)
  have hι : ∀ w, diskTube Δ (ι w) = Δ w := fun w => by
    simp [diskTube, planeCLM_apply, ι]
  have hD := contDiff_diskTube hΔ
  have hDd := hD.differentiable (by simp)
  have hDι : ∀ w v, fderiv ℝ (diskTube Δ) (ι w) (ι v) = fderiv ℝ Δ w v := fun w v => by
    have h1 := ((hDd (ι w)).hasFDerivAt.comp w ι.hasFDerivAt).congr_of_eventuallyEq
      (f₁ := Δ) (Eventually.of_forall fun w => (hι w).symm)
    rw [h1.fderiv]
    rfl
  obtain ⟨Ω, hΩ, hKΩ, hΩi, -, hΩb⟩ := exists_isOpen_embedded hD isCompact_flatDisk isOpen_univ
    (by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
      exact congrArg ι (hΔi hw hw' ((hι w).symm.trans (h.trans (hι w')))))
    (fun _ _ => mem_univ _) (by
      rintro _ ⟨w, hw, rfl⟩
      exact (det_fderiv_diskTube_pos hΔ rfl (hΔd _ hw)).ne')
  have hιΩ : ∀ w ∈ closedBall (0 : ℂ) 1, ι w ∈ Ω := fun w hw => hKΩ ⟨w, hw, rfl⟩
  obtain ⟨hDΩ, hg⟩ := contDiffOn_invFunOn_of_bijective_fderiv hΩ hD.contDiffOn hΩi hΩb
  have hgι : ∀ w ∈ closedBall (0 : ℂ) 1, invFunOn (diskTube Δ) Ω (Δ w) = ι w := fun w hw => by
    rw [← hι]
    exact hΩi.leftInvOn_invFunOn (hιΩ w hw)
  set g := invFunOn (diskTube Δ) Ω
  -- the distance from the disk
  have hσc : IsCompact ({t₀} ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) :=
    isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)
  have hW : IsOpen (T ⁻¹' (diskTube Δ '' Ω)) := hDΩ.preimage hT.continuous
  have hσW : {t₀} ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ T ⁻¹' (diskTube Δ '' Ω) := by
    rintro ⟨_, u, _⟩ ⟨rfl, hu, rfl⟩
    obtain ⟨w, hw, h1, -⟩ := hσ u hu
    exact ⟨ι w, hιΩ w (ball_subset_closedBall hw), (hι w).trans h1⟩
  obtain ⟨ρ, hρ, hρe⟩ := exists_contDiff_eventuallyEq hσc.isClosed hW hσW
    (f := fun q => (g (T q)).2.2) (hg.comp hT.contDiffOn fun q hq => hq).snd.snd
  have hρ0 : ∀ u ∈ Icc (0 : ℝ) 1, ρ (t₀, u, 0) = 0 := fun u hu => by
    obtain ⟨w, hw, h1, -⟩ := hσ u hu
    have h2 : ρ (t₀, u, 0) = (g (T (t₀, u, 0))).2.2 := (hρe (t₀, u, 0) ⟨rfl, hu, rfl⟩).self_of_nhds
    rw [h2, ← h1, hgι w (ball_subset_closedBall hw)]
    rfl
  have hρd : ∀ u ∈ Icc (0 : ℝ) 1, fderiv ℝ ρ (t₀, u, 0) (1, 0, 0) ≠ 0 := fun u hu h0 => by
    obtain ⟨w, hw, h1, h2⟩ := hσ u hu
    have hw' := ball_subset_closedBall hw
    have h3 : T (t₀, u, 0) ∈ diskTube Δ '' Ω := hσW ⟨rfl, hu, rfl⟩
    have hgd := (hg.contDiffAt (hDΩ.mem_nhds h3)).differentiableAt (by simp)
    have hTd := hT.differentiable (by simp) (t₀, u, 0)
    obtain ⟨v, hv⟩ : ∃ v, v = fderiv ℝ g (T (t₀, u, 0)) (fderiv ℝ T (t₀, u, 0) (1, 0, 0)) :=
      ⟨_, rfl⟩
    have h4 : v.2.2 = 0 := by
      have h5 : HasFDerivAt (fun q => (g (T q)).2.2) _ (t₀, u, 0) :=
        (hgd.hasFDerivAt.comp (t₀, u, (0 : ℝ)) hTd.hasFDerivAt).snd.snd
      rw [(hρe (t₀, u, 0) ⟨rfl, hu, rfl⟩).fderiv_eq, h5.fderiv] at h0
      rw [hv]
      exact h0
    refine h2 ⟨⟨v.1, v.2.1⟩, ?_⟩
    have h5 : ι ⟨v.1, v.2.1⟩ = v := Prod.ext rfl (Prod.ext rfl h4.symm)
    have h6 : fderiv ℝ (diskTube Δ ∘ g) (T (t₀, u, 0)) = ContinuousLinearMap.id ℝ _ := by
      have h7 : diskTube Δ ∘ g =ᶠ[𝓝 (T (t₀, u, 0))] id :=
        eventually_of_mem (hDΩ.mem_nhds h3) fun y hy => invFunOn_eq hy
      rw [h7.fderiv_eq, fderiv_id]
    rw [← hDι, h5, hv, ← hgι w hw', h1, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp _ (hDd _) hgd, h6]
    rfl
  -- the coordinates with this distance
  have hΨ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (ρ q, q.2) := hρ.prodMk contDiff_snd
  have hΨσ : ∀ u ∈ Icc (0 : ℝ) 1, (ρ (t₀, u, 0), u, (0 : ℝ)) = (0, u, 0) := fun u hu => by
    rw [hρ0 u hu]
  obtain ⟨V, hV, hσV, hVi, -, hVb⟩ := exists_isOpen_embedded hΨ hσc isOpen_univ
    (by
      rintro ⟨t, u, w⟩ ⟨ht, -⟩ ⟨t', u', w'⟩ ⟨ht', -⟩ h
      exact Prod.ext (ht.trans ht'.symm) (Prod.ext_iff.1 h).2)
    (fun _ _ => mem_univ _) (by
      rintro ⟨t, u, w⟩ ⟨ht, hu, hw⟩ h0
      obtain rfl : t = t₀ := ht
      obtain rfl : w = 0 := hw
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
        (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
      have h1 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => (ρ q, q.2)) (t, u, 0) v = 0 := hv
      rw [((hρ.differentiable (by simp) (t, u, 0)).hasFDerivAt.prodMk hasFDerivAt_snd).fderiv] at h1
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
      have h4 : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
        refine Prod.ext (by simp) (Eq.trans h3 (by simp [Prod.mk_zero_zero]))
      have h5 : fderiv ℝ ρ (t, u, 0) v = 0 := h2
      rw [h4, map_smul, smul_eq_zero] at h5
      exact hv0 (h4.trans (by rw [h5.resolve_right (hρd u hu), zero_smul])))
  obtain ⟨hΨV, hΦ⟩ := contDiffOn_invFunOn_of_bijective_fderiv hV hΨ.contDiffOn hVi hVb
  set Φ := invFunOn (fun q : ℝ × ℝ × ℝ => (ρ q, q.2)) V
  have hΦσ : ∀ u ∈ Icc (0 : ℝ) 1, Φ (0, u, 0) = (t₀, u, 0) := fun u hu => by
    rw [← hΨσ u hu]
    exact hVi.leftInvOn_invFunOn (hσV ⟨rfl, hu, rfl⟩)
  have hE : IsOpen {p : ℝ × ℝ | ((0 : ℝ), p) ∈ (fun q : ℝ × ℝ × ℝ => (ρ q, q.2)) '' V} :=
    hΨV.preimage (by fun_prop)
  have hE' : Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆
      {p : ℝ × ℝ | ((0 : ℝ), p) ∈ (fun q : ℝ × ℝ × ℝ => (ρ q, q.2)) '' V} := by
    rintro ⟨u, _⟩ ⟨hu, rfl⟩
    exact ⟨(t₀, u, 0), hσV ⟨rfl, hu, rfl⟩, hΨσ u hu⟩
  obtain ⟨h, hh, hhe⟩ := exists_contDiff_eventuallyEq
    (isClosed_Icc.prod isClosed_singleton) hE hE' (f := fun p => (Φ (0, p)).1 - t₀)
    ((hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => hp).fst.sub
      contDiffOn_const)
  refine ⟨h, hh, fun u hu => ?_, fun u hu => ?_⟩
  · have h1 : h (u, 0) = (Φ (0, u, 0)).1 - t₀ := (hhe (u, 0) ⟨hu, rfl⟩).self_of_nhds
    rw [h1, hΦσ u hu, sub_self]
  · obtain ⟨w, hw, h1, -⟩ := hσ u hu
    have h2 : T (t₀, u, 0) ∈ diskTube Δ '' Ω := hσW ⟨rfl, hu, rfl⟩
    have h3 : ContinuousAt (fun q => planeCLM (g (T q))) (t₀, u, 0) :=
      planeCLM.continuous.continuousAt.comp
        ((hg.contDiffAt (hDΩ.mem_nhds h2)).continuousAt.comp hT.continuous.continuousAt)
    have h4 : planeCLM (g (T (t₀, u, 0))) ∈ ball (0 : ℂ) 1 := by
      rw [← h1, hgι w (ball_subset_closedBall hw)]
      exact hw
    have h5 : Tendsto (fun q : ℝ × ℝ × ℝ => q.2) (𝓝 (t₀, u, 0)) (𝓝 (u, 0)) :=
      continuous_snd.tendsto _
    filter_upwards [hV.mem_nhds (hσV ⟨rfl, hu, rfl⟩), hW.mem_nhds (hσW ⟨rfl, hu, rfl⟩),
      h3 (isOpen_ball.mem_nhds h4), hρe (t₀, u, 0) ⟨rfl, hu, rfl⟩,
      h5 (hE.mem_nhds (hE' ⟨hu, rfl⟩)), h5 (hhe (u, 0) ⟨hu, rfl⟩)] with q hqV hqW hqb hqρ hqE hqh
    have h6 : T q ∈ Δ '' closedBall 0 1 ↔ ρ q = 0 := by
      rw [hqρ]
      constructor
      · rintro ⟨w', hw', h7⟩
        rw [← h7, hgι w' hw']
        rfl
      · intro h7
        refine ⟨planeCLM (g (T q)), ball_subset_closedBall hqb, ?_⟩
        rw [← hι]
        refine Eq.trans (congrArg _ ?_) (invFunOn_eq hqW)
        exact Prod.ext rfl (Prod.ext rfl h7.symm)
    rw [h6, hqh, add_sub_cancel]
    constructor
    · intro h7
      have h8 : Φ (0, q.2) = q := by
        rw [← h7]
        exact hVi.leftInvOn_invFunOn hqV
      rw [h8]
    · intro h7
      have h8 : (ρ (Φ (0, q.2)), (Φ (0, q.2)).2) = (0, q.2) := invFunOn_eq hqE
      have h9 : Φ (0, q.2) = q := Prod.ext h7.symm (Prod.ext_iff.1 h8).2
      rw [h9] at h8
      exact (Prod.ext_iff.1 h8).1

/-- A time of a map of period `4` is moved to the interval `[-1, 3)`. -/
theorem exists_sub_mem_Ico {E : Type*} {f : ℝ × ℝ → E} (hf : ∀ t u, f (t + 4, u) = f (t, u))
    (t : ℝ) : ∃ n : ℤ, t - n * 4 ∈ Ico (-1 : ℝ) 3 ∧ ∀ s u, f (s - n * 4, u) = f (s, u) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  refine ⟨toIcoDiv h4 (-1) t, ?_, fun s u =>
    Periodic.sub_int_mul_eq (f := fun t => f (t, u)) (fun t => hf t u) _⟩
  have h1 := toIcoMod_mem_Ico h4 (-1) t
  rwa [toIcoMod, zsmul_eq_mul, show (-1 : ℝ) + 4 = 3 by norm_num] at h1

namespace CubeTangle

variable {X Y : Finset ℝ}

/-- The blackboard framing is normal to the annulus at all times. -/
theorem IsParallel.injective_fderiv {K : CubeTangle X Y} {a : ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : K.IsParallel a) (t : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Injective (fderiv ℝ (TangleB.proj ∘ a) (t, u)) := by
  obtain ⟨n, hn, hn'⟩ := exists_sub_mem_Ico h.2.1 t
  have h1 : (fun q => (TangleB.proj ∘ a) (q - ((n : ℝ) * 4, (0 : ℝ)))) = TangleB.proj ∘ a :=
    funext fun q => congrArg TangleB.proj ((congrArg a (by ext <;> simp)).trans (hn' q.1 q.2))
  rw [← h1, fderiv_comp_sub]
  exact h.1.2.2.2 _ ⟨hn, by simpa using hu⟩

/-- A curve that meets the disks in isolated points meets them only finitely often in a compact set
of times. -/
theorem finite_mem_disks (K : CubeTangle X Y) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (h : ∀ Δ ∈ K.disks, ∀ t, γ t ∈ Δ → ∀ᶠ s in 𝓝 t, γ s ∈ Δ → s = t) {I : Set ℝ}
    (hI : IsCompact I) : {t ∈ I | ∃ Δ ∈ K.disks, γ t ∈ Δ}.Finite := by
  have h1 : ∀ Δ ∈ K.disks, {t ∈ I | γ t ∈ Δ}.Finite := fun Δ hΔ => by
    by_contra hinf
    obtain ⟨t, -, ht⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hI fun t ht => ht.1
    have h2 : γ t ∈ Δ := ((K.isCompact_of_mem_disks hΔ).isClosed.preimage hγ).closure_subset_iff.2
      (fun t ht => ht.2) (mem_closure_iff_clusterPt.2 ht.clusterPt)
    obtain ⟨s, ⟨h3, h4⟩, h5⟩ := ((accPt_iff_frequently.1 ht).and_eventually (h Δ hΔ t h2)).exists
    exact h3 (h5 h4.2)
  refine (Finite.biUnion (finite_range _) h1).subset ?_
  rintro t ⟨ht, Δ, hΔ, h2⟩
  exact mem_biUnion hΔ ⟨ht, h2⟩

/-- **Tubes adapted to disks.**  Around a parallel there are coordinates in which the disks are
cross-sections near it, and which begin in the direction of the framing.  In a closed set away from
the disks they are the band, moved in the direction of the framing. -/
theorem IsParallel.exists_tube {K : CubeTangle X Y} {a : ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : K.IsParallel a) {F : Set (ℝ × ℝ × ℝ)} (hF : IsClosed F)
    (hFK : ∀ Δ ∈ K.disks, Disjoint Δ F) : ∃ A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ A ∧
      (∀ t p, A (t + 4, p) = A (t, p)) ∧ (∀ t, ∀ u ∈ Icc (0 : ℝ) 1, A (t, u, 0) = a (t, u) ∧
        ∃ c : ℝ, fderiv ℝ A (t, u, 0) (0, 0, 1) = (0, -1, 0) + c • fderiv ℝ a (t, u) (1, 0)) ∧
      (∀ t, a (t, 0) ∈ F → ∀ u w, A (t, u, w) = a (t, u) + (0, -w, 0)) ∧
      ∀ Δ ∈ K.disks, ∀ t, a (t, 0) ∈ Δ → ∀ u ∈ Icc (0 : ℝ) 1,
        ∀ᶠ q in 𝓝 (t, u, 0), A q ∈ Δ ↔ q.1 = t := by
  obtain ⟨⟨ha, hai, hab, had⟩, hper, hC, hK, hrim, hdisk⟩ := h
  obtain ⟨hs, hinj, hder, -⟩ := K.toKirbyTangle.areSpanningDisks
  set D := K.toKirbyTangle.disk
  let T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => a (q.1, q.2.1) + (0, -q.2.2, 0)
  have hT : ContDiff ℝ ∞ T := by fun_prop
  have hT0 : ∀ t u, T (t, u, 0) = a (t, u) := fun t u => by simp [T]
  have hTd : ∀ t u, HasFDerivAt T (((fderiv ℝ a (t, u)).comp
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) +
      (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod ((-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod 0)) (t, u, 0) := fun t u =>
    ((ha.differentiable (by simp) (t, u)).hasFDerivAt.comp (t, u, (0 : ℝ))
      (hasFDerivAt_fst.prodMk hasFDerivAt_snd.fst)).add
        ((hasFDerivAt_const 0 _).prodMk (hasFDerivAt_snd.snd.neg.prodMk (hasFDerivAt_const 0 _)))
  have hcont : Continuous fun t => a (t, 0) := ha.continuous.comp (by fun_prop)
  -- the disks are graphs
  have hgraph : ∀ i t, a (t, 0) ∈ D i '' closedBall 0 1 → ∃ h : ℝ × ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (∀ u ∈ Icc (0 : ℝ) 1, h (u, 0) = 0) ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 (t, u, 0),
        T q ∈ D i '' closedBall 0 1 ↔ q.1 = t + h q.2 := by
    rintro i t ⟨w₀, hw₀, h0⟩
    refine exists_graph_disk hT (hs i) (fun w hw w' hw' e => (hinj i i w hw w' hw' e).2)
      (fun w hw => (hder i w hw).1) fun u hu => ?_
    obtain ⟨w, hw, h1⟩ := (hdisk i w₀ hw₀ t 0 (left_mem_Icc.2 zero_le_one) h0).2 u hu
    refine ⟨w, ?_, h1.trans (hT0 t u).symm, ?_⟩
    · refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) fun e => ?_)
      exact disjoint_left.1 hrim (mem_iUnion.2 ⟨i, w, mem_sphere_zero_iff_norm.2 e, rfl⟩)
        ⟨(t, u), ⟨mem_univ _, hu⟩, h1.symm⟩
    · rw [(hTd t u).fderiv]
      simpa [Prod.mk_zero_zero] using (hdisk i w hw t u hu h1).1
  let S := {t ∈ Ico (-1 : ℝ) 3 | ∃ i, a (t, 0) ∈ D i '' closedBall 0 1}
  have hfin : S.Finite := by
    refine (K.finite_mem_disks hcont ?_ (isCompact_Icc (a := (-1 : ℝ)) (b := 3))).subset
      fun t ⟨h1, i, h2⟩ => ⟨Ico_subset_Icc_self h1, _, mem_range_self i, h2⟩
    rintro _ ⟨i, rfl⟩ t hi
    obtain ⟨h, -, h0, hh⟩ := hgraph i t hi
    have h2 : Tendsto (fun t' => (t', (0 : ℝ), (0 : ℝ))) (𝓝 t) (𝓝 (t, 0, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [h2 (hh 0 (left_mem_Icc.2 zero_le_one))] with t' ht' hi'
    have h3 := ht'.1 (by rwa [hT0])
    rwa [h0 0 (left_mem_Icc.2 zero_le_one), add_zero] at h3
  have := hfin.fintype
  choose i hi using fun s : S => s.2.2
  choose h hh h0 hgr using fun s : S => hgraph (i s) s (hi s)
  have hχ : ∀ s : S, ∃ χ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝 (a (s, 0)), χ x = 1) ∧
      (∀ x ∈ F, χ x = 0) ∧ ∀ s' : S, s' ≠ s → ∀ᶠ x in 𝓝 (a (s', 0)), χ x = 0 := fun s => by
    have h1 : ((fun s' : S => a (s', 0)) '' {s}ᶜ).Finite := toFinite _
    obtain ⟨χ, h2, h3, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
      𝓘(ℝ, ℝ × ℝ × ℝ) (h1.isClosed.union hF) (isClosed_singleton (x := a (s, 0))) (by
        rw [disjoint_singleton_right]
        rintro (⟨s', h2, h3⟩ | h2)
        · exact h2 (Subtype.ext (Prod.ext_iff.1 (hai ⟨s'.2.1, left_mem_Icc.2 zero_le_one⟩
            ⟨s.2.1, left_mem_Icc.2 zero_le_one⟩ h3)).1)
        · exact disjoint_left.1 (hFK _ (mem_range_self (i s))) (hi s) h2)
    rw [nhdsSet_union, eventually_sup] at h2
    refine ⟨χ, χ.contMDiff.contDiff, ?_, h2.2.self_of_nhdsSet, fun s' hs' => ?_⟩
    · rwa [nhdsSet_singleton] at h3
    · exact h2.1.filter_mono (nhds_le_nhdsSet
        (mem_image_of_mem (fun s' : S => a (s', 0)) (mem_compl_singleton_iff.2 hs')))
  choose χ hχ hχ1 hχF hχ0 using hχ
  let g : ℝ × ℝ × ℝ → ℝ := fun q => ∑ s : S, χ s (a (q.1, 0)) * h s q.2
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun s _ =>
    ((hχ s).comp (ha.comp (contDiff_fst.prodMk contDiff_const))).mul ((hh s).comp contDiff_snd)
  have hg0 : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, g (t, u, 0) = 0 := fun t u hu =>
    Finset.sum_eq_zero fun s _ => by simp only [h0 s u hu, mul_zero]
  refine ⟨fun q => T (q.1 + g q, q.2), hT.comp ((contDiff_fst.add hg).prodMk contDiff_snd),
    fun t p => ?_, fun t u hu => ⟨?_, fderiv ℝ g (t, u, 0) (0, 0, 1), ?_⟩, fun t ht u w => ?_, ?_⟩
  · have h1 : g (t + 4, p) = g (t, p) := by simp only [g, hper]
    simp only [T, h1, add_right_comm t 4, hper]
  · simp only [hg0 t u hu, add_zero, hT0]
  · have h1 := HasFDerivAt.comp (t, u, (0 : ℝ)) (g := T)
      (f := fun q : ℝ × ℝ × ℝ => (q.1 + g q, q.2)) (by
        simpa only [hg0 t u hu, add_zero] using hTd t u)
      ((hasFDerivAt_fst.add (hg.differentiable (by simp) (t, u, 0)).hasFDerivAt).prodMk
        hasFDerivAt_snd)
    have h2 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => T (q.1 + g q, q.2)) (t, u, 0) = _ := h1.fderiv
    have h3 : fderiv ℝ g (t, u, 0) (0, 0, 1) • ((1 : ℝ), (0 : ℝ)) =
        (fderiv ℝ g (t, u, 0) (0, 0, 1), 0) := by simp
    rw [h2, ← map_smul, h3, add_comm]
    simp
  · have h1 : g (t, u, w) = 0 := Finset.sum_eq_zero fun s _ => by rw [hχF s _ ht, zero_mul]
    simp only [h1, add_zero, T]
  · rintro _ ⟨j, rfl⟩ t htj u hu
    -- the point of the list that belongs to `t`
    obtain ⟨n, hn, hper'⟩ := exists_sub_mem_Ico hper t
    have hs : t - n * 4 ∈ S := ⟨hn, j, by rwa [hper']⟩
    obtain ⟨s, hs⟩ : ∃ s : S, (s : ℝ) = t - n * 4 := ⟨⟨_, hs⟩, rfl⟩
    have hij : i s = j := by
      obtain ⟨w, hw, h1⟩ := hi s
      obtain ⟨w', hw', h2⟩ := htj
      rw [hs, hper', ← h2] at h1
      exact (hinj _ _ w hw w' hw' h1).1
    have h1 : ∀ᶠ q in 𝓝 (t, u, (0 : ℝ)), g q = h s q.2 := by
      have h2 : Tendsto (fun q : ℝ × ℝ × ℝ => a (q.1, 0)) (𝓝 (t, u, 0)) (𝓝 (a (s, 0))) :=
        (hcont.comp continuous_fst).tendsto' _ _ (by rw [hs, hper']; rfl)
      filter_upwards [h2 (hχ1 s), eventually_all.2 fun s' => eventually_imp_distrib_left.2
        fun hs' : s ≠ s' => h2 (hχ0 s' s hs')] with q h3 h4
      rw [show h s q.2 = χ s (a (q.1, 0)) * h s q.2 by rw [h3, one_mul]]
      exact Finset.sum_eq_single s (fun s' _ hs' => by rw [h4 s' hs'.symm, zero_mul])
        fun h => absurd (Finset.mem_univ _) h
    have h2 : Tendsto (fun q : ℝ × ℝ × ℝ => (q.1 - n * 4 + h s q.2, q.2)) (𝓝 (t, u, 0))
        (𝓝 (s, u, 0)) :=
      Continuous.tendsto' (by have := (hh s).continuous; fun_prop) _ _ (by simp [h0 s u hu, hs])
    filter_upwards [h1, h2 (hgr s u hu)] with q h3 h4
    rw [hij] at h4
    have h5 : T (q.1 - n * 4 + h s q.2, q.2) = T (q.1 + h s q.2, q.2) := by
      simp only [T, ← hper' (q.1 + h s q.2), sub_add_eq_add_sub]
    rw [h3, ← h5]
    refine h4.trans ?_
    simp [hs]

end CubeTangle

end Kirby

end
