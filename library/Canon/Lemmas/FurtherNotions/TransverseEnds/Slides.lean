/-
Slides over a 2-handle made transverse to the boundary.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Analysis.SmoothTransitionConcave
import Canon.Lemmas.FurtherNotions.TransverseEnds.Class
import Canon.Lemmas.Skein.Relative.CocorePush.Transport
import Canon.Lemmas.Skein.Relative.Inclusion

/-!
# Slides over a 2-handle, made transverse to the boundary

The links of a slide over a 2-handle agree outside a small neighbourhood of the handle, which misses
the framed points.  If the region can be pushed inwards near the framed points, then they are pushed
away from the boundary together, by a map of the manifold which does not move the points near the
handle, and the slide stays a slide.

## Main results

* `FurtherNotions.TransverseEnds.exists_isArcSlide`: slides made transverse.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W]

/-- The crossing of a moving curve with a cocore is kept by a change of time. -/
theorem crossesCocoreAt_of_eventuallyEq {η : EuclideanSpace ℝ (Fin 3) → W} {c c' : ℝ × ℝ → W}
    {σ : ℝ → ℝ} {σ' u s : ℝ} (h : CrossesCocoreAt I η c (σ u, s)) (hσ : HasDerivAt σ σ' u)
    (hσ' : σ' ≠ 0) (hc : c' =ᶠ[𝓝 (u, s)] fun q => c (σ q.1, q.2)) :
    CrossesCocoreAt I η c' (u, s) := by
  obtain ⟨p, hp, hpc, hli⟩ := h
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I c (σ u, s) := by
    by_contra hd
    refine hli.ne_zero 0 ?_
    show (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (σ u, s) : ℝ × ℝ →L[ℝ] E) (1, 0) = 0
    rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    rfl
  let T : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I c (σ u, s)
  let Ψ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (σ' • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hψ : HasFDerivAt (fun q : ℝ × ℝ => ((σ q.1, q.2) : ℝ × ℝ)) Ψ (u, s) :=
    (hσ.comp_hasFDerivAt (u, s) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hc' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I c' (u, s) (T.comp Ψ) :=
    (hd.hasMFDerivAt.comp (u, s) hψ.hasMFDerivAt).congr_of_eventuallyEq hc
  refine ⟨p, hp, hpc.trans hc.eq_of_nhds.symm, ?_⟩
  rw [hc'.mfderiv]
  convert hli.units_smul ![Units.mk0 σ' hσ', 1, 1] using 1
  funext i
  fin_cases i
  · show T (Ψ (1, 0)) = σ' • T (1, 0)
    rw [← map_smul]
    exact congrArg T (Prod.ext (by simp [Ψ]) (by simp [Ψ]))
  · show T (Ψ (0, 1)) = (1 : ℝˣ) • T (0, 1)
    rw [one_smul]
    exact congrArg T (Prod.ext (by simp [Ψ]) (by simp [Ψ]))
  · exact (one_smul ℝˣ _).symm

variable [IsManifold I ∞ W] {N K h γ : Set W} {P : ℝ × W → W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {δ : Fin k → ℝ}

/-- The annuli of a family of relative framed links lie, at all times, in one closed set that misses
the framed points. -/
theorem exists_isClosed_forall_bandSet_subset (hξ : IsFramedPoints I N ξ)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (h : IsRelFamily I N ξ b a) :
    ∃ A : Set W, IsClosed A ∧ (∀ u ∈ Icc (0 : ℝ) 1, bandSet (b u) ⊆ A) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ A := by
  refine ⟨⋃ i, (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) '' (Icc 0 1 ×ˢ bandRect), ?_, ?_, ?_⟩
  · exact (isCompact_iUnion fun i =>
      (isCompact_Icc.prod isCompact_bandRect).image (h.1 i).continuous).isClosed
  · rintro u hu _ ⟨i, s, t, ht, rfl⟩
    refine mem_iUnion.2 ⟨i, (u, Int.fract s, t), ⟨hu, ⟨Int.fract_nonneg s,
      (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩
    have h1 := apply_add_int_of_periodic ((h.2.2 u hu).1.2.1 i) ⌊s⌋ (Int.fract s) t
    rw [Int.fract_add_floor] at h1
    exact h1.symm
  · intro i t ht hx
    obtain ⟨i', ⟨u, q⟩, ⟨hu, hq⟩, hx⟩ := mem_iUnion.1 hx
    exact (isClosed_bandSet_and_notMem hξ (h.2.2 u hu)).2 i t ht ⟨i', q.1, q.2, abs_le.2 hq.2, hx⟩

/-- **Slides are made transverse.**  Let a region and the region with a 2-handle attached be pushed
inwards near the framed points by the same maps.  The links of a slide of directed bands over the
handle are isotopic to the links of a slide of relative framed links, which are their images under
one map. -/
theorem exists_isArcSlide [FiniteDimensional ℝ E] (hP : IsInwardPush I N K P)
    (hP' : IsInwardPush I (N ∪ h) K P) (hN : IsPushable I N K) (hN' : IsPushable I (N ∪ h) K)
    (hξ : IsFramedPoints I N ξ) (hξ' : IsFramedPoints I (N ∪ h) ξ)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) (hδ : ∀ i, |δ i| = 1) {o : Manifold.Orientation I W}
    {L L' : Set W} (hs : Directed.IsArcSlide o N h γ (fun i t => ξ i (δ i * t)) L L') :
    ∃ Q : W → W, IsArcSlide o N h γ ξ (Q '' L) (Q '' L') ∧
      Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L (Q '' L) ∧
      Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L' (Q '' L') := by
  obtain ⟨hatt, ⟨n₁, m₁, b₁, a₁, h₁, hL₁⟩, ⟨n₂, m₂, b₂, a₂, h₂, hL₂⟩, κ, hκ, n, m, b, a, hb, ha, hp,
    hL, hL', ⟨U, hU, hUξ, hUL⟩, u₀, hu₀, hdisj, ⟨x₀, hx₀⟩, hcross⟩ := hs
  have hm : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, δ i * t ∈ Icc (-1 : ℝ) 1 := fun i t ht =>
    abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)
  have hη := isFramedPoints_turn hξ hδ
  have hη' := isFramedPoints_turn hξ' hδ
  have hKη : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i (δ i * t) ∈ K := fun i t ht => hK i _ (hm i t ht)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hNh : N ⊆ N ∪ h := subset_union_left
  -- a function that grows from the ends of all links and vanishes near the handle and the annuli
  obtain ⟨A, hA, hbA, hAξ⟩ := exists_isClosed_forall_bandSet_subset hη' ⟨hb, ha, hp⟩
  set C : Set W := closure U ∪ A with hCdef
  have hC : IsClosed C := isClosed_closure.union hA
  have hCξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i (δ i * t) ∉ C := fun i t ht hx =>
    hx.elim (hUξ i t ht) (hAξ i t ht)
  obtain ⟨r, hr₁⟩ := exists_growsAt_compl h₁ hC hCξ
  have hLu : ∀ u ∈ Icc (0 : ℝ) 1, (bandSet (b u) ∪ arcSet (a u)) ∩ Cᶜ = L ∩ Cᶜ := by
    intro u hu
    have h2 : ∀ M : Set W, M ∩ Cᶜ = (M \ U) ∩ Cᶜ := fun M => by
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, fun hxU => hx.2 (Or.inl (subset_closure hxU))⟩, hx.2⟩,
        fun hx => ⟨hx.1.1, hx.2⟩⟩
    rw [h2, hUL u hu, ← h2]
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, GrowsAt I Cᶜ (b u) (a u) univ r := fun u hu =>
    hr₁.of_inter_eq hη' (h₁.of_subset hNh hη') hC.isOpen_compl hCξ (hp u hu)
      (by rw [← hL₁, hLu u hu])
  have hr₂ : GrowsAt I Cᶜ b₂ a₂ univ r := hr₁.of_inter_eq hη h₁ hC.isOpen_compl hCξ h₂ (by
    rw [← hL₁, ← hL₂, hL', hLu 1 h1])
  have hrC : ∀ x ∈ C, r x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hr₁.tsupport_subset h hx
  have hb₁ : bandSet b₁ ⊆ C := by
    rw [bandSet_eq_of_union_eq (h₁.of_subset hNh hη') (hp 0 h0) (hL₁.symm.trans hL)]
    exact (hbA 0 h0).trans subset_union_right
  have hb₂ : bandSet b₂ ⊆ C := by
    rw [bandSet_eq_of_union_eq (h₂.of_subset hNh hη') (hp 1 h1) (hL₂.symm.trans hL')]
    exact (hbA 1 h1).trans subset_union_right
  have hoff : ∀ {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W},
      GrowsAt I Cᶜ b' a' univ r → bandSet b' ⊆ C → GrowsAt I (bandSet b')ᶜ b' a' univ r :=
    fun h hb' => { h with tsupport_subset := h.tsupport_subset.trans (compl_subset_compl.2 hb') }
  -- the family with a change of time, and its push
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.smoothTransition := ⟨_, rfl⟩
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u => by
    rw [hσ]
    exact ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσd : ContDiff ℝ ∞ σ := hσ ▸ Real.smoothTransition.contDiff
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((σ q.1, q.2) : ℝ × ℝ × ℝ) :=
    (hσd.comp contDiff_fst).prodMk contDiff_snd
  have hfam : IsRelFamily I (N ∪ h) (fun i t => ξ i (δ i * t))
      (fun u => b (σ u)) fun u => a (σ u) :=
    ⟨fun i => (hb i).comp hρ.contMDiff, fun j => (ha j).comp hρ.contMDiff.contMDiffOn fun q hq =>
      ⟨mem_univ _, hq.2⟩, fun u _ => hp _ (hσI u)⟩
  have hμ : IsWeight fun u j p => r (a (σ u) j p) :=
    ⟨fun j => contMDiffOn_iff_contDiffOn.1 (hr₁.contMDiff.comp_contMDiffOn (hfam.2.1 j)),
      fun u j p hp => (hr _ (hσI u)).mem_Icc _ (Or.inr (mem_arcSet_of_mem_rect _ j hp)),
      fun u j p hp hp1 => (hr _ (hσI u)).apply_eq_zero j hp hp1⟩
  have hμp : ∀ u j e, ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < derivWithin (fun s => endGerm (fun p => r (a (σ u) j p)) e (s, t)) (Icc 0 1) 0 := by
    intro u j e t ht
    have h2 := (hr _ (hσI u)).pos j e t ht (mem_univ _)
    have h3 : ∀ s, endGerm (fun p => r (a (σ u) j p)) e (s, t) = r (endGerm (a (σ u) j) e (s, t)) :=
      fun s => by cases e <;> rfl
    simpa only [h3] using h2
  obtain ⟨ε, hε, hpush⟩ := hP'.exists_isRelFamily_pushArcs hfam hμ
  obtain ⟨ε₁, hε₁, hin₁, hjoin₁⟩ := hP.exists_joinedThrough_pushBy (T := fun _ _ => True) hKη
    (fun _ _ _ _ _ _ => trivial) h₁ (hoff hr₁ hb₁)
  obtain ⟨ε₂, hε₂, hin₂, hjoin₂⟩ := hP.exists_joinedThrough_pushBy (T := fun _ _ => True) hKη
    (fun _ _ _ _ _ _ => trivial) h₂ (hoff hr₂ hb₂)
  obtain ⟨ε₃, hε₃, hfar⟩ := exists_pos_forall_pushBy_notMem hP.contMDiffOn.continuousOn hP.zero
    hr₁.contMDiff.continuous h₁.isCompact hr₁.mem_Icc (B := closure U) isClosed_closure
    (disjoint_left.2 fun x hx hxU => hr₁.tsupport_subset hx (Or.inl hxU))
  obtain ⟨w, hw0, hw⟩ : ∃ w > 0, w ≤ ε ∧ w ≤ ε₁ ∧ w ≤ ε₂ ∧ w < ε₃ :=
    ⟨min (min ε ε₁) (min ε₂ (ε₃ / 2)), lt_min (lt_min hε.1 hε₁.1) (lt_min hε₂.1 (half_pos hε₃)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₃)⟩
  have hw1 : w ≤ 1 := hw.1.trans hε.2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = pushBy P w r := ⟨_, rfl⟩
  have hQC : ∀ x ∈ C, Q x = x := fun x hx => by rw [hQ, pushBy, hrC x hx, mul_zero, hP.zero]
  have hQU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ bandSet (b u) ∪ arcSet (a u), Q x ∈ closure U →
      x ∈ closure U := by
    intro u hu x hx hxU
    by_contra hn
    have h2 : x ∈ L \ U := hUL u hu ▸ ⟨hx, fun h => hn (subset_closure h)⟩
    exact hfar w ⟨hw0.le, hw.2.2.2⟩ x ⟨hL₁ ▸ h2.1, hn⟩ hw1 (hQ ▸ hxU)
  -- the two links of the new slide
  have hlink : ∀ {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} {ε' : ℝ},
      GrowsAt I (bandSet b')ᶜ b' a' univ r → w ≤ ε' →
      (∀ w ∈ Ioc 0 ε', IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b'
          (pushArcs P w (fun j p => r (a' j p)) a') ∧
        LeavesInwards I N (pushArcs P w (fun j p => r (a' j p)) a')) →
      (∀ γ : ℝ → ℝ, ContDiff ℝ ∞ γ → (∀ u, γ u ∈ Icc 0 ε') → (∀ u ∈ Icc (0 : ℝ) 1, γ u = 0 → True) →
        JoinedThrough I N (fun i t => ξ i (δ i * t)) (fun _ _ => True)
          (pushBy P (γ 0) r '' (bandSet b' ∪ arcSet a'))
          (pushBy P (γ 1) r '' (bandSet b' ∪ arcSet a'))) →
      IsRelLink I N ξ (Q '' (bandSet b' ∪ arcSet a')) ∧
        Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) (bandSet b' ∪ arcSet a')
          (Q '' (bandSet b' ∪ arcSet a')) := by
    intro n' m' b' a' ε' hr' hw' hin hjoin
    obtain ⟨h2, h3⟩ := hin w ⟨hw0, hw'⟩
    constructor
    · rw [hQ, image_pushBy hP.zero fun x hx => hr'.apply_band_eq_zero hx]
      exact isRelLink_of_turn hδ h2 (hN.isTransverseToBoundary hKη h2 h3)
    · have h4 := hjoin (fun u => w * Real.smoothTransition u)
        (contDiff_const.mul Real.smoothTransition.contDiff)
        (fun u => ⟨mul_nonneg hw0.le (Real.smoothTransition.nonneg u),
          (mul_le_of_le_one_right hw0.le (Real.smoothTransition.le_one u)).trans hw'⟩)
        fun _ _ _ => trivial
      beta_reduce at h4
      rw [Real.smoothTransition.zero, Real.smoothTransition.one, mul_zero, mul_one,
        pushBy_zero hP.zero, image_id, ← hQ] at h4
      obtain ⟨n'', m'', b'', a'', h5, -, h6, h7⟩ := h4
      exact ⟨n'', m'', b'', a'', h5.1, h5.2.1, h5.2.2, h6, h7⟩
  obtain ⟨hl₁, hi₁⟩ := hlink (hoff hr₁ hb₁) hw.2.1 hin₁ hjoin₁
  obtain ⟨hl₂, hi₂⟩ := hlink (hoff hr₂ hb₂) hw.2.2.1 hin₂ hjoin₂
  rw [← hL₁] at hl₁ hi₁
  rw [← hL₂] at hl₂ hi₂
  -- the pushed family
  have himg : ∀ u, Q '' (bandSet (b (σ u)) ∪ arcSet (a (σ u))) =
      bandSet (b (σ u)) ∪ arcSet (pushArcs P w (fun j p => r (a (σ u) j p)) (a (σ u))) :=
        fun u => by
    rw [hQ, image_pushBy hP.zero fun x hx => hrC x (Or.inr (hbA _ (hσI u) hx))]
  have hQa : ∀ u j p, pushArcs P w (fun j p => r (a (σ u) j p)) (a (σ u)) j p = Q (a (σ u) j p) :=
    fun u j p => by rw [hQ]; rfl
  have hcocore : standardCocore ⊆ standardHandle := fun p hp =>
    ⟨by rw [hp.1, hp.2.1]; norm_num, hp.2.2⟩
  have hcore : ∀ u, relCoreSet (b (σ u)) (pushArcs P w (fun j p => r (a (σ u) j p)) (a (σ u))) ∩
      κ '' standardCocore = relCoreSet (b (σ u)) (a (σ u)) ∩ κ '' standardCocore := by
    intro u
    ext z
    refine and_congr_left fun hz => or_congr_right ?_
    have hzU : z ∈ closure U := subset_closure (hU.2.1 (image_mono hcocore hz))
    refine exists_congr fun j => exists_congr fun s => and_congr_right fun hs0 =>
      and_congr_right fun hs1 => ?_
    have hmem : a (σ u) j (s, 0) ∈ bandSet (b (σ u)) ∪ arcSet (a (σ u)) :=
      Or.inr ⟨j, s, 0, hs0, hs1, by simp, rfl⟩
    rw [hQa]
    constructor
    · intro hz'
      rwa [hQC _ (Or.inl (hQU _ (hσI u) _ hmem (hz' ▸ hzU)))] at hz'
    · intro hz'
      rw [hz', hQC z (Or.inl hzU)]
  -- the moment of the crossing
  have hσ0 : σ 0 = 0 := by rw [hσ, Real.smoothTransition.zero]
  have hσ1 : σ 1 = 1 := by rw [hσ, Real.smoothTransition.one]
  obtain ⟨u₁, hu₁, hσu₁⟩ : u₀ ∈ σ '' Ioo 0 1 := by
    have h2 := intermediate_value_Ioo zero_le_one hσd.continuous.continuousOn
    rw [hσ0, hσ1] at h2
    exact h2 hu₀
  have hσm : StrictMonoOn σ (Icc 0 1) := fun u hu v hv h2 =>
    hσ ▸ Real.smoothTransition_lt_of_lt hu.1 hv.2 h2
  have hσne : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₁ → σ u ≠ u₀ := fun u hu hne h2 => hne
    (hσm.injOn hu (Ioo_subset_Icc_self hu₁) (h2.trans hσu₁.symm))
  have hσ' : HasDerivAt σ (deriv σ u₁) u₁ := (hσd.differentiable (by simp) u₁).hasDerivAt
  have hσ'0 : deriv σ u₁ ≠ 0 := by
    rw [hσ]
    exact (Real.smoothTransition.deriv_pos_of_mem_Ioo hu₁.1 hu₁.2).ne'
  refine ⟨Q, ⟨hatt, hl₁, hl₂, κ, hκ, n, m, fun u => b (σ u),
    fun u => pushArcs P w (fun j p => r (a (σ u) j p)) (a (σ u)), (hpush w ⟨hw0.le, hw.1⟩).1,
    (hpush w ⟨hw0.le, hw.1⟩).2.1, fun u hu => ?_, ?_, ?_, ⟨U, hU, fun i t ht => ?_, fun u hu => ?_⟩,
    u₁, hu₁, fun u hu hne => ?_, ⟨x₀, ?_⟩, ?_⟩, hi₁, hi₂⟩
  · have h2 := (hpush w ⟨hw0.le, hw.1⟩).2.2 u hu
    exact ⟨⟨δ, hδ, h2⟩,
      hN'.isTransverseToBoundary hKη h2 (hP'.leavesInwards_pushArcs (hp _ (hσI u)) hKη
      (fun j => (hr _ (hσI u)).contDiffOn_comp (hp _ (hσI u)) j) (hμ.mem_Icc u) (hμ.zero u) (hμp u)
      ⟨hw0, hw1⟩)⟩
  · rw [← himg, hσ0, ← hL]
  · rw [← himg, hσ1, ← hL']
  · have h2 := hUξ i (δ i * t) (hm i t ht)
    beta_reduce at h2
    rwa [← mul_assoc, mul_self_eq_one_of_abs_eq_one (hδ i), one_mul] at h2
  · rw [← himg]
    have h2 : ∀ M : Set W, M \ U = L \ U → Q '' M \ U = Q '' (L \ U) \ U := by
      intro M hM
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        refine ⟨⟨y, hM ▸ ⟨hy, fun hyU => hx ?_⟩, rfl⟩, hx⟩
        rwa [hQC y (Or.inl (subset_closure hyU))]
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        rw [← hM] at hy
        exact ⟨⟨y, hy.1, rfl⟩, hx⟩
    rw [h2 _ (hUL _ (hσI u)), h2 L rfl]
  · rw [disjoint_iff_inter_eq_empty, hcore, ← disjoint_iff_inter_eq_empty]
    exact hdisj _ (hσI u) (hσne u hu hne)
  · rw [hcore, hσu₁]
    exact hx₀
  · rw [← hσu₁] at hcross
    rcases hcross with ⟨i, s, hc⟩ | ⟨j, s, hs, hc⟩
    · exact Or.inl ⟨i, s, crossesCocoreAt_of_eventuallyEq hc hσ' hσ'0 EventuallyEq.rfl⟩
    · refine Or.inr ⟨j, s, hs, crossesCocoreAt_of_eventuallyEq hc hσ' hσ'0 ?_⟩
      obtain ⟨p, hp', hpc, -⟩ := hc
      have hcont : ContinuousOn (fun q : ℝ × ℝ => a (σ q.1) j (q.2, 0)) (univ ×ˢ Ioo 0 1) :=
        (ha j).continuousOn.comp (f := fun q : ℝ × ℝ => ((σ q.1, q.2, 0) : ℝ × ℝ × ℝ))
          ((hσd.continuous.comp continuous_fst).prodMk
            (continuous_snd.prodMk continuous_const)).continuousOn
          fun q hq => ⟨mem_univ _, Ioo_subset_Icc_self hq.2, by norm_num, by norm_num⟩
      have hs' : ((u₁, s) : ℝ × ℝ) ∈ univ ×ˢ Ioo (0 : ℝ) 1 := ⟨mem_univ _, hs⟩
      have hmem : a (σ u₁) j (s, 0) ∈ U := by
        have h2 : a (σ u₁) j (s, 0) = κ p := hpc.symm
        rw [h2]
        exact hU.2.1 (mem_image_of_mem κ (hcocore hp'))
      filter_upwards [(hcont.continuousAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds hs')).preimage_mem_nhds
        (hU.1.mem_nhds hmem)] with q hq
      rw [hQa, hQC _ (Or.inl (subset_closure hq))]

end FurtherNotions.TransverseEnds
