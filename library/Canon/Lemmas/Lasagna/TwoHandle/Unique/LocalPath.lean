/-
The sheets of the stages of an isotopy near one time.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Interior
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Stretch
import Canon.Lemmas.Lasagna.TwoHandle.Isotopy
import Canon.Lemmas.Lasagna.TwoHandle.Unique.SheetLabels
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Sheets near one time

If a stage of a family of moved surfaces has sheets, so have the stages at near times: they are
the graphs that the family makes of the sheets at the given time, found by the inverse function
theorem for the time and the first coordinate, and by compactness nothing else reaches thin tubes.

## Main results

* `Lasagna.HandleChart.eventually_fibre_mem`: nothing else reaches thin tubes.
* `Lasagna.HandleChart.exists_isSheetsOn_nhds`: the sheets near one time.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable (H : HandleChart o g η T)

/-- If the points of a compact set that reach the cocore at one time lie in an open set, so do
those that reach the nearby discs at near times. -/
theorem eventually_fibre_mem {θ : ℝ → W → W} (hθ : Continuous fun p : ℝ × W => θ p.1 p.2)
    {C : Set W} (hC : IsCompact C) {V : Set W} (hV : IsOpen V) (i : Fin m) {r : ℝ} (hr : r < 1)
    {t₀ : ℝ}
    (h : ∀ y ∈ C, ∀ x : ℂ, ‖x‖ ≤ r → θ t₀ y = H i (0, x) → y ∈ V) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, 0), ∀ y ∈ C, ∀ x : ℂ, ‖x‖ ≤ r → θ p.1 y = H i (p.2, x) → y ∈ V := by
  have hK := IsCompact.eventually_forall_of_forall_eventually (x₀ := ((t₀, 0) : ℝ × ℂ))
    (hC.prod (isCompact_closedBall (0 : ℂ) r))
    (P := fun p q => θ p.1 q.1 = H i (p.2, q.2) → q.1 ∈ V) fun q hq => by
      by_cases hqV : q.1 ∈ V
      · filter_upwards [((hV.preimage (continuous_fst.comp continuous_snd)).mem_nhds
          (show (((t₀, 0), q) : (ℝ × ℂ) × W × ℂ) ∈ _ from hqV))] with z hz _ using hz
      · have hne : θ t₀ q.1 ≠ H i (0, q.2) := fun e =>
          hqV (h q.1 hq.1 q.2 (mem_closedBall_zero_iff.1 hq.2) e)
        have hd : ((0, q.2) : ℂ × ℂ) ∈ handleDomain := ⟨mem_ball_self two_pos,
          mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq.2).trans_lt hr)⟩
        have h1 : ContinuousAt (fun z : (ℝ × ℂ) × W × ℂ => θ z.1.1 z.2.1) ((t₀, 0), q) :=
          (hθ.comp ((continuous_fst.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd))).continuousAt
        have h2 : ContinuousAt (fun z : (ℝ × ℂ) × W × ℂ => H i (z.1.2, z.2.2)) ((t₀, 0), q) :=
          ContinuousAt.comp_of_eq (H.isLocalDiffeomorphAt' i _ hd).contMDiffAt.continuousAt
            ((continuous_snd.comp continuous_fst).prodMk
              (continuous_snd.comp continuous_snd)).continuousAt rfl
        filter_upwards [(h1.prodMk h2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
          with z hz e using absurd e hz
  filter_upwards [hK] with p hp y hy x hx using hp (y, x) ⟨hy, mem_closedBall_zero_iff.2 hx⟩

variable {H}

/-- **The sheets near one time.** -/
theorem exists_isSheetsOn_nhds (hm : IsHandleMaps o T g η)
    {θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun p : ℝ × W => θ p.1 p.2)
    {S : Surface (𝓡∂ 4) W} {ι : Type} [Finite ι] {B : ι → Set W} (hBc : ∀ j, IsCompact (B j))
    {K : Set W} (hK : IsCompact K) (hKi : ∀ x ∈ K, (𝓡∂ 4).IsInteriorPoint x)
    (hSK : ∀ t, θ t '' S.carrier ⊆ K) (hBK : ∀ t j, θ t '' B j ⊆ K)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {t₀ ρ : ℝ} {z₀ : Strand k → ℂ → ℂ}
    {ν₀ : Strand k → ℂ → ℂ × ℂ} (h : H.IsSheets ρ (S.push (θ t₀)) z₀ ν₀)
    (hB : ∀ j i, ∀ q ∈ handleTube ρ, H i q ∉ θ t₀ '' B j) :
    ∃ (τ ε : ℝ) (Z : ℝ → Strand k → ℂ → ℂ) (N : ℝ → Strand k → ℂ → ℂ × ℂ),
      0 < τ ∧ 0 < ε ∧ H.IsSheetsOn θ S B (ball t₀ τ) ε Z N ∧
        ∀ a, ∀ w ∈ ball (0 : ℂ) ε, Z t₀ a w = z₀ a w ∧ N t₀ a w = ν₀ a w := by
  classical
  obtain ⟨r, hr, -, -, hrad⟩ := H.exists_radius hm hK hKi (r₀ := 0) one_pos
  -- the family read in the charts, from the time `t₀`
  let Ψ : Fin m → ℝ × (ℂ × ℂ) → ℂ × ℂ := fun i p =>
    invFunOn (H i) handleDomain (θ p.1 ((θ t₀).symm (H i p.2)))
  let O : Fin m → Set (ℝ × (ℂ × ℂ)) := fun i =>
    {p | p.2 ∈ handleDomain ∧ θ p.1 ((θ t₀).symm (H i p.2)) ∈ H i '' handleDomain}
  have hθ' : ∀ i, ∀ p : ℝ × (ℂ × ℂ), p.2 ∈ handleDomain →
      ContMDiffAt 𝓘(ℝ, ℝ × (ℂ × ℂ)) (𝓡∂ 4) ∞
        (fun p => θ p.1 ((θ t₀).symm (H i p.2))) p := fun i p hp => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (ℂ × ℂ)) (𝓡∂ 4) ∞ (fun p => (θ t₀).symm (H i p.2)) p :=
      ((θ t₀).symm.contMDiff _).comp p ((H.isLocalDiffeomorphAt' i _ hp).contMDiffAt.comp p
        contDiff_snd.contMDiff.contMDiffAt)
    exact (hθ _).comp p (contDiff_fst.contMDiff.contMDiffAt.prodMk h1)
  have hO : ∀ i, IsOpen (O i) := fun i => by
    have hc : ContinuousOn (fun p : ℝ × (ℂ × ℂ) => θ p.1 ((θ t₀).symm (H i p.2)))
        (Prod.snd ⁻¹' handleDomain) := fun p hp => (hθ' i p hp).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage (isOpen_domain.preimage continuous_snd)
      (H.isOpen_image i isOpen_domain subset_rfl)
  have hΨmem : ∀ i, ∀ p ∈ O i, Ψ i p ∈ handleDomain ∧
      H i (Ψ i p) = θ p.1 ((θ t₀).symm (H i p.2)) := fun i p hp => invFunOn_pos hp.2
  have hΨs : ∀ i, ContDiffOn ℝ ∞ (Ψ i) (O i) := fun i p hp => by
    obtain ⟨q, hq, hqe⟩ := hp.2
    have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_domain (H.injOn_apply i) hq
      (H.isLocalDiffeomorphAt' i q hq)).contMDiffAt
    rw [hqe] at h1
    exact (contMDiffAt_iff_contDiffAt.1 (h1.comp p (hθ' i p hp.1))).contDiffWithinAt
  let D : Fin m → ℝ × (ℂ × ℂ) → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun i p =>
    (fderiv ℝ (Ψ i) p).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ))
  have hD : ∀ i, ∀ p ∈ O i, HasFDerivAt (fun q => Ψ i (p.1, q)) (D i p) p.2 := fun i p hp => by
    have h1 : HasFDerivAt (Ψ i) (fderiv ℝ (Ψ i) p) (p.1, p.2) :=
      (((hΨs i).contDiffAt ((hO i).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  have hDc : ∀ i, ContinuousOn (D i) (O i) := fun i =>
    ((hΨs i).continuousOn_fderiv_of_isOpen (hO i) (by simp)).clm_comp continuousOn_const
  have hslice : ∀ i, ∀ p ∈ O i, (fun q => θ p.1 ((θ t₀).symm (H i q))) =ᶠ[𝓝 p.2]
      fun q => H i (Ψ i (p.1, q)) := fun i p hp => by
    filter_upwards [((hO i).preimage (continuous_const.prodMk continuous_id)).mem_nhds
      (show p.2 ∈ (fun q => (p.1, q)) ⁻¹' O i from hp)] with q hq
    exact (hΨmem i _ hq).2.symm
  -- the vectors
  have hvec : ∀ i, ∀ p ∈ O i, ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) ((θ t₀).symm.trans (θ p.1))
      (H.push i p.2 v) = H.push i (Ψ i p) (D i p v) := fun i p hp v =>
    H.tangentMap_push_eq (Ψ := fun q => Ψ i (p.1, q)) hp.1 (hΨmem i p hp).1
      ((((θ t₀).symm.trans (θ p.1)).mdifferentiable (by simp)) _) (hD i p hp) (hslice i p hp) v
  have hDinj : ∀ i, ∀ p ∈ O i, Injective (D i p) := fun i p hp v v' e => by
    refine H.push_injective i hp.1 ((LeftInverse.injective (tangentMap_symm_tangentMap
      ((θ t₀).symm.trans (θ p.1)))) ?_)
    rw [hvec i p hp, hvec i p hp, e]
  have hO₀ : ∀ i, ∀ q ∈ handleDomain, (t₀, q) ∈ O i ∧ Ψ i (t₀, q) = q := fun i q hq => by
    have he : θ t₀ ((θ t₀).symm (H i q)) = H i q := (θ t₀).apply_symm_apply _
    refine ⟨⟨hq, by rw [he]; exact mem_image_of_mem _ hq⟩, ?_⟩
    show invFunOn (H i) handleDomain (θ t₀ ((θ t₀).symm (H i q))) = q
    rw [he]
    exact (H.injOn_apply i).leftInvOn_invFunOn hq
  have hD₀ : ∀ i, ∀ q ∈ handleDomain, ∀ v, D i (t₀, q) v = v := fun i q hq v => by
    refine DFunLike.congr_fun ((hD i _ (hO₀ i q hq).1).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq ?_)) v
    filter_upwards [isOpen_domain.mem_nhds hq] with q' hq'
    exact (hO₀ i q' hq').2
  -- the graphs carried along
  let inc : Strand k → ℝ × ℂ → ℝ × (ℂ × ℂ) := fun a p => (p.1, (p.2, z₀ a p.2))
  have hincs : ∀ a, ContDiffOn ℝ ∞ (inc a) (univ ×ˢ ball 0 ρ) := fun a =>
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.prodMk
      ((h.contDiffOn a).comp contDiff_snd.contDiffOn fun p hp => hp.2))
  have hdom : ∀ a, ∀ w ∈ ball (0 : ℂ) ρ, (w, z₀ a w) ∈ handleDomain := fun a w hw =>
    handleTube_subset h.le_one (h.mem_tube a hw)
  let Oa : Strand k → Set (ℝ × ℂ) := fun a => (univ ×ˢ ball 0 ρ) ∩ inc a ⁻¹' O a.1
  have hOa : ∀ a, IsOpen (Oa a) := fun a =>
    (hincs a).continuousOn.isOpen_inter_preimage (isOpen_univ.prod isOpen_ball) (hO _)
  let Φ : Strand k → ℝ × ℂ → ℂ × ℂ := fun a p => Ψ a.1 (inc a p)
  have hΦs : ∀ a, ContDiffOn ℝ ∞ (Φ a) (Oa a) := fun a =>
    (hΨs a.1).comp ((hincs a).mono inter_subset_left) fun p hp => hp.2
  have hOa₀ : ∀ a, ∀ w ∈ ball (0 : ℂ) ρ, (t₀, w) ∈ Oa a ∧ Φ a (t₀, w) = (w, z₀ a w) :=
    fun a w hw => ⟨⟨⟨mem_univ _, hw⟩, (hO₀ a.1 _ (hdom a w hw)).1⟩,
      (hO₀ a.1 _ (hdom a w hw)).2⟩
  let G : Strand k → ℝ × ℂ → ℂ →L[ℝ] ℂ × ℂ := fun a p =>
    (D a.1 (inc a p)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ (z₀ a) p.2))
  have hG : ∀ a, ∀ p ∈ Oa a, HasFDerivAt (fun y => Φ a (p.1, y)) (G a p) p.2 := fun a p hp =>
    HasFDerivAt.comp (g := fun q : ℂ × ℂ => Ψ a.1 (p.1, q)) (f := fun y : ℂ => (y, z₀ a y)) p.2
      (hD a.1 _ hp.2) ((hasFDerivAt_id p.2).prodMk
        ((((h.contDiffOn a).contDiffAt (isOpen_ball.mem_nhds hp.1.2)).differentiableAt
          (by simp)).hasFDerivAt))
  let A : Strand k → ℝ × ℂ → ℂ →L[ℝ] ℂ := fun a p => (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (G a p)
  let J : Strand k → ℝ × ℂ → ℝ := fun a p =>
    (A a p 1).re * (A a p Complex.I).im - (A a p 1).im * (A a p Complex.I).re
  have hJc : ∀ a, ContinuousOn (J a) (Oa a) := fun a => by
    have h1 : ∀ u : ℂ, ContinuousOn (fun p => A a p u) (Oa a) := fun u =>
      continuous_fst.comp_continuousOn (((hDc a.1).comp ((hincs a).continuousOn.mono
        inter_subset_left) fun p hp => hp.2).clm_apply (continuousOn_const.prodMk
          ((((h.contDiffOn a).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp
            continuous_snd.continuousOn fun p hp => hp.1.2).clm_apply continuousOn_const)))
    exact ((Complex.continuous_re.comp_continuousOn (h1 1)).mul
      (Complex.continuous_im.comp_continuousOn (h1 _))).sub
      ((Complex.continuous_im.comp_continuousOn (h1 1)).mul
        (Complex.continuous_re.comp_continuousOn (h1 _)))
  have hdet : ∀ a p u v, (A a p u).re * (A a p v).im - (A a p u).im * (A a p v).re =
      J a p * (u.re * v.im - u.im * v.re) := fun a p u v => by
    have h1 := det_apply_apply (A a p).toLinearMap
    simp only [ContinuousLinearMap.coe_coe] at h1
    simp [J, h1 u v, h1 1 Complex.I]
  have hA₀ : ∀ a, ∀ w ∈ ball (0 : ℂ) ρ, ∀ u, A a (t₀, w) u = u := fun a w hw u => by
    show (D a.1 (t₀, (w, z₀ a w)) (u, fderiv ℝ (z₀ a) w u)).1 = u
    rw [hD₀ a.1 _ (hdom a w hw)]
  let Oa' : Strand k → Set (ℝ × ℂ) := fun a => Oa a ∩ J a ⁻¹' Ioi 0
  have hOa' : ∀ a, IsOpen (Oa' a) := fun a => (hJc a).isOpen_inter_preimage (hOa a) isOpen_Ioi
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self h.pos
  have hOa'₀ : ∀ a, (t₀, 0) ∈ Oa' a := fun a => ⟨(hOa₀ a 0 h0ρ).1, by
    simp [J, hA₀ a 0 h0ρ]⟩
  -- the inverse function theorem
  let Λ : Strand k → ℝ × ℂ → ℝ × ℂ := fun a p => (p.1, (Φ a p).1)
  have hΛs : ∀ a, ContDiffOn ℝ ∞ (Λ a) (Oa a) := fun a =>
    contDiff_fst.contDiffOn.prodMk (hΦs a).fst
  have hP : ∀ a, ∃ P : PartialDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞,
      (t₀, 0) ∈ P.source ∧ EqOn (Λ a) P P.source := fun a => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [(hOa a).mem_nhds (hOa₀ a 0 h0ρ).1] with p hp
      exact contMDiffAt_iff_contDiffAt.2 ((hΛs a).contDiffAt ((hOa a).mem_nhds hp))
    · rw [mfderiv_eq_fderiv]
      have hΦd := (((hΦs a).contDiffAt ((hOa a).mem_nhds (hOa₀ a 0 h0ρ).1)).differentiableAt
        (by simp)).hasFDerivAt
      have h1 : ∀ u, ((fderiv ℝ (Φ a) (t₀, 0)) ((0 : ℝ), u)).1 = u := fun u => by
        have h2 := DFunLike.congr_fun ((hG a _ (hOa₀ a 0 h0ρ).1).unique
          (hΦd.comp (0 : ℂ) ((hasFDerivAt_const t₀ (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))))) u
        exact (congrArg Prod.fst h2).symm.trans (hA₀ a 0 h0ρ u)
      have h3 : HasFDerivAt (Λ a) _ (t₀, 0) := hasFDerivAt_fst.prodMk hΦd.fst
      rw [h3.fderiv]
      have hinj : Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ (Φ a) (t₀, 0)))) := by
        refine (injective_iff_map_eq_zero _).2 ?_
        rintro ⟨τ, u⟩ e
        obtain rfl : τ = 0 := congrArg Prod.fst e
        exact Prod.ext rfl ((h1 u).symm.trans (congrArg Prod.snd e))
      exact ⟨hinj, (LinearMap.injective_iff_surjective (f := ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ (Φ a) (t₀, 0)))).toLinearMap)).1 hinj⟩
  choose P hP₀ hPeq using hP
  have hΛ₀ : ∀ a, ∀ w ∈ ball (0 : ℂ) ρ, Λ a (t₀, w) = (t₀, w) := fun a w hw =>
    Prod.ext rfl (congrArg Prod.fst (hOa₀ a w hw).2)
  -- the radii
  obtain ⟨r₁, hr₁, hbox⟩ := Metric.eventually_nhds_iff.1 ((eventually_all (ι := Strand k)).2
    fun a => (((P a).open_source.inter (hOa' a)).mem_nhds ⟨hP₀ a, hOa'₀ a⟩ :
      ∀ᶠ p in 𝓝 ((t₀, 0) : ℝ × ℂ), p ∈ (P a).source ∩ Oa' a))
  set r₁' := min r₁ ρ
  have hr₁' : 0 < r₁' := lt_min hr₁ h.pos
  let V : Fin m → Set W := fun i => θ t₀ ⁻¹' (H i '' handleTube r₁')
  have hV : ∀ i, IsOpen (V i) := fun i => (H.isOpen_image i (isOpen_ball.prod isOpen_ball)
    (handleTube_subset ((min_le_right _ _).trans h.le_one))).preimage (θ t₀).continuous
  have hθc : Continuous fun p : ℝ × W => (fun t => (θ t : W → W)) p.1 p.2 := hθ.continuous
  have e1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, 0), ∀ i, ∀ y ∈ S.carrier, ∀ x : ℂ, ‖x‖ ≤ r →
      θ p.1 y = H i (p.2, x) → y ∈ V i := eventually_all.2 fun i =>
    H.eventually_fibre_mem (θ := fun t => ⇑(θ t)) (t₀ := t₀) hθc S.isCompact_carrier' (hV i) i hr.2 fun y _ x hx he =>
      ⟨((0 : ℂ), x), ⟨mem_ball_self hr₁', mem_ball_zero_iff.2 (hx.trans_lt hr.2)⟩, he.symm⟩
  have e2 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, 0), ∀ j i, ∀ y ∈ B j, ∀ x : ℂ, ‖x‖ ≤ r →
      θ p.1 y = H i (p.2, x) → y ∈ (∅ : Set W) := eventually_all.2 fun j => eventually_all.2 fun i =>
    H.eventually_fibre_mem (θ := fun t => ⇑(θ t)) (t₀ := t₀) hθc (hBc j) isOpen_empty i hr.2 fun y hy x hx he =>
      absurd ⟨y, hy, he⟩ (hB j i _ ⟨h0ρ, mem_ball_zero_iff.2 (hx.trans_lt hr.2)⟩)
  have e3 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, 0), ∀ a,
      p ∈ (P a).target ∧ dist ((P a).symm p) (t₀, 0) < r₁' := eventually_all.2 fun a => by
    have h1 : (P a) (t₀, 0) = (t₀, 0) := (hPeq a (hP₀ a)).symm.trans (hΛ₀ a 0 h0ρ)
    have h2 : ((t₀, 0) : ℝ × ℂ) ∈ (P a).target := h1 ▸ (P a).map_source (hP₀ a)
    have h3 : (P a).symm (t₀, 0) = (t₀, 0) := by
      conv_lhs => rw [← h1]
      exact (P a).left_inv (hP₀ a)
    have h4 : ContinuousAt (P a).symm (t₀, 0) :=
      (P a).contMDiffOn_invFun.continuousOn.continuousAt ((P a).open_target.mem_nhds h2)
    refine Filter.Eventually.and ((P a).open_target.mem_nhds h2) (h4.eventually (p := fun q => dist q ((t₀, 0) : ℝ × ℂ) < r₁') ?_)
    rw [h3]
    exact ball_mem_nhds _ hr₁'
  obtain ⟨r₂, hr₂, hgood⟩ := Metric.eventually_nhds_iff.1 ((e1.and e2).and e3)
  set ε := min (min r₂ r₁') (1 / 2)
  have hε : 0 < ε := lt_min (lt_min hr₂ hr₁') (by norm_num)
  have hε2 : ε ≤ r₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hεr : ε ≤ r₁' := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hnear : ∀ t ∈ ball t₀ ε, ∀ w ∈ ball (0 : ℂ) ε, dist ((t, w) : ℝ × ℂ) (t₀, 0) < ε :=
    fun t ht w hw => max_lt ht hw
  have hsmall : ∀ i, ∀ w ∈ ball (0 : ℂ) ε, ∀ x : ℂ, ‖x‖ < 1 → H i (w, x) ∈ K → ‖x‖ ≤ r :=
    fun i w hw x hx hxK => by
    have hw' := (mem_ball_zero_iff.1 hw).trans_le hε1
    rcases hrad i _ ⟨mem_ball_zero_iff.2 (hw'.trans one_lt_two), mem_ball_zero_iff.2 hx⟩ hxK with
      h1 | h1
    · exact h1.le
    · simp only at h1
      linarith [hr.2]
  let Z : ℝ → Strand k → ℂ → ℂ := fun t a w => (Φ a ((P a).symm (t, w))).2
  let N : ℝ → Strand k → ℂ → ℂ × ℂ := fun t a w =>
    D a.1 (inc a ((P a).symm (t, w))) (ν₀ a ((P a).symm (t, w)).2)
  -- the facts at a point of the new sheets
  have hpt : ∀ a, ∀ t ∈ ball t₀ ε, ∀ w ∈ ball (0 : ℂ) ε, ∃ y ∈ ball (0 : ℂ) r₁',
      (P a).symm (t, w) = (t, y) ∧ (t, y) ∈ Oa' a ∧ Φ a (t, y) = (w, Z t a w) := by
    intro a t ht w hw
    obtain ⟨htar, hd⟩ := (hgood ((hnear t ht w hw).trans_le hε2)).2 a
    obtain ⟨hsrc, hO'⟩ := hbox (hd.trans_le (min_le_left _ _)) a
    have he : Λ a ((P a).symm (t, w)) = (t, w) := (hPeq a hsrc).trans ((P a).right_inv htar)
    have h1 : (P a).symm (t, w) = (t, ((P a).symm (t, w)).2) :=
      Prod.ext (congrArg Prod.fst he :) rfl
    refine ⟨_, (le_max_right _ _).trans_lt hd, h1, h1 ▸ hO', ?_⟩
    rw [← h1]
    exact Prod.ext (congrArg Prod.snd he) rfl
  have hρy : ball (0 : ℂ) r₁' ⊆ ball 0 ρ := ball_subset_ball (min_le_right _ _)
  have hmapS : ∀ a, MapsTo (P a).symm (ball t₀ ε ×ˢ ball (0 : ℂ) ε) (Oa a) := fun a p hp => by
    obtain ⟨y, -, hy, hyO, -⟩ := hpt a p.1 hp.1 p.2 hp.2
    show (P a).symm (p.1, p.2) ∈ Oa a
    rw [hy]
    exact hyO.1
  have hsymm : ∀ a, ContDiffOn ℝ ∞ (P a).symm (ball t₀ ε ×ˢ ball (0 : ℂ) ε) := fun a =>
    (contMDiffOn_iff_contDiffOn.1 (P a).contMDiffOn_invFun).mono fun p hp =>
      ((hgood ((hnear p.1 hp.1 p.2 hp.2).trans_le hε2)).2 a).1
  have hZs : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => Z p.1 a p.2)
      (ball t₀ ε ×ˢ ball (0 : ℂ) ε) := fun a => ((hΦs a).comp (hsymm a) (hmapS a)).snd
  have hNs : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => N p.1 a p.2)
      (ball t₀ ε ×ˢ ball (0 : ℂ) ε) := fun a => by
    have h1 : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (Ψ a.1) (inc a p)) (Oa a) :=
      ((hΨs a.1).fderiv_of_isOpen (hO a.1) le_rfl).comp ((hincs a).mono inter_subset_left)
        fun p hp => hp.2
    exact ((h1.clm_comp contDiffOn_const).clm_apply
      ((h.contDiffOn_field a).comp contDiff_snd.contDiffOn fun p hp => hp.1.2)).comp (hsymm a)
        (hmapS a)
  have hat : ∀ {t : ℝ}, t ∈ ball t₀ ε →
      MapsTo (fun w : ℂ => (t, w)) (ball 0 ε) (ball t₀ ε ×ˢ ball (0 : ℂ) ε) :=
    fun ht _ hw => ⟨ht, hw⟩
  refine ⟨ε, ε, Z, N, hε, hε, ⟨hZs, hNs, fun t ht => ?_, fun t ht j i q hq => ?_⟩,
    fun a w hw => ?_⟩
  · -- the sheets at one time
    set φ := (θ t₀).symm.trans (θ t)
    have hc : (S.push (θ t)).carrier = φ '' (S.push (θ t₀)).carrier := by
      show θ t '' S.carrier = φ '' (θ t₀ '' S.carrier)
      rw [image_image]
      simp [φ]
    have hdT : ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ t₀) v) =
        tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ t) v := fun v => by
      rw [tangentMap_trans_apply, tangentMap_symm_tangentMap]
    have hf : (S.push (θ t)).frames = Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ)
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) '' (S.push (θ t₀)).frames := by
      show Prod.map _ _ '' S.frames = Prod.map _ _ '' (Prod.map _ _ '' S.frames)
      rw [image_image]
      exact image_congr fun v _ => Prod.ext (hdT v.1).symm (hdT v.2).symm
    have hn : (S.push (θ t)).normal =
        tangentMap (𝓡∂ 4) (𝓡∂ 4) φ '' (S.push (θ t₀)).normal := by
      show tangentMap _ _ _ '' S.normal = tangentMap _ _ _ '' (tangentMap _ _ _ '' S.normal)
      rw [image_image]
      exact image_congr fun v _ => (hdT v).symm
    -- a sheet near a point of it
    have key : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, ∃ y, y ∈ ball (0 : ℂ) ρ ∧
        inc a (t, y) ∈ O a.1 ∧ φ (H a.1 (y, z₀ a y)) = H a.1 (w, Z t a w) ∧
        (∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push a.1 (y, z₀ a y) v) =
          H.push a.1 (w, Z t a w) (D a.1 (inc a (t, y)) v)) ∧
        N t a w = D a.1 (inc a (t, y)) (ν₀ a y) ∧ ‖Z t a w‖ < 1 ∧
        DifferentiableAt ℝ (Z t a) w ∧ 0 < J a (t, y) ∧
        ∀ u, G a (t, y) u = (A a (t, y) u, fderiv ℝ (Z t a) w (A a (t, y) u)) := by
      intro a w hw
      obtain ⟨y, hy, hsy, hyO, hΦy⟩ := hpt a t ht w hw
      have hmem := hΨmem a.1 _ hyO.1.2
      have h1 : φ (H a.1 (y, z₀ a y)) = H a.1 (w, Z t a w) := by
        rw [← hΦy]
        exact (hmem.2).symm
      have hZd : DifferentiableAt ℝ (Z t a) w :=
        (((hZs a).comp (contDiff_const.prodMk contDiff_id).contDiffOn (hat ht)).contDiffAt
          (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
      refine ⟨y, hρy hy, hyO.1.2, h1, fun v => ?_, by simp only [N, hsy], ?_, hZd, hyO.2,
        fun u => Prod.ext rfl ?_⟩
      · rw [← hΦy]
        exact hvec a.1 _ hyO.1.2 v
      · have h2 := hmem.1.2
        rw [show Ψ a.1 (inc a (t, y)) = _ from hΦy] at h2
        exact mem_ball_zero_iff.1 h2
      · have hsrc : (t, y) ∈ (P a).source := by
          rw [← hsy]
          exact (P a).map_target ((hgood ((hnear t ht w hw).trans_le hε2)).2 a).1
        have hev : (fun x => (Φ a (t, x)).2) =ᶠ[𝓝 y] fun x => Z t a (Φ a (t, x)).1 := by
          filter_upwards [((P a).open_source.preimage
            (continuous_const.prodMk continuous_id)).mem_nhds
              (show y ∈ (fun x => (t, x)) ⁻¹' (P a).source from hsrc)] with x hx
          show _ = (Φ a ((P a).symm (t, (Φ a (t, x)).1))).2
          rw [show (t, (Φ a (t, x)).1) = P a (t, x) from hPeq a hx]
          exact congrArg (fun q => (Φ a q).2) ((P a).left_inv hx).symm
        have hg := hG a (t, y) hyO.1
        have hg1 : HasFDerivAt (fun x => (Φ a (t, x)).1) (A a (t, y)) y := hg.fst
        have hg2 : HasFDerivAt (fun x => (Φ a (t, x)).2)
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (G a (t, y))) y := hg.snd
        have h3 : HasFDerivAt (Z t a) (fderiv ℝ (Z t a) w) (Φ a (t, y)).1 := by
          rw [hΦy]
          exact hZd.hasFDerivAt
        exact DFunLike.congr_fun (hg2.unique ((HasFDerivAt.comp (f := fun x => (Φ a (t, x)).1) y h3
          hg1).congr_of_eventuallyEq hev)) u
    have hpre : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, ∀ y, φ (H a.1 (y, z₀ a y)) = H a.1 (w, Z t a w) →
        ∀ x, φ x = H a.1 (w, Z t a w) → x = H a.1 (y, z₀ a y) := fun a w _ y he x hx =>
      EquivLike.injective φ (hx.trans he.symm)
    refine ⟨hε, hε1, fun a => ?_, fun a => ?_, fun a w hw => ?_, fun a b w hw hab he => ?_,
      fun a w hw h0 => ?_, fun i w hw x hx => ?_, fun a w hw q hq => ?_, fun a w hw x hx => ?_⟩
    · exact (hZs a).comp (contDiff_const.prodMk contDiff_id).contDiffOn (hat ht)
    · exact (hNs a).comp (contDiff_const.prodMk contDiff_id).contDiffOn (hat ht)
    · obtain ⟨y, -, -, -, -, -, hn, -⟩ := key a w hw
      exact hn
    · obtain ⟨y, hy, -, h1, -⟩ := key a w hw
      obtain ⟨y', hy', -, h1', -⟩ := key b w hw
      rw [← hab, ← he] at h1'
      have h2 := (H.injective' a.1 a.1 _ (hdom a y hy) _ (hdom b y' hy')
        (EquivLike.injective φ (h1.trans h1'.symm))).2
      obtain ⟨rfl, h3⟩ := Prod.mk.injEq .. ▸ h2
      exact h.injective a b y hy hab h3
    · obtain ⟨y, hy, hyO, -, -, hN, -, -, hJ, hGu⟩ := key a w hw
      obtain ⟨c, hc'⟩ := (Manifold.graphNormalPart_eq_zero_iff _ _ _).1 h0
      obtain ⟨α, β, hu⟩ := exists_smul_add_smul_eq (u := A a (t, y) 1)
        (v := A a (t, y) Complex.I) hJ.ne' c
      refine h.field_ne a y hy ((Manifold.graphNormalPart_eq_zero_iff _ _ _).2
        ⟨α • 1 + β • Complex.I, hDinj a.1 _ hyO ?_⟩)
      show _ = G a (t, y) (α • 1 + β • Complex.I)
      rw [hGu, map_add, map_smul, map_smul, hu, ← hc', hN]
    · constructor
      · intro hmem
        obtain ⟨p, hp, hpe⟩ := hmem
        have hxr := hsmall i w hw x hx (hSK t ⟨p, hp, hpe⟩)
        obtain ⟨⟨w₀, x₀⟩, hw₀, hpV⟩ := (hgood ((hnear t ht w hw).trans_le hε2)).1.1 i p hp x hxr hpe
        have hw₀' := hρy hw₀.1
        obtain ⟨b, rfl, rfl⟩ := (h.carrier_iff i w₀ hw₀' x₀ (mem_ball_zero_iff.1 hw₀.2)).1
          (hpV ▸ mem_image_of_mem _ hp)
        have hbb := hbox (y := (t, w₀)) ((max_lt (lt_of_lt_of_le ht hεr)
          hw₀.1).trans_le (min_le_left _ _)) b
        have hΦb : Φ b (t, w₀) = (w, x) := by
          refine H.injOn_apply b.1 (hΨmem b.1 _ hbb.2.1.2).1
            ⟨mem_ball_zero_iff.2 (((mem_ball_zero_iff.1 hw).trans_le hε1).trans one_lt_two),
              mem_ball_zero_iff.2 hx⟩ ?_
          rw [(hΨmem b.1 _ hbb.2.1.2).2, ← hpe]
          show θ t ((θ t₀).symm (H b.1 (w₀, z₀ b w₀))) = _
          rw [hpV, (θ t₀).symm_apply_apply]
        refine ⟨b, rfl, ?_⟩
        show (Φ b ((P b).symm (t, w))).2 = x
        rw [show (t, w) = P b (t, w₀) from
          (Prod.ext rfl (congrArg Prod.fst hΦb).symm : (t, w) = Λ b (t, w₀)).trans (hPeq b hbb.1)]
        exact (congrArg (fun q => (Φ b q).2) ((P b).left_inv hbb.1)).trans (congrArg Prod.snd hΦb)
      · rintro ⟨a, rfl, rfl⟩
        obtain ⟨y, hy, -, h1, -⟩ := key a w hw
        rw [hc, ← h1]
        exact mem_image_of_mem _ ((h.carrier_iff a.1 y hy _ (h.norm_lt a y hy)).2 ⟨a, rfl, rfl⟩)
    · obtain ⟨y, hy, -, h1, hv, -, -, -, hJ, hGu⟩ := key a w hw
      have hd' : ∀ u, D a.1 (inc a (t, y)) (u, fderiv ℝ (z₀ a) y u) =
          (A a (t, y) u, fderiv ℝ (Z t a) w (A a (t, y) u)) := hGu
      constructor
      · intro hqm
        rw [hf] at hqm
        obtain ⟨q₀, hq₀, rfl⟩ := hqm
        obtain ⟨u, v, huv, rfl⟩ := (h.frames_iff a y hy q₀ (hpre a w hw y h1 _ hq)).1 hq₀
        refine ⟨A a (t, y) u, A a (t, y) v, ?_, ?_⟩
        · rw [hdet, ← mul_assoc, mul_comm a.direction, mul_assoc]
          exact mul_neg_of_pos_of_neg hJ huv
        · rw [Prod.map_apply, hv, hv, hd', hd']
      · rintro ⟨u, v, huv, rfl⟩
        have hsur : ∀ c, ∃ x, A a (t, y) x = c := fun c => by
          obtain ⟨α, β, e⟩ := exists_smul_add_smul_eq (u := A a (t, y) 1)
            (v := A a (t, y) Complex.I) hJ.ne' c
          exact ⟨α • 1 + β • Complex.I, by rw [map_add, map_smul, map_smul, e]⟩
        obtain ⟨u₀, rfl⟩ := hsur u
        obtain ⟨v₀, rfl⟩ := hsur v
        rw [hdet, ← mul_assoc, mul_comm a.direction, mul_assoc] at huv
        rw [hf]
        refine ⟨(H.push a.1 (y, z₀ a y) (u₀, fderiv ℝ (z₀ a) y u₀),
          H.push a.1 (y, z₀ a y) (v₀, fderiv ℝ (z₀ a) y v₀)), (h.frames_iff a y hy _ rfl).2
            ⟨u₀, v₀, neg_of_mul_neg_right huv hJ.le, rfl⟩, ?_⟩
        rw [Prod.map_apply, hv, hv, hd', hd']
    · obtain ⟨y, hy, -, h1, hv, hN, -⟩ := key a w hw
      rw [hn]
      constructor
      · rintro ⟨x₀, hx₀, rfl⟩
        rw [(h.normal_iff a y hy x₀ (hpre a w hw y h1 _ hx)).1 hx₀, hv, hN]
      · intro he
        exact ⟨_, (h.normal_iff a y hy _ rfl).2 rfl, by rw [he, hv, hN]⟩
  · rintro ⟨p, hp, hpe⟩
    have hq' : ‖q.2‖ < 1 := mem_ball_zero_iff.1 hq.2
    have hxr := hsmall i q.1 hq.1 q.2 hq' (hBK t j ⟨p, hp, hpe⟩)
    exact ((hgood ((hnear t ht q.1 hq.1).trans_le hε2)).1.2 j i p hp q.2 hxr hpe :)
  · obtain ⟨y, hy, hsy, hyO, -⟩ := hpt a t₀ (mem_ball_self hε) w hw
    have hw' : w ∈ ball (0 : ℂ) ρ := hρy (ball_subset_ball hεr hw)
    have hsrc : (t₀, w) ∈ (P a).source := (hbox (y := (t₀, w))
      ((hnear t₀ (mem_ball_self hε) w hw).trans_le (hεr.trans (min_le_left _ _))) a).1
    have h1 : (P a).symm (t₀, w) = (t₀, w) := by
      conv_lhs => rw [← hΛ₀ a w hw', hPeq a hsrc]
      exact (P a).left_inv hsrc
    exact ⟨by simp only [Z, h1, (hOa₀ a w hw').2],
      by simp only [N, h1]; exact hD₀ a.1 _ (hdom a w hw') _⟩

end HandleChart

end Lasagna

end
