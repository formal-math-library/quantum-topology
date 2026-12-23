/-
The 0-trace of a slice knot immerses injectively in four-space.
-/
import Canon.Lemmas.Kirby.ZeroTrace.HandleGerm
import Canon.Lemmas.Kirby.ZeroTrace.HandleMap
import Canon.Lemmas.Kirby.ZeroTrace.SliceOfImmersion
import Canon.Lemmas.Knot.DiscTube
import Canon.Lemmas.Knot.DiscTubeFraming
import Canon.Lemmas.Knot.SliceDiscParam
import Canon.Lemmas.Manifold.InwardPush

/-!
# A slice disc gives an embedded trace

For a slice knot the inversion in the sphere makes of the disc in the ball a disc outside it, whose
tube has the framing of the 0-trace.  The ball and this tube, straightened along the attaching
region, receive the trace pushed into its interior.

## Main results

* `Kirby.TraceGluing.exists_outsideTube`: the tube outside the ball.
* `Kirby.TraceGluing.exists_immersion_of_isSlice`: the trace of a slice knot immerses injectively
  in `ℝ⁴`.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Kirby.TraceGluing

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The tube outside the ball.**  Along a slice disc turned inside out a tube of zero framing
extends to a tube outside the ball. -/
theorem exists_outsideTube (T : Knot.Tube K) (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = 0)
    (hK : Knot.IsSlice K) :
    ∃ (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ Φ ∧
      InjOn Φ (closedBall 0 1 ×ˢ closedBall 0 ε) ∧
      (∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε, Bijective (fderiv ℝ Φ q)) ∧
      (∀ z w, ‖z‖ < 1 → ‖w‖ ≤ ε → 1 < ‖Φ (z, w)‖) ∧
      (∀ (a : Circle) (w : ℂ), ‖w‖ ≤ ε → Φ ((a : ℂ), w) = tubePoint T (a, w)) ∧
      ∀ (a : Circle) (w : ℂ), ‖w‖ ≤ ε →
        ⟪Φ ((a : ℂ), w), fderiv ℝ Φ ((a : ℂ), w) ((a : ℂ), 0)⟫_ℝ < 0 := by
  obtain ⟨d, hd, hdi, hdd, hdin, hdK, hdout, hdne⟩ := hK.exists_disc_ne_zero
  obtain ⟨n, Δ, ε₁, hε₁, hε₁1, hΔ, hΔi, hΔd, hΔin, hΔT, hΔout, hΔ0⟩ :=
    T.exists_discTube hd hdi hdd hdin hdK hdout
  obtain rfl : n = 0 :=
    Knot.Tube.eq_zero_of_twisted_discTube T hlk n Δ hε₁ hΔ.continuous.continuousOn hΔi hΔin hΔT
  obtain ⟨ε₂, hε₂, -, hsub⟩ := Knot.Tube.exists_closedBall_prod_subset
    (isOpen_compl_singleton.preimage hΔ.continuous) (fun z hz => by
      show Δ (z, 0) ≠ 0
      rw [hΔ0]
      exact hdne z hz)
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set S := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε with hSdef
  have hS₁ : S ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε₁ :=
    Set.prod_mono subset_rfl (closedBall_subset_closedBall (min_le_left _ _))
  have hne : ∀ q ∈ S, Δ q ≠ 0 := fun q hq =>
    hsub (Set.prod_mono subset_rfl (closedBall_subset_closedBall (min_le_right _ _)) hq)
  have hSc : IsCompact S := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 ε)
  obtain ⟨q₀, hq₀, hmin⟩ := hSc.exists_isMinOn
    (f := fun q => ‖Δ q‖) ⟨(0, 0), mem_closedBall_self zero_le_one, mem_closedBall_self hε.le⟩
    hΔ.continuous.norm.continuousOn
  set c := ‖Δ q₀‖ ^ 2
  have hc : 0 < c := pow_pos (norm_pos_iff.2 (hne q₀ hq₀)) 2
  -- the inversion, made smooth at the origin
  let J : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x =>
    Real.smoothTransition ((4 * ‖x‖ ^ 2 - c) / c) • sphereInversion x
  have hJ : ContDiff ℝ ∞ J := contDiff_iff_contDiffAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 4)))).congr_of_eventuallyEq ?_
      have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) => (4 * ‖y‖ ^ 2 - c) / c) 0 := by
        fun_prop
      filter_upwards [hcont.eventually_lt continuousAt_const (show
        (4 * ‖(0 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 - c) / c < 0 by simp; field_simp; linarith)]
        with y hy
      simp [J, Real.smoothTransition.zero_of_nonpos hy.le]
    · exact (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const
            _)).contDiffAt.smul
        (contDiffOn_sphereInversion.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
  have hnear : ∀ q ∈ S, J =ᶠ[𝓝 (Δ q)] sphereInversion := by
    intro q hq
    have h : c ≤ ‖Δ q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hmin hq) 2
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds
      (show c / 2 < ‖Δ q‖ ^ 2 by linarith)] with y hy
    change c / 2 < ‖y‖ ^ 2 at hy
    simp only [J]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hc]; linarith), one_smul]
  have hJΔ : ∀ q ∈ S, J (Δ q) = sphereInversion (Δ q) := fun q hq => (hnear q hq).self_of_nhds
  have hΔat : ∀ q, DifferentiableAt ℝ Δ q := fun q => hΔ.differentiable (by simp) q
  have hcirc : ∀ (a : Circle) (w : ℂ), ‖w‖ ≤ ε →
      ((a : ℂ), w) ∈ S ∧ ‖Δ ((a : ℂ), w)‖ = 1 ∧ J (Δ ((a : ℂ), w)) = tubePoint T (a, w) := by
    intro a w hw
    have hq : ((a : ℂ), w) ∈ S :=
      ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, mem_closedBall_zero_iff.2 hw⟩
    have h := hΔT (Complex.arg (a : ℂ)) w (hw.trans (min_le_left _ _))
    rw [Circle.exp_arg, Int.cast_zero, zero_mul, Circle.exp_zero, Circle.coe_one, one_mul] at h
    have h1 : ‖Δ ((a : ℂ), w)‖ = 1 := by rw [h]; exact norm_eq_of_mem_sphere _
    refine ⟨hq, h1, ?_⟩
    rw [hJΔ _ hq, sphereInversion, h1, one_pow, inv_one, one_smul, h]
    rfl
  refine ⟨fun q => J (Δ q), ε, hε, hJ.comp hΔ, fun q hq q' hq' e => ?_, fun q hq => ?_,
    fun z w hz hw => ?_, fun a w hw => (hcirc a w hw).2.2, fun a w hw => ?_⟩
  · simp only [hJΔ q hq, hJΔ q' hq'] at e
    refine hΔi (hS₁ hq) (hS₁ hq') ?_
    rw [← sphereInversion_sphereInversion (hne q hq), e,
      sphereInversion_sphereInversion (hne q' hq')]
  · rw [show (fun q => J (Δ q)) = J ∘ Δ from rfl,
      fderiv_comp q (hJ.differentiable (by simp) _) (hΔat q), (hnear q hq).fderiv_eq]
    exact (bijective_fderiv_sphereInversion (hne q hq)).comp (hΔd q (hS₁ hq))
  · have hq : (z, w) ∈ S := ⟨mem_closedBall_zero_iff.2 hz.le, mem_closedBall_zero_iff.2 hw⟩
    show 1 < ‖J (Δ (z, w))‖
    rw [hJΔ _ hq, norm_sphereInversion]
    exact (one_lt_inv₀ (norm_pos_iff.2 (hne _ hq))).2 (hΔin z w hz (hw.trans (min_le_left _ _)))
  · obtain ⟨hq, h1, -⟩ := hcirc a w hw
    set q : ℂ × ℂ := ((a : ℂ), w)
    have hu := (hΔat q).hasFDerivAt.norm_sq
    have hv := ((hJ.differentiable (by simp) _).comp q (hΔat q)).hasFDerivAt.norm_sq
    have hinv := (hasDerivAt_inv (show ‖Δ q‖ ^ 2 ≠ 0 by rw [h1]; norm_num)).comp_hasFDerivAt q hu
    have heq : (fun r => ‖(J ∘ Δ) r‖ ^ 2) =ᶠ[𝓝 q] ((fun y : ℝ => y⁻¹) ∘ fun r => ‖Δ r‖ ^ 2) := by
      filter_upwards [hΔ.continuous.continuousAt.eventually (hnear q hq)] with r hr
      simp only [comp_apply, hr, norm_sphereInversion, inv_pow]
    have h := congrArg (fun M : ℂ × ℂ →L[ℝ] ℝ => M ((a : ℂ), 0))
      ((hv.congr_of_eventuallyEq heq.symm).unique hinv)
    simp [h1] at h
    have hpos := hΔout (a : ℂ) w a.norm_coe (hw.trans (min_le_left _ _))
    simp only [comp_def] at h
    linarith

variable {T : Knot.Tube K} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]

/-- A map whose composite with a local diffeomorphism is smooth with injective differential is
so itself. -/
theorem contMDiffAt_and_injective_of_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → W} {p : E} {F : W → EuclideanSpace ℝ (Fin 4)}
    {h : E → EuclideanSpace ℝ (Fin 4)} (hg : ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ g y)
    (hgd : Bijective (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) g p)) (hF : F ∘ g =ᶠ[𝓝 p] h)
    (hh : ContDiffAt ℝ ∞ h p) (hhd : Injective (fderiv ℝ h p)) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ F (g p) ∧
      Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F (g p)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Φ, hpΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint hg hgd
  have htgt : g p ∈ Φ.target := hΦ hpΦ ▸ Φ.map_source hpΦ
  have hinv : Φ.symm (g p) = p := by rw [hΦ hpΦ]; exact Φ.left_inv hpΦ
  have hsymm : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, E) ∞ Φ.symm (g p) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds htgt)
  have hFeq : F =ᶠ[𝓝 (g p)] h ∘ Φ.symm := by
    have h1 : ∀ᶠ x in 𝓝 (g p), (F ∘ g) (Φ.symm x) = h (Φ.symm x) :=
      hsymm.continuousAt.eventually (hinv.symm ▸ hF)
    filter_upwards [h1, Φ.open_target.mem_nhds htgt] with x hx hxt
    have e : g (Φ.symm x) = x :=
      (hΦ (Φ.toPartialEquiv.map_target hxt)).trans (Φ.toPartialEquiv.right_inv hxt)
    exact (congrArg F e).symm.trans hx
  have hh' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ h (Φ.symm (g p)) := by
    rw [hinv]; exact hh.contMDiffAt
  have hFs : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ F (g p) :=
    (hh'.comp _ hsymm).congr_of_eventuallyEq hFeq
  refine ⟨hFs, ?_⟩
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (F ∘ g) p =
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F (g p)).comp
        (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) g p) :=
    mfderiv_comp p (hFs.mdifferentiableAt (by simp)) (hg.self_of_nhds.mdifferentiableAt (by simp))
  rw [hF.mfderiv_eq, mfderiv_eq_fderiv] at h2
  intro v w e
  obtain ⟨v', rfl⟩ := hgd.2 v
  obtain ⟨w', rfl⟩ := hgd.2 w
  have key : ∀ u : E, fderiv ℝ h p u =
      mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F (g p) (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) g p u) :=
    fun u => DFunLike.congr_fun h2 u
  rw [hhd ((key v').trans (e.trans (key w').symm))]

variable (G : TraceGluing T W)

include G

/-- **The trace of a slice knot immerses injectively in `ℝ⁴`.** -/
theorem exists_immersion_of_isSlice (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = 0)
    (hK : Knot.IsSlice K) :
    ∃ f : W → EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ f ∧ Injective f ∧
      ∀ x, Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x) := by
  classical
  have := G.t2Space
  have := G.compactSpace
  obtain ⟨φ, hφ, -, hφi, hφC⟩ :=
    Manifold.exists_inward_push (I := 𝓡∂ 4) (M := W) isCompact_univ
  set ψ := φ 1
  have hψ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ψ := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  set D := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 with hDdef
  have hDc : IsCompact D := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
  -- a radius for the handle
  set C : ℕ → Set W := fun k => G.handle '' (D ∩ {q | 1 - 1 / ((k : ℝ) + 2) ≤ ‖q.2‖}) with hCdef
  have hCc : ∀ k, IsClosed (C k) := fun k =>
    ((hDc.inter_right (isClosed_le continuous_const continuous_snd.norm)).image_of_continuousOn
      (G.continuousOn_handle.mono inter_subset_left)).isClosed
  have hCmono : Directed (· ⊆ ·) fun k => (C k)ᶜ := by
    refine directed_of_isDirected_le fun i j hij => compl_subset_compl.2 (image_mono ?_)
    rintro q ⟨hq, hq'⟩
    refine ⟨hq, le_trans ?_ (show 1 - 1 / ((j : ℝ) + 2) ≤ ‖q.2‖ from hq')⟩
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have hcover : range ψ ⊆ ⋃ k, (C k)ᶜ := by
    rintro _ ⟨x, rfl⟩
    have hint : ψ x ∈ (𝓡∂ 4).interior W := hφC 1 one_pos x (mem_univ x)
    have hlt : ∀ q ∈ D, G.handle q = ψ x → ‖q.2‖ < 1 := fun q hq e =>
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.2) fun h1 =>
        (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4) (M := W)).le_bot
          ⟨hint, e ▸ G.handle_mem_boundary (mem_closedBall_zero_iff.1 hq.1) h1⟩
    by_cases hh : ∃ q ∈ D, G.handle q = ψ x
    · obtain ⟨q, hq, e⟩ := hh
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ‖q.2‖))
      refine mem_iUnion.2 ⟨k, ?_⟩
      rintro ⟨q', ⟨hq', hk'⟩, e'⟩
      rw [G.injOn_handle hq' hq (e'.trans e.symm)] at hk'
      have h1 : 0 < 1 - ‖q.2‖ := by linarith [hlt q hq e]
      rw [div_lt_iff₀ h1] at hk
      simp only [mem_ofPred_eq, sub_le_comm, le_div_iff₀ (by positivity : (0 : ℝ) < k + 2)] at hk'
      nlinarith
    · exact mem_iUnion.2 ⟨0, fun ⟨q, hq, e⟩ => hh ⟨q, hq.1, e⟩⟩
  obtain ⟨k, hk⟩ := (isCompact_range hψ.continuous).elim_directed_cover _
    (fun k => (hCc k).isOpen_compl) hcover hCmono
  set r : ℝ := 1 - 1 / ((k : ℝ) + 2) with hrdef
  have hk2 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  have hk3 : 1 / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hlt : ∀ x, ∀ q ∈ D, G.handle q = ψ x → ‖q.2‖ < r := fun x q hq e =>
    not_le.1 fun h => hk ⟨x, rfl⟩ ⟨q, ⟨hq, h⟩, e⟩
  -- the maps
  obtain ⟨L, O, hL, hO, -, -, hLd, hseam, hLg, hout⟩ := G.exists_seamInverse hr1
  obtain ⟨Λ, U, hU, hΛ, hΛU, hΛeq, hΛT, hΛd⟩ := G.exists_handleGerm hr1 hL hO hLd hseam hLg hout
  obtain ⟨Φ, ε, hε, hΦ, hΦi, hΦd, hΦout, hΦT, hΦin⟩ := exists_outsideTube T hlk hK
  obtain ⟨H, δ, hδ, hH, hHi, hHΛ⟩ := exists_handleMap T hr0 hε hΦ hΦi hΦd hΦout hΦT hΦin hΛ
    (fun a b hb => hΛT a b (hΛU a b hb) (hb.trans hr1.le)) hΛd
  set F : W → EuclideanSpace ℝ (Fin 4) := fun x =>
    if x ∈ G.ball '' closedBall 0 1 then invFunOn G.ball (closedBall 0 1) x
    else H (invFunOn G.handle D x) with hFdef
  have hFball : ∀ p, ‖p‖ ≤ 1 → F (G.ball p) = p := fun p hp => by
    rw [hFdef]
    simp only
    rw [if_pos ⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩,
      G.injOn_ball.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hp)]
  have hFhandle : ∀ q : ℂ × ℂ, ‖q.1‖ < 1 → ‖q.2‖ ≤ 1 → F (G.handle q) = H q := fun q h1 h2 => by
    rw [hFdef]
    simp only
    rw [if_neg, G.injOn_handle.leftInvOn_invFunOn
      (show q ∈ D from ⟨mem_closedBall_zero_iff.2 h1.le, mem_closedBall_zero_iff.2 h2⟩)]
    rintro ⟨p, hp, e⟩
    exact G.ball_ne_handle (mem_closedBall_zero_iff.1 hp) h1 h2 e
  -- near the seam it is the seam inverse
  obtain ⟨U', hU', hU'eq⟩ : ∃ U', IsOpen U' ∧ U' = {q : ℂ × ℂ | 1 - δ < ‖q.1‖ ∧ ‖q.2‖ < r} ∩ U :=
    ⟨_, ((isOpen_lt continuous_const continuous_fst.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const)).inter hU, rfl⟩
  set O₂ := O ∩ (G.handle '' (D \ U'))ᶜ
  have hO₂ : IsOpen O₂ := hO.inter ((hDc.diff hU').image_of_continuousOn
    (G.continuousOn_handle.mono sdiff_subset)).isClosed.isOpen_compl
  have hFL : ∀ x ∈ O₂, F x = L x := by
    intro x hx
    by_cases hb : x ∈ G.ball '' closedBall 0 1
    · obtain ⟨p, hp, rfl⟩ := hb
      rw [hFball p (mem_closedBall_zero_iff.1 hp), hLg p hp hx.1]
    · rcases G.exists_ball_or_handle x with ⟨p, hp, rfl⟩ | ⟨q, h1, h2, rfl⟩
      · exact absurd ⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩ hb
      · have hqU : q ∈ U' := by
          by_contra h
          exact hx.2 ⟨q, ⟨⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩, h⟩, rfl⟩
        rw [hU'eq] at hqU
        rcases h1.lt_or_eq with hlt1 | heq1
        · rw [hFhandle q hlt1 h2, hHΛ q hqU.1.1 h1 hqU.1.2.le, (hΛeq q hqU.2 h1 h2).2]
        · exact absurd ⟨tubePoint T (⟨q.1, mem_sphere_zero_iff_norm.2 heq1⟩, q.2),
            mem_closedBall_zero_iff.2 (norm_tubePoint T _).le, G.ball_tubePoint h2⟩ hb
  -- the three kinds of points
  have hcases : ∀ x, (∃ p, ‖p‖ < 1 ∧ G.ball p = ψ x) ∨
      (∃ a : Circle, ∃ b : ℂ, ‖b‖ < r ∧ G.ball (tubePoint T (a, b)) = ψ x) ∨
      ∃ q : ℂ × ℂ, ‖q.1‖ < 1 ∧ ‖q.2‖ < r ∧ G.handle q = ψ x := by
    intro x
    rcases G.interior_cases (hφC 1 one_pos x (mem_univ x)) with
      h | ⟨a, b, hb, e⟩ | ⟨q, h1, h2, e⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨a, b, ?_, e⟩)
      exact hlt x ((a : ℂ), b)
        ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, mem_closedBall_zero_iff.2 hb.le⟩
        ((G.ball_tubePoint hb.le).symm.trans e)
    · exact Or.inr (Or.inr ⟨q, h1, hlt x q
        ⟨mem_closedBall_zero_iff.2 h1.le, mem_closedBall_zero_iff.2 h2.le⟩ e, e⟩)
  have hgood : ∀ x, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ F (ψ x) ∧
      Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F (ψ x)) := by
    intro x
    rcases hcases x with ⟨p, hp, e⟩ | ⟨a, b, hb, e⟩ | ⟨q, h1, h2, e⟩ <;> rw [← e]
    · have hB : ∀ y, ‖y‖ < 1 → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 y :=
        fun y hy => mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy))
            ball_subset_closedBall
      have hg : ∀ y, ‖y‖ < 1 →
          IsLocalDiffeomorphWithinAt (𝓡∂ 4) G.ball (closedBall 0 1) y := fun y hy =>
        G.ball_diffeo y ⟨mem_closedBall_zero_iff.2 hy.le, by
          rintro ⟨z, -, rfl⟩
          exact hy.ne (norm_eq_of_mem_sphere z)⟩
      obtain ⟨-, A, hA, hAb⟩ := hg p hp
      refine contMDiffAt_and_injective_of_comp ?_ ?_ ?_ contDiffAt_id
        (by rw [fderiv_id]; exact injective_id)
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with y hy
        exact (hg y (mem_ball_zero_iff.1 hy)).1.contMDiffAt (hB y (mem_ball_zero_iff.1 hy))
      · rw [(hA.hasMFDerivAt (hB p hp)).mfderiv]; exact hAb
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with y hy
        exact hFball y (mem_ball_zero_iff.1 hy).le
    · have hmem : G.ball (tubePoint T (a, b)) ∈ O₂ := by
        refine ⟨hseam _ ⟨(a, b), ⟨mem_univ _, mem_closedBall_zero_iff.2 hb.le⟩, rfl⟩, ?_⟩
        rintro ⟨q, ⟨hq, hqU⟩, e'⟩
        have h := G.injOn_handle hq
          (show ((a : ℂ), b) ∈ D from ⟨mem_closedBall_zero_iff.2 a.norm_coe.le,
            mem_closedBall_zero_iff.2 (hb.le.trans hr1.le)⟩)
          (e'.trans (G.ball_tubePoint (hb.le.trans hr1.le)))
        apply hqU
        rw [h, hU'eq]
        exact ⟨⟨by show 1 - δ < ‖(a : ℂ)‖; rw [a.norm_coe]; linarith, hb⟩, hΛU a b hb.le⟩
      have hev : F =ᶠ[𝓝 (G.ball (tubePoint T (a, b)))] L := by
        filter_upwards [hO₂.mem_nhds hmem] with y hy using hFL y hy
      refine ⟨hL.contMDiffAt.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq]
      exact ((hLd _ hmem.1).mfderivToContinuousLinearEquiv (by simp)).injective
    · have hopen : IsOpen {y : ℂ × ℂ | ‖y.1‖ < 1 ∧ ‖y.2‖ < 1} :=
        (isOpen_lt continuous_fst.norm continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const)
      have hB : ∀ y : ℂ × ℂ, ‖y.1‖ < 1 → ‖y.2‖ < 1 → D ∈ 𝓝 y := fun y h1 h2 =>
        mem_of_superset (hopen.mem_nhds ⟨h1, h2⟩) fun z hz =>
          ⟨mem_closedBall_zero_iff.2 hz.1.le, mem_closedBall_zero_iff.2 hz.2.le⟩
      have hg : ∀ y : ℂ × ℂ, ‖y.1‖ < 1 → ‖y.2‖ < 1 →
          IsLocalDiffeomorphWithinAt (𝓡∂ 4) G.handle D y := fun y h1 h2 =>
        G.handle_diffeo y ⟨mem_of_mem_nhds (hB y h1 h2), fun h =>
          h2.ne (mem_sphere_zero_iff_norm.1 h.2)⟩
      have h2' := h2.trans hr1
      obtain ⟨-, A, hA, hAb⟩ := hg q h1 h2'
      obtain ⟨hHs, hHd, -⟩ := hH q h1 h2.le
      refine contMDiffAt_and_injective_of_comp ?_ ?_ ?_ hHs hHd.1
      · filter_upwards [hopen.mem_nhds (show q ∈ _ from ⟨h1, h2'⟩)] with y hy
        exact (hg y hy.1 hy.2).1.contMDiffAt (hB y hy.1 hy.2)
      · rw [(hA.hasMFDerivAt (hB q h1 h2')).mfderiv]; exact hAb
      · filter_upwards [hopen.mem_nhds (show q ∈ _ from ⟨h1, h2'⟩)] with y hy
        exact hFhandle y hy.1 hy.2.le
  refine ⟨fun x => F (ψ x), fun x => (hgood x).1.comp x hψ.contMDiffAt, fun x y e => ?_,
    fun x => ?_⟩
  · refine (hφi 1).1 ?_
    show ψ x = ψ y
    simp only at e
    rcases hcases x with ⟨p, hp, ex⟩ | ⟨a, b, hb, ex⟩ | ⟨q, h1, h2, ex⟩ <;>
      rcases hcases y with ⟨p', hp', ey⟩ | ⟨a', b', hb', ey⟩ | ⟨q', h1', h2', ey⟩ <;>
        rw [← ex, ← ey] at e <;> rw [← ex, ← ey]
    · rw [hFball p hp.le, hFball p' hp'.le] at e; rw [e]
    · rw [hFball p hp.le, hFball _ (norm_tubePoint T _).le] at e; rw [e]
    · rw [hFball p hp.le, hFhandle q' h1' (h2'.trans hr1).le] at e
      have := (hH q' h1' h2'.le).2.2
      rw [← e] at this
      linarith
    · rw [hFball p' hp'.le, hFball _ (norm_tubePoint T _).le] at e; rw [e]
    · rw [hFball _ (norm_tubePoint T _).le, hFball _ (norm_tubePoint T _).le] at e; rw [e]
    · rw [hFball _ (norm_tubePoint T _).le, hFhandle q' h1' (h2'.trans hr1).le] at e
      have := (hH q' h1' h2'.le).2.2
      rw [← e, norm_tubePoint] at this
      linarith
    · rw [hFball p' hp'.le, hFhandle q h1 (h2.trans hr1).le] at e
      have := (hH q h1 h2.le).2.2
      rw [e] at this
      linarith
    · rw [hFball _ (norm_tubePoint T _).le, hFhandle q h1 (h2.trans hr1).le] at e
      have := (hH q h1 h2.le).2.2
      rw [e, norm_tubePoint] at this
      linarith
    · rw [hFhandle q h1 (h2.trans hr1).le, hFhandle q' h1' (h2'.trans hr1).le] at e
      rw [hHi ⟨h1, h2.le⟩ ⟨h1', h2'.le⟩ e]
  · rw [show (fun x => F (ψ x)) = F ∘ ψ from rfl,
      mfderiv_comp x ((hgood x).1.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))]
    exact (hgood x).2.comp ((hφi 1).2.1 x)

end Kirby.TraceGluing
