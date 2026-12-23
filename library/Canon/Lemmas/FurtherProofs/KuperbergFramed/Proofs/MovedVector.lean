/-
The first vector of a framing is carried by an isotopy of a smaller handlebody.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DirectionLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.MovedSurface
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TurnPath

/-!
# The first vector of a framing, carried by an isotopy of a smaller handlebody

A handlebody lies in a side of a Heegaard surface, and the first vector of a framing points out of
it. An isotopy keeps the smaller handlebody. Then the first vector can be carried along there, while
it stays as it is in the rest of the side: between the two it is moved on the shortest way. On the
Heegaard surface it never becomes normal and inward in doing so, except where it was before.

## Main results

* `FurtherProofs.KuperbergFramed.exists_moved_vector`: the framing with this first vector.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology Quaternion

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Where a surface touches one around it from inside, a direction out of the inner side leads out
of the outer side as well. -/
private theorem neg_of_nested {f f' : M → ℝ} {p : M} {L L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hf : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f p L) (hf' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f' p L')
    (h : ∀ᶠ q in 𝓝 p, 0 ≤ f q → 0 ≤ f' q) (hp : f p = 0) (hp' : f' p = 0) (hL : L' ≠ 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : L v < 0) : L' v < 0 := by
  let φ := extChartAt (𝓡 3) p
  have hφ : φ.symm (φ p) = p := φ.left_inv (mem_extChartAt_source p)
  have key : ∀ (g : M → ℝ) (G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) g p G → g p = 0 → ∀ w,
      Tendsto (fun t : ℝ => t⁻¹ * g (φ.symm (φ p + t • w))) (𝓝[>] 0) (𝓝 (G w)) := by
    intro g G hg hg0 w
    have h1 : HasFDerivWithinAt (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
      (fun y => g (φ.symm y)) G (range (𝓡 3)) (φ p) := hg.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h1
    have h2 : HasDerivAt (fun t : ℝ => φ p + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (φ p)
    simpa [hφ, hg0] using (h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)).tendsto_slope_zero_right
  have hpos : ∀ w, 0 < L w → 0 ≤ L' w := fun w hw => by
    have h0 : Tendsto (fun t : ℝ => φ.symm (φ p + t • w)) (𝓝[>] 0) (𝓝 p) := by
      have h1 : ContinuousAt (fun t : ℝ => φ.symm (φ p + t • w)) 0 :=
        (continuousAt_extChartAt_symm p).comp_of_eq (by fun_prop) (by simp [φ])
      simpa [ContinuousAt, hφ] using h1.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto (key f' L' hf' hp' w) ?_
    filter_upwards [(key f L hf hp w).eventually (lt_mem_nhds hw), self_mem_nhdsWithin,
      h0.eventually h] with t h1 h2 h4
    have h3 : 0 < t⁻¹ := inv_pos.2 h2
    exact mul_nonneg h3.le (h4 ((pos_iff_pos_of_mul_pos h1).1 h3).le)
  obtain ⟨w, hw⟩ : ∃ w, L' w < 0 := by
    obtain ⟨w, hw⟩ := ContinuousLinearMap.exists_ne_zero hL
    rcases hw.lt_or_gt with h1 | h1
    exacts [⟨w, h1⟩, ⟨-w, by simpa using h1⟩]
  have h1 : 0 < |L w| + 1 := by positivity
  have h2 : 0 < -L v / (|L w| + 1) := div_pos (neg_pos.2 hv) h1
  have h3 := hpos (-v + (-L v / (|L w| + 1)) • w) ?_
  · rw [map_add, map_neg, map_smul, smul_eq_mul] at h3
    linarith [mul_neg_of_pos_of_neg h2 hw]
  · rw [map_add, map_neg, map_smul, smul_eq_mul]
    have h4 : -L v / (|L w| + 1) * (|L w| + 1) = -L v := div_mul_cancel₀ _ h1.ne'
    nlinarith [neg_abs_le (L w)]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {h k : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {O : Set M}

/-- **The first vector is carried by an isotopy of a smaller handlebody** `0 ≤ k`, while it stays in
the rest of the handlebody `0 ≤ σ * h`: it points out of the smaller handlebody all the time. -/
theorem exists_moved_vector (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F) (hγ : ∀ j, Continuous (γ j))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hkreg : ∀ p, k p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0)
    (hkh : ∀ p, 0 ≤ k p → 0 ≤ σ * h p) (hO : IsOpen O) (hZO : sideZeros γ χ σ ⊆ O)
    (hout : ∀ p ∉ O, k p = 0 → frameGradient F k p 0 < 0) {Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2)
    (h0 : ∀ p, Φ 0 p = p) (hside : ∀ t p, SignType.sign (k (Φ t p)) = SignType.sign (k p))
    (hfix : ∀ t, ∀ p ∈ O, Φ t p = p)
    (hfoot : ∀ p ∈ closure {q | 0 ≤ σ * h q ∧ k q < 0}, k p = 0 → ∀ᶠ q in 𝓝 p, Φ 1 q = q) :
    ∃ F', IsSideHomotopic o h σ γ χ F F' ∧ (∀ p ∈ O, F' p = F p) ∧
      (∀ p, 0 ≤ k p → ∃ c : ℝ, 0 < c ∧ F' (Φ 1 p) (EuclideanSpace.single 0 1) =
        c • mfderiv (𝓡 3) (𝓡 3) (Φ 1) p (F p (EuclideanSpace.single 0 1))) ∧
      ∀ p, 0 ≤ σ * h p → k p < 0 → ∃ c : ℝ, 0 < c ∧
        F' p (EuclideanSpace.single 0 1) = c • F p (EuclideanSpace.single 0 1) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let e : VecThree := EuclideanSpace.single 0 1
  -- the carried vector, in the framing
  let B : unitInterval × M → VecThree := fun z =>
    (F z.2).symm (mapFraming (Φ z.1) (by simp) F z.2 e)
  have hB : Continuous B := by
    have h1 := continuous_mapFraming_family hΦ (K := fun _ => F) (hF.1.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact hF.continuous_symm.comp (h1.comp (continuous_id.prodMk continuous_const))
  have hB0 : ∀ z, B z ≠ 0 := fun z h1 => by
    simp [B, e] at h1
  have hBid : ∀ (t : unitInterval) p, (∀ᶠ q in 𝓝 p, Φ t q = q) → B (t, p) = e := fun t p h1 => by
    change (F p).symm (mapFraming (Φ t) (by simp) F p e) = e
    rw [mapFraming_of_eventuallyEq _ h1, LinearEquiv.symm_apply_apply]
  have hBO : ∀ t, ∀ p ∈ O, B (t, p) = e := fun t p hpO =>
    hBid t p ((hO.eventually_mem hpO).mono fun q => hfix t q)
  have hBv : ∀ (f : M → ℝ) (t : unitInterval) p,
      frameGradient (mapFraming (Φ t) (by simp) F) f p 0 = inner ℝ (B (t, p)) (gradVec F f p) :=
    fun f t p => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm (gradVec F f p _)]
      exact mfderiv_eq_sum_frameGradient F f p _
  -- it points out of the smaller handlebody
  have hBk : ∀ p ∉ O, k p = 0 → ∀ t, inner ℝ (B (t, p)) (gradVec F k p) < 0 := fun p hpO hkp t => by
    obtain ⟨q, rfl⟩ : ∃ q, Φ t q = p := (Φ t).surjective p
    have hq : k q = 0 := by rw [← sign_eq_zero_iff, ← hside t, hkp, sign_zero]
    obtain ⟨r, hr, hrF⟩ := exists_frameGradient_moved (F := F) hk hk hkreg hkreg (Φ t) (hside t) hq
    rw [← hBv, hrF]
    exact mul_neg_of_pos_of_neg hr (hout q (fun h1 => hpO ((hfix t q h1).symm ▸ h1)) hq)
  have hσh : ∀ p, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun q => σ * h q) p
      (σ • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p) := fun p =>
    (hh.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt.const_smul σ
  have hσreg : ∀ p, h p = 0 → σ • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := fun p hhp =>
    smul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (hreg p hhp)
  have hBh : ∀ p ∉ O, k p = 0 → h p = 0 → ∀ t, inner ℝ (B (t, p)) (σ • gradVec F h p) < 0 :=
    fun p hpO hkp hhp t => by
      rw [real_inner_smul_right, ← hBv]
      refine neg_of_nested (hk.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt (hσh p)
        (.of_forall hkh) hkp (by simp [hhp]) (hσreg p hhp)
        (v := mapFraming (Φ t) (by simp) F p e) ?_
      exact (hBv k t p).trans_lt (hBk p hpO hkp t)
  have hkh0 : ∀ p, h p = 0 → k p ≤ 0 := fun p hhp => not_lt.1 fun hkp => by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := σ • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p
    have hL : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun q => σ * h q) p L := hσh p
    have h1 : ∀ v, ¬0 < L v := fun v hv => by
      refine hv.not_gt (neg_of_nested hL.neg hL ?_ (by simp [hhp]) (by simp [hhp]) (hσreg p hhp)
        (neg_neg_of_pos hv))
      filter_upwards [hk.continuous.continuousAt.eventually (lt_mem_nhds hkp)] with q hq _
      exact hkh q hq.le
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := ContinuousLinearMap.exists_ne_zero (hσreg p hhp)
    rcases hv.lt_or_gt with h2 | h2
    exacts [h1 (-v) (by simpa using h2), h1 v h2]
  -- all this near the surface `k = 0`
  have hforall : ∀ {f : unitInterval × M → ℝ}, Continuous f → ∀ p, (∀ t, f (t, p) < 0) →
      ∀ᶠ q in 𝓝 p, ∀ t, f (t, q) < 0 := fun {f} hf p h1 => by
    refine (isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_).mono
      fun q hq t => hq t (mem_univ t)
    exact (hf.comp continuous_swap).continuousAt.eventually (gt_mem_nhds (h1 t))
  have hgc : ∀ {f : M → VecThree}, Continuous f →
      Continuous fun z : unitInterval × M => inner ℝ (B z) (f z.2) := fun hf =>
    hB.inner (hf.comp continuous_snd)
  have hW : ∀ᶠ p in 𝓝ˢ {p | k p = 0}, (p ∈ O ∨ ∀ t, inner ℝ (B (t, p)) (gradVec F k p) < 0) ∧
      (p ∈ O ∨ h p ≠ 0 ∨ ∀ t, inner ℝ (B (t, p)) (σ • gradVec F h p) < 0) ∧
      (p ∈ closure {q | 0 ≤ σ * h q ∧ k q < 0} → ∀ᶠ q in 𝓝 p, Φ 1 q = q) := by
    refine eventually_nhdsSet_iff_forall.2 fun p hkp => .and ?_ (.and ?_ ?_)
    · by_cases hpO : p ∈ O
      · exact (hO.eventually_mem hpO).mono fun q => .inl
      · exact (hforall (hgc (continuous_gradVec hF hk)) p (hBk p hpO hkp)).mono fun q => .inr
    · by_cases hpO : p ∈ O
      · exact (hO.eventually_mem hpO).mono fun q => .inl
      by_cases hhp : h p = 0
      · exact (hforall (hgc ((continuous_gradVec hF hh).const_smul σ)) p
          (hBh p hpO hkp hhp)).mono fun q h1 => .inr (.inr h1)
      · exact (hh.continuous.continuousAt.eventually_ne hhp).mono fun q h1 => .inr (.inl h1)
    · by_cases hpD : p ∈ closure {q | 0 ≤ σ * h q ∧ k q < 0}
      · exact (eventually_eventually_nhds.2 (hfoot p hpD hkp)).mono fun q h1 _ => h1
      · exact (isClosed_closure.isOpen_compl.eventually_mem hpD).mono fun q h1 h2 => absurd h2 h1
  obtain ⟨U, hU, hkU, hUW⟩ := eventually_nhdsSet_iff_exists.1 hW
  obtain ⟨c, hc, hcU⟩ := hU.isClosed_compl.isCompact.exists_forall_le' (f := fun p => |k p|)
    hk.continuous.abs.continuousOn (a := 0) fun p hp => abs_pos.2 fun h1 => hp (hkU h1)
  replace hUW : ∀ p, |k p| < c → _ := fun p hp =>
    hUW p (by_contra fun h1 => (hcU p h1).not_gt hp)
  -- the carried vector takes over
  let a : M → ℝ := fun p => projIcc 0 1 zero_le_one (1 + k p / c)
  have ha : Continuous a := continuous_subtype_val.comp
    (continuous_projIcc.comp (continuous_const.add (hk.continuous.div_const c)))
  have ha1 : ∀ p, 0 ≤ k p → a p = 1 := fun p hkp => congrArg Subtype.val
    (projIcc_of_right_le zero_le_one (le_add_of_nonneg_right (div_nonneg hkp hc.le)))
  have ha0 : ∀ p, k p ≤ -c → a p = 0 := fun p hkp => congrArg Subtype.val
    (projIcc_of_le_left zero_le_one (by
      have h1 := (div_le_div_iff_of_pos_right hc).2 hkp
      rw [neg_div, div_self hc.ne'] at h1
      linarith))
  have ha01 : ∀ p, a p ∈ Icc (0 : ℝ) 1 := fun p => (projIcc _ _ _ _).2
  let u : unitInterval × M → VecThree := fun z => (1 - a z.2) • e + a z.2 • B z
  have hu : Continuous u := ((continuous_const.sub (ha.comp continuous_snd)).smul
    continuous_const).add ((ha.comp continuous_snd).smul hB)
  have hue : ∀ t p, a p = 0 ∨ B (t, p) = e → u (t, p) = e := fun t p h1 => by
    rcases h1 with h1 | h1
    · simp [u, h1]
    · simp only [u, h1, ← add_smul, sub_add_cancel, one_smul]
  have hB1 : ∀ p, B (0, p) = e := fun p => hBid 0 p (Eventually.of_forall h0)
  have huw : ∀ p w, (∀ t, inner ℝ (B (t, p)) w < 0) → ∀ t, inner ℝ (u (t, p)) w < 0 :=
    fun p w h1 t => by
      have h2 := h1 0
      rw [hB1] at h2
      simp only [u, inner_add_left, real_inner_smul_left]
      rcases (ha01 p).2.eq_or_lt with h3 | h3
      · simpa [h3] using h1 t
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.2 h3) h2)
          (mul_nonpos_of_nonneg_of_nonpos (ha01 p).1 (h1 t).le)
  have he : e ≠ 0 := by simp [e]
  have hu0 : ∀ z, u z ≠ 0 := fun ⟨t, p⟩ => by
    rcases le_or_gt (k p) (-c) with h1 | h1
    · rwa [hue t p (.inl (ha0 p h1))]
    rcases le_or_gt 0 (k p) with h2 | h2
    · simpa [u, ha1 p h2] using hB0 (t, p)
    rcases (hUW p (abs_lt.2 ⟨h1, h2.trans hc⟩)).1 with h3 | h3
    · rwa [hue t p (.inr (hBO t p h3))]
    · intro h4
      simpa [h4] using huw p _ h3 t
  obtain ⟨Q, hQ, hQ1, hQ0, hQu, hQe⟩ := exists_quaternion_path hu hu0
  have hu1 : ∀ p, u (0, p) = e := fun p => hue 0 p (.inr (hB1 p))
  simp only [hu1] at hQu hQe
  have hQO : ∀ p ∈ O, ∀ t, Q (t, p) = 1 := fun p hpO => hQe p fun t => hue t p (.inr (hBO t p hpO))
  have hpath := isSideHomotopic_rotor hF hδ hp hσ hγ hQ hQ1 hO.isClosed_compl
    (fun t p hp => hQO p (not_not.1 hp) t) (fun p hp h1 => h1 (hZO hp)) fun t p hpO hhp h1 => ?_
  · have hF0 : frameMul F (fun p => rotor (Q (0, p))) = F := funext fun p =>
      frameMul_eq_self (by rw [hQ0, rotor_one])
    rw [hF0] at hpath
    have hF1 : ∀ p, ∃ c : ℝ, 0 < c ∧ frameMul F (fun p => rotor (Q (1, p))) p e =
        c • F p (u (1, p)) := fun p => by
      obtain ⟨c, hc, hcu⟩ := hQu 1 p
      refine ⟨c, hc, ?_⟩
      have hdet : 0 < (rotor (Q (1, p))).det := by
        rw [det_rotor, hQ1, one_pow]
        exact one_pos
      rw [frameMul_apply F _ (bijective_of_det_pos hdet), hcu, map_smul]
    refine ⟨_, hpath, fun p hp => frameMul_eq_self (by rw [hQO p hp, rotor_one]), fun p hkp => ?_,
      fun p hhp hkp => ?_⟩
    · obtain ⟨d, hd, hdF⟩ := hF1 (Φ 1 p)
      refine ⟨d, hd, hdF.trans (congrArg (d • ·) ?_)⟩
      have h1 : u (1, Φ 1 p) = B (1, Φ 1 p) := by
        simp [u, ha1 (Φ 1 p) (by rwa [← sign_nonneg_iff, hside, sign_nonneg_iff])]
      rw [h1]
      exact ((F (Φ 1 p)).apply_symm_apply _).trans (mapFraming_apply (Φ 1) (by simp) F p e)
    · obtain ⟨d, hd, hdF⟩ := hF1 p
      refine ⟨d, hd, hdF.trans ?_⟩
      rw [hue 1 p]
      refine (le_or_gt (k p) (-c)).imp (ha0 p) fun h1 => hBid 1 p ?_
      exact (hUW p (abs_lt.2 ⟨h1, hkp.trans hc⟩)).2.2 (subset_closure ⟨hhp, hkp⟩)
  · rcases le_or_gt (k p) (-c) with h2 | h2
    · rw [hQe p (fun t => hue t p (.inl (ha0 p h2))) t, rotor_one] at h1
      have h3 : unitNormal F h p 0 = σ := by
        have h4 := congrArg (σ * · 0) h1
        simpa [← mul_assoc, hσ2] using h4.symm
      exact hpO (hZO (hp.mem p hhp ((unitNormal_eq_iff hσ).1 h3).1 ((unitNormal_eq_iff hσ).1 h3).2))
    · obtain ⟨d, hd, hdu⟩ := hQu t p
      have h3 := (((hUW p (abs_lt.2 ⟨h2, (hkh0 p hhp).trans_lt hc⟩)).2.1.resolve_left
        hpO).resolve_left (not_not.2 hhp))
      have h4 := mul_neg_of_pos_of_neg hd (huw p _ h3 t)
      rw [← real_inner_smul_left, ← hdu, h1, real_inner_smul_left, real_inner_smul_right,
        ← mul_assoc, hσ2, one_mul, unitNormal, real_inner_smul_left] at h4
      exact h4.not_ge (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) real_inner_self_nonneg)

end FurtherProofs.KuperbergFramed
