/-
Births of a family which keeps the germ of a good domain.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthScaling
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Uniqueness

/-!
# Births of a family are inserted births off a good domain

A birth of a family which keeps the germ of a good domain lies off it, and so does the chart in
which, for small scales, it is an inserted birth; the paths to the model keep the germ.

## Main results

* `HandleCalculus.IsGoodDomain.notMem_of_isBirthPoint`: births are off the domain;
* `HandleCalculus.IsGoodDomain.exists_isBirth`: the inserted birth off the domain.
-/

noncomputable section

open Set Filter Function Metric Module Canon.BirthJet Canon.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus.IsGoodDomain

open Canon

variable {M : ClosedOrientedManifold 3} {F : ℝ → M.carrier → ℝ} {t₀ : ℝ} {z : M.carrier}
  {g : M.carrier → ℝ} {N : Set M.carrier}

/-- Births of a family which keeps the germ of a good domain are off it. -/
theorem notMem_of_isBirthPoint (hg : IsGoodDomain g N)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hFg : ∀ x ∈ N, F t₀ =ᶠ[𝓝 x] g) (hb : IsBirthPoint 3 F t₀ z) : z ∉ N := fun hz => by
  obtain ⟨e, he, hze, hj⟩ := hb
  obtain ⟨hc, hn⟩ := (exists_isDegenerateJet_iff hF he hze).1 hj.1
  exact hn ((hg.nondegenerate z hz ((isCriticalPoint_iff_of_eventuallyEq (hFg z hz)).1
    hc)).congr_of_eventuallyEq (hFg z hz))

/-- Near a birth of a family which keeps the germ of a good domain there are two times on opposite
sides whose members are joined, by paths keeping the germ, to two functions which differ by a
birth inserted in a chart off the domain. -/
theorem exists_isBirth (hg : IsGoodDomain g N)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hFg : ∀ t, ∀ x ∈ N, F t =ᶠ[𝓝 x] g) (hb : IsBirthPoint 3 F t₀ z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F t₀) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F t₀) x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s s' a c : ℝ) (ψ : OpenPartialHomeomorph M.carrier Space) (G G' : M.carrier → ℝ)
      (t₁ t₂ : ℝ), |t₁ - t₀| < δ ∧ |t₂ - t₀| < δ ∧ (t₁ - t₀) * (t₂ - t₀) < 0 ∧
      IsBirth G G' s s' a c ψ ∧ Disjoint ψ.source N ∧ IsMorseFunction (𝓡 3) G ∧
      IsMorseFunction (𝓡 3) G' ∧ (∀ x ∈ N, G =ᶠ[𝓝 x] g) ∧ (∀ x ∈ N, G' =ᶠ[𝓝 x] g) ∧
      IsMorseFunction (𝓡 3) (F t₁) ∧ IsMorseFunction (𝓡 3) (F t₂) ∧
      (∀ U V, IsSplittingSet (F t₁) U → IsSplittingSet G V → N ⊆ U → N ⊆ V →
        IsFlowMovableOff 3 N U V) ∧
      ∀ U V, IsSplittingSet (F t₂) U → IsSplittingSet G' V → N ⊆ U → N ⊆ V →
        IsFlowMovableOff 3 N U V := by
  have hzN : z ∉ N := hg.notMem_of_isBirthPoint hF (hFg t₀) hb
  obtain ⟨s, s', A, κ, φ, hs, hs', hA, hκ, hφ, hzφ, hφz, hn⟩ := hb.exists_isNormalBirth hF
  set h : ℝ × Space → ℝ := fun q => A * F (t₀ + κ * q.1) (φ.symm q.2) with hh
  -- the three paths of parameters
  set γ₁ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 0, 1)
  set γ₂ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 1, 1)
  set γ₃ : ℝ → ℝ × ℝ × ℝ := fun m => (0, 1 - m, 1 - 2 * m)
  set Q : Set (ℝ × ℝ × ℝ) := γ₁ '' Icc 0 1 ∪ (γ₂ '' Icc 0 1 ∪ γ₃ '' Icc 0 1)
  have hQ : IsCompact Q := (isCompact_Icc.image (by fun_prop)).union
    ((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop)))
  have hQm : ∀ q ∈ Q, IsModel s s' q := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    exacts [isModel_flat s s' m, isModel_height_zero s s' m, isModel_height s s' hm]
  have hQτ : ∀ q ∈ Q, q.2.2 ∈ Icc (-1 : ℝ) 1 := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;>
      simp only [γ₁, γ₂, γ₃, mem_Icc] at hm ⊢ <;> constructor <;> linarith [hm.1, hm.2]
  -- a small scale
  have hcont : Continuous fun d : ℝ => |κ| * |d| ^ 4 := by fun_prop
  have hzN' : φ.symm 0 ∈ Nᶜ := by rwa [← hφz, φ.left_inv hzφ]
  have hoffN : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ p ∈ closedBall (0 : Space) 512, φ.symm (scale d p) ∈ Nᶜ :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun d p => φ.symm (scale d p) ∈ Nᶜ) fun p _ => by
      have h0 : scale 0 p = 0 := by
        ext i
        rw [scale_apply]
        fin_cases i <;> simp [weight]
      refine ((φ.continuousAt_symm (x := scale (0, p).1 (0, p).2) ?_).comp
        (f := fun w : ℝ × Space => scale w.1 w.2) continuous_scale_apply.continuousAt).eventually
        (hg.isClosed.isOpen_compl.mem_nhds ?_)
      · simp only [h0]
        rw [← hφz]
        exact φ.map_source hzφ
      · simpa [h0] using hzN'
  obtain ⟨η, hη, hηnd⟩ := Metric.eventually_nhds_iff.1 (hb.eventually_forall_nondegenerate hF hnd)
  obtain ⟨d, ⟨hd, hblend⟩, ⟨hdδ, hdη⟩, hdN⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (hn.eventually_forall_blend hs hs' hQ hQm 512)).and
      (((hcont.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hδ)).and
        ((hcont.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hη))
          |>.and hoffN |>.filter_mono nhdsWithin_le_nhds) |>.exists
  replace hd : 0 < d := hd
  set T : ℝ → ℝ := fun τ => t₀ + κ * (d ^ 4 * τ)
  have hT : ∀ τ ∈ Icc (-1 : ℝ) 1, |T τ - t₀| ≤ |κ| * |d| ^ 4 := fun τ hτ => by
    simp only [T, add_sub_cancel_left, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (abs_le.2 hτ))
      (abs_nonneg κ)
  set ψ := φ.transHomeomorph (scaleHomeomorph hd.ne')
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hφ _ (scale d⁻¹).contDiff (scale d).contDiff
  have hψs : ∀ p, ψ.symm p = φ.symm (scale d p) := fun p => rfl
  have hψt : ψ.target = scale d ⁻¹' φ.target := rfl
  set K := closedBall (0 : Space) 512
  have hKt : K ⊆ ψ.target := fun p hp => hψt ▸ (hblend (γ₁ 0)
    (.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))) p hp).1
  set a := d ^ 6 / A
  have ha : 0 < a := by positivity
  set X : ℝ × ℝ × ℝ → Space → ℝ := fun q p =>
    a * (blend s s' q.1 q.2.1 (rescaled h d q.2.2) p - rescaled h d q.2.2 p)
  set Φ : ℝ × ℝ × ℝ → M.carrier → ℝ := fun q x =>
    F (T q.2.2) x + ψ.source.indicator (fun x => X q (ψ x)) x
  have hX0 : ∀ q p, 368 ≤ ‖p‖ → X q p = 0 := fun q p hp => by
    have : cutoff p = 0 := cutoff_eq_zero (by nlinarith [norm_nonneg p])
    simp [X, blend, birthBump, blendCutoff_eq_zero hp, this]
  have hXK : ∀ q p, p ∉ K → X q p = 0 := fun q p hp => hX0 q p (by
    have : 512 < ‖p‖ := by simpa [K] using hp
    linarith)
  have hsmooth : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M.carrier => Φ (γ q.1) q.2 := by
    intro γ hγ
    refine ContMDiff.add ?_ (contMDiff_indicator_chart hψ (X := fun q => X (γ q.1) q.2) ?_
      (isCompact_closedBall _ _) hKt fun m p _ hp => hXK _ p hp)
    · exact hF.comp ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ fun m => T (γ m).2.2)).comp
        contMDiff_fst |>.prodMk contMDiff_snd)
    · have hr : ContDiffOn ℝ ∞ (fun q : ℝ × Space => rescaled h d (γ q.1).2.2 q.2)
          (univ ×ˢ ψ.target) := by
        unfold rescaled
        refine contDiffOn_const.mul (ContDiffOn.sub ?_ ?_)
        · exact hn.smooth.comp (ContDiff.contDiffOn (by fun_prop)) fun q hq => ⟨trivial, hq.2⟩
        · exact hn.smooth.comp (ContDiff.contDiffOn (by fun_prop))
            fun q _ => ⟨trivial, hn.zero_mem⟩
      have h1 := contDiff_blendCutoff
      have h2 := contDiff_flat s s'
      have h3 := contDiff_birthBump
      simp only [X, blend]
      fun_prop
  have hval : ∀ q, ∀ p ∈ ψ.target, Φ q (ψ.symm p) =
      a * blend s s' q.1 q.2.1 (rescaled h d q.2.2) p + F (T q.2.2) z := fun q p hp => by
    have h0 : φ.symm 0 = z := by rw [← hφz, φ.left_inv hzφ]
    simp only [Φ, indicator_of_mem (ψ.map_target hp), ψ.right_inv hp, X]
    rw [hψs, show F (T q.2.2) (φ.symm (scale d p)) =
      a * rescaled h d q.2.2 p + F (T q.2.2) z by
        simp only [rescaled, hh, a, T, h0]; field_simp; ring]
    ring
  have hmorse : ∀ q ∈ Q, IsMorseFunction (𝓡 3) (Φ q) := fun q hq => by
    refine isMorseFunction_of_eq_blend hψ ?_ hKt (f₀ := F (T q.2.2))
      (fun x hx => ?_) (fun x hx => ?_) ha.ne' (hval q) fun p hp => (hblend q hq p hp).2
    · exact (hsmooth (fun _ => q) contDiff_const).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    · filter_upwards [((isCompact_closedBall _ _).image_of_continuousOn
        (ψ.continuousOn_symm.mono hKt)).isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [Φ, add_eq_left]
      by_cases hys : y ∈ ψ.source
      · rw [indicator_of_mem hys]
        exact hXK q _ fun hk => hy ⟨_, hk, ψ.left_inv hys⟩
      · exact indicator_of_notMem hys _
    · refine hηnd (lt_of_le_of_lt (hT _ (hQτ q hq)) hdη) x fun e => hx ⟨0, ?_, ?_⟩
      · simp [K]
      · rw [hψs, map_zero, ← hφz, φ.left_inv hzφ]
        exact (congrArg Prod.snd e).symm
  have hgerm : ∀ q, ∀ x ∈ N, Φ q =ᶠ[𝓝 x] g := fun q x hx => by
    have hxK : x ∉ ψ.symm '' K := by
      rintro ⟨p, hp, rfl⟩
      exact hdN p hp hx
    filter_upwards [((isCompact_closedBall _ _).image_of_continuousOn
      (ψ.continuousOn_symm.mono hKt)).isClosed.isOpen_compl.mem_nhds hxK, hFg (T q.2.2) x hx]
      with y hy hy'
    rw [← hy']
    simp only [Φ, add_eq_left]
    by_cases hys : y ∈ ψ.source
    · rw [indicator_of_mem hys]
      exact hXK q _ fun hk => hy ⟨_, hk, ψ.left_inv hys⟩
    · exact indicator_of_notMem hys _
  have hpath : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ → γ '' Icc 0 1 ⊆ Q →
      ∀ U V, IsSplittingSet (Φ (γ 0)) U → IsSplittingSet (Φ (γ 1)) V → N ⊆ U → N ⊆ V →
        IsFlowMovableOff 3 N U V := fun γ hγ hγQ U V hU hV hNU hNV =>
    hg.isFlowMovableOff_of_path (F := fun m => Φ (γ m)) isPreconnected_Icc (hsmooth γ hγ)
      (fun m hm => hmorse _ (hγQ (mem_image_of_mem _ hm))) (fun m _ => hgerm (γ m))
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hU hV hNU hNV
  have p₁ := hpath γ₁ (by fun_prop) subset_union_left
  have p₂ := hpath γ₂ (by fun_prop) (subset_union_left.trans subset_union_right)
  have p₃ := hpath γ₃ (by fun_prop) (subset_union_right.trans subset_union_right)
  have e1 : Φ (γ₁ 0) = F (T 1) := funext fun x => by simp [Φ, X, γ₁, blend]
  have e2 : Φ (γ₃ 1) = F (T (-1)) := funext fun x => by
    simp [Φ, X, γ₃, blend, show (1 : ℝ) - 2 = -1 by norm_num]
  have e3 : Φ (γ₂ 0) = Φ (γ₃ 0) := by simp [γ₂, γ₃]
  have m₁ := hmorse _ (.inl (mem_image_of_mem γ₁ (right_mem_Icc.2 zero_le_one)))
  have m₁₀ := hmorse _ (.inl (mem_image_of_mem γ₁ (left_mem_Icc.2 zero_le_one)))
  have m₂ := hmorse _ (.inr (.inl (mem_image_of_mem γ₂ (right_mem_Icc.2 zero_le_one))))
  have m₂₀ := hmorse _ (.inr (.inl (mem_image_of_mem γ₂ (left_mem_Icc.2 zero_le_one))))
  have m₃ := hmorse _ (.inr (.inr (mem_image_of_mem γ₃ (right_mem_Icc.2 zero_le_one))))
  obtain ⟨W, hW, hNW⟩ := hg.exists_isSplittingSet m₂₀ (hgerm _)
  refine ⟨s, s', a, F (T 1) z, ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 200), Φ (γ₁ 1), Φ (γ₂ 1),
    T 1, T (-1), (hT 1 (by norm_num)).trans_lt hdδ, (hT (-1) (by norm_num)).trans_lt hdδ,
    by simp only [T]; nlinarith [mul_self_pos.2 (mul_ne_zero hκ (pow_ne_zero 4 hd.ne'))], ?_, ?_,
    m₁, m₂, hgerm _, hgerm _, e1 ▸ m₁₀, e2 ▸ m₃,
    fun U V hU hV => p₁ U V (e1.symm ▸ hU) hV, fun U V hU hV hNU hNV => ?_⟩
  · have ho : IsOpen (ψ.source ∩ ψ ⁻¹' ball 0 200) := ψ.isOpen_inter_preimage isOpen_ball
    have hsrc : ∀ x, x ∈ (ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 200)).source ↔
        x ∈ ψ.source ∧ ‖ψ x‖ < 200 := fun x => by
      rw [ψ.restr_source' _ ho]
      simp
    have hin : ∀ q x, x ∈ ψ.source → Φ q x =
        a * blend s s' q.1 q.2.1 (rescaled h d q.2.2) (ψ x) + F (T q.2.2) z := fun q x hx => by
      simpa [ψ.left_inv hx] using hval q _ (ψ.map_source hx)
    refine ⟨hs, hs', ha, restr_mem_maximalAtlas' hψ ho, fun p hp => ?_, fun x hx => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · have hp' : ‖p‖ < 200 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp) (by norm_num)
      have hpt : p ∈ ψ.target := hKt (by simp [K]; linarith)
      rw [OpenPartialHomeomorph.restr_target, ho.interior_eq]
      exact ⟨hpt, ψ.map_target hpt, by simpa [ψ.right_inv hpt] using hp'⟩
    · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
      rw [hin _ x hx]
      simp [γ₁, blend, blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
    · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
      rw [hin _ x hx]
      simp [γ₂, blend, height, coeff, flat, birthBump,
        blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
      left
      ring
    · by_cases hxs : x ∈ ψ.source
      · have hb0 : cutoff (ψ x) = 0 := cutoff_eq_zero (by
          have := not_lt.1 fun hlt => hx ((hsrc x).2 ⟨hxs, hlt⟩)
          nlinarith)
        simp [Φ, γ₁, γ₂, indicator_of_mem hxs, X, blend, birthBump, hb0]
      · simp [Φ, γ₁, γ₂, indicator_of_notMem hxs]
  · refine disjoint_left.2 fun x hx hxN => ?_
    rw [ψ.restr_source' _ (ψ.isOpen_inter_preimage isOpen_ball)] at hx
    obtain ⟨hxs, -, hx200⟩ := hx
    have hmem : ψ x ∈ closedBall (0 : Space) 512 := mem_closedBall_zero_iff.2
      ((mem_ball_zero_iff.1 hx200).le.trans (by norm_num))
    exact hdN _ hmem (by rwa [← hψs, ψ.left_inv hxs])
  · exact (p₃ W U (e3 ▸ hW) (e2.symm ▸ hU) hNW hNU).symm.trans (p₂ W V hW hV hNW hNV)

end HandleCalculus.IsGoodDomain

end
