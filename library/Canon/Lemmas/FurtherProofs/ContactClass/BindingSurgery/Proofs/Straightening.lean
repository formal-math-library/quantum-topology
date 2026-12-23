/-
An angle of a solid torus is the projection after a diffeomorphism with compact support.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.LevelPlane
import Canon.Lemmas.StableMappingClass.DiscDiffeo.Contraction

/-!
# Straightening an angle

The flow across the levels of an angle and the flat plane of one level give coordinates of the
universal cover of the solid torus in which the angle is the parameter.  They change with a turn by
a diffeomorphism of the plane with compact support.  This is isotopic to the identity by Smale's
theorem, so the coordinates may be chosen to commute with the turns.

## Main results

* `FurtherProofs.ContactClass.IsCoverAngle.exists_straightening`
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

/-- A smooth map of the cover that commutes with the turn between two levels, prolonged from one
period to all of the cover. -/
theorem exists_prolongation {h : ℝ × ℂ → ℝ} (hc : Continuous h)
    (ht : ∀ p, h (p + coverTurn) = h p + 2 * Real.pi) {D : ℝ × ℂ → ℝ × ℂ} (hD : ContDiff ℝ ∞ D)
    (hglue : ∀ p, -1 < h p → h p < 0 → D (p + coverTurn) = D p + coverTurn) :
    ∃ D' : ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ D' ∧ (∀ p, D' (p + coverTurn) = D' p + coverTurn) ∧
      ∀ p, 0 ≤ h p → h p < 2 * Real.pi → D' p = D p := by
  have hk (p : ℝ × ℂ) (k : ℤ) : h (p - k • coverTurn) = h p - k * (2 * Real.pi) := by
    simpa using AddConstMapClass.map_sub_zsmul (AddConstMap.mk h ht) p k
  let D' : ℝ × ℂ → ℝ × ℂ := fun p =>
    D (p - ⌊h p / (2 * Real.pi)⌋ • coverTurn) + ⌊h p / (2 * Real.pi)⌋ • coverTurn
  have hfl (k : ℤ) (p : ℝ × ℂ) (h1 : k * (2 * Real.pi) ≤ h p)
      (h2 : h p < (k + 1) * (2 * Real.pi)) : ⌊h p / (2 * Real.pi)⌋ = k :=
    Int.floor_eq_iff.2 ⟨(le_div_iff₀ Real.two_pi_pos).2 h1, (div_lt_iff₀ Real.two_pi_pos).2 h2⟩
  have key (k : ℤ) (p : ℝ × ℂ) (h1 : k * (2 * Real.pi) - 1 < h p)
      (h2 : h p < (k + 1) * (2 * Real.pi)) : D' p = D (p - k • coverTurn) + k • coverTurn := by
    rcases le_or_gt (k * (2 * Real.pi)) (h p) with h3 | h3
    · simp only [D', hfl k p h3 h2]
    · have h4 : ⌊h p / (2 * Real.pi)⌋ = k - 1 := hfl (k - 1) p
        (by push_cast; linarith [Real.pi_gt_three]) (by push_cast; linarith)
      have h5 := hglue (p - k • coverTurn) (by rw [hk]; linarith) (by rw [hk]; linarith)
      simp only [D', h4, sub_smul, one_smul]
      rw [sub_sub_eq_add_sub, add_sub_right_comm, h5]
      abel
  refine ⟨D', contDiff_iff_contDiffAt.2 fun p => ?_, fun p => ?_, fun p h1 h2 => ?_⟩
  · have h1 := Int.floor_le (h p / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (h p / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at h1
    rw [div_lt_iff₀ Real.two_pi_pos] at h2
    have hs (k : ℤ) : ContDiff ℝ ∞ fun p => D (p - k • coverTurn) + k • coverTurn :=
      (hD.comp (contDiff_id.sub contDiff_const)).add contDiff_const
    refine (hs ⌊h p / (2 * Real.pi)⌋).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds ((sub_one_lt _).trans_le h1) h2)]
      with q hq using key _ q hq.1 hq.2
  · simp only [D', ht, add_div, div_self Real.two_pi_pos.ne', Int.floor_add_one, add_smul, one_smul,
      add_sub_add_right_eq_sub, add_assoc]
  · have := key 0 p (by push_cast; linarith) (by push_cast; linarith)
    simpa using this

/-- A map that commutes with the turn fixes a point if it fixes its translate in one period. -/
theorem eq_self_of_period {E : ℝ × ℂ → ℝ × ℂ} (hE : ∀ p, E (p + coverTurn) = E p + coverTurn)
    {h : ℝ × ℂ → ℝ} (ht : ∀ p, h (p + coverTurn) = h p + 2 * Real.pi) {p : ℝ × ℂ}
    (H : ∀ k : ℤ, 0 ≤ h (p + k • coverTurn) → h (p + k • coverTurn) < 2 * Real.pi →
      E (p + k • coverTurn) = p + k • coverTurn) : E p = p := by
  have hk (k : ℤ) : h (p + k • coverTurn) = h p + k * (2 * Real.pi) := by
    simpa using AddConstMapClass.map_add_zsmul (AddConstMap.mk h ht) p k
  have h1 := Int.floor_le (h p / (2 * Real.pi))
  have h2 := Int.lt_floor_add_one (h p / (2 * Real.pi))
  rw [le_div_iff₀ Real.two_pi_pos] at h1
  rw [div_lt_iff₀ Real.two_pi_pos] at h2
  have h3 := H (-⌊h p / (2 * Real.pi)⌋) (by rw [hk]; push_cast; linarith)
    (by rw [hk]; push_cast; linarith)
  have h4 := AddConstMapClass.map_add_zsmul (AddConstMap.mk E hE) p (-⌊h p / (2 * Real.pi)⌋)
  exact add_right_cancel (h4.symm.trans h3)

namespace IsCoverAngle

variable {Q : ℝ × ℂ → ℝ} {R : ℝ}

/-- Coordinates in which the angle is the parameter, and which change with a turn by a
diffeomorphism of the plane with compact support. -/
theorem exists_coordinates (h : IsCoverAngle Q R) (hR : 0 < R) :
    ∃ F F' : ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F' ∧ (∀ p, F' (F p) = p) ∧
      (∀ p, F (F' p) = p) ∧ (∀ p, Q (F p) = p.1) ∧ ∃ μ μ' : ℂ → ℂ, ContDiff ℝ ∞ μ ∧
      ContDiff ℝ ∞ μ' ∧ (∀ w, μ' (μ w) = w) ∧ (∀ w, μ (μ' w) = w) ∧
      (∀ t w, F (t + 2 * Real.pi, μ w) = F (t, w) + coverTurn) ∧ ∃ R' > 0,
        (∀ p : ℝ × ℂ, R' ≤ ‖p.2‖ → F p = p) ∧ ∀ w, R' ≤ ‖w‖ → μ w = w := by
  obtain ⟨Θ, hΘ, h0, hadd, hQ, hturn, hout⟩ := h.exists_flow
  obtain ⟨G, hG, R₁, hGR⟩ := h.exists_flattening hR
  have hGs := G.contMDiff.contDiff
  have hGs' := G.symm.contMDiff.contDiff
  let F : ℝ × ℂ → ℝ × ℂ := fun p => Θ p.1 (G (0, p.2))
  let F' : ℝ × ℂ → ℝ × ℂ := fun p => (Q p, (G.symm (Θ (-Q p) p)).2)
  have hF : ContDiff ℝ ∞ F := hΘ.comp (contDiff_fst.prodMk (hGs.comp
    (contDiff_const.prodMk contDiff_snd)))
  have hF' : ContDiff ℝ ∞ F' := h.contDiff.prodMk (contDiff_snd.comp (hGs'.comp
    (hΘ.comp (h.contDiff.neg.prodMk contDiff_id))))
  have hneg (t p) : Θ (-t) (Θ t p) = p := by rw [← hadd, neg_add_cancel, h0]
  have hneg' (t p) : Θ t (Θ (-t) p) = p := by rw [← hadd, add_neg_cancel, h0]
  have hQF (p) : Q (F p) = p.1 := by
    rw [show Q (F p) = Q (G (0, p.2)) + p.1 from hQ _ _, (hG _).2 rfl, zero_add]
  have hF'F (p) : F' (F p) = p := by
    refine Prod.ext (hQF p) ?_
    show (G.symm (Θ (-Q (F p)) (F p))).2 = p.2
    rw [hQF, show F p = Θ p.1 (G (0, p.2)) from rfl, hneg, G.symm_apply_apply]
  have hFF' (p) : F (F' p) = p := by
    have h1 : (G.symm (Θ (-Q p) p)).1 = 0 := by
      rw [← hG, G.apply_symm_apply, hQ, add_neg_cancel]
    show Θ (Q p) (G (0, (G.symm (Θ (-Q p) p)).2)) = p
    rw [← h1, Prod.mk.eta, G.apply_symm_apply, hneg']
  let μ : ℂ → ℂ := fun w => (F' (F (0, w) + coverTurn)).2
  let μ' : ℂ → ℂ := fun w => (F' (F (2 * Real.pi, w) - coverTurn)).2
  have hμ : ContDiff ℝ ∞ μ := contDiff_snd.comp (hF'.comp
    ((hF.comp (contDiff_const.prodMk contDiff_id)).add contDiff_const))
  have hμ' : ContDiff ℝ ∞ μ' := contDiff_snd.comp (hF'.comp
    ((hF.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const))
  have hFμ (w) : F (2 * Real.pi, μ w) = F (0, w) + coverTurn := by
    have h1 : (F' (F (0, w) + coverTurn)).1 = 2 * Real.pi := by
      rw [show (F' (F (0, w) + coverTurn)).1 = Q (F (0, w) + coverTurn) from rfl, h.add_turn, hQF,
        zero_add]
    rw [← h1, Prod.mk.eta, hFF']
  have hFμ' (w) : F (0, μ' w) = F (2 * Real.pi, w) - coverTurn := by
    have h1 : (F' (F (2 * Real.pi, w) - coverTurn)).1 = 0 := by
      have := h.add_turn (F (2 * Real.pi, w) - coverTurn)
      rw [sub_add_cancel, hQF] at this
      exact (add_eq_right.1 this.symm)
    rw [← h1, Prod.mk.eta, hFF']
  have hFo (p : ℝ × ℂ) (hp : max R₁ (R + 1) ≤ ‖p.2‖) : F p = p := by
    show Θ p.1 (G (0, p.2)) = p
    rw [hGR (0, p.2) ((le_max_left _ _).trans hp),
      hout _ (0, p.2) ((lt_add_one R).trans_le ((le_max_right _ _).trans hp)), zero_add]
  refine ⟨F, F', hF, hF', hF'F, hFF', hQF, μ, μ', hμ, hμ', fun w => ?_, fun w => ?_, fun t w => ?_,
    max R₁ (R + 1), lt_max_of_lt_right (by linarith), hFo, fun w hw => ?_⟩
  · show (F' (F (2 * Real.pi, μ w) - coverTurn)).2 = w
    rw [hFμ, add_sub_cancel_right, hF'F]
  · show (F' (F (0, μ' w) + coverTurn)).2 = w
    rw [hFμ', sub_add_cancel, hF'F]
  · rw [show F (t + 2 * Real.pi, μ w) = Θ t (F (2 * Real.pi, μ w)) from hadd _ _ _, hFμ, hturn,
      show F (0, w) = G (0, w) from h0 _]
  · have h1 : F ((0, w) + coverTurn) = (0, w) + coverTurn := hFo _ (by simpa [coverTurn] using hw)
    show (F' (F (0, w) + coverTurn)).2 = w
    rw [hFo (0, w) hw, ← h1, hF'F]
    exact add_zero w

/-- **An angle of the solid torus is the projection after a diffeomorphism with compact
support.** -/
theorem exists_straightening (h : IsCoverAngle Q R) (hR : 0 < R) :
    ∃ B B' : ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ B' ∧ (∀ p, B' (B p) = p) ∧
      (∀ p, B (B' p) = p) ∧ (∀ p, Q (B p) = p.1) ∧ (∀ p, B (p + coverTurn) = B p + coverTurn) ∧
      ∃ R', ∀ p : ℝ × ℂ, R' ≤ ‖p.2‖ → B p = p := by
  obtain ⟨F, F', hF, hF', hF'F, hFF', hQF, μ, μ', hμ, hμ', hμ'μ, hμμ', hFμ, R', hR', hFo, hμo⟩ :=
    h.exists_coordinates hR
  have hμi (w : ℂ) : Injective (fderiv ℝ μ w) := by
    have h1 := (hμ'.differentiable (by simp) (μ w)).hasFDerivAt.comp w
      (hμ.differentiable (by simp) w).hasFDerivAt
    rw [show μ' ∘ μ = id from funext hμ'μ] at h1
    exact LeftInverse.injective (g := fderiv ℝ μ' (μ w)) fun v =>
      DFunLike.congr_fun (h1.unique (hasFDerivAt_id w)) v
  obtain ⟨Φ, hΦ, hb, hi, hout, hΦ0, hΦ1, -⟩ := StableMappingClass.DiscDiffeo.exists_contraction_disc
    (P := ℝ) hR' (φ := fun q => μ q.2) (hμ.comp contDiff_snd)
    (fun _ => ⟨fun a b hab => (hμ'μ a).symm.trans ((congrArg μ' hab).trans (hμ'μ b)),
      fun w => ⟨μ' w, hμμ' w⟩⟩) (fun _ => hμi) fun _ => hμo
  -- the diffeomorphisms of the plane that make up for a turn
  let M : ℝ × ℂ → ℂ := fun p => Φ ((5 - p.1) / 4, 0, p.2)
  have hM : ContDiff ℝ ∞ M := hΦ.comp
    (((contDiff_const.sub contDiff_fst).div_const _).prodMk (contDiff_const.prodMk contDiff_snd))
  obtain ⟨M', hM', hM'M, hMM'⟩ := hM.exists_family_inverse (fun t => hb ((5 - t) / 4) 0)
    fun t => hi ((5 - t) / 4) 0
  have hM1 (t : ℝ) (ht : t ≤ 1) (w : ℂ) : M (t, w) = w :=
    hΦ1 _ ((one_le_div (by norm_num)).2 (by linarith)) _ _
  have hM5 (t : ℝ) (ht : 5 ≤ t) (w : ℂ) : M (t, w) = μ w :=
    hΦ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)) _ _
  let C : ℝ × ℂ → ℝ × ℂ := fun p => F (p.1, M p)
  let C' : ℝ × ℂ → ℝ × ℂ := fun p => ((F' p).1, M' (F' p))
  have hC : ContDiff ℝ ∞ C := hF.comp (contDiff_fst.prodMk hM)
  have hC' : ContDiff ℝ ∞ C' := (contDiff_fst.comp hF').prodMk (hM'.comp hF')
  have hC'C (p) : C' (C p) = p := by
    show ((F' (F (p.1, M p))).1, M' (F' (F (p.1, M p)))) = p
    rw [hF'F]
    exact Prod.ext rfl (hM'M p.1 p.2)
  have hCC' (p) : C (C' p) = p := by
    show F ((F' p).1, M ((F' p).1, M' ((F' p).1, (F' p).2))) = p
    rw [hMM', Prod.mk.eta, hFF']
  have hQC (p) : Q (C p) = p.1 := hQF _
  have hC'Q (p) : (C' p).1 = Q p := by rw [← hQC, hCC']
  have hfst (p : ℝ × ℂ) : (p + coverTurn).1 = p.1 + 2 * Real.pi := rfl
  have hglue (p : ℝ × ℂ) (h1 : -1 < p.1) (h2 : p.1 < 0) : C (p + coverTurn) = C p + coverTurn := by
    show F (p.1 + 2 * Real.pi, M (p.1 + 2 * Real.pi, p.2 + 0)) = F (p.1, M (p.1, p.2)) + coverTurn
    rw [hM5 _ (by linarith [Real.pi_gt_three]), hM1 _ (by linarith), hFμ, add_zero]
  obtain ⟨B, hB, hBt, hBC⟩ := exists_prolongation continuous_fst hfst hC hglue
  obtain ⟨B', hB', hB't, hB'C⟩ := exists_prolongation h.contDiff.continuous h.add_turn hC'
    fun p h1 h2 => by
      rw [← hC'C (C' p + coverTurn), hglue _ (by rwa [hC'Q]) (by rwa [hC'Q]), hCC']
  refine ⟨B, B', hB, hB', fun p => ?_, fun p => ?_, fun p => ?_, hBt, R', fun p hp => ?_⟩
  · refine eq_self_of_period (E := B' ∘ B) (fun p => ?_) hfst fun k h1 h2 => ?_
    · rw [comp_apply, hBt, hB't, comp_apply]
    · rw [comp_apply, hBC _ h1 h2, hB'C _ (by rwa [hQC]) (by rwa [hQC]), hC'C]
  · refine eq_self_of_period (E := B ∘ B') (fun p => ?_) h.add_turn fun k h1 h2 => ?_
    · rw [comp_apply, hB't, hBt, comp_apply]
    · rw [comp_apply, hB'C _ h1 h2, hBC _ (by rwa [hC'Q]) (by rwa [hC'Q]), hCC']
  · refine congrArg Prod.fst (eq_self_of_period (E := fun p => (Q (B p), p.2)) (fun p => ?_) hfst
      fun k h1 h2 => ?_)
    · rw [hBt, h.add_turn]
      rfl
    · rw [hBC _ h1 h2, hQC]
  · refine eq_self_of_period hBt hfst fun k h1 h2 => ?_
    have hq : (p + k • coverTurn).2 = p.2 := by simp [coverTurn]
    rw [hBC _ h1 h2]
    show F ((p + k • coverTurn).1, M ((p + k • coverTurn).1, (p + k • coverTurn).2)) = _
    rw [show M ((p + k • coverTurn).1, (p + k • coverTurn).2) = (p + k • coverTurn).2 from
      hout _ _ _ (by rwa [hq]), Prod.mk.eta, hFo _ (by rwa [hq])]

end IsCoverAngle

end FurtherProofs.ContactClass

end
