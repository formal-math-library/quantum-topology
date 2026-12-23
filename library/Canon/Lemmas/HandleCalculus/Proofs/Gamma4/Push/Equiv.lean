/-
Charts which give equivalent pushes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Neck

/-!
# Charts which give equivalent pushes

Two charts are related when the pushes read in their squeezes into some neighbourhood of the neck
and the puck are equivalent. Charts joined by a path of charts are related, so are charts equal
near the neck and the puck, and charts which are equal on the puck; related clear charts give
equivalent pushes. Moves towards the cap turn charts into charts.

## Main definitions and results

* `HandleCalculus.Gamma4.IsPushRelated`, `HandleCalculus.Gamma4.IsPushRelated.markingEquiv`
* `HandleCalculus.Gamma4.IsPushRelated.of_eqOn_puck`
* `HandleCalculus.Gamma4.exists_shrinkPath`, `HandleCalculus.Gamma4.neckConj`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm roundBall)

/-- A diffeomorphism fixing the unit ball and a neighbourhood of a compact set is joined, by such
maps, to one fixing a neighbourhood of both. -/
theorem exists_shrinkPath (D : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) {K N : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hN : IsOpen N) (hKN : K ⊆ N) (hfix : ∀ u, u ∈ N ∨ u ∈ unitBall → D u = u) :
    ∃ F : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath F ∧ F 0 = D ∧
      ∃ W O, IsOpen W ∧ IsOpen O ∧ K ⊆ W ∧ unitBall ⊆ O ∧
        (∀ t u, u ∈ W ∨ u ∈ unitBall → F t u = u) ∧ ∀ u ∈ O, F 1 u = u := by
  obtain ⟨I, W, hI, hW, h1I, hKW, hIW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : ℝ))) hK
    (hN.preimage (continuous_fst.smul continuous_snd :
      Continuous fun q : ℝ × (ℂ × ℝ) => q.1 • q.2))
    (by
      rintro ⟨r, u⟩ ⟨hr, hu⟩
      obtain rfl : r = 1 := hr
      show (1 : ℝ) • u ∈ N
      rw [one_smul]
      exact hKN hu)
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 hI 1 (h1I rfl)
  set ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) one_half_pos
  set r : ℝ → ℝ := fun t => 1 - ε * Real.smoothTransition t
  have hr : ∀ t, 0 < r t ∧ r t ≤ 1 ∧ r t ∈ I := fun t => by
    have h2 : ε ≤ 1 / 2 := min_le_right _ _
    have h3 : ε ≤ δ / 2 := min_le_left _ _
    have h4 : ε * Real.smoothTransition t ≤ ε :=
      mul_le_of_le_one_right hε.le (Real.smoothTransition.le_one t)
    have h5 : 0 ≤ ε * Real.smoothTransition t :=
      mul_nonneg hε.le (Real.smoothTransition.nonneg t)
    refine ⟨by simp only [r]; linarith, by simp only [r]; linarith, hδI ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> simp only [r] <;> linarith
  have hrs : ContDiff ℝ ∞ r :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  let M : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    { toFun := fun u => r t • u
      invFun := fun u => (r t)⁻¹ • u
      left_inv := fun u => inv_smul_smul₀ (hr t).1.ne' u
      right_inv := fun u => smul_inv_smul₀ (hr t).1.ne' u
      contMDiff_toFun := (contDiff_id.const_smul (r t)).contMDiff
      contMDiff_invFun := (contDiff_id.const_smul (r t)⁻¹).contMDiff }
  have hM : IsDiffeoPath M := ⟨(hrs.comp contDiff_fst).smul contDiff_snd,
    ((hrs.inv fun t => (hr t).1.ne').comp contDiff_fst).smul contDiff_snd⟩
  have hF : ∀ t u, r t • u ∈ N ∨ r t • u ∈ unitBall →
      ((M t).trans D).trans (M t).symm u = u := fun t u hu => by
    show (r t)⁻¹ • D (r t • u) = u
    rw [hfix _ hu, inv_smul_smul₀ (hr t).1.ne']
  have hball : ∀ (t : ℝ) (u : ℂ × ℝ), sqNorm (r t • u) = r t ^ 2 * sqNorm u := fun t u => by
    simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hnn : ∀ u : ℂ × ℝ, 0 ≤ sqNorm u := fun u => by
    simp only [sqNorm]
    positivity
  refine ⟨fun t => ((M t).trans D).trans (M t).symm, (hM.trans_const D).trans hM.symm,
    Diffeomorph.ext fun u => ?_, W, {u | sqNorm (r 1 • u) < 1}, hW, ?_, hKW, fun u hu => ?_,
    fun t u hu => hF t u (hu.imp (fun h => hIW (mk_mem_prod (hr t).2.2 h)) fun h => ?_),
    fun u hu => hF 1 u (Or.inr (le_of_lt (show sqNorm (r 1 • u) < 1 from hu)))⟩
  · show (r 0)⁻¹ • D (r 0 • u) = D u
    rw [show r 0 = 1 by simp [r], inv_one, one_smul, one_smul]
  · exact isOpen_lt (Canon.Alexander.contDiff_sqNorm.continuous.comp
      (continuous_id.const_smul (r 1))) continuous_const
  · have hu' : sqNorm u ≤ 1 := hu
    show sqNorm (r 1 • u) < 1
    rw [hball]
    exact mul_lt_one_of_nonneg_of_lt_one_left (sq_nonneg _)
      (pow_lt_one₀ (hr 1).1.le (by simpa [r] using hε) two_ne_zero) hu'
  · have hu' : sqNorm u ≤ 1 := h
    show sqNorm (r t • u) ≤ 1
    rw [hball]
    exact mul_le_one₀ (pow_le_one₀ (hr t).1.le (hr t).2.1) (hnn u) hu'

/-- Squeezed into some neighbourhood of the neck and the puck the two charts give equivalent
pushes. -/
def IsPushRelated (φ χ a b : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  ∃ O, IsOpen O ∧ pushBody ⊆ O ∧ ∀ σ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
    (∃ U, IsOpen U ∧ pushBody ⊆ U ∧ ∀ p ∈ U, σ p = p) → (∀ p ∈ pushWall, σ p = p) →
      MapsTo σ pushRegion O →
        MarkingEquiv (φ.trans (pushBy (σ.trans a) χ)) (φ.trans (pushBy (σ.trans b) χ))

namespace IsPushRelated

variable {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} {φ χ a b d : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Symmetry. -/
theorem symm (h : IsPushRelated φ χ a b) : IsPushRelated φ χ b a := by
  obtain ⟨O, hO, hBO, h⟩ := h
  exact ⟨O, hO, hBO, fun σ h1 h2 h3 => (h σ h1 h2 h3).symm⟩

/-- Transitivity. -/
theorem trans (h : IsPushRelated φ χ a b) (h' : IsPushRelated φ χ b d) :
    IsPushRelated φ χ a d := by
  obtain ⟨O, hO, hBO, h⟩ := h
  obtain ⟨O', hO', hBO', h'⟩ := h'
  exact ⟨O ∩ O', hO.inter hO', subset_inter hBO hBO', fun σ h1 h2 h3 =>
    (h σ h1 h2 fun p hp => (h3 hp).1).trans (h' σ h1 h2 fun p hp => (h3 hp).2)⟩

/-- A path of charts relates its ends. -/
theorem of_path (hs : c.Splits B B₁ B₂) (hφ : φ '' unitBall = B₂) (hχ : IsPushModel χ)
    {P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hP : IsDiffeoPath P) {N : Set (ℂ × ℝ)} (hN : IsOpen N)
    (hKN : pushNeck ⊆ N) (hPN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ N, P t p = c.map p)
    (himg : ∀ t ∈ Icc (0 : ℝ) 1, P t '' puckBall = B₁) :
    IsPushRelated φ χ (P 0) (P 1) := by
  have hch : ∀ t ∈ Icc (0 : ℝ) 1, IsPushChart c B₁ (P t) := fun t ht =>
    ⟨eventually_nhdsSet_iff_exists.2 ⟨N, hN, hKN, hPN t ht⟩, himg t ht⟩
  obtain ⟨O, hO, hBO, hOw⟩ := exists_clear_nhd hs hP hch hN hKN hPN
  refine ⟨O, hO, hBO, fun σ hσ hw hm => ?_⟩
  obtain ⟨U, hU, hBU, hσU⟩ := hσ
  have hch' : ∀ t ∈ Icc (0 : ℝ) 1, IsPushChart c B₁ (σ.trans (P t)) := fun t ht =>
    (hch t ht).squeeze hU hBU hσU
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, IsClearOn B₂ (σ.trans (P t)) := fun t ht =>
    (hch' t ht).isClearOn_squeeze hs hw fun p hp => hOw t ht _ (hm hp)
  exact markingEquiv_of_chartPath hs (hP.const_trans σ) hch' (hU.inter hN)
    (fun p hp => ⟨hBU (Or.inl hp), hKN hp⟩)
    (fun t ht p hp => by
      show P t (σ p) = c.map p
      rw [hσU p hp.1, hPN t ht p hp.2])
    (hcl 0 (left_mem_Icc.2 zero_le_one)) (hcl 1 (right_mem_Icc.2 zero_le_one)) hχ hχ hφ

/-- Charts equal near the neck and the puck are related. -/
theorem of_eqOn (hχ : IsPushModel χ) {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hBO : pushBody ⊆ O)
    (he : EqOn a b O) : IsPushRelated φ χ a b := by
  refine ⟨O, hO, hBO, fun σ _ _ hm => ?_⟩
  have key : pushBy (σ.trans a) χ = pushBy (σ.trans b) χ := Diffeomorph.ext fun x => by
    obtain ⟨y, rfl⟩ := (σ.trans b).surjective x
    show pushBy (σ.trans a) χ (σ.trans b y) = pushBy (σ.trans b) χ (σ.trans b y)
    rw [pushBy_apply (σ.trans b)]
    have hin : ∀ z ∈ pushRegion, σ.trans a z = σ.trans b z := fun z hz => he (hm hz)
    by_cases hy : y ∈ pushRegion
    · have hy' : χ y ∈ pushRegion := by
        by_contra hout
        exact hout ((χ.injective (hχ.2.2.1 _ hout)).symm ▸ hy)
      rw [← hin y hy, pushBy_apply, hin _ hy']
    · obtain ⟨y', hy'⟩ := (σ.trans a).surjective (σ.trans b y)
      have hy'' : y' ∉ pushRegion := fun h => hy (by
        have e : σ.trans b y' = σ.trans b y := (hin y' h).symm.trans hy'
        exact (σ.trans b).injective e ▸ h)
      rw [hχ.2.2.1 y hy]
      have e : σ.trans b y = σ.trans a y' := hy'.symm
      rw [e, pushBy_apply, hχ.2.2.1 y' hy'']
  rw [key]
  exact .refl _

/-- **Related clear charts give equivalent pushes.** -/
theorem markingEquiv (hs : c.Splits B B₁ B₂) (hφ : φ '' unitBall = B₂) (hχ : IsPushModel χ)
    (h : IsPushRelated φ χ a b) (ha : IsPushChart c B₁ a) (hb : IsPushChart c B₁ b)
    (hca : IsClearOn B₂ a) (hcb : IsClearOn B₂ b) {χ₀ χ₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hχ₀ : IsPushModel χ₀) (hχ₁ : IsPushModel χ₁) :
    MarkingEquiv (φ.trans (pushBy a χ₀)) (φ.trans (pushBy b χ₁)) := by
  obtain ⟨O, hO, hBO, h⟩ := h
  obtain ⟨S, hS, ⟨U, hU, hBU, hSU⟩, hSw, hSr, hS0, hS1⟩ := exists_regionSqueeze hO hBO
  have hone : ∀ {e : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}, IsPushChart c B₁ e → IsClearOn B₂ e →
      ∀ {χ'}, IsPushModel χ' →
        MarkingEquiv (φ.trans (pushBy e χ')) (φ.trans (pushBy ((S 1).trans e) χ)) := by
    intro e he hce χ' hχ'
    obtain ⟨N, hN, hKN, heN⟩ := eventually_nhdsSet_iff_exists.1 he.eventually_eq
    have hch : ∀ t : ℝ, IsPushChart c B₁ ((S t).trans e) := fun t => he.squeeze hU hBU (hSU t)
    have hcl : IsClearOn B₂ ((S 1).trans e) := (hch 1).isClearOn_squeeze hs (hSw 1)
      fun p hp hf => ((Set.ext_iff.1 hce _).1 ⟨hf, hSr 1 hp⟩).1
    have e0 : (S 0).trans e = e := Diffeomorph.ext fun p => congrArg e (hS0 p)
    have := markingEquiv_of_chartPath hs (hS.trans_const e) (fun t _ => hch t) (hU.inter hN)
      (fun p hp => ⟨hBU (Or.inl hp), hKN hp⟩)
      (fun t _ p hp => by
        show e (S t p) = c.map p
        rw [hSU t p hp.1, heN p hp.2])
      (e0.symm ▸ hce) hcl hχ' hχ hφ
    rwa [e0] at this
  exact (hone ha hca hχ₀).trans
    ((h _ ⟨U, hU, hBU, hSU 1⟩ (hSw 1) hS1).trans (hone hb hcb hχ₁).symm)

/-- **Charts equal on the puck are related.** -/
theorem of_eqOn_puck (hs : c.Splits B B₁ B₂) (hφ : φ '' unitBall = B₂) (hχ : IsPushModel χ)
    (ha : IsPushChart c B₁ a) (hb : IsPushChart c B₁ b) (he : EqOn a b puckBall)
    {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : IsPuck G) : IsPushRelated φ χ a b := by
  obtain ⟨Na, hNa, hKa, haN⟩ := eventually_nhdsSet_iff_exists.1 ha.eventually_eq
  obtain ⟨Nb, hNb, hKb, hbN⟩ := eventually_nhdsSet_iff_exists.1 hb.eventually_eq
  have hfix : ∀ u, u ∈ G ⁻¹' (Na ∩ Nb) ∨ u ∈ unitBall →
      ((G.trans (a.trans b.symm)).trans G.symm) u = u := fun u hu => by
    have hG' : b.symm (a (G u)) = G u := by
      rcases hu with hu | hu
      · rw [haN _ hu.1, ← hbN _ hu.2, b.symm_apply_apply]
      · rw [he (hG.2.2 ▸ mem_image_of_mem G hu : G u ∈ puckBall), b.symm_apply_apply]
    show G.symm (b.symm (a (G u))) = u
    rw [hG', G.symm_apply_apply]
  obtain ⟨F, hF, hF0, W, O, hW, hO, hKW, hBO, hFt, hF1⟩ := exists_shrinkPath _
    (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).image G.symm.continuous
      : IsCompact (G.symm '' pushNeck))
    ((hNa.inter hNb).preimage G.continuous)
    (by
      rintro _ ⟨v, hv, rfl⟩
      show G (G.symm v) ∈ Na ∩ Nb
      rw [G.apply_symm_apply]
      exact ⟨hKa hv, hKb hv⟩) hfix
  have hrun : ∀ t p, F t (G.symm p) = G.symm p →
      ((G.symm.trans (F t)).trans G).trans b p = b p := fun t p hp => by
    show b (G (F t (G.symm p))) = b p
    rw [hp, G.apply_symm_apply]
  have hGs : ∀ {p}, p ∈ puckBall → G.symm p ∈ unitBall := fun {p} hp => by
    rw [← hG.2.2] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    rwa [G.symm_apply_apply]
  have hpath := of_path hs hφ hχ (P := fun t => ((G.symm.trans (F t)).trans G).trans b)
    (((hF.const_trans G.symm).trans_const G).trans_const b)
    (N := G.symm ⁻¹' W ∩ Nb) ((hW.preimage G.symm.continuous).inter hNb)
    (fun p hp => ⟨hKW (mem_image_of_mem G.symm hp), hKb hp⟩)
    (fun t _ p hp => by rw [hrun t p (hFt t _ (Or.inl hp.1)), hbN p hp.2])
    fun t _ => by
      rw [← hb.image_puck]
      exact image_congr fun p hp => hrun t p (hFt t _ (Or.inr (hGs hp)))
  have h0 : ((G.symm.trans (F 0)).trans G).trans b = a := Diffeomorph.ext fun p => by
    show b (G (F 0 (G.symm p))) = a p
    rw [hF0]
    show b (G (G.symm (b.symm (a (G (G.symm p)))))) = a p
    simp
  rw [h0] at hpath
  refine hpath.trans (of_eqOn hχ ((hO.union hW).preimage G.symm.continuous) ?_ fun p hp => ?_)
  · rintro p (hp | hp)
    · exact Or.inr (hKW (mem_image_of_mem G.symm hp))
    · exact Or.inl (hBO (hGs hp))
  · exact hrun 1 p (hp.elim (hF1 _) fun h => hFt 1 _ (Or.inl h))

end IsPushRelated

/-- A chart followed around a move towards the cap. -/
def neckConj (c : Cut) (τ ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
  (τ.trans ψ).trans ((c.map.symm.trans τ.symm).trans c.map)

/-- Where the moved point is in the domain of the chart of the cut, so is the moved chart. -/
theorem neckConj_apply_of_eq {c : Cut} {τ ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {p : ℂ × ℝ}
    (h : ψ (τ p) = c.map (τ p)) : neckConj c τ ψ p = c.map p := by
  show c.map (τ.symm (c.map.symm (ψ (τ p)))) = c.map p
  rw [h, c.map.symm_apply_apply, τ.symm_apply_apply]

/-- Moves keeping the puck and the pocket keep the image of the puck. -/
theorem image_neckConj {c : Cut} {B₁ : Set (ℂ × ℝ)} {τ ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hψ : ψ '' puckBall = B₁) (hp : ∀ p, τ p ∈ puckBall ↔ p ∈ puckBall)
    (hB : ∀ p, c.map (τ p) ∈ B₁ ↔ c.map p ∈ B₁) : neckConj c τ ψ '' puckBall = B₁ := by
  ext y
  obtain ⟨x, rfl⟩ := c.map.surjective y
  constructor
  · rintro ⟨p, hp', e⟩
    have e' : τ.symm (c.map.symm (ψ (τ p))) = x := c.map.injective e
    refine (hB x).1 ?_
    rw [← e', τ.apply_symm_apply, c.map.apply_symm_apply, ← hψ]
    exact mem_image_of_mem ψ ((hp p).2 hp')
  · intro hx
    obtain ⟨q, hq, e⟩ : c.map (τ x) ∈ ψ '' puckBall := hψ.symm ▸ (hB x).2 hx
    refine ⟨τ.symm q, (hp _).1 (by rwa [τ.apply_symm_apply]), ?_⟩
    show c.map (τ.symm (c.map.symm (ψ (τ (τ.symm q))))) = c.map x
    rw [τ.apply_symm_apply, e, c.map.symm_apply_apply, τ.symm_apply_apply]

end HandleCalculus.Gamma4

end
