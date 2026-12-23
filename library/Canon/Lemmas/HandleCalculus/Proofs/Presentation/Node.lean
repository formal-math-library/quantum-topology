/-
The node of a field of a closed presentation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HandleBox
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.NodeCrossings

/-!
# The node of a presentation field

A presentation field has a node on its cut: the boxes at the centres of the handles, scaled by a
quarter, have sides whose orbits come backwards through the handle and the shell to the cut.
Rescaled to the unit sphere, the tubes of the node are isotopic through disjoint tubes off the
discs to the attaching regions narrowed to a tenth.

## Main results

* `HandleCalculus.Presentation.Data.IsNodeField.exists_node`.
-/

noncomputable section

open Set Metric Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology Real
open Kirby (secondCoord hollowBall)
open HandleCalculus.HollowCut (cutFun IsCutData)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem fact_finrank : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

attribute [local instance] fact_finrank

namespace Data.IsNodeField

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}
  {D : Data M o t c ε} {f : M → ℝ} {X : M → E4} {φ : ℝ → M → M} {h : M → ℝ} {μ ν ρ : ℝ}
  (H : D.IsNodeField f X φ h μ ν ρ)
include H

omit [T2Space M] in
private theorem eps_lt_norm {σ r : ℝ} {l : Fin k} (hσ : ε + (1 - ρ) * ‖c l‖ < √σ) (hr : ρ ≤ r)
    (hr' : r ≤ 1) {x : E4} (hx : σ ≤ ‖secondCoord x - c l‖ ^ 2) :
    ε < ‖secondCoord (r⁻¹ • x) - c l‖ := by
  have hr0 : 0 < r := H.isCutData.pos.trans_le hr
  rw [← HollowModel.wMap_apply, map_smul, HollowModel.wMap_apply,
    show r⁻¹ • secondCoord x - c l = r⁻¹ • (secondCoord x - r • c l) by
      rw [smul_sub, inv_smul_smul₀ hr0.ne'],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
  have h1 : √σ ≤ ‖secondCoord x - c l‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg _, hx⟩
  have h2 : ‖c l - r • c l‖ = (1 - r) * ‖c l‖ := by
    rw [show c l - r • c l = (1 - r) • c l by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (by linarith)]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (secondCoord x) (r • c l) (c l)
  rw [norm_sub_rev (r • c l) (c l), h2] at h3
  have h4 : (1 - r) * ‖c l‖ ≤ (1 - ρ) * ‖c l‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h5 : ‖secondCoord x - r • c l‖ ≤ r⁻¹ * ‖secondCoord x - r • c l‖ :=
    le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hr0).2 hr')
  linarith

/-- **A presentation field has a node** on its cut, whose tubes, rescaled to the unit sphere, are
isotopic off the discs to the attaching regions narrowed to a tenth. -/
theorem exists_node :
    ∃ (N : Cerf.Node M) (e : Fin m ≃ Fin N.count) (P : ℝ → Fin m → ℝ × ℂ → S3),
      Cerf.IsNodeOf f N ∧ N.cut = h ∧ N.level = D.g '' {p | cutFun c μ ν ρ p = 0} ∧
      (∀ p, cutFun c μ ν ρ p = 0 → N.cut ∘ D.g =ᶠ[𝓝 p] cutFun c μ ν ρ) ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => P q.1 i q.2) ∧
      (∀ u i s w, P u i (s + 2 * π, w) = P u i (s, w)) ∧
      (∀ u i p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (P u i) p)) ∧
      (∀ u i i' s s' w w', P u i (s, w) = P u i' (s', w') →
        i = i' ∧ w = w' ∧ ∃ z : ℤ, s - s' = z * (2 * π)) ∧
      (∀ u i p l, ε < ‖secondCoord (P u i p : E4) - c l‖) ∧
      (∀ i p l, ν ≤ ‖ρ • secondCoord (P 0 i p : E4) - c l‖ ^ 2) ∧
      (∀ i p, N.tube (e i) p = D.g (ρ • (P 0 i p : E4))) ∧
      ∀ i s w (b : closedBall (0 : ℂ) 1), (b : ℂ) = (1 / 10 : ℝ) • Cerf.squash w →
        P 1 i (s, w) = t i (Circle.exp s, b) := by
  classical
  obtain ⟨σ, hνσ, hσc, hσt, hσpos⟩ := H.exists_clearance
  have hρ1 : ρ ≤ 1 := H.isCutData.lt_one.le
  have hρ0 : 0 < ρ := H.isCutData.pos
  choose A hA hAz hAiff hAd using fun j => H.exists_coreCrossing j
  -- the points pushed to the first unit circle
  set L : ℝ → ℂ × ℂ → ℂ × ℂ := fun u q => ((coreRadius u)⁻¹ • q.1, q.2)
  have hr0 : ∀ u, 0 < coreRadius u := fun u => lt_of_lt_of_le (by norm_num) (coreRadius_mem u).1
  have hLn : ∀ j z, ‖(L z.1 (A j z)).1‖ = 1 := fun j z => by
    show ‖(coreRadius z.1)⁻¹ • (A j z).1‖ = 1
    rw [norm_smul, (hAz j z).1, Real.norm_of_nonneg (inv_nonneg.2 (hr0 _).le),
      inv_mul_cancel₀ (hr0 _).ne']
  have hLm : ∀ j z, L z.1 (A j z) ∈ bidisc := fun j z =>
    ⟨mem_closedBall_zero_iff.2 (hLn j z).le,
      mem_closedBall_zero_iff.2 ((hAz j z).2.1.trans (by norm_num))⟩
  set Q : Fin m → ℝ × ℝ × ℂ → M := fun j z => D.η j (L z.1 (A j z))
  have hLA : ∀ j, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℂ => L z.1 (A j z) := fun j =>
    (((contDiff_coreRadius.comp contDiff_fst).inv fun z => (hr0 _).ne').smul (hA j).fst).prodMk
      (hA j).snd
  have hQ : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 4) ∞ (Q j) := fun j z =>
    ((D.ηinv_spec j).contMDiffAt _ (hLm j z)).comp z (hLA j).contMDiff.contMDiffAt
  obtain ⟨B, hB, hBz, hBiff, hBd⟩ := H.exists_shellCrossing hνσ hσpos hQ fun j z =>
    ⟨_, D.copy.attach_mem j _, mem_sphere_zero_iff_norm.1 (Subtype.prop _),
      fun l => hσt j _ l, (D.handle_eq_ball (hLm j z) (hLn j z)).symm⟩
  have hb0 : ∀ u, 0 < ballRadius ρ u := fun u => hρ0.trans_le (ballRadius_mem hρ1 u).1
  have hmem : ∀ u j p, (ballRadius ρ u)⁻¹ • B j (u, p) ∈ S3 := fun u j p => by
    rw [mem_sphere_zero_iff_norm, norm_smul, (hBz j (u, p)).2.1,
      Real.norm_of_nonneg (inv_nonneg.2 (hb0 u).le), inv_mul_cancel₀ (hb0 u).ne']
  set P : ℝ → Fin m → ℝ × ℂ → S3 := fun u j p => ⟨_, hmem u j p⟩
  have hinj : ∀ u j j' p p', P u j p = P u j' p' → j = j' ∧ startSide p = startSide p' := by
    intro u j j' p p' e
    have e1 : B j (u, p) = B j' (u, p') :=
      smul_right_injective E4 (inv_ne_zero (hb0 u).ne') (congrArg Subtype.val e)
    obtain ⟨rfl, e2⟩ := D.copy.handle_eq (hLm j (u, p)) (hLm j' (u, p'))
      ((hBiff j j' u p p').1 e1)
    refine ⟨rfl, (hAiff j u p p').1 (Prod.ext ?_ ?_)⟩
    · exact smul_right_injective ℂ (inv_ne_zero (hr0 u).ne') (congrArg Prod.fst e2)
    · exact (congrArg Prod.snd e2 :)
  have hPi : ∀ u i i' s s' w w', P u i (s, w) = P u i' (s', w') →
      i = i' ∧ w = w' ∧ ∃ z : ℤ, s - s' = z * (2 * π) := by
    intro u i i' s s' w w' e
    obtain ⟨rfl, e'⟩ := hinj u i i' _ _ e
    simp only [startSide, Prod.mk.injEq] at e'
    refine ⟨rfl, ?_, ?_⟩
    · have := smul_right_injective ℂ (show (1 / 10 : ℝ) ≠ 0 by norm_num) e'.2
      simpa using congrArg Cerf.unsquash this
    · obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1
        (Subtype.ext (smul_right_injective ℂ (show (5 / 8 : ℝ) ≠ 0 by norm_num) e'.1))
      exact ⟨z, by linarith⟩
  have hper : ∀ u i s w, P u i (s + 2 * π, w) = P u i (s, w) := fun u i s w => by
    refine Subtype.ext (congrArg ((ballRadius ρ u)⁻¹ • ·) ((hBiff i i u _ _).2 ?_))
    show D.η i (L u (A i (u, (s + 2 * π, w)))) = D.η i (L u (A i (u, (s, w))))
    rw [(hAiff i u _ (s, w)).2 (by simp [startSide, Circle.exp_add])]
  -- where the tubes are
  have hzero : ∀ j p, ‖B j (0, p)‖ = ρ ∧ cutFun c μ ν ρ (B j (0, p)) = 0 := fun j p => by
    have e := (hBz j (0, p)).2.1
    rw [ballRadius_zero] at e
    exact ⟨e, by rw [IsCutData.cutFun_eq_of_forall fun l => hνσ.trans ((hBz j (0, p)).2.2.1 l), e,
      sub_self]⟩
  have hρP : ∀ j p, ρ • (P 0 j p : E4) = B j (0, p) := fun j p => by
    show ρ • ((ballRadius ρ 0)⁻¹ • B j (0, p)) = _
    rw [ballRadius_zero, smul_inv_smul₀ hρ0.ne']
  have hX := H.isPseudoGradient.contMDiff_field
  have hlin : ∀ j, ∀ q ∈ ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (1 / 2),
      differential (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (D.ηinv j) (D.η j q) (X (D.η j q)) = (-q.1, q.2) :=
    fun j q hq => H.eq_pure j q (Set.prod_mono ball_subset_closedBall ball_subset_closedBall hq)
  set box : Fin m → ℂ × ℂ → M := fun j q => D.η j ((1 / 4 : ℝ) • q)
  have hbox : ∀ j, IsFlowBox φ (box j) := fun j =>
    (D.ηinv_spec j).isFlowBox_quarter (hlin j) hX H.isFlow
  have hside : ∀ j p, ∃ s, φ s (box j (Cerf.boxSide p)) = D.g (B j (0, p)) := fun j p => by
    obtain ⟨s₁, hs₁⟩ := (hAz j (0, p)).2.2.2
    obtain ⟨s₂, hs₂⟩ := (hBz j (0, p)).2.2.2.2
    have e : L 0 (A j (0, p)) = A j (0, p) := by simp [L, coreRadius_zero]
    have e' : φ (Real.log (5 / 2) + (s₁ + s₂)) (D.g (B j (0, p))) = box j (Cerf.boxSide p) := by
      rw [H.isFlow.map_add, H.isFlow.map_add, hs₂]
      show φ _ (φ s₁ (D.η j (L 0 (A j (0, p))))) = _
      rw [e, hs₁]
      exact (D.ηinv_spec j).flow_quarter_side (hlin j) hX H.isFlow (Circle.norm_coe _).le
        (Cerf.norm_squash_lt_one _).le
    exact ⟨-(Real.log (5 / 2) + (s₁ + s₂)), by rw [← e', ← H.isFlow.map_add, neg_add_cancel,
      H.isFlow.map_zero]⟩
  have hgzero : ∀ j p, h (D.g (B j (0, p))) = 0 := fun j p =>
    (show D.g (B j (0, p)) ∈ {x | h x = 0} from H.level ▸ mem_image_of_mem _ (hzero j p).2)
  have hcross : ∀ j p, box j (Cerf.boxSide p) ∈ IsFlowCut.crossed φ h ∧
      Cerf.sideTube φ h (box j) p = D.g (B j (0, p)) := fun j p => by
    obtain ⟨s, hs⟩ := hside j p
    exact Cerf.crossPoint_eq_of_flow_eq H.isFlowCut H.isFlow hs (hgzero j p)
  have hq : ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ∃ p, Cerf.boxSide p = q := fun q h1 h2 =>
    ⟨(Complex.arg q.1, Cerf.unsquash q.2), Prod.ext (by
      simp only [Cerf.boxSide, Circle.coe_exp]
      simpa [h1] using Complex.norm_mul_exp_arg_mul_I q.1) (Cerf.squash_unsquash h2)⟩
  have htubes : Cerf.IsTubeSystem {x | h x = 0} fun j => Cerf.sideTube φ h (box j) := by
    refine Cerf.isTubeSystem_sideTube H.isFlowCut H.isFlow hbox (fun j q h1 h2 => ?_)
      fun i j q q' h1 h2 h1' h2' s hs => ?_
    · obtain ⟨p, rfl⟩ := hq q h1 h2
      exact (hcross j p).1
    · obtain ⟨⟨s₁, w₁⟩, rfl⟩ := hq q h1 h2
      obtain ⟨⟨s₂, w₂⟩, rfl⟩ := hq q' h1' h2'
      have e := ((Cerf.crossPoint_eq_iff H.isFlowCut H.isFlow (hcross i _).1).2 ⟨s, hs⟩).2
      have e1 : D.g (B i (0, (s₁, w₁))) = D.g (B j (0, (s₂, w₂))) :=
        (hcross i _).2.symm.trans (e.trans (hcross j _).2)
      have e2 : P 0 i (s₁, w₁) = P 0 j (s₂, w₂) := Subtype.ext (congrArg
        ((ballRadius ρ 0)⁻¹ • ·) (D.copy.injOn_ball (hBz i _).1 (hBz j _).1 e1))
      obtain ⟨rfl, rfl, z, hz⟩ := hPi 0 i j _ _ _ _ e2
      refine ⟨rfl, ?_⟩
      simp only [Cerf.boxSide, Prod.mk.injEq, and_true]
      exact congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨z, by linarith⟩)
  set N : Cerf.Node M := ⟨h, m, fun j => Cerf.sideTube φ h (box j)⟩
  refine ⟨N, Equiv.refl _, P, ⟨X, φ, H.isPseudoGradient, ?_⟩, rfl, H.level,
    H.cut_eventuallyEq, fun i => ?_, hper, fun u i p => ?_, hPi,
    fun u i p l => ?_, fun i p l => ?_, fun i p => ?_, fun i s w b hb => ?_⟩
  · refine ⟨hX, H.isFlow, H.isLinearZero, H.isFlowCut, H.neg_iff, H.noConnection, htubes, box,
      hbox, fun i j hij => ?_, fun p => ?_, fun i s w => ?_⟩
    · simp only [disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
      have hm : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)), (1 / 4 : ℝ) • q ∈ bidisc := fun q hq => by
        simp only [bidisc, mem_prod, mem_closedBall_zero_iff, Prod.smul_fst, Prod.smul_snd,
          norm_smul]
        constructor <;> norm_num <;> linarith [hq.1, hq.2]
      exact hij (D.copy.handle_eq (hm q' hq') (hm q hq) e).1.symm
    · simp only [box, smul_zero]
      exact H.index_two_iff p
    · exact ⟨_, rfl⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 3) ∞ fun q : ℝ × ℝ × ℂ => P q.1 i q.2 :=
      ((((contDiff_ballRadius ρ).comp contDiff_fst).inv fun z => (hb0 _).ne').smul
        (hB i)).contMDiff.codRestrict_sphere (n := 3) fun q => hmem q.1 i q.2
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod] at h1
    exact h1
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => (ballRadius ρ u)⁻¹ • B i (u, p) :=
      ((hB i).comp (contDiff_const.prodMk contDiff_id)).const_smul (ballRadius ρ u)⁻¹
    have hLd : ∀ q, HasFDerivAt (L u) (((coreRadius u)⁻¹ • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) q := fun q =>
      (hasFDerivAt_fst.const_smul (coreRadius u)⁻¹).prodMk hasFDerivAt_snd
    have hAu : DifferentiableAt ℝ (fun p => A i (u, p)) p :=
      ((hA i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p
    have hLi : Injective (fderiv ℝ (fun p => L u (A i (u, p))) p) := by
      show Injective (fderiv ℝ (L u ∘ fun p => A i (u, p)) p)
      rw [((hLd _).comp p hAu.hasFDerivAt).fderiv]
      have hLc : Injective (((coreRadius u)⁻¹ • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℂ ℂ)) := fun a b e =>
        Prod.ext (smul_right_injective ℂ (inv_ne_zero (hr0 u).ne') (congrArg Prod.fst e :))
          (congrArg Prod.snd e :)
      exact hLc.comp (hAd i u p)
    have hBi := hBd i u p (injective_mfderiv_comp_inverse (D.ηinv_spec i)
      ((D.ηinv_spec i).subset (hLm i (u, p)))
      ((hLd _).differentiableAt.comp p hAu) hLi)
    have hval : Injective (fderiv ℝ (fun p => (ballRadius ρ u)⁻¹ • B i (u, p)) p) := by
      have hBu : DifferentiableAt ℝ (fun p => B i (u, p)) p :=
        ((hB i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p
      rw [fderiv_fun_const_smul hBu]
      exact fun a b e => hBi (smul_right_injective E4 (inv_ne_zero (hb0 u).ne') e)
    have hP : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (P u i) :=
      hc.contMDiff.codRestrict_sphere (n := 3) fun q => hmem u i q
    have h2 : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P u i) p) := by
      have e := mfderiv_comp (g := ((↑) : S3 → E4)) p
        ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp))
        (hP.mdifferentiable (by simp) p)
      rw [show ((↑) : S3 → E4) ∘ P u i = fun p => (ballRadius ρ u)⁻¹ • B i (u, p) from rfl,
        mfderiv_eq_fderiv] at e
      intro a b hab
      apply hval
      rw [e]
      exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (P u i p)) hab
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  · exact H.eps_lt_norm (hσc l) (ballRadius_mem hρ1 u).1 (ballRadius_mem hρ1 u).2
      ((hBz i (u, p)).2.2.1 l)
  · rw [← HollowModel.wMap_apply, ← map_smul, hρP, HollowModel.wMap_apply]
    exact hνσ.trans ((hBz i (0, p)).2.2.1 l)
  · rw [hρP]
    exact (hcross i p).2
  · have h5 := coreRadius_one
    have h1 := (hBz i (1, (s, w))).2.2.2.1 (ballRadius_one ρ)
    have e : L 1 (A i (1, (s, w))) = ((Circle.exp s : ℂ), (b : ℂ)) := by
      rw [(hAz i (1, (s, w))).2.2.1 h5]
      simp only [L, startSide, h5, smul_smul, hb]
      norm_num
    refine Subtype.ext ?_
    show (ballRadius ρ 1)⁻¹ • B i (1, (s, w)) = _
    rw [ballRadius_one, inv_one, one_smul]
    refine D.copy.injOn_ball (hBz i _).1 (D.copy.attach_mem _ _) (h1.trans ?_)
    show D.η i (L 1 (A i (1, (s, w)))) = _
    rw [e]
    exact (D.handle_eq_ball (by rw [← e]; exact hLm i (1, (s, w))) (Circle.norm_coe _)).trans rfl

end Data.IsNodeField

end HandleCalculus.Presentation

end
