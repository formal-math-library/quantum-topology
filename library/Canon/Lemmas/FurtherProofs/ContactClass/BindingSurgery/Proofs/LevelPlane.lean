/-
The levels of an angle on the universal cover of a solid torus are flat planes.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.CollaredPlane
import Canon.Lemmas.FloerAnalysis.TR.ModuliCharts
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.PlaneSetFlatten
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.AngleFlow
import Canon.Lemmas.SkeinStructure.PlaneCurve.EulerProduct

/-!
# The levels of an angle

A level of an angle of the solid torus is a retract of the universal cover, so a simply connected
surface, and it has one end.  So it is a plane, and a diffeomorphism with compact support carries a
standard plane to it.

## Main results

* `FurtherProofs.ContactClass.IsCoverAngle.exists_levelPlane`: the level is a plane.
* `FurtherProofs.ContactClass.IsCoverAngle.exists_flattening`: the diffeomorphism.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass.IsCoverAngle

variable {Q : ℝ × ℂ → ℝ} {R : ℝ}

/-- The angle differs from the parameter by a bounded amount. -/
theorem exists_bound (h : IsCoverAngle Q R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |Q p - p.1| ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_of_coverTurn (F := fun p => Q p - p.1) (R := R) (c := (0 : ℝ))
    (h.contDiff.continuous.sub continuous_fst) (fun p => by
      rw [h.add_turn]
      simp [coverTurn]) fun p hp => sub_eq_zero.2 (h.outside p hp.le)
  exact ⟨C, C.2, hC⟩

/-- **The level is a plane.** -/
theorem exists_levelPlane (h : IsCoverAngle Q R) (hR : 0 < R) : ∃ c : ℂ → ℝ × ℂ, Continuous c ∧
    Injective c ∧ range c = {p | Q p = 0} ∧ Tendsto c (cocompact ℂ) (cocompact (ℝ × ℂ)) := by
  obtain ⟨Θ, hΘ, h0, -, hQ, -, -⟩ := h.exists_flow
  let B : Set (ℝ × ℂ) := {z | z ∈ (univ : Set (ℝ × ℂ)) ∧ Q z = 0}
  have hBc : IsClosed B := isClosed_univ.inter (isClosed_eq h.contDiff.continuous continuous_const)
  have : ContractibleSpace B := SkeinStructure.PlaneCurve.contractibleSpace_of_retraction
    (r := fun p => Θ (-Q p) p)
    (hΘ.continuous.comp (h.contDiff.continuous.neg.prodMk continuous_id))
    (fun p => ⟨mem_univ _, by rw [hQ, add_neg_cancel]⟩) fun p hp => by
      show Θ (-Q p) p = p
      rw [hp.2, neg_zero, h0]
  have hchart (x : B) : ∃ e : OpenPartialHomeomorph B ℂ, x ∈ e.source := by
    have hs : Surjective (fderiv ℝ Q x) := LinearMap.surjective (f := (fderiv ℝ Q x).toLinearMap)
      fun h1 => h.fderiv_ne_zero x (ContinuousLinearMap.coe_injective h1)
    have hn : Module.finrank ℝ (fderiv ℝ Q x).ker = 2 := by
      have h1 := (fderiv ℝ Q (x : ℝ × ℂ)).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, Module.finrank_prod,
        Module.finrank_self, Complex.finrank_real_complex] at h1
      exact Nat.add_left_cancel h1
    obtain ⟨e, he⟩ := FloerAnalysis.exists_zeroSet_chart (r := ∞) (by simp) isOpen_univ
      h.contDiff.contDiffOn x hs hn
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      by simpa using he⟩
  -- the end of the level
  have hpos (r : ℝ) : 0 < R + Real.exp r := add_pos hR (Real.exp_pos r)
  have hρ : IsEmbedding fun r : ℝ => Real.log (R + Real.exp (-r)) := by
    have hc : Continuous fun r : ℝ => Real.log (R + Real.exp r) :=
      (continuous_const.add Real.continuous_exp).log fun r => (hpos r).ne'
    have hm : StrictMono fun r : ℝ => Real.log (R + Real.exp r) := fun a b hab =>
      Real.log_lt_log (hpos a) (by gcongr)
    exact (hm.isEmbedding_of_ordConnected (isPreconnected_range hc).ordConnected).comp
      (Homeomorph.neg ℝ).isEmbedding
  let g : Circle × ℝ → ℂ := fun p => ((R + Real.exp (-p.2) : ℝ) : ℂ) * p.1
  have hg : IsEmbedding g := by
    convert Manifold3.StandardTorus.isOpenEmbedding_coe_polar.isEmbedding.comp
      (IsEmbedding.id.prodMap hρ) using 1
    funext p
    show _ = ((Real.exp (Real.log (R + Real.exp (-p.2))) : ℝ) : ℂ) * _
    rw [Real.exp_log (hpos _)]
    rfl
  have hgn (p) : ‖g p‖ = R + Real.exp (-p.2) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hpos _).le]
  let e : Circle × ℝ → B := fun p => ⟨(0, g p), mem_univ _, h.outside (0, g p) (by
    rw [hgn]
    exact le_add_of_nonneg_right (Real.exp_pos _).le)⟩
  have hemb : IsEmbedding e := .of_comp (by fun_prop) (by fun_prop)
    (show IsEmbedding ((fun p : B => (p : ℝ × ℂ).2) ∘ e) from hg)
  have hmem (p : B) (hp : R < ‖(p : ℝ × ℂ).2‖) :
      ∃ s, e (s, -Real.log (‖(p : ℝ × ℂ).2‖ - R)) = p := by
    have hp0 : (‖(p : ℝ × ℂ).2‖ : ℂ) ≠ 0 := by exact_mod_cast (hR.trans hp).ne'
    refine ⟨⟨(p : ℝ × ℂ).2 / ‖(p : ℝ × ℂ).2‖, mem_sphere_zero_iff_norm.2 ?_⟩,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (hR.trans hp).ne']
    · exact p.2.2.symm.trans (h.outside p hp.le)
    · show ((R + Real.exp (- -Real.log (‖(p : ℝ × ℂ).2‖ - R)) : ℝ) : ℂ) *
        ((p : ℝ × ℂ).2 / ‖(p : ℝ × ℂ).2‖) = _
      rw [neg_neg, Real.exp_log (sub_pos.2 hp), add_sub_cancel, mul_div_cancel₀ _ hp0]
  have himg (S : Set ℝ) : e '' (univ ×ˢ S) =
      {p : B | R < ‖(p : ℝ × ℂ).2‖ ∧ -Real.log (‖(p : ℝ × ℂ).2‖ - R) ∈ S} := by
    ext p
    constructor
    · rintro ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · show R < ‖g (s, r)‖
        rw [hgn]
        exact lt_add_of_pos_right _ (Real.exp_pos _)
      · show -Real.log (‖g (s, r)‖ - R) ∈ S
        rwa [hgn, add_sub_cancel_left, Real.log_exp, neg_neg]
    · rintro ⟨hp, hr⟩
      obtain ⟨s, hs⟩ := hmem p hp
      exact ⟨_, ⟨mem_univ _, hr⟩, hs⟩
  have hcn : Continuous fun p : B => ‖(p : ℝ × ℂ).2‖ := by fun_prop
  have hval : IsClosedEmbedding (Subtype.val : B → ℝ × ℂ) := hBc.isClosedEmbedding_subtypeVal
  have hφ : Nonempty (B ≃ₜ ℂ) := by
    refine (Manifold3.subsingleton_and_nonempty_homeomorph_of_collars (ι := Unit) hchart
      (c := fun _ => e) (fun _ => ⟨hemb, ?_⟩) (fun a b hab => absurd (Subsingleton.elim a b) hab)
      (fun a => ?_) ?_).2
    · rw [← image_univ, ← univ_prod_univ, himg]
      simpa using isOpen_lt continuous_const hcn
    · rw [iUnion_const, himg]
      convert isClosed_le (continuous_const (y := R + Real.exp (-a))) hcn using 1
      ext p
      constructor
      · rintro ⟨hp, hr⟩
        have := (Real.le_log_iff_exp_le (sub_pos.2 hp)).1 (neg_le.1 hr)
        exact le_sub_iff_add_le'.1 this
      · intro hp
        have hp' : Real.exp (-a) ≤ ‖(p : ℝ × ℂ).2‖ - R := le_sub_iff_add_le'.2 hp
        have h1 := sub_pos.1 ((Real.exp_pos _).trans_le hp')
        exact ⟨h1, neg_le.2 ((Real.le_log_iff_exp_le (sub_pos.2 h1)).2 hp')⟩
    · obtain ⟨C, -, hC⟩ := h.exists_bound
      have hcompl : {p : B | R < ‖(p : ℝ × ℂ).2‖ ∧
          -Real.log (‖(p : ℝ × ℂ).2‖ - R) ∈ Iio 0}ᶜ = {p : B | ‖(p : ℝ × ℂ).2‖ ≤ R + 1} := by
        ext p
        constructor
        · intro hp
          by_contra hlt
          have h1 : 1 < ‖(p : ℝ × ℂ).2‖ - R := lt_sub_iff_add_lt'.2 (not_le.1 hlt)
          exact hp ⟨sub_pos.1 (one_pos.trans h1), neg_neg_of_pos (Real.log_pos h1)⟩
        · rintro hp ⟨h1, h2⟩
          exact (neg_neg_iff_pos.1 h2).not_ge
            (Real.log_nonpos (sub_pos.2 h1).le (sub_le_iff_le_add'.2 hp))
      rw [iUnion_const, himg, hcompl]
      refine (hval.isCompact_preimage ((isCompact_closedBall (0 : ℝ) C).prod
        (isCompact_closedBall (0 : ℂ) (R + 1)))).of_isClosed_subset
          (isClosed_le hcn continuous_const) fun p hp => ⟨?_, mem_closedBall_zero_iff.2 hp⟩
      have := hC p
      rwa [p.2.2, zero_sub, abs_neg, ← Real.norm_eq_abs, ← mem_closedBall_zero_iff] at this
  obtain ⟨φ⟩ := hφ
  refine ⟨fun z => φ.symm z, by fun_prop, Subtype.val_injective.comp φ.symm.injective, ?_,
    (hval.comp φ.symm.isClosedEmbedding).tendsto_cocompact⟩
  rw [range_comp' (g := Subtype.val), φ.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  exact sep_univ

/-- **The level is a flat plane**: a diffeomorphism with compact support carries the standard plane
to it. -/
theorem exists_flattening (h : IsCoverAngle Q R) (hR : 0 < R) : ∃ G : (ℝ × ℂ) ≃ₘ[ℝ] (ℝ × ℂ),
    (∀ p, Q (G p) = 0 ↔ p.1 = 0) ∧ ∃ R' : ℝ, ∀ p : ℝ × ℂ, R' ≤ ‖p.2‖ → G p = p := by
  obtain ⟨c, hc, hci, hcr, hcp⟩ := h.exists_levelPlane hR
  obtain ⟨C, -, hC⟩ := h.exists_bound
  let s : (ℂ × ℝ) ≃L[ℝ] ℝ × ℂ := .prodComm ℝ ℂ ℝ
  have hflat : FloerLinks.GrigsbyNi.IsFlatPlane {p : ℂ × ℝ | Q (s p) = 0} univ (fun p => Q (s p))
      (fun z => s.symm (c z)) (max R C) :=
    { isOpen := isOpen_univ
      subset := subset_univ _
      contDiffOn := (h.contDiff.comp s.contDiff).contDiffOn
      mem_iff := fun p _ => Iff.rfl
      regular := fun p _ h0 => h.fderiv_ne_zero (s p) <| by
        rw [show (fun p => Q (s p)) = Q ∘ s from rfl, s.comp_right_fderiv] at h0
        exact ContinuousLinearMap.ext fun v => by
          simpa using DFunLike.congr_fun h0 (s.symm v)
      outside := fun p hp => ⟨mem_univ _, h.outside _ ((le_max_left _ _).trans hp)⟩
      bounded := fun p hp _ => by
        have := hC (s p)
        rw [show Q (s p) = 0 from hp, zero_sub, abs_neg] at this
        exact this.trans (le_max_right _ _)
      continuous := by fun_prop
      injective := s.symm.injective.comp hci
      range_eq := by
        ext p
        refine ⟨fun ⟨z, hz⟩ => ?_, fun hp => ?_⟩
        · exact (hcr ▸ mem_range_self z : c z ∈ {p | Q p = 0}) |> (hz ▸ · )
        · obtain ⟨z, hz⟩ : s p ∈ range c := hcr ▸ hp
          exact ⟨z, s.symm_apply_eq.2 hz⟩
      proper := s.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp hcp }
  obtain ⟨G, hG, K, hK, hGK⟩ := hflat.exists_diffeomorph
  obtain ⟨R', hR'⟩ := hK.isBounded.exists_norm_le
  refine ⟨(s.symm.toDiffeomorph.trans G).trans s.toDiffeomorph, fun p => ?_, R' + 1, fun p hp => ?_⟩
  · have : G (s.symm p) ∈ G '' (univ ×ˢ {0}) ↔ p.1 = 0 := by
      rw [G.injective.mem_set_image (f := G)]
      simp [s]
    rwa [hG] at this
  · show s (G (s.symm p)) = p
    rw [hGK _ fun hpK => ?_, s.apply_symm_apply]
    exact (hp.trans ((norm_fst_le (s.symm p)).trans (hR' _ hpK))).not_gt (lt_add_one _)

end FurtherProofs.ContactClass.IsCoverAngle

end
