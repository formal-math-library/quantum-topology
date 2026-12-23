/-
Unit functions on a neck as quotients of unit functions on the two sides.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitExtension

/-!
# Changes of trivialisation over a neck

Let a neck divide a connected four-manifold with torus ends into two sides, each of which may have
several components.  Then each twisted function on the neck with values in the unit quaternions is
the quotient of two such functions, one on each side.

The function is extended to a twisted function `w` on the manifold with finitely many zeros near the
neck.  On one side another function `c` is conjugate to `w` near the zeros, and it has no other
zeros, since those on the other side are moved far out on the ends past them.  Then `w * c` can be
changed near its zeros so that it has no zeros on the first side, and its quotient by `c` is `w`.

## Main results

* `FurtherProofs.PropertyP.IsEndSystem.exists_eq_mul`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Module Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Finite G]
  {q : G → ℍ[ℝ]} {τ σ : M → ℝ} {κ : Type*} [Nonempty κ] [Finite κ] {Φ : κ → TorusEnd e G}

/-- **A change of trivialisation over a neck** is a quotient of trivialisations of the two sides. -/
theorem IsEndSystem.exists_eq_mul (h : IsEndSystem τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hσG : ∀ (g : G) x, σ (g • x) = σ x)
    (hστ : ∀ x, 0 < τ x → 1 ≤ |σ x|) {g : M → ℍ[ℝ]}
    (hg : ∀ x, |σ x| < 1 → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ g x ∧ ‖g x‖ = 1 ∧
      ∀ a : G, g (a • x) * q a = q a * g x) :
    ∃ u v : M → ℍ[ℝ],
      (∀ x, σ x < 1 / 2 → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
        ∀ a : G, u (a • x) * q a = q a * u x) ∧
      (∀ x, -1 / 2 < σ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v x ∧ ‖v x‖ = 1 ∧
        ∀ a : G, v (a • x) * q a = q a * v x) ∧
      ∀ x, |σ x| < 1 / 2 → u x = g x * v x := by
  have hτc : Continuous τ := h.contMDiff.continuous
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hE : finrank ℝ E = 4 := by
    have := finrank_eq_card_basis (he.toBasisAt (mem_univ ((Φ k₀).toFun (1, 0))))
    rwa [Fintype.card_fin] at this
  have hq : ∀ a, q a ≠ 0 := ht.ne_zero
  -- an extension
  let β : ContDiffBump (0 : ℝ) := ⟨5 / 8, 7 / 8, by norm_num, by norm_num⟩
  let v₀ : M → ℍ[ℝ] := fun x => 1 + β (σ x) • (g x - 1)
  have hv₀1 : ∀ x, |σ x| ≤ 5 / 8 → v₀ x = g x := fun x hx => by
    have h1 : β (σ x) = 1 := β.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx)
    simp [v₀, h1]
  have hv₀0 : ∀ x, 7 / 8 ≤ |σ x| → v₀ x = 1 := fun x hx => by
    have h1 : β (σ x) = 0 := β.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
    simp [v₀, h1]
  have hv₀ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v₀ := fun x => by
    rcases lt_or_ge |σ x| 1 with hx | hx
    · exact contMDiffAt_const.add ((β.contDiff.contMDiff.contMDiffAt.comp x (hσ x)).smul
        ((hg x hx).1.sub contMDiffAt_const))
    · refine (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hσ.continuous.abs.continuousAt.eventually_const_lt
        (show 7 / 8 < |σ x| by linarith)] with y hy using hv₀0 y hy.le
  have hv₀G : IsTwisted q v₀ := fun a x => by
    rcases lt_or_ge |σ x| 1 with hx | hx
    · have h1 : g (a • x) = q a * g x * (q a)⁻¹ := by
        rw [← (hg x hx).2.2 a, mul_assoc, mul_inv_cancel₀ (hq a), mul_one]
      simp only [v₀, hσG, h1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
        mul_one, mul_inv_cancel₀ (hq a)]
    · rw [hv₀0 x (by linarith), hv₀0 (a • x) (by rw [hσG]; linarith), mul_one,
        mul_inv_cancel₀ (hq a)]
  -- its zeros are generic
  have hC : IsCompact {x | τ x ≤ 0} := h.isCompact_le 0
  have hCσ : ∀ x, |σ x| < 1 → τ x ≤ 0 := fun x hx => not_lt.1 fun h1 => (hστ x h1).not_gt hx
  have hσa : Continuous fun x => |σ x| := hσ.continuous.abs
  obtain ⟨w, hw, hwG, hwO, hwr⟩ := ht.exists_isRegularAt hE (K := {x | |σ x| ∈ Icc (5 / 8) (7 / 8)})
    (O := {x | |σ x| ∈ Ioo (1 / 2) 1}) (hC.of_isClosed_subset (isClosed_Icc.preimage hσa)
      fun x hx => hCσ x (hx.2.trans_lt (by norm_num))) (isOpen_Ioo.preimage hσa)
    (fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt (by norm_num)⟩)
    (fun a x hx => by simpa only [mem_ofPred_eq, hσG] using hx) hv₀ hv₀G fun x hx h0 => by
      rcases le_or_gt |σ x| (5 / 8) with h1 | h1
      · rw [hv₀1 x h1] at h0
        simpa [h0] using (hg x (by linarith)).2.1
      · rw [hv₀0 x (not_lt.1 fun h2 => hx ⟨h1.le, h2.le⟩)] at h0
        exact (one_ne_zero h0).elim
  have hwg : ∀ x, |σ x| ≤ 1 / 2 → w x = g x := fun x hx => by
    rw [hwO x fun h1 => h1.1.not_ge hx, hv₀1 x (by linarith)]
  have hw0 : ∀ x, w x = 0 → |σ x| ∈ Ioo (1 / 2) 1 := fun x hx => by
    by_contra h1
    rcases le_or_gt |σ x| (1 / 2) with h2 | h2
    · rw [hwg x h2] at hx
      simpa [hx] using (hg x (by linarith)).2.1
    · rw [hwO x h1, hv₀0 x (by linarith [not_lt.1 fun h3 => h1 ⟨h2, h3⟩])] at hx
      exact one_ne_zero hx
  have hfin := finite_setOf_eq_zero hw hwr hC fun x hx h0 => hx (hCσ x (hw0 x h0).2)
  let S : Set M := {x | w x = 0 ∧ σ x < 0}
  let S' : Set M := {x | w x = 0 ∧ 0 < σ x}
  have hS : S.Finite := hfin.subset fun x hx => hx.1
  have hS' : S'.Finite := hfin.subset fun x hx => hx.1
  have hwG0 : ∀ (a : G) x, w x = 0 → w (a • x) = 0 := fun a x hx => by simp [hwG a, hx]
  have hSG : ∀ (a : G), ∀ x ∈ S, a • x ∈ S := fun a x hx => ⟨hwG0 a x hx.1, by rw [hσG]; exact hx.2⟩
  have hSG' : ∀ (a : G), ∀ x ∈ S', a • x ∈ S' := fun a x hx =>
    ⟨hwG0 a x hx.1, by rw [hσG]; exact hx.2⟩
  have hSτ : ∀ x ∈ S, τ x ≤ 0 := fun x hx => hCσ x (hw0 x hx.1).2
  -- the zeros on the second side are moved far out, past the others
  have hjoin : ∀ x ∈ S', ∃ y ∈ {x | 3 < τ x}, JoinedIn Sᶜ x y := fun x hx => by
    have : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    have := ChartedSpace.locallyPathConnectedSpace H M
    have h1 : τ ((Φ k₀).toFun (4, 0)) = 4 := h.height k₀ 4 0 (by norm_num)
    have h2 : (Φ k₀).toFun (4, 0) ∈ Sᶜ := fun h2 => by linarith [hSτ _ h2]
    have h3 := isPreconnected_diff_finite (I := I) (M := M) (by
      rw [← finrank_eq_rank, hE]
      norm_num) isOpen_univ isPreconnected_univ
        (fun x _ => BoundarylessManifold.isInteriorPoint) hS
    rw [← compl_eq_univ_sdiff] at h3
    exact ⟨_, by simp [h1]; norm_num, ((hS.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1
      ⟨⟨_, h2⟩, h3⟩).joinedIn x (fun h4 => lt_asymm h4.2 hx.2) _ h2⟩
  obtain ⟨Ψ, hΨ, hΨS, hΨS'⟩ := ht.exists_isOrbitMotion_of_joinedIn (by omega) hS.isCompact hSG
    (isOpen_lt continuous_const hτc) hS' hSG' hjoin
  have hΨs : ∀ x, Ψ x = x → Ψ.symm x = x := fun x hx => by
    conv_lhs => rw [← hx]
    exact Ψ.symm_apply_apply x
  have hΨ0 : ∀ x, τ x < 3 → w (Ψ.symm x) = 0 → x ∈ S := fun x hx h0 => by
    have h1 := hw0 _ h0
    rcases lt_trichotomy (σ (Ψ.symm x)) 0 with h2 | h2 | h2
    · have h3 := hΨS.self_of_nhdsSet _ (show Ψ.symm x ∈ S from ⟨h0, h2⟩)
      rw [Ψ.apply_symm_apply] at h3
      exact h3 ▸ ⟨h0, h2⟩
    · rw [h2, abs_zero] at h1
      linarith [h1.1]
    · obtain ⟨a, ha⟩ := hΨS' _ ⟨h0, h2⟩
      rw [mem_ofPred_eq, h.smul, Ψ.apply_symm_apply] at ha
      linarith
  -- the time is stopped before them
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  have hstar : ∀ {f : M → ℍ[ℝ]}, IsTwisted q f → IsTwisted q fun x => star (f x) :=
    fun {f} hf a x => by
      have h1 : (q a)⁻¹ = star (q a) := inv_eq_of_mul_eq_one_left (by
        simp [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ht.norm_eq_one])
      simp only [hf a x, h1, star_mul, star_star, mul_assoc]
  obtain ⟨c, hc, hcG, hcb, hcv, -⟩ := h.exists_isTwisted_stopped he le_rfl
    (v := fun x => star (w (Ψ.symm x))) (fun x _ =>
      (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contMDiff.contMDiffAt.comp x
        ((hw _).comp x (Ψ.symm.contMDiff x)))
    (hstar fun a x => by rw [hΨ.symm.apply_smul, hwG a])
  have hc0 : ∀ x, c x = 0 → x ∈ S := fun x hx => by
    obtain ⟨y, hy, hyx, hxy⟩ := hcv x
    have h1 := hΨ0 y (by linarith) (star_eq_zero.1 (hxy ▸ hx))
    exact hyx ((hSτ y h1).trans (by norm_num)) ▸ h1
  let Z : Set M := {x | c x = star (w x)}
  have hZS : ∀ x ∈ S, Z ∈ 𝓝 x := fun x hx => by
    filter_upwards [hΨS.filter_mono (nhds_le_nhdsSet hx), hτc.continuousAt.eventually_lt_const
      (show τ x < 2 by linarith [hSτ x hx])] with y h1 h2
    show c y = star (w y)
    rw [hcb y (by linarith), hΨs y h1]
  have hZG : ∀ a : G, ∀ x, Z ∈ 𝓝 x → Z ∈ 𝓝 (a • x) := fun a x hx => by
    have h1 : (fun y => a⁻¹ • y) ⁻¹' Z ∈ 𝓝 (a • x) :=
      (ht.contMDiff_smul a⁻¹).continuous.continuousAt.preimage_mem_nhds (by rwa [inv_smul_smul])
    filter_upwards [h1] with y hy
    have h2 := hstar hwG a (a⁻¹ • y)
    rw [smul_inv_smul] at h2
    have h3 := hcG a (a⁻¹ • y)
    rw [smul_inv_smul, show c (a⁻¹ • y) = star (w (a⁻¹ • y)) from hy] at h3
    exact h3.trans h2.symm
  have hSσ : ∀ x ∈ S, σ x < -1 / 2 := fun x hx => by
    have h1 := (hw0 x hx.1).1
    rw [abs_of_neg hx.2] at h1
    linarith
  obtain ⟨χ, L, hχ, hχG, -, -, hL, hχL, hχS⟩ := ht.exists_cutoff hS.isCompact hSG
    (O := interior Z ∩ {x | σ x < -1 / 2})
    (isOpen_interior.inter (isOpen_lt hσ.continuous continuous_const))
    (fun x hx => ⟨mem_interior_iff_mem_nhds.2 (hZS x hx), hSσ x hx⟩)
    fun a x hx => ⟨mem_interior_iff_mem_nhds.2 (hZG a x (mem_interior_iff_mem_nhds.1 hx.1)),
      (hσG a x).trans_lt hx.2⟩
  -- functions without zeros are normalised
  have hnorm : ∀ {W : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ W → IsTwisted q W → ∀ x, W x ≠ 0 →
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => ‖W x‖⁻¹ • W x) x ∧ ‖‖W x‖⁻¹ • W x‖ = 1 ∧
        ∀ a : G, (‖W (a • x)‖⁻¹ • W (a • x)) * q a = q a * (‖W x‖⁻¹ • W x) :=
    fun {W} hW hWG x hx => ⟨(((contDiffAt_norm ℝ hx).contMDiffAt.comp x (hW x)).inv₀
      (norm_ne_zero_iff.2 hx)).smul (hW x), by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)], fun a => by
      rw [hWG a, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one, one_mul, mul_one,
        smul_mul_assoc, mul_assoc, inv_mul_cancel₀ (hq a), mul_one, mul_smul_comm]⟩
  have hχ0 : ∀ x, -1 / 2 ≤ σ x → χ x = 0 := fun x hx => hχL x fun h1 => (hL h1).2.not_ge hx
  let W : M → ℍ[ℝ] := fun x => w x * c x + χ x ^ 2 • (1 : ℍ[ℝ])
  have hW : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ W :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp_contMDiff
      (hw.prodMk_space hc)).add ((hχ.pow 2).smul contMDiff_const)
  have hWG : IsTwisted q W := (hwG.mul hq hcG).add
    (IsTwisted.smul (fun a x => by rw [hχG]) fun a x => by rw [mul_one, mul_inv_cancel₀ (hq a)])
  have hW0 : ∀ x, σ x < 1 / 2 → W x ≠ 0 := fun x hx h0 => by
    have hwS : w x = 0 → x ∈ S := fun h1 => ⟨h1, by
      by_contra h2
      have h3 := (hw0 x h1).1
      rw [abs_of_nonneg (not_lt.1 h2)] at h3
      exact h3.not_gt hx⟩
    have hS1 : x ∈ S → χ x = 1 := fun h1 => hχS.self_of_nhdsSet x h1
    have hχx : χ x = 0 := by
      by_contra h1
      have h2 : x ∈ Z := interior_subset (hL (not_imp_comm.1 (hχL x) h1)).1
      have h3 : ‖w x‖ * ‖w x‖ + χ x ^ 2 = 0 := by
        have h4 := congrArg QuaternionAlgebra.re h0
        simpa [W, show c x = star (w x) from h2, Quaternion.self_mul_star,
          Quaternion.normSq_eq_norm_mul_self] using h4
      exact h1 (pow_eq_zero_iff two_ne_zero |>.1
        (by nlinarith [mul_self_nonneg ‖w x‖, sq_nonneg (χ x)]))
    have h1 : x ∈ S := by
      have h2 : w x * c x = 0 := by simpa [W, hχx] using h0
      exact (mul_eq_zero.1 h2).elim hwS (hc0 x)
    exact one_ne_zero ((hS1 h1).symm.trans hχx)
  refine ⟨_, _, fun x hx => hnorm hW hWG x (hW0 x hx),
    fun x hx => hnorm hc hcG x fun h0 => (hSσ x (hc0 x h0)).not_gt hx, fun x hx => ?_⟩
  have h1 : W x = g x * c x := by
    simp [W, hχ0 x (by linarith [(abs_lt.1 hx).1]), hwg x hx.le]
  rw [h1, norm_mul, (hg x (by linarith)).2.1, one_mul, mul_smul_comm]

end FurtherProofs.PropertyP
