/-
Extension of gauge transformations near a small hole to the whole complement of the hole.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.OuterExtension

/-!
# Extending gauge transformations from a hole to infinity

A gauge transformation that is defined near a small hole in a four-manifold may have non-zero degree
on the boundary of the hole.  On an open manifold it still extends to the whole complement of the
hole: the degree is carried to infinity along a tube.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasOuterExtension`: gauge transformations extend
  from small holes at a point.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.hasOuterExtension_of_isTube`: extension along a
  tube.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isClopen_hasOuterExtension`: extension from one
  point of a component gives it from all points.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The unit quaternions are joined by smooth paths.** -/
theorem exists_contDiff_norm_eq_one {c : ℍ[ℝ]} (hc : ‖c‖ = 1) :
    ∃ γ : ℝ → ℍ[ℝ], ContDiff ℝ ∞ γ ∧ (∀ t, ‖γ t‖ = 1) ∧ γ 0 = 1 ∧ γ 1 = c := by
  have h1 (a : ℍ[ℝ]) (ha : ‖a‖ = 1) (ha1 : a ≠ -1) :
      ∃ γ : ℝ → ℍ[ℝ], ContDiff ℝ ∞ γ ∧ (∀ t, ‖γ t‖ = 1) ∧ γ 0 = 1 ∧ γ 1 = a := by
    set f : ℝ → ℍ[ℝ] := fun t => t • a - (t - 1) • 1 with hf
    have hfs : ContDiff ℝ ∞ f := (contDiff_id.smul contDiff_const).sub
      ((contDiff_id.sub contDiff_const).smul contDiff_const)
    have hf0 (t : ℝ) : f t ≠ 0 := fun h => by
      have h2 : t • a = (t - 1) • (1 : ℍ[ℝ]) := sub_eq_zero.1 h
      have h3 := congrArg norm h2
      rw [norm_smul, norm_smul, ha, norm_one, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        at h3
      have h4 : t = 1 / 2 := by
        have := sq_eq_sq_iff_abs_eq_abs _ _ |>.2 h3
        linarith
      rw [h4, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, neg_smul, ← smul_neg] at h2
      exact ha1 (smul_right_injective _ (by norm_num) h2)
    refine ⟨fun t => ‖f t‖⁻¹ • f t, ((hfs.norm ℝ hf0).inv fun t => norm_ne_zero_iff.2 (hf0 t)).smul
      hfs, fun t => ?_, by simp [hf], by simp [hf, ha]⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf0 t))]
  by_cases hc1 : c = -1
  · set d : ℍ[ℝ] := Quaternion.coeComplex Complex.I
    have hd : d * d = -1 := by
      rw [← Quaternion.coeComplex_mul, Complex.I_mul_I]
      ext <;> simp
    have hd1 : ‖d‖ = 1 := by
      have := congrArg norm hd
      rw [norm_mul, norm_neg, norm_one] at this
      nlinarith [norm_nonneg d]
    obtain ⟨γ, h2, h3, h4, h5⟩ := h1 d hd1 fun h => by
      rw [h] at hd
      have := congrArg (fun z : ℍ[ℝ] => z.re) hd
      simp at this
      norm_num at this
    exact ⟨fun t => γ t * γ t, h2.mul h2, fun t => by simp [h3], by simp [h4],
      by simp [h5, hd, hc1]⟩
  · exact h1 c hc hc1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n}

namespace QuaternionBundle

variable (F : QuaternionBundle T)

/-- Gauge transformations which are defined near `s`, except on a small set `K` around `s`, extend
to gauge transformations outside of `K`. -/
def HasOuterExtension (s : M) : Prop :=
  ∀ N ∈ 𝓝 s, ∃ B ∈ 𝓝 s, B ⊆ N ∧ ∀ K ⊆ B, ∀ v : M → ℍ[ℝ],
    (∀ x ∈ N \ K, F.IsSmoothAt v x ∧ ‖v x‖ = 1) →
      ∃ V : M → ℍ[ℝ], (∀ x ∉ K, F.IsSmoothAt V x ∧ ‖V x‖ = 1) ∧ ∀ x ∈ B \ K, V x = v x

variable {F}

/-- **Extension along a tube** on which the bundle has the smooth trivialisation `t`. -/
theorem hasOuterExtension_of_isTube {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] {G : Type*} [Group G] [MulAction G M]
    {j : OpenPartialHomeomorph M (ℝ × F')} (hj : PropertyP.IsTube I G j)
    {t : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (ht1 : ∀ x, t x 1 = 1)
    (ht : ∀ v : M → ℍ[ℝ], ∀ x ∈ j.source,
      F.IsSmoothAt v x ↔ ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => t y (v y)) x) :
    F.HasOuterExtension (j.symm 0) := by
  classical
  have h0t : (0 : ℝ × F') ∈ j.target := hj.subset_target ⟨by simp, by simp⟩
  intro N hN
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 (j.symm.continuousAt h0t hN)
  obtain ⟨ρ, hρ, hρ1, hρρ₀⟩ : ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ ρ < ρ₀ :=
    ⟨min 1 ρ₀ / 2, by positivity, by linarith [min_le_left 1 ρ₀],
      by linarith [min_le_right 1 ρ₀, lt_min one_pos hρ₀]⟩
  have hsub : ∀ z : ℝ × F', ‖z‖ ≤ ρ → z ∈ j.target ∧ j.symm z ∈ N := fun z hz => by
    refine ⟨hj.subset_target ⟨?_, (norm_snd_le z).trans_lt (by linarith)⟩,
      hball (by simpa using by linarith)⟩
    linarith [(abs_le.1 ((norm_fst_le z).trans hz)).1]
  obtain ⟨C, r, hr, -, hCs, hCid, hCr, hCle, hCc⟩ := PropertyP.exists_collapse (F := F') hρ
  let b : ContDiffBump (0 : ℝ × F') := ⟨ρ / 8, ρ / 4, by positivity, by linarith⟩
  refine ⟨j.source ∩ j ⁻¹' ball 0 (min r (ρ / 8)), ?_, fun x hx => ?_, fun K hK v hv => ?_⟩
  · refine inter_mem (j.open_source.mem_nhds (j.map_target h0t))
      ((j.continuousAt (j.map_target h0t)).preimage_mem_nhds ?_)
    rw [j.right_inv h0t]
    exact ball_mem_nhds _ (by positivity)
  · have h1 := (hsub (j x) ((mem_ball_zero_iff.1 hx.2).le.trans
      ((min_le_right _ _).trans (by linarith)))).2
    rwa [j.left_inv hx.1] at h1
  -- points of the tube outside the hole go to points near the hole
  have hmap : ∀ y ∈ j.source, y ∉ K → j.symm (C (j y)) ∈ N \ K := fun y hy hyK => by
    obtain ⟨h1, h2⟩ := hsub (C (j y)) (hCle _)
    refine ⟨h2, fun h3 => ?_⟩
    have h4 := (hK h3).2
    rw [mem_preimage, j.right_inv h1, mem_ball_zero_iff] at h4
    by_cases h5 : ‖j y‖ < r
    · rw [hCid _ h5, j.left_inv hy] at h3
      exact hyK h3
    · exact absurd (hCr _ (not_lt.1 h5)) (not_le.2 (h4.trans_le (min_le_left _ _)))
  have hp : j.symm (-ρ, 0) ∈ N \ K := by
    have h1 : ‖((-ρ, 0) : ℝ × F')‖ = ρ := by
      rw [Prod.norm_mk, norm_zero, norm_neg, Real.norm_of_nonneg hρ.le, max_eq_left hρ.le]
    obtain ⟨h2, h3⟩ := hsub (-ρ, 0) h1.le
    refine ⟨h3, fun h4 => ?_⟩
    have h5 := (hK h4).2
    rw [mem_preimage, j.right_inv h2, mem_ball_zero_iff, h1] at h5
    linarith [min_le_right r (ρ / 8)]
  set w : M → ℍ[ℝ] := fun y => t y (v y) with hw
  have hw1 (y : M) (hy : y ∈ N \ K) : ‖w y‖ = 1 := by
    rw [hw, LinearIsometryEquiv.norm_map, (hv y hy).2]
  obtain ⟨γ, hγ, hγn, hγ0, hγ1⟩ := exists_contDiff_norm_eq_one (c := (w (j.symm (-ρ, 0)))⁻¹)
    (by rw [norm_inv, hw1 _ hp, inv_one])
  set V : M → ℍ[ℝ] := fun x => if x ∈ j.source then
    (t x).symm (w (j.symm (C (j x))) * γ (1 - b (j x))) else 1 with hV
  have hVj (x : M) (hx : x ∈ j.source) : t x (V x) = w (j.symm (C (j x))) * γ (1 - b (j x)) := by
    simp only [hV, if_pos hx, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨V, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxj : x ∈ j.source
    · have h2 := hmap x hxj hx
      have h8 := (hsub _ (hCle (j x))).1
      refine ⟨(ht V x hxj).2 ?_, ?_⟩
      · have h1 : (fun y => t y (V y)) =ᶠ[𝓝 x] fun y => w (j.symm (C (j y))) * γ (1 - b (j y)) := by
          filter_upwards [j.open_source.mem_nhds hxj] with y hy using hVj y hy
        refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
        have h4 : ContMDiffAt I 𝓘(ℝ, ℝ × F') ∞ j x :=
          hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hxj)
        have h6 : ContMDiffAt I I ∞ (fun z => j.symm (C (j z))) x :=
          ContMDiffAt.comp x (hj.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds h8))
            (hCs.contMDiff.contMDiffAt.comp x h4)
        have h7 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => w (j.symm (C (j z)))) x :=
          ContMDiffAt.comp x ((ht v _ (j.map_target h8)).1 (hv _ h2).1) h6
        have h9 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => γ (1 - b (j z))) x :=
          (hγ.comp (contDiff_const.sub b.contDiff)).contMDiff.contMDiffAt.comp x h4
        exact contDiff_mul.contMDiff.contMDiffAt.comp x (h7.prodMk_space h9)
      · rw [← (t x).norm_map, hVj x hxj, norm_mul, hw1 _ h2, hγn, one_mul]
    · have h1 : V =ᶠ[𝓝 x] fun _ => 1 := by
        have hZ := hj.isClosed (ρ / 2) (by positivity) (by linarith)
        have hxZ : x ∉ j.symm '' {p | -(ρ / 2) ≤ p.1 ∧ ‖p.2‖ ≤ ρ / 2} := by
          rintro ⟨p, hp, rfl⟩
          exact hxj (j.map_target (hj.subset_target ⟨by linarith [hp.1], by linarith [hp.2]⟩))
        filter_upwards [hZ.isOpen_compl.mem_nhds hxZ] with y hy
        by_cases hyj : y ∈ j.source
        · have h3 : (j y).1 ≤ -ρ / 2 ∨ ρ / 2 ≤ ‖(j y).2‖ := by
            by_contra! h4
            exact hy ⟨j y, ⟨by linarith [h4.1], h4.2.le⟩, j.left_inv hyj⟩
          have h4 : ρ / 4 ≤ ‖j y‖ := by
            rcases h3 with h3 | h3
            · refine le_trans ?_ (norm_fst_le (j y))
              rw [Real.norm_eq_abs, le_abs]
              right
              linarith
            · exact le_trans (by linarith) (norm_snd_le (j y))
          have h5 : b (j y) = 0 := b.zero_of_le_dist (by simpa using h4)
          refine (t y).injective ?_
          rw [hVj y hyj, hCc _ h3, h5, sub_zero, hγ1, ht1, mul_inv_cancel₀]
          exact norm_ne_zero_iff.1 (by simp [hw1 _ hp])
        · simp only [hV, if_neg hyj]
      exact ⟨(isSmooth_one.isSmoothAt x).congr_of_eventuallyEq h1, by simp [h1.eq_of_nhds]⟩
  · have h2 : ‖j x‖ < min r (ρ / 8) := mem_ball_zero_iff.1 hx.1.2
    have h3 : b (j x) = 1 := b.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 (h2.le.trans (min_le_right _ _)))
    refine (t x).injective ?_
    rw [hVj x hx.1.1, h3, sub_self, hγ0, mul_one, hCid _ (h2.trans_le (min_le_left _ _)),
      j.left_inv hx.1.1]

/-- Diffeomorphisms with support in a gauge carry the extension property along. -/
theorem HasOuterExtension.map {s : M} (hs : F.HasOuterExtension s) {k : T.Index} {C : Set M}
    (hC : IsClosed C) (hCk : C ⊆ T.source k) (Φ : M ≃ₘ⟮I, I⟯ M) (hΦ : ∀ x ∉ C, Φ x = x) :
    F.HasOuterExtension (Φ s) := by
  -- sections are carried along in the gauge
  set P : (M → M) → (M → ℍ[ℝ]) → M → ℍ[ℝ] := fun φ v x =>
    (F.turn k x).symm (F.turn k (φ x) (v (φ x))) with hP
  have hΦ' (x : M) (hx : x ∉ C) : Φ.symm x = x := by
    conv_lhs => rw [← hΦ x hx]
    exact Φ.symm_apply_apply x
  have hPs (φ : M ≃ₘ⟮I, I⟯ M) (hφ : ∀ x ∉ C, φ x = x) (v : M → ℍ[ℝ]) (x : M)
      (hv : F.IsSmoothAt v (φ x) ∧ ‖v (φ x)‖ = 1) : F.IsSmoothAt (P φ v) x ∧ ‖P φ v x‖ = 1 := by
    refine ⟨?_, by simp [hP, hv.2]⟩
    by_cases hx : x ∈ T.source k
    · have hφx : φ x ∈ T.source k := by
        by_contra h1
        have h2 : φ x = x := φ.injective (hφ _ fun h2 => h1 (hCk h2))
        rw [h2] at h1
        exact h1 hx
      refine (MetricBundle.isSmoothAt_iff hx).2 ?_
      have h1 : F.read k (P φ v) = F.read k v ∘ φ := funext fun y => by
        simp [hP, MetricBundle.read]
      rw [h1]
      exact ContMDiffAt.comp x ((MetricBundle.isSmoothAt_iff hφx).1 hv.1) (φ.contMDiff x)
    · have hxC : x ∉ C := fun h => hx (hCk h)
      rw [hφ x hxC] at hv
      refine hv.1.congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
      simp [hP, hφ y hy]
  intro N hN
  obtain ⟨B, hB, hBN, hv⟩ := hs (Φ ⁻¹' N) (Φ.continuous.continuousAt.preimage_mem_nhds hN)
  refine ⟨Φ.symm ⁻¹' B, Φ.symm.continuous.continuousAt.preimage_mem_nhds
    (by rwa [Φ.symm_apply_apply]), fun x hx => ?_, fun K hK v hvK => ?_⟩
  · have h1 := hBN hx
    rwa [mem_preimage, Φ.apply_symm_apply] at h1
  · obtain ⟨V, hV, hVv⟩ := hv (Φ ⁻¹' K) (fun x hx => by
      have h1 := hK hx
      rwa [mem_preimage, Φ.symm_apply_apply] at h1) (P Φ v) fun x hx => hPs Φ hΦ v x (hvK (Φ x) hx)
    refine ⟨P Φ.symm V, fun x hx => hPs Φ.symm hΦ' V x (hV _ fun h => hx (by
      rwa [mem_preimage, Φ.apply_symm_apply] at h)), fun x hx => ?_⟩
    have h1 := hVv (Φ.symm x) ⟨hx.1, fun h2 => hx.2 (by
      rwa [mem_preimage, Φ.apply_symm_apply] at h2)⟩
    simp [hP, h1]

/-- **The points at which the extension property holds** form a union of components. -/
theorem isClopen_hasOuterExtension [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] :
    IsClopen {x : M | F.HasOuterExtension x} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have h1 (a : M) : ∀ᶠ b in 𝓝 a, F.HasOuterExtension b ↔ F.HasOuterExtension a := by
    obtain ⟨C, hCa, hC, hCk⟩ := exists_mem_nhds_isClosed_subset
      ((T.isOpen_source _).mem_nhds (T.mem_source_index a))
    have ha : I.IsInteriorPoint a := BoundarylessManifold.isInteriorPoint
    filter_upwards [eventually_exists_diffeomorph_apply_eq ha hCa] with b ⟨Φ, hb, hΦ, _⟩
    refine ⟨fun hb' => ?_, fun ha => hb ▸ ha.map hC hCk Φ hΦ⟩
    have h2 := hb'.map hC hCk Φ.symm fun x hx => by
      conv_lhs => rw [← hΦ x hx]
      exact Φ.symm_apply_apply x
    rwa [← hb, Φ.symm_apply_apply] at h2
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_),
    isOpen_iff_mem_nhds.2 fun a ha => ?_⟩
  · filter_upwards [h1 a] with b hb using fun h3 => ha (hb.1 h3)
  · filter_upwards [h1 a] with b hb using hb.2 ha

end QuaternionBundle

end FurtherProofs.InstantonKnot
