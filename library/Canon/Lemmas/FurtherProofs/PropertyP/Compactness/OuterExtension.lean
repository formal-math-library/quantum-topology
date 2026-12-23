/-
Extension of functions near a small hole to the whole complement of the hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Collapse
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EquivariantMove

/-!
# Extending gauge transformations from a hole to infinity

A function to the unit quaternions that is defined near a small hole in a four-manifold may have
non-zero degree on the boundary of the hole.  On an open manifold it still extends to the whole
complement of the hole: the degree is carried to infinity along a tube.  The extension is twisted
if the tube is disjoint from its translates.

## Main definitions

* `FurtherProofs.PropertyP.HasOuterExtension I q s`: unit functions extend from small holes at
  `s`.
* `FurtherProofs.PropertyP.IsTube I G j`: the coordinates `j` on a tube which goes to infinity.

## Main results

* `FurtherProofs.PropertyP.IsTube.hasOuterExtension`: extension along a tube.
* `FurtherProofs.PropertyP.isClopen_hasOuterExtension`,
  `FurtherProofs.PropertyP.HasOuterExtension.of_preconnectedSpace`: extension from one point gives
  it from all points of the component, and from all points, if the quotient is connected.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Metric

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (I q) in
/-- Functions to the unit quaternions which are defined near `s`, except on a small set `K` around
`s`, extend to twisted functions outside the translates of `K`, up to a constant factor. -/
def HasOuterExtension (s : M) : Prop :=
  ∀ N ∈ 𝓝 s, ∃ B ∈ 𝓝 s, B ⊆ N ∧ ∀ K ⊆ B, ∀ v : M → ℍ[ℝ],
    (∀ x ∈ N \ K, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v x ∧ ‖v x‖ = 1) →
      ∃ (V : M → ℍ[ℝ]) (c : ℍ[ℝ]), ‖c‖ = 1 ∧ IsTwisted q V ∧
        (∀ x, (∀ g : G, g • x ∉ K) → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ V x ∧ ‖V x‖ = 1) ∧
        ∀ x ∈ B \ K, V x = v x * c

variable (I G) in
/-- The coordinates `j` map an open set onto a neighbourhood of the tube `(-1, ∞) × ball 0 1`, the
tube goes to infinity, and its translates are disjoint. -/
structure IsTube (j : OpenPartialHomeomorph M (ℝ × F)) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℝ × F) ∞ j j.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℝ × F) I ∞ j.symm j.target
  subset_target : {p : ℝ × F | -1 < p.1 ∧ ‖p.2‖ < 1} ⊆ j.target
  isClosed (r : ℝ) : 0 < r → r < 1 → IsClosed (j.symm '' {p | -r ≤ p.1 ∧ ‖p.2‖ ≤ r})
  eq_one_of_smul_mem (g : G) : ∀ y ∈ j.source, g • y ∈ j.source → g = 1

/-- **Extension along a tube.** -/
theorem IsTube.hasOuterExtension [FiniteDimensional ℝ F] [Finite G] (h : IsTwist e q)
    {j : OpenPartialHomeomorph M (ℝ × F)} (hj : IsTube I G j) :
    HasOuterExtension I q (j.symm 0) := by
  have h0t : (0 : ℝ × F) ∈ j.target := hj.subset_target ⟨by simp, by simp⟩
  intro N hN
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 (j.symm.continuousAt h0t hN)
  obtain ⟨ρ, hρ, hρ1, hρρ₀⟩ : ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ ρ < ρ₀ :=
    ⟨min 1 ρ₀ / 2, by positivity, by linarith [min_le_left 1 ρ₀],
      by linarith [min_le_right 1 ρ₀, lt_min one_pos hρ₀]⟩
  have hsub : ∀ z : ℝ × F, ‖z‖ ≤ ρ → z ∈ j.target ∧ j.symm z ∈ N := fun z hz => by
    refine ⟨hj.subset_target ⟨?_, (norm_snd_le z).trans_lt (by linarith)⟩,
      hball (by simpa using by linarith)⟩
    linarith [(abs_le.1 ((norm_fst_le z).trans hz)).1]
  obtain ⟨C, r, hr, hrρ, hCs, hCid, hCr, hCle, hCc⟩ := exists_collapse (F := F) hρ
  refine ⟨j.source ∩ j ⁻¹' ball 0 r, ?_, fun x hx => ?_, fun K hK v hv => ?_⟩
  · refine inter_mem (j.open_source.mem_nhds (j.map_target h0t))
      ((j.continuousAt (j.map_target h0t)).preimage_mem_nhds ?_)
    rw [j.right_inv h0t]
    exact ball_mem_nhds _ hr
  · have h1 := (hsub (j x) (by have := hx.2; simp at this; linarith)).2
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
    · exact absurd (hCr _ (not_lt.1 h5)) (not_le.2 h4)
  have hp : j.symm (-ρ, 0) ∈ N \ K := by
    have h1 : ‖((-ρ, 0) : ℝ × F)‖ = ρ := by
      rw [Prod.norm_mk, norm_zero, norm_neg, Real.norm_of_nonneg hρ.le, max_eq_left hρ.le]
    obtain ⟨h2, h3⟩ := hsub (-ρ, 0) h1.le
    refine ⟨h3, fun h4 => ?_⟩
    have h5 := (hK h4).2
    rw [mem_preimage, j.right_inv h2, mem_ball_zero_iff, h1] at h5
    linarith
  set c : ℍ[ℝ] := (v (j.symm (-ρ, 0)))⁻¹ with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_inv, (hv _ hp).2, inv_one]
  obtain ⟨V, hVt, hV1, hV⟩ := h.exists_isTwisted_extension j.open_source hj.eq_one_of_smul_mem
    fun y => v (j.symm (C (j y))) * c
  refine ⟨V, c, hc1, hVt, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxj : ∃ g : G, g • x ∈ j.source
    · obtain ⟨g, hg⟩ := hxj
      have h1 := hV g⁻¹ _ hg
      rw [inv_smul_smul, inv_inv] at h1
      have h2 := hmap _ hg (hx g)
      obtain ⟨h3, h4⟩ := hv _ h2
      refine ⟨ContMDiffAt.congr_of_eventuallyEq ?_ h1, ?_⟩
      · have h5 : ContMDiffAt I 𝓘(ℝ, ℝ × F) ∞ (fun z => C (j (g • z))) x :=
          hCs.contMDiff.contMDiffAt.comp x (ContMDiffAt.comp x
            (hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hg)) (h.contMDiff_smul g x))
        have h6 : ContMDiffAt I I ∞ (fun z => j.symm (C (j (g • z)))) x :=
          ContMDiffAt.comp x (hj.contMDiffOn_symm.contMDiffAt
            (j.open_target.mem_nhds (hsub _ (hCle _)).1)) h5
        have h7 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => v (j.symm (C (j (g • z))))) x :=
          ContMDiffAt.comp x h3 h6
        exact ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g⁻¹) (q g⁻¹)⁻¹).comp
          ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip c)).contMDiff.contMDiffAt.comp x h7
      · rw [h1.eq_of_nhds]
        simp [h.norm_eq_one, h4, hc1]
    · push Not at hxj
      have h1 : V =ᶠ[𝓝 x] fun _ => 1 := by
        set Z := j.symm '' {p | -(ρ / 2) ≤ p.1 ∧ ‖p.2‖ ≤ ρ / 2}
        have hZ : IsClosed (⋃ g : G, (fun y => g • y) ⁻¹' Z) := isClosed_iUnion_of_finite fun g =>
          (hj.isClosed (ρ / 2) (by positivity) (by linarith)).preimage
            (h.contMDiff_smul g).continuous
        have hxZ : x ∉ ⋃ g : G, (fun y => g • y) ⁻¹' Z := fun h2 => by
          obtain ⟨g, p, hp, hpx⟩ := mem_iUnion.1 h2
          refine hxj g ?_
          rw [← show j.symm p = g • x from hpx]
          exact j.map_target (hj.subset_target ⟨by linarith [hp.1], by linarith [hp.2]⟩)
        filter_upwards [hZ.isOpen_compl.mem_nhds hxZ] with y hy
        by_cases hyj : ∃ g : G, g • y ∈ j.source
        · obtain ⟨g, hg⟩ := hyj
          have h2 := (hV g⁻¹ _ hg).eq_of_nhds
          have h3 : (j (g • y)).1 ≤ -ρ / 2 ∨ ρ / 2 ≤ ‖(j (g • y)).2‖ := by
            by_contra! h4
            exact hy (mem_iUnion.2 ⟨g, j (g • y), ⟨by linarith [h4.1], h4.2.le⟩, j.left_inv hg⟩)
          rw [inv_smul_smul, inv_inv, hCc _ h3, hc,
            mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [(hv _ hp).2])), mul_one,
            mul_inv_cancel₀ (h.ne_zero _)] at h2
          exact h2
        · push Not at hyj
          exact hV1 y hyj
      exact ⟨contMDiffAt_const.congr_of_eventuallyEq h1, by simp [h1.eq_of_nhds]⟩
  · have h1 := (hV 1 x hx.1.1).eq_of_nhds
    have h2 : ‖j x‖ < r := by simpa using hx.1.2
    have h3 : q 1 = 1 ∨ q 1 = -1 := by
      have h4 := h.mul 1 1
      rw [mul_one, ← mul_neg] at h4
      rcases h4 with h4 | h4
      · exact Or.inl (mul_left_cancel₀ (h.ne_zero 1) (by rw [← h4, mul_one]))
      · exact Or.inr (neg_eq_iff_eq_neg.1 (mul_left_cancel₀ (h.ne_zero 1) (by rw [← h4, mul_one])))
    rw [one_smul, inv_one, one_smul, hCid _ h2, j.left_inv hx.1.1] at h1
    rcases h3 with h3 | h3 <;> simpa [h3] using h1

/-- The inverse of an equivariant diffeomorphism is equivariant. -/
theorem symm_smul_of_forall {Ψ : M ≃ₘ⟮I, I⟯ M} (hΨ : ∀ (g : G) (x : M), Ψ (g • x) = g • Ψ x)
    (g : G) (x : M) : Ψ.symm (g • x) = g • Ψ.symm x := by
  conv_lhs => rw [← Ψ.apply_symm_apply x, ← hΨ]
  exact Ψ.symm_apply_apply _

/-- Equivariant diffeomorphisms carry the extension property along. -/
theorem HasOuterExtension.map {s : M} (hs : HasOuterExtension I q s) (Ψ : M ≃ₘ⟮I, I⟯ M)
    (hΨ : ∀ (g : G) (x : M), Ψ (g • x) = g • Ψ x) : HasOuterExtension I q (Ψ s) := by
  have hΨ' := symm_smul_of_forall hΨ
  intro N hN
  obtain ⟨B, hB, hBN, hv⟩ := hs (Ψ ⁻¹' N) (Ψ.continuous.continuousAt.preimage_mem_nhds hN)
  refine ⟨Ψ.symm ⁻¹' B, Ψ.symm.continuous.continuousAt.preimage_mem_nhds
    (by rwa [Ψ.symm_apply_apply]), fun x hx => ?_, fun K hK v hvK => ?_⟩
  · have h1 := hBN hx
    rwa [mem_preimage, Ψ.apply_symm_apply] at h1
  · obtain ⟨V, c, hc, hVt, hV, hVv⟩ := hv (Ψ ⁻¹' K) (fun x hx => by
      have h1 := hK hx
      rwa [mem_preimage, Ψ.symm_apply_apply] at h1) (v ∘ Ψ) fun x hx =>
        ⟨(hvK (Ψ x) hx).1.comp x (Ψ.contMDiff x), (hvK (Ψ x) hx).2⟩
    refine ⟨V ∘ Ψ.symm, c, hc, fun g x => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [Function.comp_apply, hΨ', hVt]
      rfl
    · obtain ⟨h1, h2⟩ := hV (Ψ.symm x) fun g hg => hx g (by
        rwa [mem_preimage, hΨ, Ψ.apply_symm_apply] at hg)
      exact ⟨h1.comp x (Ψ.symm.contMDiff x), h2⟩
    · have h1 := hVv (Ψ.symm x) ⟨hx.1, fun h2 => hx.2 (by
        rwa [mem_preimage, Ψ.apply_symm_apply] at h2)⟩
      rwa [Function.comp_apply, Ψ.apply_symm_apply] at h1

/-- The extension property holds at the translates of a point. -/
theorem HasOuterExtension.smul [ContinuousConstSMul G M] (h : IsTwist e q) {s : M}
    (hs : HasOuterExtension I q s) (g : G) : HasOuterExtension I q (g • s) := by
  intro N hN
  obtain ⟨B, hB, hBN, hv⟩ := hs ((g • ·) ⁻¹' N)
    ((continuous_const_smul g).continuousAt.preimage_mem_nhds hN)
  refine ⟨(g⁻¹ • ·) ⁻¹' B, (continuous_const_smul g⁻¹).continuousAt.preimage_mem_nhds
    (by rwa [inv_smul_smul]), fun x hx => ?_, fun K hK v hvK => ?_⟩
  · have h1 := hBN hx
    rwa [mem_preimage, smul_inv_smul] at h1
  · obtain ⟨V, c, hc, hVt, hV, hVv⟩ := hv ((g • ·) ⁻¹' K) (fun x hx => by
      have h1 := hK hx
      rwa [mem_preimage, inv_smul_smul] at h1) (fun x => (q g)⁻¹ * v (g • x)) fun x hx =>
        ⟨(contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp x
          ((hvK (g • x) hx).1.comp x (h.contMDiff_smul g x)), by
          rw [norm_mul, norm_inv, h.norm_eq_one g, (hvK (g • x) hx).2, inv_one, one_mul]⟩
    refine ⟨V, c * (q g)⁻¹, by rw [norm_mul, hc, norm_inv, h.norm_eq_one g, inv_one, one_mul], hVt,
      fun x hx => hV x fun g' hg' => hx (g * g') (by rwa [mul_smul]), fun x hx => ?_⟩
    have h1 := hVt g (g⁻¹ • x)
    rw [smul_inv_smul, hVv _ ⟨hx.1, fun h2 => hx.2 (by rwa [mem_preimage, smul_inv_smul] at h2)⟩,
      smul_inv_smul] at h1
    rw [h1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (h.ne_zero g), one_mul]

/-- **The extension property holds at all points of a component or at none.** -/
theorem isClopen_hasOuterExtension [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M] [Finite G] (h : IsTwist e q) :
    IsClopen {a : M | HasOuterExtension I q a} := by
  have h1 : ∀ a, ∀ᶠ b in 𝓝 a, HasOuterExtension I q b ↔ HasOuterExtension I q a := fun a => by
    filter_upwards [eventually_exists_equivariant_apply_eq h a] with b ⟨Ψ, hΨ, hb⟩
    refine ⟨fun hb' => ?_, fun ha => hb ▸ ha.map Ψ hΨ⟩
    have h2 := hb'.map Ψ.symm (symm_smul_of_forall hΨ)
    rwa [← hb, Ψ.symm_apply_apply] at h2
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_),
    isOpen_iff_mem_nhds.2 fun a ha => ?_⟩
  · filter_upwards [h1 a] with b hb using fun h3 => ha (hb.1 h3)
  · filter_upwards [h1 a] with b hb using hb.2 ha

/-- **The extension property holds at all points or at none**, if the quotient by the group is
connected. -/
theorem HasOuterExtension.of_preconnectedSpace [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M] [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    [Finite G] (h : IsTwist e q) {s : M} (hs : HasOuterExtension I q s) (x : M) :
    HasOuterExtension I q x := by
  have : ContinuousConstSMul G M := ⟨fun g => (h.contMDiff_smul g).continuous⟩
  let π : M → MulAction.orbitRel.Quotient G M := Quotient.mk _
  have h3 : π ⁻¹' (π '' {a : M | HasOuterExtension I q a}) = {a : M | HasOuterExtension I q a} := by
    refine (subset_preimage_image π _).antisymm' fun b ⟨a, ha, hab⟩ => ?_
    obtain ⟨g, hg⟩ := Quotient.exact hab.symm
    exact hg ▸ ha.smul h g
  have h4 := (isQuotientMap_quotient_mk'.isClopen_preimage (s := π '' _)).1
    (h3 ▸ isClopen_hasOuterExtension h)
  have h5 : x ∈ π ⁻¹' (π '' {a : M | HasOuterExtension I q a}) := by
    rw [mem_preimage, h4.eq_univ ⟨π s, s, hs, rfl⟩]
    trivial
  exact h3.subset h5

end FurtherProofs.PropertyP
