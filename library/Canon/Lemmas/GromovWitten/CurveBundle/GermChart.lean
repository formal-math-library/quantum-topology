/-
The orbifold chart of a finite group of germs, with its action.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Linearisation

/-!
# Charts of finite groups of germs, with their action

The chart of `exists_orbifoldChart_of_germs` with the action of its group: in the linearising
coordinate it is the action of the germs.

## Main results

* `StableMappingClass.Moduli.exists_germChart`.
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ}

variable {X : Type*} [TopologicalSpace X]

/-- **The chart of a finite group of germs**: if their orbits are the fibres of a continuous map
`q` to a Hausdorff space which takes neighbourhoods of `0` to neighbourhoods, then `q` read in a
linearising coordinate is an orbifold chart, with the same stabilisers. -/
theorem exists_germChart [T2Space X] {G : Type} [Group G] [Finite G]
    {α : G → (Fin d → ℂ) → Fin d → ℂ} {U : Set (Fin d → ℂ)} (hU : IsOpen U) (h0U : 0 ∈ U)
    (h0 : ∀ γ, α γ 0 = 0) (hd : ∀ γ, DifferentiableOn ℂ (α γ) U) (h1 : ∀ v ∈ U, α 1 v = v)
    (hmul : ∀ γ δ, ∀ᶠ v in 𝓝 0, α (γ * δ) v = α γ (α δ v))
    {q : (Fin d → ℂ) → X} (hq : ContinuousOn q U)
    (hfib : ∀ v ∈ U, ∀ w ∈ U, q v = q w ↔ ∃ γ, α γ v = w)
    (hnhds : ∀ V ∈ 𝓝 (0 : Fin d → ℂ), q '' V ∈ 𝓝 (q 0)) :
    ∃ (c : OrbifoldChart d X) (e : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)),
      c.source ⊆ e.target ∧ e.symm '' c.source ⊆ U ∧ e 0 = 0 ∧ (0 : Fin d → ℂ) ∈ e.source ∧
        c.toFun = q ∘ e.symm ∧ DifferentiableOn ℂ e.symm c.source ∧
        (∃ N, IsOpen N ∧ (0 : Fin d → ℂ) ∈ N ∧ DifferentiableOn ℂ e N ∧
          e.symm '' c.source ⊆ N) ∧
        ∃ ι : c.G ≃* G, ∀ γ, ∀ v ∈ c.source, e.symm (c.act γ v) = α (ι γ) (e.symm v) := by
  obtain ⟨L, N, e, hN, h0N, hNs, he0, heq, hed, hsd⟩ := exists_linearisation hU h0U h0 hd h1 hmul
  have he0s : (0 : Fin d → ℂ) ∈ e.source := (hNs h0N).2
  have hsymm0 : e.symm 0 = 0 := by
    have := e.left_inv he0s
    rwa [he0] at this
  -- a range on which the germs stay inside `U`
  have hM : ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), v ∈ N ∧ ∀ γ, α γ v ∈ U := by
    refine (hN.eventually_mem h0N).and (eventually_all.2 fun γ => ?_)
    have hc := (((hd γ).differentiableAt (hU.mem_nhds h0U))).continuousAt.tendsto
    rw [h0] at hc
    exact hc.eventually (hU.eventually_mem h0U)
  have h0t : (0 : Fin d → ℂ) ∈ e.target := by simpa [he0] using e.map_source he0s
  have hM' : ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), v ∈ e.target ∧ e.symm v ∈ N ∧ ∀ γ, α γ (e.symm v) ∈ U :=
    (e.open_target.eventually_mem h0t).and
      ((e.tendsto_symm he0s |>.mono_left (by rw [he0])).eventually hM)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hM'
  -- invariant convex neighbourhoods
  obtain ⟨B, hB⟩ : ∃ B : ℝ → Set (Fin d → ℂ), B = fun r => {v | ∀ γ, L γ v ∈ ball 0 r} :=
    ⟨_, rfl⟩
  have hBopen : ∀ r, IsOpen (B r) := fun r => by
    rw [hB]
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun γ => isOpen_ball.preimage (L γ).continuous
  have hBconv : ∀ r, Convex ℝ (B r) := fun r => by
    rw [hB]
    simp only [ofPred_forall]
    exact convex_iInter fun γ => (convex_ball 0 r).linear_preimage
      (((L γ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ).toLinearMap)
  have hB0 : ∀ r > 0, (0 : Fin d → ℂ) ∈ B r := fun r hr => by simp [hB, hr]
  have hBinv : ∀ r γ, ∀ v ∈ B r, L γ v ∈ B r := fun r γ v hv => by
    simp only [hB, mem_ofPred_eq] at hv ⊢
    intro δ
    have := hv (δ * γ)
    rwa [map_mul] at this
  have hL1 : ∀ v, L 1 v = v := fun v => by
    rw [map_one]
    rfl
  have hBball : ∀ r, B r ⊆ ball 0 r := fun r v hv => by
    simp only [hB, mem_ofPred_eq] at hv
    have h := hv 1
    rwa [hL1] at h
  obtain ⟨q', hq'⟩ : ∃ q' : (Fin d → ℂ) → X, q' = q ∘ e.symm := ⟨_, rfl⟩
  have hq'c : ContinuousOn q' (ball 0 ρ) := hq' ▸ hq.comp
    (e.continuousOn_symm.mono fun v hv => (hball v hv).1)
    fun v hv => (hNs (hball v hv).2.1).1
  -- the fibres in the linear coordinate
  have hfib' : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      q' v = q' w ↔ ∃ γ, L γ v = w := by
    intro v hv w hw
    obtain ⟨hvt, hvN, hvU⟩ := hball v hv
    obtain ⟨hwt, hwN, -⟩ := hball w hw
    simp only [hq', Function.comp_apply]
    rw [hfib _ (hNs hvN).1 _ (hNs hwN).1]
    refine exists_congr fun γ => ⟨fun h => ?_, fun h => ?_⟩
    · have := (heq γ _ hvN).2
      rw [h, e.right_inv hvt, e.right_inv hwt] at this
      exact this.symm
    · refine e.injOn (heq γ _ hvN).1 (hNs hwN).2 ?_
      rw [(heq γ _ hvN).2, e.right_inv hvt, e.right_inv hwt, h]
  -- openness from properness on a compact invariant neighbourhood
  obtain ⟨V', hV'⟩ : ∃ V', V' = {v | ∀ γ, L γ v ∈ closedBall (0 : Fin d → ℂ) (ρ / 2)} := ⟨_, rfl⟩
  have hV'ball : V' ⊆ ball 0 ρ := fun v hv => by
    simp only [hV', mem_ofPred_eq] at hv
    exact closedBall_subset_ball (half_lt_self hρ) (hL1 v ▸ hv 1)
  have hV'c : IsCompact V' := by
    refine (isCompact_closedBall (0 : Fin d → ℂ) (ρ / 2)).of_isClosed_subset ?_ fun v hv => by
      simp only [hV', mem_ofPred_eq] at hv
      exact hL1 v ▸ hv 1
    rw [hV', ofPred_forall]
    exact isClosed_iInter fun γ => isClosed_closedBall.preimage (L γ).continuous
  have hsub : B (ρ / 2) ⊆ V' := fun v hv => by
    simp only [hB, hV', mem_ofPred_eq] at hv ⊢
    exact fun γ => ball_subset_closedBall (hv γ)
  have himg : q' '' B (ρ / 2) ∈ 𝓝 (q' 0) := by
    rw [show q' 0 = q 0 by simp [hq', hsymm0]]
    refine mem_of_superset (hnhds (e.source ∩ e ⁻¹' B (ρ / 2)) ?_) ?_
    · exact (e.isOpen_inter_preimage (hBopen _)).mem_nhds
        ⟨he0s, by rw [mem_preimage, he0]; exact hB0 _ (half_pos hρ)⟩
    · rintro _ ⟨v, ⟨hvs, hvB⟩, rfl⟩
      exact ⟨e v, hvB, by simp [hq', e.left_inv hvs]⟩
  obtain ⟨O, hO, hOo, h0O⟩ := mem_nhds_iff.1 himg
  have hpre : ball (0 : Fin d → ℂ) (ρ / 2) ∩ q' ⁻¹' O ∈ 𝓝 0 :=
    inter_mem (ball_mem_nhds 0 (half_pos hρ))
      ((hq'c.continuousAt (ball_mem_nhds 0 hρ)).preimage_mem_nhds (hOo.mem_nhds h0O))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hpre
  have hrρ : B r ⊆ ball 0 ρ := ((hBball r).trans hrsub).trans fun v hv =>
    ball_subset_ball (by linarith) hv.1
  refine ⟨{
    G := G
    act := L
    source := B r
    isOpen_source := hBopen r
    convex_source := hBconv r
    zero_mem := hB0 r hr
    act_mem := hBinv r
    toFun := q'
    continuousOn := hq'c.mono hrρ
    isOpen_image := ?_
    eq_iff := fun v hv w hw => hfib' v (hrρ hv) w (hrρ hw) }, e,
    fun v hv => (hball v (hrρ hv)).1, ?_, he0, he0s, hq',
    hsd.mono fun v hv => ⟨e.symm v, (hball v (hrρ hv)).2.1, e.right_inv (hball v (hrρ hv)).1⟩,
    ⟨N, hN, h0N, hed, image_subset_iff.2 fun v hv => (hball v (hrρ hv)).2.1⟩,
    MulEquiv.refl G, fun γ v hv => ?_⟩
  · intro W hW hWo
    obtain ⟨W', hW'⟩ : ∃ W', W' = ⋃ γ : G, L γ '' W := ⟨_, rfl⟩
    have hW'o : IsOpen W' := hW' ▸ isOpen_iUnion fun γ => (L γ).toHomeomorph.isOpenMap _ hWo
    have hW'B : W' ⊆ B r := by
      rw [hW']
      exact iUnion_subset fun γ => image_subset_iff.2 fun v hv => hBinv r γ v (hW hv)
    have himage : q' '' W = q' '' W' := by
      refine Subset.antisymm (image_mono fun v hv => hW' ▸ mem_iUnion.2 ⟨1, v, hv, hL1 v⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [hW'] at hw
      obtain ⟨γ, v, hv, rfl⟩ := mem_iUnion.1 hw
      exact ⟨v, hv, (hfib' v (hrρ (hW hv)) _ (hrρ (hBinv r γ v (hW hv)))).2 ⟨γ, rfl⟩⟩
    have hcl : IsClosed (q' '' (V' \ W')) :=
      ((hV'c.diff hW'o).image_of_continuousOn (hq'c.mono (sdiff_subset.trans hV'ball))).isClosed
    have key : q' '' W' = O \ q' '' (V' \ W') := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨(hrsub (hBball r (hW'B hv))).2, ?_⟩
        rintro ⟨w, ⟨hwV, hwW⟩, hwv⟩
        obtain ⟨γ, hγ⟩ := (hfib' v (hrρ (hW'B hv)) w (hV'ball hwV)).1 hwv.symm
        rw [hW'] at hv hwW
        obtain ⟨δ, u, hu, rfl⟩ := mem_iUnion.1 hv
        exact hwW (mem_iUnion.2 ⟨γ * δ, u, hu, by rw [map_mul, ← hγ]; rfl⟩)
      · rintro ⟨hxO, hx⟩
        obtain ⟨v, hv, rfl⟩ := hO hxO
        exact ⟨v, by_contra fun h => hx ⟨v, ⟨hsub hv, h⟩, rfl⟩, rfl⟩
    rw [himage, key]
    exact hOo.sdiff hcl
  · rintro _ ⟨v, hv, rfl⟩
    exact (hNs (hball v (hrρ hv)).2.1).1
  · obtain ⟨hvt, hvN, -⟩ := hball v (hrρ hv)
    have h := heq γ _ hvN
    rw [e.right_inv hvt] at h
    change e.symm (L γ v) = α γ (e.symm v)
    rw [← h.2, e.left_inv h.1]

end StableMappingClass.Moduli
