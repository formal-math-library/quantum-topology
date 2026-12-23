import Canon.Lemmas.Bordism.Higher.EmbeddingImage

/-!
# Submanifolds inside a hyperplane

A subset of `E × ℝ` that has a local equation at a point and lies in the hyperplane `E × 0` near
it has, as a subset of `E`, a local equation with one component less, and the same tangent
vectors.  The last coordinate is found from one component of the equation by the inverse function
theorem, and the other components are read along it.

## Main results

* `HigherFusion.Ribbon.exists_isLocalEquation_hyperplane`.
-/

open Filter Topology Function Module
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A local equation of a set in `E × 0` gives one of the set in `E`. -/
theorem exists_isLocalEquation_hyperplane {M : Set (E × ℝ)} {x : E} {c : ℕ}
    {F : E × ℝ → Fin c → ℝ} (hF : IsLocalEquation M (x, 0) F) (hx : (x, (0 : ℝ)) ∈ M)
    (hM : ∀ z ∈ M, z.2 = 0) (htan : ∀ e, fderiv ℝ F (x, 0) e = 0 → e.2 = 0) :
    ∃ (c' : ℕ) (G : E → Fin c' → ℝ), c' + 1 = c ∧
      IsLocalEquation {u | (u, (0 : ℝ)) ∈ M} x G ∧
      ∀ u, fderiv ℝ G x u = 0 ↔ fderiv ℝ F (x, 0) (u, 0) = 0 := by
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := hF
  set D := fderiv ℝ F (x, 0) with hD
  set β : Fin c → ℝ := D (0, 1) with hβ
  have hβ0 : β ≠ 0 := fun h => one_ne_zero (htan (0, 1) h)
  obtain ⟨ℓ₀, hℓ₀⟩ := (LinearMap.toSpanSingleton ℝ (Fin c → ℝ) β).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun s t h => smul_left_injective ℝ hβ0 h)
  let ℓ : (Fin c → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ₀
  have hℓ : ∀ t : ℝ, ℓ (t • β) = t := fun t => LinearMap.congr_fun hℓ₀ t
  let P₀ : (Fin c → ℝ) →ₗ[ℝ] LinearMap.ker ℓ₀ :=
    LinearMap.codRestrict _ (LinearMap.id - (LinearMap.toSpanSingleton ℝ _ β).comp ℓ₀) fun z => by
      have := hℓ (ℓ₀ z)
      simp_all [ℓ]
  have hdim : finrank ℝ (LinearMap.ker ℓ₀) + 1 = c := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ℓ₀
    have hr : LinearMap.range ℓ₀ = ⊤ := LinearMap.range_eq_top.2 fun t => ⟨t • β, hℓ t⟩
    rw [hr, finrank_top, finrank_self, finrank_fin_fun] at h1
    omega
  let b : LinearMap.ker ℓ₀ ≃ₗ[ℝ] (Fin (finrank ℝ (LinearMap.ker ℓ₀)) → ℝ) :=
    (finBasis ℝ _).equivFun
  let π : (Fin c → ℝ) →L[ℝ] (Fin (finrank ℝ (LinearMap.ker ℓ₀)) → ℝ) :=
    LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ P₀)
  have hπ : ∀ z, π z = 0 ↔ z = ℓ z • β := fun z => by
    change b (P₀ z) = 0 ↔ _
    rw [b.map_eq_zero_iff, ← Subtype.coe_inj]
    exact sub_eq_zero
  have hπsurj : ∀ w, ∃ z, π z = w := fun w => by
    refine ⟨(b.symm w : Fin c → ℝ), ?_⟩
    have h0 : ℓ₀ (b.symm w : Fin c → ℝ) = 0 := LinearMap.mem_ker.1 (b.symm w).2
    have : P₀ (b.symm w : Fin c → ℝ) = b.symm w := Subtype.ext (by simp [P₀, h0])
    simp [π, this]
  have hπβ : π β = 0 := (hπ β).2 <| by
    have hℓβ : ℓ β = 1 := by simpa using hℓ 1
    rw [hℓβ, one_smul]
  -- the component along `β` determines the last coordinate
  let A : E →L[ℝ] ℝ := ℓ.comp (D.comp (ContinuousLinearMap.inl ℝ E ℝ))
  let q : E × ℝ → E × ℝ := fun z => (z.1, ℓ (F z) - A (z.1 - x))
  have hq : ContDiff ℝ ∞ q := contDiff_fst.prodMk
    ((ℓ.contDiff.comp hFs).sub (A.contDiff.comp (contDiff_fst.sub contDiff_const)))
  have hdq : ∀ e, fderiv ℝ q (x, 0) e = e := by
    intro e
    have h1 : HasFDerivAt q ((ContinuousLinearMap.fst ℝ E ℝ).prod
        (ℓ.comp D - A.comp (ContinuousLinearMap.fst ℝ E ℝ))) (x, 0) :=
      hasFDerivAt_fst.prodMk ((ℓ.hasFDerivAt.comp _
        (hFs.differentiable (by simp) _).hasFDerivAt).sub
        (A.hasFDerivAt.comp (x, (0 : ℝ)) (hasFDerivAt_fst.sub_const x)))
    have he : D e = D (e.1, 0) + e.2 • β := by
      rw [hβ, ← map_smul, ← map_add]
      exact congrArg D (Prod.ext (by simp) (by simp))
    rw [h1.fderiv]
    refine Prod.ext rfl ?_
    show ℓ (D e) - ℓ (D (e.1, 0)) = e.2
    rw [he, map_add, hℓ]
    ring
  obtain ⟨τ, hτ, hτq, hqτ⟩ := exists_smooth_localInverse hq hdq
  have hF0 : F (x, 0) = 0 := ((Set.ext_iff.1 hMU _).1 ⟨hx, hxU⟩).1
  let σ : E → E × ℝ := fun u => τ (u, -A (u - x))
  have hσ : ContDiff ℝ ∞ σ := hτ.comp
    (contDiff_id.prodMk (A.contDiff.comp (contDiff_id.sub contDiff_const)).neg)
  have hzero : ∀ z : E × ℝ, ℓ (F z) = 0 → q z = (z.1, -A (z.1 - x)) := fun z hz => by
    simp [q, hz]
  let G : E → Fin (finrank ℝ (LinearMap.ker ℓ₀)) → ℝ := fun u => π (F (u, (σ u).2))
  have hG : ContDiff ℝ ∞ G :=
    π.contDiff.comp (hFs.comp (contDiff_id.prodMk (contDiff_snd.comp hσ)))
  have hσx : σ x = (x, 0) := by
    have h := hτq.self_of_nhds
    rw [hzero _ (by simp [hF0])] at h
    exact h
  have hdG : HasFDerivAt G (π.comp (D.comp ((ContinuousLinearMap.id ℝ E).prod
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (fderiv ℝ σ x))))) x := by
    have h2 : HasFDerivAt (fun u => (u, (σ u).2)) ((ContinuousLinearMap.id ℝ E).prod
        ((ContinuousLinearMap.snd ℝ E ℝ).comp (fderiv ℝ σ x))) x :=
      (hasFDerivAt_id x).prodMk
        (hasFDerivAt_snd.comp x (hσ.differentiable (by simp) x).hasFDerivAt)
    have h3 : HasFDerivAt F D (x, (σ x).2) := by
      rw [hσx]
      exact (hFs.differentiable (by simp) _).hasFDerivAt
    exact π.hasFDerivAt.comp x (h3.comp x h2)
  have hdG' : ∀ u, fderiv ℝ G x u = π (D (u, 0)) := fun u => by
    rw [hdG.fderiv]
    show π (D (u, (fderiv ℝ σ x u).2)) = _
    rw [show ((u, (fderiv ℝ σ x u).2) : E × ℝ) = (u, 0) + (fderiv ℝ σ x u).2 • (0, 1) from
        Prod.ext (by simp) (by simp), map_add, map_smul, map_add, ← hβ, map_smul,
      hπβ, smul_zero, add_zero]
  refine ⟨_, G, hdim, ⟨hG, fun w => ?_, ?_⟩, fun u => ?_⟩
  · obtain ⟨z, rfl⟩ := hπsurj w
    obtain ⟨e, rfl⟩ := hsurj z
    refine ⟨e.1, ?_⟩
    rw [hdG']
    have : D e = D (e.1, 0) + e.2 • β := by
      rw [hβ, ← map_smul, ← map_add]
      exact congrArg D (Prod.ext (by simp) (by simp))
    rw [this, map_add, map_smul, hπβ, smul_zero,
      add_zero]
  · -- near `x` the zeros of the new equation are the points of the set
    have hx0 : Tendsto (fun u : E => (u, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto x
    have hσ0 : Tendsto (fun u : E => (u, (σ u).2)) (𝓝 x) (𝓝 (x, 0)) := by
      have := (continuous_id.prodMk (continuous_snd.comp hσ.continuous)).tendsto x
      simpa [hσx] using this
    have hqd : Tendsto (fun u : E => (u, -A (u - x))) (𝓝 x) (𝓝 (q (x, 0))) := by
      rw [hzero _ (by simp [hF0])]
      exact (continuous_id.prodMk (A.continuous.comp
        (continuous_id.sub continuous_const)).neg).tendsto x
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 <|
      (hx0.eventually (hU.mem_nhds hxU)).and <| (hσ0.eventually (hU.mem_nhds hxU)).and <|
        (hx0.eventually hτq).and (hqd.eventually hqτ)
    refine ⟨V, hVo, hxV, ?_⟩
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, and_congr_left_iff]
    intro huV
    obtain ⟨hu0, huσ, hτ0, hqσ⟩ := hV u huV
    have hfst : (σ u).1 = u := congrArg Prod.fst hqσ
    constructor
    · intro hu
      have hFu : F (u, 0) = 0 := ((Set.ext_iff.1 hMU _).1 ⟨hu, hu0⟩).1
      have : σ u = (u, 0) := by
        rw [hzero _ (by simp [hFu])] at hτ0
        exact hτ0
      simp [G, this, hFu]
    · intro hGu
      have hl : ℓ (F (σ u)) = 0 := by
        have h := congrArg Prod.snd hqσ
        change ℓ (F (σ u)) - A ((σ u).1 - x) = -A (u - x) at h
        rw [hfst] at h
        linarith
      have hz : F (σ u) = 0 := by
        have h : π (F (σ u)) = 0 := by
          rw [show σ u = (u, (σ u).2) from Prod.ext hfst rfl]
          exact hGu
        rw [(hπ _).1 h, hl, zero_smul]
      have hm : σ u ∈ M := by
        refine ((Set.ext_iff.1 hMU _).2 ⟨hz, ?_⟩).1
        rwa [show σ u = (u, (σ u).2) from Prod.ext hfst rfl]
      rwa [show σ u = (u, 0) from Prod.ext hfst (hM _ hm)] at hm
  · rw [hdG', hπ]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have h2 : D ((u, 0) - ℓ (D (u, 0)) • (0, 1)) = 0 := by
      rw [map_sub, map_smul, ← hβ, ← h, sub_self]
    have h3 := htan _ h2
    simp at h3
    rw [h, h3, zero_smul]

end HigherFusion.Ribbon
