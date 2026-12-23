/-
A path of framings is followed at a speed which depends on the point.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFanSide
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalShear

/-!
# Paths of framings which are constant on a closed set

A path of framings without zeros on one side of a surface is followed at a speed which depends on
the point: it stays where it is on a closed set, and runs to its end far from this set.  Between
them a shear along the surface keeps a given transverse direction away from the first vectors of the
framings.

## Main results

* `FurtherProofs.KuperbergFramed.exists_sheared_path`: any speed and any shear give such a path.
* `FurtherProofs.KuperbergFramed.exists_path_along`: the path which is constant on a closed set.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

section Time

/-- The place in a path which is followed while the time runs from one to two. -/
def pathTime (s : ℝ) : unitInterval := projIcc 0 1 zero_le_one (s - 1)

/-- The amount of a shear which grows before that and disappears after it. -/
def pathShear (s : ℝ) : ℝ := max 0 (min 1 (min s (3 - s)))

/-- The place in the path is continuous. -/
theorem continuous_pathTime : Continuous pathTime :=
  continuous_projIcc.comp (continuous_id.sub continuous_const)

/-- The amount of the shear is continuous. -/
theorem continuous_pathShear : Continuous pathShear := by
  unfold pathShear
  fun_prop

/-- Until one the path stays at its start. -/
theorem pathTime_of_le {s : ℝ} (hs : s ≤ 1) : pathTime s = 0 :=
  projIcc_of_le_left _ (by linarith)

/-- From two on the path stays at its end. -/
theorem pathTime_of_ge {s : ℝ} (hs : 2 ≤ s) : pathTime s = 1 :=
  projIcc_of_right_le _ (by linarith)

/-- The amount of the shear is between zero and one. -/
theorem pathShear_mem (s : ℝ) : pathShear s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The shear is complete while the path is followed. -/
theorem pathShear_eq_one {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : pathShear s = 1 := by
  rw [pathShear, min_eq_left (le_min h1 (by linarith)), max_eq_right zero_le_one]

/-- There is no shear at the start. -/
theorem pathShear_zero : pathShear 0 = 0 := by norm_num [pathShear]

/-- There is no shear at the end. -/
theorem pathShear_three : pathShear 3 = 0 := by norm_num [pathShear]

end Time

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p : M}

/-- The differential of a function in the coordinates of another frame. -/
theorem inner_gradVec_of_comp {A : VecThree → VecThree} (hG : ∀ v, G p v = F p (A v))
    (v : VecThree) : inner ℝ (gradVec G h p) v = inner ℝ (gradVec F h p) (A v) := by
  have h1 (K : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (u : VecThree) :
      inner ℝ (gradVec K h p) u = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p (K p u) := by
    rw [mfderiv_eq_sum_frameGradient K, LinearEquiv.symm_apply_apply]
    simp [PiLp.inner_apply, gradVec_apply]
  rw [h1, h1, hG]

/-- The derivative of a function along a tangent vector does not depend on the frame. -/
theorem inner_gradVec_symm (w : TangentSpace (𝓡 3) p) :
    inner ℝ (gradVec G h p) ((G p).symm w) = inner ℝ (gradVec F h p) ((F p).symm w) := by
  refine (inner_gradVec_of_comp (fun v => ((F p).apply_symm_apply (G p v)).symm) _).trans ?_
  rw [LinearEquiv.apply_symm_apply]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {Y : (p : M) → TangentSpace (𝓡 3) p} {U : Set M}

section Speed

variable (hK : Continuous fun q : (unitInterval × M) × VecThree =>
    (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
  (hp : ∀ t, IsFraming o (K t) ∧ IsSidePinned h σ γ χ δ (K t))
  (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hU : IsOpen U)
  (hY : ContinuousOn (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 3) M)) U)
  (hYU : ∀ p ∈ U, 0 < inner ℝ (gradVec (K 0) h p) ((K 0 p).symm (Y p)))

include hK hp hh hU hY hYU

/-- **A path of framings may be followed at a speed which depends on the point**, with a shear along
the level surfaces of a function. -/
theorem exists_sheared_path (hδ : 0 < δ) (hγ : ∀ j, Continuous (γ j))
    (hZ : Disjoint U (sideZeros γ χ σ)) {z : M → ℝ} (hz : Continuous z) (hzU : tsupport z ⊆ U)
    {μ : unitInterval × M → unitInterval} (hμ : Continuous μ) {θ : unitInterval × M → ℝ}
    (hθ : Continuous θ) :
    ∃ (δ' : ℝ) (L : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p), 0 < δ' ∧
      (Continuous fun q : (unitInterval × M) × VecThree =>
        (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ t, IsFraming o (L t) ∧ IsSidePinned h σ γ χ δ' (L t)) ∧
      (∀ t p, z p * θ (t, p) = 0 → L t p = K (μ (t, p)) p) ∧
      ∀ t p, gradVec (L t) h p = gradVec (K (μ (t, p))) h p ∧
        (p ∈ U → (L t p).symm (Y p) = normalMix (gradVec (K (μ (t, p))) h p)
          ((K (μ (t, p)) p).symm (Y p)) (z p * θ (t, p))) := by
  let Q : unitInterval × M → unitInterval × M := fun q => (μ q, q.2)
  have hQ : Continuous Q := hμ.prodMk continuous_snd
  let n : unitInterval × M → VecThree := fun q => gradVec (K q.1) h q.2
  let x : unitInterval × M → VecThree := fun q => (K q.1 q.2).symm (Y q.2)
  have hD : ∀ q, q.2 ∈ U → inner ℝ (n q) (x q) ≠ 0 := fun q hq =>
    ((hYU _ hq).trans_eq (inner_gradVec_symm _)).ne'
  have hn : Continuous n := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => continuous_frameGradient_family hh hK i)
  have hx : ContinuousOn x (univ ×ˢ U) :=
    (continuous_symm_family (hp 0).1 hK).comp_continuousOn (f := fun q : unitInterval × M =>
      (q.1, (⟨q.2, Y q.2⟩ : TangentBundle (𝓡 3) M))) (continuousOn_fst.prodMk
        (hY.comp continuousOn_snd fun q hq => hq.2))
  let E : unitInterval × M → EndThree := fun q =>
    normalShear (n (Q q)) (x (Q q)) (z q.2 * θ q)
  have hdom : ∀ q : unitInterval × M, inner ℝ (n (Q q)) (x (Q q)) ≠ 0 ∨ z q.2 * θ q = 0 :=
    fun q => by
      by_cases hq : q.2 ∈ tsupport z
      · exact .inl (hD _ (hzU hq))
      · exact .inr (by rw [image_eq_zero_of_notMem_tsupport hq, zero_mul])
  have hE : Continuous E := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : q.2 ∈ tsupport z
    · exact continuousAt_normalShear (hn.comp hQ).continuousAt (ContinuousAt.comp (hx.continuousAt
        ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hzU hq⟩)) hQ.continuousAt)
          ((hz.comp continuous_snd).mul hθ).continuousAt (hD _ (hzU hq))
    · refine (continuousAt_const (y := (1 : EndThree))).congr ?_
      have h2 : ∀ᶠ q' in 𝓝 q, q'.2 ∉ tsupport z :=
        continuousAt_snd.eventually ((isClosed_tsupport z).isOpen_compl.eventually_mem hq)
      refine h2.mono fun q' hq' => ?_
      simp only [E, image_eq_zero_of_notMem_tsupport hq', zero_mul, normalShear_zero]
  let B : unitInterval → M → EndThree := fun t p =>
    frameRatio (K 0) (K (μ (t, p))) p * E (t, p)
  have hB : Continuous fun q : unitInterval × M => B q.1 q.2 :=
    ((continuous_frameRatio hK (hp 0).1).comp hQ).mul hE
  have hdet : ∀ t p, 0 < (B t p).det := fun t p => by
    have h2 : (B t p).det = (frameRatio (K 0) (K (μ (t, p))) p).det * (E (t, p)).det :=
      LinearMap.det_comp _ _
    rw [h2, det_normalShear (hdom _), mul_one]
    exact det_frameRatio_pos ((hp 0).1.2 p) ((hp _).1.2 p)
  let L : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul (K 0) (B t)
  have hL : ∀ t p v, L t p v = K (μ (t, p)) p (E (t, p) v) := fun t p v => by
    refine (frameMul_apply _ _ (bijective_of_det_pos (hdet t p)) v).trans ?_
    exact (K 0 p).apply_symm_apply _
  have hL1 : ∀ t p, z p * θ (t, p) = 0 → L t p = K (μ (t, p)) p :=
    fun t p h2 => LinearEquiv.ext fun v => by
      rw [hL]
      simp only [E, h2, normalShear_zero]
      rfl
  have hgrad : ∀ t p, gradVec (L t) h p = gradVec (K (μ (t, p))) h p := fun t p =>
    ext_inner_right ℝ fun v =>
      (inner_gradVec_of_comp (hL t p) v).trans (inner_normalShear (hdom (t, p)) v)
  have hsymm : ∀ t p, p ∈ U → (L t p).symm (Y p) = normalMix (gradVec (K (μ (t, p))) h p)
      ((K (μ (t, p)) p).symm (Y p)) (z p * θ (t, p)) := fun t p hpU => by
    rw [LinearEquiv.symm_apply_eq, hL, normalShear_normalMix (hD _ hpU),
      LinearEquiv.apply_symm_apply]
  obtain ⟨δ₁, hδ₁, hγz⟩ := exists_pos_forall_mem_of_sideZeros (γ := γ) (χ := χ) (σ := σ)
    (isClosed_tsupport z).isOpen_compl (fun p hp hpz => hZ.notMem_of_mem_left (hzU hpz) hp) hγ
  have hLz : ∀ t p, p ∉ tsupport z → L t p = K (μ (t, p)) p := fun t p h2 =>
    hL1 t p (by rw [image_eq_zero_of_notMem_tsupport h2, zero_mul])
  have hLχ : ∀ t, ∀ v ∈ startBall σ, L t (χ v) = K (μ (t, χ v)) (χ v) := fun t v hv =>
    hLz t _ fun hpz => hZ.notMem_of_mem_left (hzU hpz) (.inr (mem_image_of_mem _ hv))
  refine ⟨min δ δ₁, L, lt_min hδ hδ₁, continuous_frameMul_family (hp 0).1 hB hdet,
    fun t => ⟨isFraming_frameMul (hp 0).1 (hB.comp (Continuous.prodMk_right t)) (hdet t), ?_⟩,
    hL1, fun t p => ⟨hgrad t p, hsymm t p⟩⟩
  have hg : ∀ p, frameGradient (L t) h p = frameGradient (K (μ (t, p))) h p := fun p =>
    WithLp.toLp_injective 2 (hgrad t p)
  have hv : ∀ j τ, |τ| < δ₁ → frameVelocity (L t) (γ j) τ =
      frameVelocity (K (μ (t, γ j (Circle.exp τ)))) (γ j) τ := fun j τ hτ =>
    frameVelocity_congr EventuallyEq.rfl (hLz t _ (hγz j τ hτ))
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hLχ t v hv ▸ (hp _).2.model v hv,
    fun v hv => hLχ t v hv ▸ (hp _).2.vertical v hv, fun p hp0 hzero hpos => ?_⟩
  · rw [IsCombingZero, hg]
    exact (hp _).2.zero j
  · have hτ' : |τ| < δ₁ := (abs_of_pos hτ.1).trans_lt (hτ.2.trans_le (min_le_right _ _))
    rw [hv j τ hτ', hv j (-τ) ((abs_neg τ).trans_lt hτ')]
    exact ⟨((hp _).2.leaves j τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩).1,
      ((hp _).2.leaves j τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩).2⟩
  · rw [IsCombingZero, hg] at hzero
    rw [hg] at hpos
    exact (hp _).2.mem p hp0 hzero hpos

/-- **Near a compact part of the surface** the transverse direction stays away from the first vector
during the whole time. -/
theorem exists_isOpen_forall_mul_normalMix_lt (hσ : σ = 1 ∨ σ = -1)
    (hZ : Disjoint U (sideZeros γ χ σ)) {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (hC0 : ∀ p ∈ C, h p = 0) (h0 : ∀ p ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a • (K 0 p).symm (Y p) + b • gradVec (K 0) h p ≠ σ • EuclideanSpace.single 0 1)
    (h1 : ∀ p ∈ C, ∃ c : ℝ, (K 1 p).symm (Y p) = c • gradVec (K 1) h p) :
    ∃ V, IsOpen V ∧ C ⊆ V ∧ ∀ s ∈ Icc (0 : ℝ) 3, ∀ p ∈ V,
      σ * normalMix (gradVec (K (pathTime s)) h p) ((K (pathTime s) p).symm (Y p))
          (pathShear s) 0 <
        ‖normalMix (gradVec (K (pathTime s)) h p) ((K (pathTime s) p).symm (Y p))
          (pathShear s)‖ := by
  have he : ‖σ • (EuclideanSpace.single 0 1 : VecThree)‖ = 1 := by
    rcases hσ with rfl | rfl <;> simp
  have hev (v : VecThree) : σ * v 0 = inner ℝ (σ • EuclideanSpace.single 0 1) v := by
    simp [inner_smul_left, EuclideanSpace.inner_single_left]
  simp only [hev]
  let Q : ℝ × M → unitInterval × M := fun q => (pathTime q.1, q.2)
  have hQ : Continuous Q := (continuous_pathTime.comp continuous_fst).prodMk continuous_snd
  let n : unitInterval × M → VecThree := fun q => gradVec (K q.1) h q.2
  let x : unitInterval × M → VecThree := fun q => (K q.1 q.2).symm (Y q.2)
  have hD : ∀ q, q.2 ∈ U → 0 < inner ℝ (n q) (x q) := fun q hq =>
    (hYU _ hq).trans_eq (inner_gradVec_symm _)
  have hn : Continuous n := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => continuous_frameGradient_family hh hK i)
  have hx : ContinuousOn x (univ ×ˢ U) :=
    (continuous_symm_family (hp 0).1 hK).comp_continuousOn (f := fun q : unitInterval × M =>
      (q.1, (⟨q.2, Y q.2⟩ : TangentBundle (𝓡 3) M))) (continuousOn_fst.prodMk
        (hY.comp continuousOn_snd fun q hq => hq.2))
  have hUo : IsOpen (univ ×ˢ U : Set (ℝ × M)) := isOpen_univ.prod hU
  have hy : ContinuousOn (fun q : ℝ × M => normalMix (n (Q q)) (x (Q q)) (pathShear q.1))
      (univ ×ˢ U) := fun q hq => (continuousAt_normalMix (hn.comp hQ).continuousAt
    (ContinuousAt.comp (hx.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hq.2⟩))
      hQ.continuousAt) (continuous_pathShear.comp continuous_fst).continuousAt
        (hD _ hq.2).ne').continuousWithinAt
  have hO := hy.isOpen_inter_preimage hUo
    (t := {v | inner ℝ (σ • EuclideanSpace.single 0 1) v < ‖v‖})
    (isOpen_lt (continuous_const.inner continuous_id) continuous_norm)
  have hs : ∀ q ∈ Icc (0 : ℝ) 3 ×ˢ C, inner ℝ (σ • EuclideanSpace.single 0 1)
      (normalMix (n (Q q)) (x (Q q)) (pathShear q.1)) <
        ‖normalMix (n (Q q)) (x (Q q)) (pathShear q.1)‖ := by
    rintro ⟨s, p⟩ ⟨-, hpC⟩
    have hpU : p ∈ U := hCU hpC
    rcases lt_or_ge s 1 with h2 | h2
    · rw [show Q (s, p) = (0, p) from Prod.ext (pathTime_of_le h2.le) rfl]
      exact inner_normalMix_lt_norm he (hD _ hpU) (pathShear_mem s) (h0 p hpC)
    · have h3 : pathShear s = 1 ∨ ∃ c : ℝ, x (Q (s, p)) = c • n (Q (s, p)) := by
        rcases le_total s 2 with h4 | h4
        · exact .inl (pathShear_eq_one h2 h4)
        · refine .inr ?_
          rw [show Q (s, p) = (1, p) from Prod.ext (pathTime_of_ge h4) rfl]
          exact h1 p hpC
      have h4 : 0 < inner ℝ (n (Q (s, p))) (x (Q (s, p))) * (‖n (Q (s, p))‖ ^ 2)⁻¹ :=
        mul_pos (hD _ hpU) (inv_pos.2 (lt_of_le_of_ne (sq_nonneg _)
          (norm_sq_ne_zero_of_inner (hD (Q (s, p)) hpU).ne').symm))
      rw [normalMix_eq_smul (hD (Q (s, p)) hpU).ne' h3]
      generalize inner ℝ (n (Q (s, p))) (x (Q (s, p))) * (‖n (Q (s, p))‖ ^ 2)⁻¹ = r at h4 ⊢
      refine inner_lt_norm_of_ne he fun c hc h5 => ?_
      have h6 : n (Q (s, p)) = (r⁻¹ * c) • σ • EuclideanSpace.single 0 1 := by
        rw [mul_smul, ← h5, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]
      have h7 : 0 < r⁻¹ * c := lt_of_le_of_ne (mul_nonneg (inv_nonneg.2 h4.le) hc) fun h7 => by
        rw [← h7, zero_smul] at h6
        exact (hD (Q (s, p)) hpU).ne' (by rw [h6, inner_zero_left])
      have h8 : ∀ i, frameGradient (K (pathTime s)) h p i =
          ((r⁻¹ * c) • σ • (EuclideanSpace.single 0 1 : VecThree)) i := fun i =>
        congrArg (fun v => v i) h6
      generalize r⁻¹ * c = b at h7 h8
      refine hZ.notMem_of_mem_left hpU ((hp (pathTime s)).2.mem p (hC0 p hpC) ⟨?_, ?_⟩ ?_) <;>
        rw [h8]
      · simp
      · simp
      · rcases hσ with rfl | rfl <;> simpa using h7
  obtain ⟨u, v, -, hv, hu, hCv, huv⟩ := generalized_tube_lemma isCompact_Icc hC hO
    fun q hq => ⟨⟨mem_univ _, hCU hq.2⟩, hs q hq⟩
  exact ⟨v, hv, hCv, fun s hs p hp => (huv ⟨hu hs, hp⟩ : (s, p) ∈ _).2⟩

end Speed

/-- **A path of framings without zeros on one side of a surface is made constant on a closed set**,
so that a transverse direction which is away from the first vector at the start, and normal to the
surface at the end, has both properties at the new end. -/
theorem exists_path_along [T2Space M] [CompactSpace M]
    (hK : Continuous fun q : (unitInterval × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) (hδ : 0 < δ)
    (hp : ∀ t, IsFraming o (K t) ∧ IsSidePinned h σ γ χ δ (K t))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hσ : σ = 1 ∨ σ = -1) (hγ : ∀ j, Continuous (γ j))
    {C : Set M} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hC0 : ∀ p ∈ C, h p = 0) (hZ : Disjoint U (sideZeros γ χ σ))
    (hY : ContinuousOn (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 3) M)) U)
    (hYh : ∀ p ∈ U, h p = 0 → 0 < inner ℝ ((K 0 p).symm (Y p)) (gradVec (K 0) h p))
    (h0 : ∀ p ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a • (K 0 p).symm (Y p) + b • gradVec (K 0) h p ≠ σ • EuclideanSpace.single 0 1)
    (h1 : ∀ p ∈ U, h p = 0 → ∃ c : ℝ, (K 1 p).symm (Y p) = c • gradVec (K 1) h p) :
    ∃ V, IsOpen V ∧ C ⊆ V ∧ V ⊆ U ∧ ∀ N : Set M, IsClosed N → N ∩ {p | 0 ≤ σ * h p} ⊆ V →
      (∀ p ∈ V, h p = 0 → p ∉ N → ∃ c : ℝ, (K 0 p).symm (Y p) = c • gradVec (K 0) h p) →
      ∃ (δ' : ℝ) (L : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p), 0 < δ' ∧
        (Continuous fun q : (unitInterval × M) × VecThree =>
          (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) ∧ L 0 = K 0 ∧
        (∀ t, IsFraming o (L t) ∧ IsSidePinned h σ γ χ δ' (L t)) ∧
        (∀ t, ∀ p ∈ N, L t p = K 0 p) ∧ (∀ p, 0 ≤ σ * h p → p ∉ V → L 1 p = K 1 p) ∧
        ∀ p ∈ V, 0 ≤ σ * h p → p ∉ N →
          σ * ((L 1 p).symm (Y p)) 0 < ‖(L 1 p).symm (Y p)‖ ∧
            (h p = 0 → ∃ c : ℝ, (L 1 p).symm (Y p) = c • gradVec (L 1) h p) := by
  let D : M → ℝ := fun p => inner ℝ (gradVec (K 0) h p) ((K 0 p).symm (Y p))
  have hDc : ContinuousOn D U := (continuous_gradVec (hp 0).1 hh).continuousOn.inner
    ((hp 0).1.continuous_symm.comp_continuousOn hY)
  have hU' : IsOpen (U ∩ D ⁻¹' Ioi 0) := hDc.isOpen_inter_preimage hU isOpen_Ioi
  have hCU' : C ⊆ U ∩ D ⁻¹' Ioi 0 := fun p hp =>
    ⟨hCU hp, (hYh p (hCU hp) (hC0 p hp)).trans_eq (real_inner_comm _ _)⟩
  have hY' := hY.mono (inter_subset_left (t := D ⁻¹' Ioi 0))
  have hZ' := hZ.mono_left (inter_subset_left (t := D ⁻¹' Ioi 0))
  obtain ⟨v, hv, hCv, hs⟩ := exists_isOpen_forall_mul_normalMix_lt hK hp hh hU' hY'
    (fun p hp => hp.2) hσ hZ' hC hCU' hC0 h0 fun p hp => h1 p (hCU hp) (hC0 p hp)
  obtain ⟨W, hW, hCW, hWU, -⟩ := exists_open_between_and_isCompact_closure hC hU' hCU'
  obtain ⟨z, hzU, hz1, -⟩ := exists_tsupport_one_of_isOpen_isClosed hU'
    isClosed_closure.isCompact isClosed_closure hWU
  refine ⟨W ∩ v, hW.inter hv, subset_inter hCW hCv, fun p hp => (hWU (subset_closure hp.1)).1,
    fun N hN hNV hNn => ?_⟩
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hN
    ((isClosed_le continuous_const (continuous_const.mul hh.continuous)).sdiff (hW.inter hv))
      (disjoint_left.2 fun p hp hp' => hp'.2 (hNV ⟨hp, hp'.1⟩))
  have hsc : Continuous fun q : unitInterval × M => (q.1 : ℝ) * (3 * f q.2) := by fun_prop
  obtain ⟨δ', L, hδ', hL, hLp, hL1, hLY⟩ := exists_sheared_path hK hp hh hU' hY'
    (fun p hp => hp.2) hδ hγ hZ' z.continuous hzU (continuous_pathTime.comp hsc)
      (continuous_pathShear.comp hsc)
  have hL0 : ∀ (t : unitInterval) p, (t : ℝ) * (3 * f p) = 0 → L t p = K 0 p := fun t p h2 => by
    refine (hL1 t p ?_).trans ?_
    · simp only [Function.comp_apply, h2, pathShear_zero, mul_zero]
    · simp only [Function.comp_apply, h2, pathTime_of_le zero_le_one]
  refine ⟨δ', L, hδ', hL, funext fun p => hL0 0 p (zero_mul _), hLp, fun t p hpN => hL0 t p ?_,
    fun p hpσ hpV => ?_, fun p hpV hpσ hpN => ?_⟩
  · rw [hf0 hpN, Pi.zero_apply, mul_zero, mul_zero]
  · have h2 : ((1 : unitInterval) : ℝ) * (3 * f p) = 3 := by
      rw [hf1 ⟨hpσ, hpV⟩]
      norm_num
    refine (hL1 1 p ?_).trans ?_
    · simp only [Function.comp_apply, h2, pathShear_three, mul_zero]
    · simp only [Function.comp_apply, h2, pathTime_of_ge (by norm_num : (2 : ℝ) ≤ 3)]
  · have hpU := hWU (subset_closure hpV.1)
    obtain ⟨h2, h3⟩ := hLY 1 p
    have h4 := h3 hpU
    simp only [hz1 (subset_closure hpV.1), Pi.one_apply, one_mul, Function.comp_apply, Icc.coe_one]
      at h2 h4
    have h5 : 3 * f p ∈ Icc (0 : ℝ) 3 := ⟨by linarith [(hf p).1], by linarith [(hf p).2]⟩
    rw [h4, h2]
    refine ⟨hs _ h5 p hpV.2, fun hp0 => ⟨_, normalMix_eq_smul
      ((show 0 < D p from hpU.2).trans_eq (inner_gradVec_symm _)).ne' ?_⟩⟩
    rcases le_total (3 * f p) 1 with h6 | h6
    · exact .inr (by rw [pathTime_of_le h6]; exact hNn p hpV hp0 hpN)
    · rcases le_total (3 * f p) 2 with h7 | h7
      · exact .inl (pathShear_eq_one h6 h7)
      · exact .inr (by rw [pathTime_of_ge h7]; exact h1 p hpU.1 hp0)

end FurtherProofs.KuperbergFramed

end
