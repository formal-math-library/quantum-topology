/-
Two gradient-like fields of one diagram turn alike beside a lower circle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideChange

/-!
# Two fields beside a lower circle

Let two gradient-like fields have one handlebody, one level and one lower circle.  A loop pushed
off the circle bounds a cap for either field, and a vector tangent to the level along it has the
same turns in lifts of the two fields on their caps.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.exists_sides`: equal turns.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function PoleDegree EulerVect ComplexConjugate
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow

open _root_.FloerAnalysis.SpinClass _root_.FloerAnalysis.SpinClass.LowerFlow
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}
  (F : LowerFlow w g) (F' : LowerFlow w' g) (i i' : Fin g) {R R' : ℝ}
  (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)

/-- A band about the circle is in a given open set. -/
theorem exists_band_subset {ε : ℝ} (hε0 : 0 < ε) (hR : F.IsRadius i R) (hC : IsCompact (F.circle i))
    (hne : (F.circle i).Nonempty) {V : Set M} (hV : IsOpen V) (hVc : F.circle i ⊆ V) :
    ∃ ε₁, 0 < ε₁ ∧ ε₁ ≤ ε ∧ ∀ δ θ, |δ| ≤ ε₁ → F.annulus i R (δ, θ) ∈ V := by
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) (2 * π), F.annulus i R (δ, θ) ∈ V :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ =>
      ((F.continuousAt_exit (equator_mem_crossing hR hC hne θ)).comp
        (continuousAt_cyl hR (p := (0, θ)) (by simp [hR.1.le]))).eventually (hV.mem_nhds
          (hVc (equator_exit_mem_circle hR (equator_mem_crossing hR hC hne θ))))
  obtain ⟨η, hη, hs⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min ε (η / 2), lt_min hε0 (by linarith), min_le_left _ _, fun δ θ hδ => ?_⟩
  obtain ⟨θ', hθ', e⟩ := (show Periodic (cylPoint R δ) (2 * π) from
    cylPoint_add_two_pi R δ).exists_mem_Ico₀ Real.two_pi_pos θ
  simp only [annulus, cyl, e]
  exact hs (by rw [Real.dist_eq, sub_zero]; linarith [hδ.trans (min_le_right _ _)]) θ'
    ⟨hθ'.1, hθ'.2.le⟩

/-- Carried vectors along a continuous loop are continuous. -/
theorem continuous_levelVector (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {X : Type*} [TopologicalSpace X] {z U : X → ℝ × ℂ} (hz : Continuous z) (hU : Continuous U)
    (hm : ∀ θ, axes (z θ) ∈ (F.e i).target ∧ F.point i (z θ) ∈ F.crossing) :
    Continuous fun θ => F.levelVector i L (z θ) (U θ) := by
  set D : Set (ℝ × ℂ) := {Y | axes Y ∈ (F.e i).target ∧ F.point i Y ∈ F.crossing}
  have hD : IsOpen D :=
    ((F.e i).isOpen_inter_preimage_symm F.isOpen_crossing).preimage axes.continuous
  have hsub : ∀ Y ∈ D, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun Y => F.exitMap i (axes Y)) Y :=
    fun Y hY => (F.contMDiffAt_exitMap i hY.1 hY.2).comp Y
      axes.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
  have htan : ContinuousOn (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) fun Y => F.exitMap i (axes Y))
      (Bundle.TotalSpace.proj ⁻¹' D) :=
    (ContMDiffOn.continuousOn_tangentMapWithin (s := D) (n := ∞)
      (fun Y hY => (hsub Y hY).contMDiffWithinAt) (by simp) hD.uniqueMDiffOn).congr fun a ha =>
        (tangentMapWithin_eq_tangentMap (hD.uniqueMDiffWithinAt ha)
          ((hsub _ ha).mdifferentiableAt (by simp))).symm
  have hvec : Continuous fun θ =>
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm (z θ, U θ) :
        TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp (hz.prodMk hU)
  exact (hLc.comp (htan.comp_continuous hvec fun θ => hm θ)).congr fun θ =>
    (F.levelVector_eq i L (hm θ).1 (hm θ).2 _).symm

/-- A carried vector is no multiple of a convex combination of the fields. -/
theorem levelVector_ne_smul (hb : F.below = F'.below) (hl : F.level = F'.level)
    (hLi : ∀ q, Injective (L q)) {Y U : ℝ × ℂ} (hY : axes Y ∈ (F.e i).target)
    (hc : F.point i Y ∈ F.crossing) (hU : ∀ r : ℝ, U ≠ r • saddleField Y) {a b r : ℝ} (ha : 0 ≤ a)
    (hb' : 0 ≤ b) (hab : a + b = 1) :
    F.levelVector i L Y U ≠ r • L (F.exitMap i (axes Y))
      (a • w (F.exitMap i (axes Y)) + b • w' (F.exitMap i (axes Y))) := fun e => by
  set P := F.exitMap i (axes Y)
  have h0 := F.mfderiv_exitMap_ne_zero i hY hc hU
  rw [← map_smul] at e
  have e' := hLi _ e
  have h1 := F.mfderiv_other_exitMap F' i hl hY hc U
  have hP : P ∈ F.level := F.exit_mem_level hc
  have hA := F.increasing_level F' hb hl hP
  have hB := F'.increasing P (F'.ne_zero_of_level (hl.le hP))
  have h1' : r * (a * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f P (w P)) +
      b * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f P (w' P))) = 0 := by
    rw [e', map_smul, map_add, map_smul, map_smul] at h1
    exact h1
  generalize (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f P (w P)) = α at h1' hA
  generalize (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f P (w' P)) = β at h1' hB
  rcases mul_eq_zero.1 h1' with h | h
  · exact h0 (by rw [e', h, zero_smul])
  · rcases ha.eq_or_lt with h0 | h0
    · rw [← h0] at h hab
      nlinarith
    · nlinarith [mul_pos h0 hA, mul_nonneg hb' hB.le]

/-- Small pushes of the equator stay on one side of the plane at the other saddle. -/
theorem exists_small_change (hl : F.level = F'.level) (hci : F.circle i = F'.circle i')
    (hC : IsCompact (F.circle i)) (hne : (F.circle i).Nonempty) (hR : F.IsRadius i R)
    (hR' : F'.IsRadius i' R') {ε : ℝ} (hε0 : 0 < ε)
    (hinj : ∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
      cylPoint R δ θ = cylPoint R δ' θ')
    {ε' : ℝ} (hε'0 : 0 < ε') (hε' : ε' ≤ R' / 2)
    (hcr' : ∀ δ θ, |δ| ≤ ε' → F'.cyl i' R' (δ, θ) ∈ F'.crossing)
    {T : ℝ} {ρ : ℤ} {μ : ℝ} (hmem₀ : ∀ θ, sideLoop R 0 θ ∈ F.changeDom F' i i' T ∧
      (F.change F' i i' T (sideLoop R 0 θ)).1 = 0 ∧
      ‖(F.change F' i i' T (sideLoop R 0 θ)).2‖ < R' ∧
      0 < (ρ : ℝ) * (conj (F.change F' i i' T (sideLoop R 0 θ)).2 *
        (fderiv ℝ (F.change F' i i' T) (sideLoop R 0 θ) (sideVel R θ)).2).im)
    (hk : Winds (fun θ => (F.change F' i i' T (sideLoop R 0 θ)).2) ρ)
    (hμ : 0 < μ * (fderiv ℝ (F.change F' i i' T) (sideLoop R 0 0) (1, 0)).1) :
    ∃ η, 0 < η ∧ η ≤ ε ∧ ∀ δ, δ ≠ 0 → |δ| ≤ η →
      Winds (fun θ => (F.change F' i i' T (sideLoop R δ θ)).2) ρ ∧
      ∀ θ, sideLoop R δ θ ∈ F.changeDom F' i i' T ∧
        |(F.change F' i i' T (sideLoop R δ θ)).1| ≤ ε' ∧
        ‖(F.change F' i i' T (sideLoop R δ θ)).2‖ ≤ R' ∧
        0 < μ * (F.change F' i i' T (sideLoop R δ θ)).1 * δ ∧
        0 < (ρ : ℝ) * (conj (F.change F' i i' T (sideLoop R δ θ)).2 *
          (fderiv ℝ (F.change F' i i' T) (sideLoop R δ θ) (sideVel R θ)).2).im := by
  obtain ⟨hDo, hΨd⟩ := F.change_spec F' i i' T
  have hpc := fun Y (hY : Y ∈ F.changeDom F' i i' T) => F.point_change F' i i' hl hY
  set Ψ := F.change F' i i' T
  have hΨ' : ContinuousOn (fderiv ℝ Ψ) (F.changeDom F' i i' T) :=
    hΨd.continuousOn_fderiv_of_isOpen hDo (by simp)
  clear_value Ψ
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      sideLoop R δ θ ∈ F.changeDom F' i i' T ∧
      |(Ψ (sideLoop R δ θ)).1| < ε' ∧ ‖(Ψ (sideLoop R δ θ)).2‖ < R' ∧
      0 < (ρ : ℝ) * (conj (Ψ (sideLoop R δ θ)).2 *
        (fderiv ℝ Ψ (sideLoop R δ θ) (sideVel R θ)).2).im := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    have hs : ContinuousAt (fun q : ℝ × ℝ => sideLoop R q.1 q.2) (0, θ) :=
      (continuous_sideLoop R).continuousAt
    have hz : ContinuousAt (fun q : ℝ × ℝ => Ψ (sideLoop R q.1 q.2)) (0, θ) :=
      ContinuousAt.comp (g := Ψ) (f := fun q : ℝ × ℝ => sideLoop R q.1 q.2) (x := (0, θ))
        (hΨd.continuousOn.continuousAt (hDo.mem_nhds (hmem₀ θ).1)) hs
    have hu : ContinuousAt (fun q : ℝ × ℝ => fderiv ℝ Ψ (sideLoop R q.1 q.2) (sideVel R q.2))
        (0, θ) :=
      (ContinuousAt.comp (g := fderiv ℝ Ψ) (f := fun q : ℝ × ℝ => sideLoop R q.1 q.2)
        (x := (0, θ)) (hΨ'.continuousAt (hDo.mem_nhds (hmem₀ θ).1)) hs).clm_apply
          ((continuous_sideVel R).comp continuous_snd).continuousAt
    refine (hs.eventually (hDo.mem_nhds (hmem₀ θ).1)).and
      (((continuous_abs.comp continuous_fst).continuousAt.comp hz |>.eventually
        (gt_mem_nhds (by simpa [(hmem₀ θ).2.1] using hε'0))).and
      (((continuous_norm.comp continuous_snd).continuousAt.comp hz |>.eventually
        (gt_mem_nhds (hmem₀ θ).2.2.1)).and ?_))
    have hcc : ContinuousAt (fun q : ℝ × ℝ => (ρ : ℝ) * (conj (Ψ (sideLoop R q.1 q.2)).2 *
        (fderiv ℝ Ψ (sideLoop R q.1 q.2) (sideVel R q.2)).2).im) (0, θ) :=
      continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
        ((Complex.continuous_conj.continuousAt.comp
          (continuous_snd.continuousAt.comp hz)).mul (continuous_snd.continuousAt.comp hu)))
    exact hcc.eventually (lt_mem_nhds (hmem₀ θ).2.2.2)
  have hsign : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≠ 0 → 0 < μ * (Ψ (sideLoop R δ 0)).1 * δ := by
    have hd0 : HasDerivAt (fun δ : ℝ => (Ψ (sideLoop R δ 0)).1)
        (fderiv ℝ Ψ (sideLoop R 0 0) (1, 0)).1 0 :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).comp_hasDerivAt (0 : ℝ)
        (((hΨd.differentiableOn (by simp)).differentiableAt
          (hDo.mem_nhds (hmem₀ 0).1)).hasFDerivAt.comp_hasDerivAt
          (f := fun δ : ℝ => sideLoop R δ 0) (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ)
              ((R : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)))))
    have := (hd0.tendsto_slope_zero.const_mul μ).eventually (lt_mem_nhds hμ)
    filter_upwards [eventually_nhdsWithin_iff.1 this] with δ hδ hne0
    have h := hδ hne0
    simp only [zero_add, (hmem₀ 0).2.1, sub_zero, smul_eq_mul] at h
    refine lt_of_lt_of_eq (mul_pos h (mul_self_pos.2 hne0)) ?_
    field_simp
  obtain ⟨η₁, hη₁, hs₁⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨η₂, hη₂, hs₂⟩ := Metric.eventually_nhds_iff.1 hsign
  refine ⟨min ε (min (η₁ / 2) (η₂ / 2)), lt_min hε0 (lt_min (by linarith) (by linarith)),
    min_le_left _ _, fun δ hδ0 hδ => ?_⟩
  simp only [le_min_iff] at hδ
  obtain ⟨hδε, hδη₁, hδη₂⟩ := hδ
  have hall : ∀ t, |t| ≤ |δ| → ∀ θ, sideLoop R t θ ∈ F.changeDom F' i i' T ∧
      |(Ψ (sideLoop R t θ)).1| < ε' ∧ ‖(Ψ (sideLoop R t θ)).2‖ < R' ∧
      0 < (ρ : ℝ) * (conj (Ψ (sideLoop R t θ)).2 *
        (fderiv ℝ Ψ (sideLoop R t θ) (sideVel R θ)).2).im := fun t ht θ => by
    obtain ⟨φ, hφ, e⟩ := (periodic_sideLoop R t).exists_mem_Ico₀ Real.two_pi_pos θ
    simp only [Prod.mk.injEq] at e
    have := hs₁ (y := t) (by rw [Real.dist_eq, sub_zero]; linarith) φ ⟨hφ.1, hφ.2.le⟩
    simpa only [e.1, e.2] using this
  have hz2 : ∀ t, |t| ≤ |δ| → ∀ θ, (Ψ (sideLoop R t θ)).2 ≠ 0 := fun t ht θ e => by
    simpa [e] using (hall t ht θ).2.2.2
  refine ⟨?_, fun θ => ⟨(hall δ le_rfl θ).1, (hall δ le_rfl θ).2.1.le,
    (hall δ le_rfl θ).2.2.1.le, ?_, (hall δ le_rfl θ).2.2.2⟩⟩
  · have hle : ∀ τ ∈ Icc (0 : ℝ) 1, |τ * δ| ≤ |δ| := fun τ hτ => by
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hτ.2
    have h := winds_of_homotopy (G := fun τ θ => (Ψ (sideLoop R (τ * δ) θ)).2)
      (continuous_snd.comp_continuousOn (hΨd.continuousOn.comp
        (f := fun q : ℝ × ℝ => sideLoop R (q.1 * δ) q.2)
        ((continuous_sideLoop R).comp
          ((continuous_fst.mul continuous_const).prodMk continuous_snd)).continuousOn
        fun q hq => (hall _ (hle q.1 hq.1) q.2).1))
      (fun τ hτ θ => hz2 _ (hle τ hτ) θ)
      (fun τ _ θ => congrArg (fun q => (Ψ q.1).2) (periodic_sideLoop R (τ * δ) θ))
      (n := ρ) (by simpa using hk)
    simpa using h
  · have hz1 : ∀ θ, (Ψ (sideLoop R δ θ)).1 ≠ 0 := fun θ e => by
      obtain ⟨hm, hz1e, hz2e, -⟩ := hall δ le_rfl θ
      obtain ⟨-, -, hx⟩ := hpc _ hm
      obtain ⟨-, -, φ, hφ⟩ := exists_cylinder hR' hε' hcr' hz1e.le hz2e.le (hz2 δ le_rfl θ)
      have hin : F.annulus i R (δ, θ) ∈ F.circle i := by
        rw [hci, ← F.exitMap_sideLoop i, ← hx, exitMap, ← point, hφ, e, zero_mul, zero_div]
        exact equator_exit_mem_circle hR' (equator_mem_crossing hR' (hci ▸ hC) (hci ▸ hne) φ)
      obtain ⟨θ', e'⟩ := (mem_circle_iff hR hC hne).1 hin
      exact hδ0 (congrArg (fun v : R3 => v 0)
        (hinj 0 θ' δ θ (by simp [hε0.le]) hδε e')).symm
    have hcont : Continuous fun θ => μ * (Ψ (sideLoop R δ θ)).1 * δ :=
      (continuous_const.mul (continuous_fst.comp (hΨd.continuousOn.comp_continuous
        ((continuous_sideLoop R).comp (continuous_const.prodMk continuous_id))
        fun θ => (hall δ le_rfl θ).1))).mul continuous_const
    by_contra hle
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨θ, not_lt.1 hle⟩
      ⟨0, (hs₂ (y := δ) (by rw [Real.dist_eq, sub_zero]; linarith) hδ0).le⟩
    rcases mul_eq_zero.1 ((mul_eq_zero.1 ht).resolve_right hδ0) with h | h
    · simp [h] at hμ
    · exact hz1 t h

/-- **Equal turns.**  Loops pushed off a common circle bound caps for both fields, on which lifts
of the fields give one tangent vector field of the level the same turns. -/
theorem exists_sides (hb : F.below = F'.below) (hl : F.level = F'.level)
    (hci : F.circle i = F'.circle i') (hC : IsCompact (F.circle i))
    (hne : (F.circle i).Nonempty) (hR : F.IsRadius i R) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ R / 2)
    (hcr : ∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing)
    (hinj : ∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
      cylPoint R δ θ = cylPoint R δ' θ')
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {V : Set M} (hV : IsOpen V) (hVc : F.circle i ⊆ V) :
    ∃ ε₀, 0 < ε₀ ∧ ε₀ ≤ ε ∧ ∀ δ, δ ≠ 0 → |δ| ≤ ε₀ →
      ∃ (K K' : Set M) (Y : ℝ → ℝ × ℂ) (m : ℤ), IsCompact K ∧ IsCompact K' ∧
        (∀ q ∈ K, q ∈ F.below ∧ w q ≠ 0 ∧ (q ∈ F.crossing → F.exit q ∈ V \ F.circle i)) ∧
        (∀ q ∈ K', q ∈ F'.below ∧ w' q ≠ 0 ∧ (q ∈ F'.crossing → F'.exit q ∈ V \ F.circle i)) ∧
        Continuous Y ∧ Periodic Y (2 * π) ∧
        (∀ θ (a b r : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
          Y θ ≠ r • L (F.annulus i R (δ, θ))
            (a • w (F.annulus i R (δ, θ)) + b • w' (F.annulus i R (δ, θ)))) ∧
        (∀ θ, F.annulus i R (δ, θ) ∈ K ∧ F.annulus i R (δ, θ) ∈ K') ∧
        (∀ s : M → ℂ × ℂ, ContinuousOn s K → (∀ q ∈ K, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) →
          Winds (fun θ => normal (s (F.annulus i R (δ, θ))) (Y θ)) m) ∧
        ∀ s : M → ℂ × ℂ, ContinuousOn s K' → (∀ q ∈ K', IsSpinor (L q (w' q)) (s q) ∧ s q ≠ 0) →
          Winds (fun θ => normal (s (F.annulus i R (δ, θ))) (Y θ)) m := by
  -- the data of the other field
  obtain ⟨R', hR'⟩ := F'.exists_isRadius i'
  have hC' : IsCompact (F'.circle i') := hci ▸ hC
  have hne' : (F'.circle i').Nonempty := hci ▸ hne
  obtain ⟨ε'', hε''0, hε'', hcr'', hinj''⟩ := exists_annulus hR' hC' hne'
  obtain ⟨ε', hε'0, hε'le, hV'⟩ := F'.exists_band_subset i' hε''0 hR' hC' hne' hV (hci ▸ hVc)
  have hε' : ε' ≤ R' / 2 := hε'le.trans hε''
  have hcr' : ∀ δ θ, |δ| ≤ ε' → F'.cyl i' R' (δ, θ) ∈ F'.crossing := fun δ θ h =>
    hcr'' δ θ (h.trans hε'le)
  obtain ⟨ε₁, hε₁0, hε₁, hV₁⟩ := F.exists_band_subset i hε0 hR hC hne hV hVc
  -- orientations
  obtain ⟨o, ho, hoY⟩ := F.exists_orientation i L hLc hLi
    (C := Icc (-(R / 2)) (R / 2) ×ˢ closedBall (0 : ℂ) R)
    ((convex_Icc _ _).prod (convex_closedBall _ _)).isPreconnected
    fun Y hY => (mem_target_of_small hR (abs_le.2 hY.1) (mem_closedBall_zero_iff.1 hY.2)).2.1
  obtain ⟨o', ho', hoY'⟩ := F'.exists_orientation i' L hLc hLi
    (C := Icc (-(R' / 2)) (R' / 2) ×ˢ closedBall (0 : ℂ) R')
    ((convex_Icc _ _).prod (convex_closedBall _ _)).isPreconnected
    fun Y hY => (mem_target_of_small hR' (abs_le.2 hY.1) (mem_closedBall_zero_iff.1 hY.2)).2.1
  have hoR : ∀ Y : ℝ × ℂ, |Y.1| ≤ R / 2 → ‖Y.2‖ ≤ R →
      0 < (o : ℝ) * LinearMap.det (F.reading i L Y).toLinearMap := fun Y a b =>
    hoY Y ⟨abs_le.1 a, mem_closedBall_zero_iff.2 b⟩
  have hoR' : ∀ Y : ℝ × ℂ, |Y.1| ≤ R' / 2 → ‖Y.2‖ ≤ R' →
      0 < (o' : ℝ) * LinearMap.det (F'.reading i' L Y).toLinearMap := fun Y a b =>
    hoY' Y ⟨abs_le.1 a, mem_closedBall_zero_iff.2 b⟩
  obtain ⟨T, ρ, hρ, hmem₀, hk, hμ⟩ :=
    F.exists_change F' i i' L hb hl hci hC hne hR hR' hLc hLi hoR hoR' ho'
  obtain ⟨η, hη0, hηε, hη⟩ := F.exists_small_change F' i i' hl hci hC hne hR hR' hε0 hinj hε'0
    hε' hcr' hmem₀ hk hμ
  obtain ⟨hDo, hΨd⟩ := F.change_spec F' i i' T
  refine ⟨min ε₁ η, lt_min hε₁0 hη0, (min_le_left _ _).trans hε₁, fun δ hδ0 hδ => ?_⟩
  have hδ₁ := hδ.trans (min_le_left _ _)
  have hδε : |δ| ≤ ε := hδ₁.trans hε₁
  obtain ⟨hkδ, hall⟩ := hη δ hδ0 (hδ.trans (min_le_right _ _))
  set z : ℝ → ℝ × ℂ := fun θ => F.change F' i i' T (sideLoop R δ θ)
  set U : ℝ → ℝ × ℂ := fun θ =>
    fderiv ℝ (F.change F' i i' T) (sideLoop R δ θ) (sideVel R θ)
  have hslp : Periodic (sideLoop R δ) (2 * π) := fun θ =>
    congrArg Prod.fst (periodic_sideLoop R δ θ)
  have hsvp : Periodic (sideVel R) (2 * π) := fun θ =>
    congrArg Prod.snd (periodic_sideLoop R δ θ)
  have hsl : Continuous (sideLoop R δ) :=
    (continuous_sideLoop R).comp (continuous_const.prodMk continuous_id)
  have hzc : Continuous z := hΨd.continuousOn.comp_continuous hsl fun θ => (hall θ).1
  have hUc : Continuous U := ((hΨd.continuousOn_fderiv_of_isOpen hDo (by simp)).comp_continuous hsl
    fun θ => (hall θ).1).clm_apply (continuous_sideVel R)
  have hzp : Periodic z (2 * π) := fun θ => congrArg (F.change F' i i' T) (hslp θ)
  have hUp : Periodic U (2 * π) := fun θ => by simp only [U, hslp θ, hsvp θ]
  set σ : ℤ := if 0 < δ then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσdef]; split <;> simp
  have hσδ : 0 < (σ : ℝ) * δ := by
    rw [hσdef]
    split <;> rename_i h
    · simpa using h
    · simpa using (not_lt.1 h).lt_of_ne hδ0
  have hside : ∀ θ, 0 < ((σ * (o * o' * ρ) : ℤ) : ℝ) * (z θ).1 := fun θ => by
    have h := mul_pos (hall θ).2.2.2.1 hσδ
    by_contra hle
    push_cast at hle h
    nlinarith [mul_nonpos_iff.2 (Or.inl ⟨mul_self_nonneg δ, not_lt.1 hle⟩)]
  have hz2 : ∀ θ, (z θ).2 ≠ 0 := fun θ e => by
    have := (hall θ).2.2.2.2
    rw [show (F.change F' i i' T (sideLoop R δ θ)).2 = 0 from e] at this
    simp at this
  have hs2 : ∀ θ : ℝ, ‖(sideLoop R δ θ).2‖ ≤ R := fun θ => by
    simp [sideLoop, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR.1]
  have hs3 : ∀ θ : ℝ, (sideLoop R δ θ).2 ≠ 0 := fun θ => by
    simp [sideLoop, hR.1.ne', Complex.exp_ne_zero]
  have hcr₁ : ∀ δ θ, |δ| ≤ ε₁ → F.cyl i R (δ, θ) ∈ F.crossing := fun δ θ h =>
    hcr δ θ (h.trans hε₁)
  have hspec := capSet_spec hR (hε₁.trans hε) hcr₁ hsl hslp (fun θ => hδ0) (fun θ => hδ₁) hs2 hs3
    (fun δ θ δ' θ' h h' => hinj δ θ δ' θ' (h.trans hε₁) (h'.trans hε₁)) hC hne hV₁
  have hspec' := capSet_spec hR' hε' hcr' hzc hzp
    (fun θ e => by simpa [e] using hside θ) (fun θ => (hall θ).2.1) (fun θ => (hall θ).2.2.1) hz2
    (fun δ θ δ' θ' h h' => hinj'' δ θ δ' θ' (h.trans hε'le) (h'.trans hε'le)) hC' hne' hV'
  have hm : ∀ θ, axes (sideLoop R δ θ) ∈ (F.e i).target ∧
      F.point i (sideLoop R δ θ) ∈ F.crossing := fun θ => ⟨(hall θ).1.1, (hall θ).1.2.1⟩
  refine ⟨F.capSet i R (sideLoop R δ), F'.capSet i' R' z,
    fun θ => F.levelVector i L (sideLoop R δ θ) (sideVel R θ), -(σ * o) * 1, hspec.1, hspec'.1,
    hspec.2, fun q hq => hci ▸ hspec'.2 q hq,
    F.continuous_levelVector i L hLc hsl (continuous_sideVel R) hm,
    fun θ => by simp only [hslp θ, hsvp θ], fun θ a b r ha hb' hab => ?_, fun θ => ⟨?_, ?_⟩,
    fun s hs hsp => ?_, fun s hs hsp => ?_⟩
  · rw [← F.exitMap_sideLoop i R δ θ]
    exact F.levelVector_ne_smul F' i L hb hl hLi (hm θ).1 (hm θ).2
      (fun r => ne_smul_saddleField (cross_sideVel hR.1 δ θ).ne' r) ha hb' hab
  · refine Or.inr ⟨(1, θ), ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, ?_⟩
    show F.Θ (1 * _) _ = _
    rw [one_mul, ← F.exitMap_sideLoop i]
    rfl
  · refine Or.inr ⟨(1, θ), ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, ?_⟩
    show F'.Θ (1 * _) _ = _
    rw [one_mul, ← F.exitMap_sideLoop i, ← (F.point_change F' i i' hl (hall θ).1).2.2]
    rfl
  · have h := winds_cap hR (hε₁.trans hε) hcr₁ L hLc hLi ho hσ
      (fun Y a b => hoR Y (a.trans (hε₁.trans hε)) b)
      hsl (continuous_sideVel R) hslp hsvp (fun θ => hσδ) (fun θ => hδ₁) hs2
      (ρ := (1 : ℝ)) one_ne_zero (fun θ => by rw [one_mul]; exact cross_sideVel hR.1 δ θ)
      (k := 1) (by
        have hc : Winds (fun _ : ℝ => (R : ℂ)) 0 :=
          ⟨fun _ => Complex.log R, continuous_const,
            fun _ => Complex.exp_log (by exact_mod_cast hR.1.ne'), by simp⟩
        simpa [sideLoop, rim] using hc.mul winds_rim)
      hs hsp
    simpa only [F.exitMap_sideLoop i] using h
  · have hσ' : σ * (o * o' * ρ) = 1 ∨ σ * (o * o' * ρ) = -1 := by
      rcases hσ with h | h <;> rcases ho with h1 | h1 <;> rcases ho' with h2 | h2 <;>
        rcases hρ with h3 | h3 <;> simp [h, h1, h2, h3]
    have h := winds_cap hR' hε' hcr' L hLc hLi ho' hσ'
      (fun Y a b => hoR' Y (a.trans hε') b)
      hzc hUc hzp hUp hside (fun θ => (hall θ).2.1) (fun θ => (hall θ).2.2.1)
      (ρ := (ρ : ℝ)) (by rcases hρ with rfl | rfl <;> simp) (fun θ => (hall θ).2.2.2.2) hkδ hs hsp
    have hm' : -(σ * (o * o' * ρ) * o') * ρ = -(σ * o) * 1 := by
      rcases ho' with h1 | h1 <;> rcases hρ with h2 | h2 <;> simp [h1, h2]
    rw [hm'] at h
    refine (congrArg (Winds · _) (funext fun θ => ?_)).mp h
    rw [(F.point_change F' i i' hl (hall θ).1).2.2, F.exitMap_sideLoop i,
      F.levelVector_change F' i i' L hl (hall θ).1]

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow
