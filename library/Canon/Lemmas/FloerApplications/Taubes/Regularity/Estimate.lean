/-
The linear estimate for small motions of a holomorphic curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Inequality
import Canon.Lemmas.FloerApplications.Taubes.Regularity.LinearBound
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SmallMotions
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Weights

/-!
# The linear estimate for small motions

Two small motions of a curve are compared that are holomorphic for two nearby structures.  The
difference of the structures is bounded by the difference of finitely many numbers that belong to
the motions.  The number of these is known from the index of the linear equation and the number of
directions in which the structure is changed.  If they are the same for two motions that are
holomorphic for one structure, then the motions are the same; and they change along each solution of
the linearised equation.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_estimate`: the estimate.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {k : ℕ}
  {τ : Fin k → v.Domain → ℝ × Space} {E : TangentBundle (𝓡 3) M → M} {n : ℤ}

/-- **The linear estimate for small motions**: their parameters are bounded by finitely many of the
numbers that belong to them, and a motion in the direction of a solution is seen in these. -/
theorem IsTransverseFrame.exists_estimate [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hτ : IsCriticalFamily α J.1 v e X τ)
    (hi : HasSurfaceIndex v σ X T n) {q : ℕ} {B : Fin q → EndomorphismField (𝓡 3) M}
    (hB : ∀ i, IsStructureField α (B i)) {Y : Fin q → v.Domain → ℂ}
    (hY : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Y i) ∧ tsupport (Y i) ⊆ v.interior)
    (hBY : ∀ i, ∀ z ∈ v.interior, structureVariation α J.1 v e X (B i) z = Y i z)
    (hYs : ∀ g ∈ surfaceFields v σ, ∃ f ∈ surfaceFields v σ, ∃ c : Fin q → ℝ,
      ∀ z, surfaceOperator v X T f z + ∑ i, c i • Y i z = g z) {z₀ : v.Domain} {θ : ℂ → ℂ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' immersedPart v)
    (hθv : chartPairing z₀ θ (fun z => normalQuotient α J.1 v e z (1, 0)) ≠ 0) :
    ∃ δ₁ > 0, ∀ δ₀ ∈ Ioc 0 δ₁, ∃ d : ℕ, (d : ℤ) + 1 = n + k + q ∧ ∃ (C C' C'' ε δ : ℝ)
      (P : (v.Domain → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (K : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (L : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (U : Set {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}),
      0 < C ∧ 0 < ε ∧ C * ε < 1 ∧ 0 < δ ∧ IsOpen U ∧ J ∈ U ∧
      (∀ h, IsSmallFunction α J.1 v (δ • heightWeight v δ₀) h → ‖P h‖ ≤ C'') ∧
      (∀ J₁ ∈ U, ∃ (r : ℝ) (γ : EuclideanSpace ℝ (Fin q) →
          {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}), 0 < r ∧ γ 0 = J₁ ∧
        ContinuousOn γ (ball 0 r) ∧ ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ∀ η > 0,
          ∀ᶠ J' in 𝓝 (γ x), ∀ᶠ J'' in 𝓝 (γ y), ∀ (h' h'' : v.Domain → ℂ)
            (κ' κ'' : EuclideanSpace ℝ (Fin k)) (b : ℝ), 0 ≤ b →
            IsSmallMotion α J v e X τ E z₀ θ (heightWeight v δ₀) δ J'.1 b h' κ' →
            IsSmallMotion α J v e X τ E z₀ θ (heightWeight v δ₀) δ J''.1 b h'' κ'' →
              ‖y - x‖ ≤ C * (ε * ‖y - x‖ + η + C' * b +
                ‖P (h'' - h') + K (κ'' - κ') + L (y - x)‖)) ∧
      ∀ J' ∈ U, (∀ (h h₁ : v.Domain → ℂ) (κ : EuclideanSpace ℝ (Fin k)) (c : ℝ),
          IsSmallMotion α J v e X τ E z₀ θ (heightWeight v δ₀) (δ / 2) J'.1 0 h κ →
          IsSmallFunction α J.1 v (c • heightWeight v δ₀) h₁ → chartPairing z₀ θ h₁ = 0 →
          (∀ᶠ t in 𝓝 (0 : ℝ), IsNearlyHolomorphic α J'.1
            (moved E v (motion α J.1 v e τ (h + t • h₁) κ)) X ((c * t ^ 2) • heightWeight v δ₀)) →
          P h₁ = 0 → ∀ z ∈ immersedPart v, h₁ z = 0) ∧
        ∀ (h' h'' : v.Domain → ℂ) (κ : EuclideanSpace ℝ (Fin k)),
          IsSmallMotion α J v e X τ E z₀ θ (heightWeight v δ₀) δ J'.1 0 h' κ →
          IsSmallMotion α J v e X τ E z₀ θ (heightWeight v δ₀) δ J'.1 0 h'' κ →
          P (h'' - h') = 0 → ∀ z ∈ immersedPart v, h'' z = h' z := by
  have hvJ := hv.isCurve
  have := hvJ.1
  have := hvJ.2.1
  have := hvJ.2.2.1
  have := hvJ.2.2.2.1
  have hU := isOpen_immersedPart hα hvJ
  have hZ := finite_diff_immersedPart hα hn hvJ
  have hZ1 : v.interior \ (v.interior \ immersedPart v) = immersedPart v :=
    sdiff_sdiff_eq_self (show immersedPart v ≤ v.interior from fun _ hz => hz.1)
  obtain ⟨t, ht, ht0, ht1⟩ := hv.exists_translationFunction hα hn
  obtain ⟨C₁, hC₁⟩ := hv.exists_jetSize_le hα hn
  let Y' : Fin (k + q) → v.Domain → ℂ :=
    Fin.append (fun i => sectionVariation α J.1 v e X (τ i)) Y
  have hY' (i : Fin (k + q)) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Y' i) ∧
      tsupport (Y' i) ⊆ v.interior := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [show Y' (Fin.castAdd q i) = _ from Fin.append_left _ _ i]
      exact ⟨hτ.contMDiff_sectionVariation i,
        (tsupport_sectionVariation_subset e X (τ i)).trans (hτ.tsupport_subset i)⟩
    · rw [show Y' (Fin.natAdd k i) = _ from Fin.append_right _ _ i]
      exact hY i
  have hYs' : ∀ g ∈ surfaceFields v σ, ∃ f ∈ surfaceFields v σ, ∃ c : Fin (k + q) → ℝ,
      ∀ z, surfaceOperator v X T f z + ∑ i, c i • Y' i z = g z := fun g hg => by
    obtain ⟨f, hf, c, hc⟩ := hYs g hg
    refine ⟨f, hf, Fin.append 0 c, fun z => ?_⟩
    simp only [Y', Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, zero_add]
    exact hc z
  obtain ⟨δ₁, hδ₁, h11⟩ := hv.exists_family hα hn hE hτ hB
  refine ⟨δ₁, hδ₁, fun δ₀ hδ₀ => ?_⟩
  have hw (z : v.Domain) := heightWeight_pos v δ₀ z
  have hwc : ContinuousOn (heightWeight v δ₀) v.interior :=
    (continuousOn_const.mul (hvJ.2.2.2.2.1.continuousOn.fst.norm)).rexp
  obtain ⟨d, hd, ε₅, C₅, P, B₅, hε₅, h5⟩ := exists_linear_bound hv.isSurfaceField
    hv.isSurfacePotential hv.isNondegeneratePotential hi hwc (fun z _ => hw z)
    (fun p hp => hv.exists_isBigO_heightWeight hα hn hδ₀.1 hp) hY' hYs' hθ hθc
    (hθs.trans (inter_subset_inter_right _ (preimage_mono fun _ hz => hz.1))) ht ht0
    (by rwa [chartPairing_congr hθs ht1]) hZ
  rw [hZ1] at h5
  obtain ⟨C₆, h12⟩ := h11 δ₀ ⟨hδ₀.1.le, hδ₀.2⟩
  have hC₅ : 1 ≤ max C₅ 1 := le_max_right _ _
  set C₇ := max C₅ 1
  have hε : 0 < min ε₅ (1 / (4 * C₇)) := lt_min hε₅ (by positivity)
  have hε1 : min ε₅ (1 / (4 * C₇)) ≤ ε₅ := min_le_left _ _
  have hε2 : C₇ * min ε₅ (1 / (4 * C₇)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  set ε := min ε₅ (1 / (4 * C₇))
  obtain ⟨δ₂, hδ₂, U, hUo, hJU, h13⟩ := h12 ε hε
  have hsmall {c : ℝ} {h : v.Domain → ℂ} (hh : IsSmallFunction α J.1 v (c • heightWeight v δ₀) h) :
      ∃ K, ∀ z ∈ immersedPart v, jetSize X h z ≤ K * heightWeight v δ₀ z :=
    ⟨C₁ * c, fun z hz => (hC₁ _ h hh z hz).trans_eq (mul_assoc _ _ _).symm⟩
  have hmono {h : v.Domain → ℂ}
      (hh : IsSmallFunction α J.1 v (min δ₂ 1 • heightWeight v δ₀) h) :
      IsSmallFunction α J.1 v (δ₂ • heightWeight v δ₀) h :=
    hh.mono fun z _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hw z).le
  refine ⟨d, by push_cast at hd; linarith, 2 * C₇, |C₆|, C₅, ε, min δ₂ 1, P,
    B₅.comp ((appendMap k q).comp (.inl ℝ _ _)), B₅.comp ((appendMap k q).comp (.inr ℝ _ _)), U,
    by positivity, hε, by linarith, lt_min hδ₂ one_pos, hUo, hJU, fun h hh => ?_,
    fun J₁ hJ₁ => ?_, ?_⟩
  · refine (h5 h hh.contMDiffOn (hsmall hh)).1 fun z hz => (hh.norm_le z hz).trans ?_
    exact (mul_le_mul_of_nonneg_right (min_le_right δ₂ 1) (hw z).le).trans_eq (one_mul _)
  · obtain ⟨r, γ, hr, hγ0, hγ, h14⟩ := h13 J₁ hJ₁
    refine ⟨r, γ, hr, hγ0, hγ, fun x hx y hy η hη => ?_⟩
    filter_upwards [h14 x hx y hy η hη] with J' h15
    filter_upwards [h15] with J'' h16 h' h'' κ' κ'' b hb hm' hm''
    have h17 := h16 h' h'' κ' κ'' b (hmono hm'.isSmallFunction)
      (hm'.norm_le.trans (min_le_left _ _))
      (hmono hm''.isSmallFunction) (hm''.norm_le.trans (min_le_left _ _)) hm'.isNearlyHolomorphic
      hm''.isNearlyHolomorphic
    have h18 : IsSmallFunction α J.1 v ((δ₂ + δ₂) • heightWeight v δ₀) (h'' - h') := by
      rw [add_smul]
      exact (hmono hm''.isSmallFunction).sub (hmono hm'.isSmallFunction) hU
    have h19 : chartPairing z₀ θ (h'' - h') = 0 := by
      rw [chartPairing_sub hθ.continuous hθc hθs hU hm''.isSmallFunction.contMDiffOn.continuousOn
        hm'.isSmallFunction.contMDiffOn.continuousOn, hm''.chartPairing_eq, hm'.chartPairing_eq,
        sub_zero]
    set x' := appendMap k q (κ'' - κ', y - x)
    have h20 := ((h5 _ h18.contMDiffOn (hsmall h18)).2 h19).1 x'
      (ε * (‖κ'' - κ'‖ + ‖y - x‖) + η + |C₆| * b) fun z hz => by
        have h24 : ∑ i, x' i • Y' i z =
            ∑ i, (κ'' - κ') i • sectionVariation α J.1 v e X (τ i) z +
              ∑ i, (y - x) i • structureVariation α J.1 v e X (B i) z := by
          simp only [Fin.sum_univ_add, x', appendMap_castAdd, appendMap_natAdd, Y', Fin.append_left,
            Fin.append_right, hBY _ z hz.1]
        rw [h24, ← add_assoc]
        refine (h17 z hz).trans (add_le_add
          (mul_le_mul_of_nonneg_right hε1 (jetSize_nonneg _ _ _))
          (mul_le_mul_of_nonneg_right ?_ (hw z).le))
        exact add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self C₆) hb) _
    have h21 : B₅.comp ((appendMap k q).comp (.inl ℝ _ _)) (κ'' - κ') +
        B₅.comp ((appendMap k q).comp (.inr ℝ _ _)) (y - x) = B₅ x' := by
      simp [x', ← map_add]
    obtain ⟨h22, h23⟩ := norm_le_norm_appendMap (κ'' - κ', y - x)
    rw [add_assoc (P _), h21]
    have h24 : 0 ≤ |C₆| * b := by positivity
    have h25 : 0 ≤ ‖P (h'' - h') + B₅ x'‖ := norm_nonneg _
    have h26 : ‖x'‖ ≤ C₇ * (ε * (‖κ'' - κ'‖ + ‖y - x‖) + η + |C₆| * b +
        ‖P (h'' - h') + B₅ x'‖) :=
      h20.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h27 : C₇ * ε * ‖κ'' - κ'‖ ≤ 1 / 4 * ‖x'‖ :=
      mul_le_mul hε2 h22 (norm_nonneg _) (by norm_num)
    have h28 : 0 ≤ C₇ * (ε * ‖y - x‖ + η + |C₆| * b + ‖P (h'' - h') + B₅ x'‖) := by positivity
    refine h23.trans ?_
    nlinarith
  · intro J' hJ'
    obtain ⟨r, γ, hr, rfl, hγ, h14⟩ := h13 J' hJ'
    refine ⟨fun h h₁ κ c hm hh₁ hθ₁ hk hP => ?_, fun h' h'' κ hm' hm'' hP => ?_⟩
    swap
    · have h15 : IsSmallFunction α J.1 v ((δ₂ + δ₂) • heightWeight v δ₀) (h'' - h') := by
        rw [add_smul]
        exact (hmono hm''.isSmallFunction).sub (hmono hm'.isSmallFunction) hU
      have h16 : chartPairing z₀ θ (h'' - h') = 0 := by
        rw [chartPairing_sub hθ.continuous hθc hθs hU
          hm''.isSmallFunction.contMDiffOn.continuousOn
          hm'.isSmallFunction.contMDiffOn.continuousOn,
          hm''.chartPairing_eq, hm'.chartPairing_eq, sub_zero]
      refine fun z hz => sub_eq_zero.1 (((h5 _ h15.contMDiffOn (hsmall h15)).2 h16).2
        (fun z hz => le_of_forall_pos_le_add fun η hη => ?_) hP z hz)
      have h17 := (h14 0 (mem_ball_self hr) 0 (mem_ball_self hr) (η / heightWeight v δ₀ z)
        (div_pos hη (hw z))).self_of_nhds.self_of_nhds h' h'' κ κ 0 (hmono hm'.isSmallFunction)
        (hm'.norm_le.trans (min_le_left _ _)) (hmono hm''.isSmallFunction)
        (hm''.norm_le.trans (min_le_left _ _)) hm'.isNearlyHolomorphic hm''.isNearlyHolomorphic z hz
      simp only [sub_self, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, norm_zero,
        mul_zero, zero_add, div_mul_cancel₀ _ (hw z).ne'] at h17
      exact h17.trans (add_le_add_left (mul_le_mul_of_nonneg_right hε1 (jetSize_nonneg _ _ _)) _)
    have hδ : 0 < min δ₂ 1 / 2 := by positivity
    have hδ2 : min δ₂ 1 / 2 ≤ δ₂ := by linarith [min_le_left δ₂ 1]
    refine ((h5 h₁ hh₁.contMDiffOn (hsmall hh₁)).2 hθ₁).2 (fun z hz => ?_) hP
    have h15 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖surfaceOperator v X T h₁ z‖ ≤
        ε * jetSize X h₁ z + t * ((1 + C₆ * |c|) * heightWeight v δ₀ z) := by
      have h16 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * |c| < min δ₂ 1 / 2 :=
        (continuous_abs.mul continuous_const).continuousAt.eventually_lt_const (by simpa using hδ)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hk, nhdsWithin_le_nhds h16]
        with t ht hkt hct
      have h17 := (h14 0 (mem_ball_self hr) 0 (mem_ball_self hr) (t ^ 2)
        (pow_pos ht 2)).self_of_nhds.self_of_nhds h (h + t • h₁) κ κ (|c| * t ^ 2)
        (hm.isSmallFunction.mono fun z _ => mul_le_mul_of_nonneg_right ?_ (hw z).le)
        (hm.norm_le.trans ?_) ((hm.isSmallFunction.add (hh₁.smul hU t) hU).mono fun z _ => ?_)
        (hm.norm_le.trans ?_) ?_ ?_ z hz
      · have h18 := hh₁.mdifferentiableAt hU hz
        simp only [add_sub_cancel_left, sub_self, PiLp.zero_apply, zero_smul, Finset.sum_const_zero,
          add_zero, norm_zero, mul_zero, zero_add, surfaceOperator_smul_apply h18, jetSize_smul h18,
          norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < t from ht)] at h17
        refine le_of_mul_le_mul_left (h17.trans_eq ?_) ht
        ring
      · exact hδ2
      · exact hδ2
      · have h18 : |t| * c ≤ min δ₂ 1 / 2 :=
          (mul_le_mul_of_nonneg_left (le_abs_self c) (abs_nonneg t)).trans hct.le
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [min_le_left δ₂ 1]) (hw z).le
      · exact hδ2
      · exact hm.isNearlyHolomorphic.mono fun z _ =>
          mul_le_mul_of_nonneg_right (by positivity) (hw _).le
      · exact hkt.mono fun z _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg t)) (hw _).le
    have h16 : Tendsto (fun t => ε * jetSize X h₁ z + t * ((1 + C₆ * |c|) * heightWeight v δ₀ z))
        (𝓝[>] 0) (𝓝 (ε * jetSize X h₁ z)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h17 := (continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
        (f := fun t => ε * jetSize X h₁ z + t * ((1 + C₆ * |c|) * heightWeight v δ₀ z))
      simpa using h17
    exact (ge_of_tendsto h16 h15).trans (mul_le_mul_of_nonneg_right hε1 (jetSize_nonneg _ _ _))

end FarFloer.Taubes
