/-
Connections with small curvature on the torus ends are near finitely many flat models.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndModel

/-!
# Limits on torus ends

On the torus ends of a framed four-manifold every connection with small curvature has a transform
near one of finitely many flat models, and the distance is bounded by the curvature on the slices.

## Main definitions

* `FurtherProofs.PropertyP.IsModelSystem Φ he q 𝓑`: finite sets of models which are enough.

## Main results

* `FurtherProofs.PropertyP.IsFlatModel.energyDensity_eq_zero`: the models are flat.
* `FurtherProofs.PropertyP.IsTorusTime.exists_isModelSystem`: finitely many models are enough.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Gauge.CurvatureEstimates Gauge.RadialGauge FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- **The models are flat** on the ends. -/
theorem IsFlatModel.energyDensity_eq_zero [BoundarylessManifold I M] (h : IsTorusTime τ Φ)
    {σ : κ → Fin 3 ⊕ G → ℤˣ} {v : κ → Space 4 → ℍ[ℝ]} {B : Fin 4 → M → ℍ[ℝ]}
    (hB : IsFlatModel Φ he q σ v B) {x : M} (hx : 1 < τ x) : energyDensity he B x = 0 := by
  obtain ⟨k, y, hy, rfl⟩ := h.exists_coord_eq (x := x) (by linarith)
  have hy1 : 1 < y 0 := hy ▸ hx
  have h1 : ∀ i, (Φ k).form he B i =ᶠ[𝓝 y] flatForm (v k) i := fun i => by
    filter_upwards [(isOpen_slab isOpen_Ioi).mem_nhds (show y ∈ slab (Ioi 1) from hy1)] with z hz
    exact hB.form_eq k z i (le_of_lt hz)
  have h2 : ∀ i j, curv quaternionBracket ((Φ k).form he B) i j y = 0 := fun i j => by
    rw [← curv_flatForm (isOpen_slab isOpen_univ) (hB.isSignedGauge k).contDiffOn
      (hB.isSignedGauge k).norm_eq_one i j (show y ∈ slab univ from mem_univ (y 0))]
    simp only [curv, pd, (h1 _).fderiv_eq, (h1 _).eq_of_nhds]
  have h3 := (Φ k).covNormSq_form (he := he) (fun i => (hB.isConnection i).1)
    (show 0 < y 0 by linarith)
  have h4 : covNormSq quaternionBracket ((Φ k).form he B) 0 y = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h5 : covTensor quaternionBracket ((Φ k).form he B) 0 i y = 0 := h2 _ _
    rw [h5, norm_zero, zero_pow two_ne_zero]
  linarith

/-- The transform by the quotient of two unit functions. -/
theorem gaugeForm_mul_inv {u v : Space 4 → ℍ[ℝ]} {a : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]} {y : Space 4}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ (fun z => (v z)⁻¹) y) (hu1 : ‖u y‖ = 1)
    (hv1 : ‖v y‖ = 1) (i : Fin 4) :
    ‖gaugeForm (fun z => u z * (v z)⁻¹) a y (basisVec i) - flatForm v i y‖ =
      ‖transformed u (fun z => a z (basisVec i)) (basisVec i) y‖ := by
  have hu0 : u y ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1])
  have h1 : gaugeForm (fun z => u z * (v z)⁻¹) a y (basisVec i) - flatForm v i y =
      v y * transformed u (fun z => a z (basisVec i)) (basisVec i) y * (v y)⁻¹ := by
    rw [gaugeForm_apply, fderiv_mul_apply hu hv, transformed, star_eq_inv_of_norm hu1, flatForm,
      mul_inv_rev, inv_inv]
    simp only [mul_add, add_mul, mul_assoc, inv_mul_cancel_left₀ hu0]
    abel
  rw [h1, norm_mul, norm_mul, norm_inv, hv1, inv_one, one_mul, mul_one]

/-- The distance of a transform from a flat form on the manifold, from its distance in the
coordinates of the end. -/
theorem TorusEnd.norm_gaugeTransform_sub_le (Φ : TorusEnd e G) {u v : Space 4 → ℍ[ℝ]} {w : M → ℍ[ℝ]}
    {A B : Fin 4 → M → ℍ[ℝ]} {y : Space 4} {c : ℝ} (hy : 0 < y 0)
    (hw : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w (Φ.coord y))
    (hwu : w ∘ Φ.coord =ᶠ[𝓝 y] fun z => u z * (v z)⁻¹)
    (hB : ∀ i, Φ.form he B i y = flatForm v i y) (hu : DifferentiableAt ℝ u y)
    (hv : DifferentiableAt ℝ (fun z => (v z)⁻¹) y) (hu1 : ‖u y‖ = 1) (hv1 : ‖v y‖ = 1)
    (h : ∀ i, ‖transformed u (Φ.form he A i) (basisVec i) y‖ ≤ c) (i : Fin 4) :
    ‖gaugeTransform e w A i (Φ.coord y) - B i (Φ.coord y)‖ ≤ 2 * c := by
  refine Φ.norm_apply_coord_le (he := he) (A := fun i x => gaugeTransform e w A i x - B i x) hy
    (fun i => ?_) i
  have h2 : Φ.form he (gaugeTransform e w A) i y =
      gaugeForm (fun z => u z * (v z)⁻¹) (formPullback he Φ.coord A) y (basisVec i) := by
    rw [TorusEnd.form, formPullback_gaugeTransform (Φ.mdifferentiableAt_coord hy)
      (hw.mdifferentiableAt (by simp)), gaugeForm_apply, gaugeForm_apply, hwu.eq_of_nhds,
      hwu.fderiv_eq]
  have h3 : Φ.form he (fun i x => gaugeTransform e w A i x - B i x) i y =
      Φ.form he (gaugeTransform e w A) i y - Φ.form he B i y := by
    simp only [TorusEnd.form, formPullback_apply, smul_sub, Finset.sum_sub_distrib]
  rw [h3, h2, hB, gaugeForm_mul_inv hu hv hu1 hv1]
  exact h i

/-- The set `𝓑` is a finite set of flat models, and every connection with small curvature on the
ends has a transform near one of them, where the distance is bounded by the curvature on the
slices. -/
structure IsModelSystem (Φ : κ → TorusEnd e G) (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ])
    (𝓑 : Set (Fin 4 → M → ℍ[ℝ])) : Prop where
  finite : 𝓑.Finite
  exists_isFlatModel : ∀ B ∈ 𝓑, ∃ σ v, IsFlatModel Φ he q σ v B
  exists_near : ∃ m > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (J : κ → Set ℝ) (ρ : κ → ℝ → ℝ),
    IsConnection I q A →
    (∀ k, IsOpen (J k) ∧ (J k).OrdConnected ∧ (J k).Nonempty ∧ J k ⊆ Ioi 1) →
    (∀ k, ∀ y ∈ slab (J k), √(energyDensity he A ((Φ k).coord y)) ≤ ρ k (y 0)) →
    (∀ k, ∀ t ∈ J k, ρ k t ≤ m) →
    ∃ B ∈ 𝓑, ∃ w : M → ℍ[ℝ], IsTwisted q w ∧ (∀ x, ‖w x‖ = 1) ∧ ∀ k, ∀ y ∈ slab (J k),
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w ((Φ k).coord y) ∧ ∀ i,
        ‖gaugeTransform e w A i ((Φ k).coord y) - B i ((Φ k).coord y)‖ ≤ C * ρ k (y 0)

/-- **Limits on torus ends.**  There is a finite set of flat models such that every connection with
small curvature on the ends has a transform near one of them. -/
theorem IsTorusTime.exists_isModelSystem [BoundarylessManifold I M] [Finite κ] [Finite G]
    (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hq : HasNoInvariants q) : ∃ 𝓑, IsModelSystem Φ he q 𝓑 := by
  cases nonempty_fintype κ
  have hq0 : ∀ g, q g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [ht.norm_eq_one g])
  choose m hm C hC using fun k => (Φ k).exists_isSignedGauge ht hq he
  obtain ⟨m', hm', hmk⟩ := Pi.exists_forall_pos_add_lt hm
  let R : Set (κ → Fin 3 ⊕ G → ℤˣ) := {σ | ∃ v : κ → Space 4 → ℍ[ℝ],
    (∀ k, (Φ k).IsSignedGauge q (σ k) univ (v k)) ∧
      ∀ (k : κ) (y : Space 4) (t : ℝ), v k (y + t • basisVec 0) = v k y}
  choose v hv hvt using fun σ : R => σ.2
  choose B hB using fun σ : R => h.exists_isFlatModel ht he (hv σ) (hvt σ)
  refine ⟨range B, finite_range B, ?_, m', hm', 2 * ∑ k, |C k|, fun A J ρ hA hJ hρ hρm => ?_⟩
  · rintro _ ⟨σ, rfl⟩
    exact ⟨_, _, hB σ⟩
  have hJ1 : ∀ k, J k ⊆ Ioi 1 := fun k => (hJ k).2.2.2
  have hJ0 : ∀ k, J k ⊆ Ioi 0 := fun k => (hJ1 k).trans (Ioi_subset_Ioi zero_le_one)
  choose σ u hu hub using fun k => hC k A (J k) hA (hJ k).1 (hJ k).2.1 (hJ0 k) fun y hy => by
    have h1 := hρ k y hy
    have h2 := hρm k (y 0) hy
    have h3 := hmk k
    linarith
  choose c hc using fun k => (hJ k).2.2.1
  have hσ : σ ∈ R := ⟨_, fun k => (hu k).comp_time (φ := fun _ => c k) contDiff_const
    fun _ _ => hc k, fun k y t => by
    dsimp only
    congr 1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
    module⟩
  have hv1 : ∀ k y, ‖v ⟨σ, hσ⟩ k y‖ = 1 := fun k y => (hv ⟨σ, hσ⟩ k).norm_eq_one y (mem_univ _)
  have hv0 : ∀ k y, v ⟨σ, hσ⟩ k y ≠ 0 := fun k y => norm_ne_zero_iff.1 (by simp [hv1 k y])
  have hvi : ∀ k, ContDiff ℝ ∞ fun y => (v ⟨σ, hσ⟩ k y)⁻¹ := fun k => contDiffOn_univ.1
    (contDiffOn_inv_of_norm_eq_one (hv ⟨σ, hσ⟩ k).contDiffOn (hv ⟨σ, hσ⟩ k).norm_eq_one)
  obtain ⟨w, hw1, hw2, hw3⟩ := h.exists_function he (fun k => ⟨(hJ k).1, hJ0 k⟩)
    (f := fun k y => u k y * (v ⟨σ, hσ⟩ k y)⁻¹)
    (fun k => (hu k).contDiffOn.mul (hvi k).contDiffOn)
    (fun k => (hu k).isTwistedOn ((hv ⟨σ, hσ⟩ k).mono (subset_univ _)) hq0)
    (F₀ := fun _ => 1) fun g x => by simp [hq0 g]
  refine ⟨B ⟨σ, hσ⟩, ⟨_, rfl⟩, w, hw1, fun x => ?_, fun k y hy => ⟨(hw2 k y hy).2, ?_⟩⟩
  · by_cases hx : ∀ k, x ∉ (Φ k).coord '' slab (J k)
    · rw [hw3 x hx, norm_one]
    · push Not at hx
      obtain ⟨k, y, hy, rfl⟩ := hx
      rw [(hw2 k y hy).1, norm_mul, norm_inv, (hu k).norm_eq_one y hy, hv1, inv_one, mul_one]
  · have hρ0 : 0 ≤ ρ k (y 0) := (Real.sqrt_nonneg _).trans (hρ k y hy)
    have hCk : C k ≤ ∑ k, |C k| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
    have hS := isOpen_slab (hJ k).1
    refine fun i => ((Φ k).norm_gaugeTransform_sub_le (hJ0 k hy) (hw2 k y hy).2
      (Filter.eventually_of_mem (hS.mem_nhds hy) fun z hz => (hw2 k z hz).1)
      (fun i => (hB ⟨σ, hσ⟩).form_eq k y i (le_of_lt (hJ1 k hy)))
      (differentiableAt_of_contDiffOn hS (hu k).contDiffOn hy)
      ((hvi k).differentiable (by simp) y) ((hu k).norm_eq_one y hy) (hv1 k y)
      (c := (∑ k, |C k|) * ρ k (y 0)) (fun i => ?_) i).trans_eq (by ring)
    refine (hub k y hy (ρ k (y 0)) (fun z hz => hz ▸ hρ k z ?_) i).trans
      (mul_le_mul_of_nonneg_right hCk hρ0)
    show z 0 ∈ J k
    exact hz ▸ hy

end FurtherProofs.PropertyP
