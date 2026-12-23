/-
The difference of the charges of two connections as a number of zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.PowerZero
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.RegularPreimages
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.ZeroSum
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The charge counts zeros

Let a function to the quaternions without zeros outside a compact set bring two connections together
there.  If its zeros are not degenerate, the difference of the charges is their number, counted with
signs.  The zeros of a twisted function come in free orbits, so that the difference is a multiple of
the order of the group.

## Main results

* `FurtherProofs.PropertyP.charge_sub_charge_eq_finsum`: the charge counts zeros.
* `FurtherProofs.PropertyP.exists_charge_sub_charge_eq_card_mul`: integrality of the charge.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module Metric

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {v : M → ℍ[ℝ]}

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] (he : IsLocalFrameOn I E ∞ e univ)
  {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
/-- The sum of the signs of the zeros of a twisted function is a multiple of the order of the
group. -/
theorem IsTwist.exists_finsum_eq_card_mul [Finite G] (ht : IsTwist e q)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hvt : IsTwisted q v) (hZ : {x | v x = 0}.Finite) :
    ∃ k : ℤ, ∑ᶠ x ∈ {x | v x = 0},
      (SignType.sign (quaternionBasis.det fun l => frameDeriv e l v x) : ℝ) = Nat.card G * k := by
  classical
  have := Fintype.ofFinite G
  set s : M → SignType := fun x => SignType.sign (quaternionBasis.det fun l => frameDeriv e l v x)
    with hs
  have hsG : ∀ (g : G) (x : M), s (g • x) = s x := fun g x => by
    obtain ⟨r, hr, hrw⟩ := exists_det_conj_eq (ht.ne_zero g)
    have h1 : ∀ l, frameDeriv e l v (g • x) = q g * frameDeriv e l v x * (q g)⁻¹ := fun l =>
      hvt.frameDeriv ht (hv.mdifferentiable (by simp)) l g x
    simp only [hs, h1, hrw, sign_mul, sign_pos hr, one_mul]
  obtain ⟨V, -, hVZ, hV⟩ := ht.exists_disjoint_translates_of_finite hZ
  set W := hZ.toFinset.filter (· ∈ V) with hW
  refine ⟨∑ x ∈ W, (s x : ℤ), ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ, Nat.card_eq_fintype_card]
  have h1 : ∑ p ∈ (Finset.univ : Finset G) ×ˢ W, (s (p.1 • p.2) : ℝ) =
      ∑ x ∈ hZ.toFinset, (s x : ℝ) := by
    refine Finset.sum_nbij (fun p : G × M => p.1 • p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
      (fun x hx => ?_) fun _ _ => rfl
    · obtain ⟨h1, -⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hp).2
      rw [hZ.mem_toFinset, mem_ofPred_eq] at h1 ⊢
      rw [hvt, h1, mul_zero, zero_mul]
    · have h2 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
      have h3 := (Finset.mem_filter.1 (Finset.mem_product.1 hp').2).2
      have h4 : (p'.1⁻¹ * p.1) • p.2 = p'.2 := by
        rw [mul_smul, inv_smul_eq_iff]
        exact h
      have h5 := hV _ _ h2 (h4 ▸ h3)
      rw [h5, one_smul] at h4
      exact Prod.ext (inv_mul_eq_one.1 h5).symm h4
    · obtain ⟨g, hg⟩ := hVZ x (hZ.mem_toFinset.1 hx)
      refine ⟨(g⁻¹, g • x), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2
        ⟨hZ.mem_toFinset.2 ?_, hg⟩⟩, inv_smul_smul g x⟩
      rw [mem_ofPred_eq, hvt, show v x = 0 from hZ.mem_toFinset.1 hx, mul_zero, zero_mul]
  rw [← h1, Finset.sum_product]
  simp only [hsG, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rfl

/-- **Integrality of the charge**: if a twisted function without zeros outside a compact set brings
two connections together there, their charges differ by a multiple of the order of the group. -/
theorem exists_charge_sub_charge_eq_card_mul [I.Boundaryless] [Finite G] (ht : IsTwist e q)
    (hτ : IsExhaustion e τ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
    (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hEB : Integrable (energyDensity he B) (frameVolume e))
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hvt : IsTwisted q v) {L : Set M} (hL : IsCompact L)
    (hvL : ∀ x ∉ L, v x ≠ 0)
    (h2 : ∀ i, MemLp (fun x => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x - B i x) 2
      ((frameVolume e).restrict Lᶜ))
    (h4 : ∀ i, MemLp (fun x => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x - B i x) 4
      ((frameVolume e).restrict Lᶜ)) :
    ∃ k : ℤ, charge he B - charge he A = Nat.card G * k := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, by simp [charge, Measure.eq_zero_of_isEmpty]⟩
  have hE : finrank ℝ E = 4 := (finrank_eq_card_basis (he.toBasisAt (mem_univ x₀))).trans (by simp)
  obtain ⟨w, L', hw, hwt, hL', hLL', hwv, hwr⟩ := ht.exists_isRegularAt_eq_compl hE hv hvt hL hvL
  have hwL : ∀ x ∉ L', w x ≠ 0 := fun x hx => by
    rw [hwv x hx]
    exact hvL x fun h => hx (hLL' h)
  have hmem : ∀ (p : ℝ≥0∞) (i : Fin 4), MemLp (fun x =>
      gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x - B i x) p ((frameVolume e).restrict Lᶜ) →
        MemLp (fun x => gaugeTransform e (fun y => ‖w y‖⁻¹ • w y) A i x - B i x) p
          ((frameVolume e).restrict L'ᶜ) := fun p i h =>
    (memLp_congr_ae (ae_restrict_of_forall_mem hL'.measurableSet.compl fun x hx => by
      have h1 : (fun y => ‖w y‖⁻¹ • w y) =ᶠ[𝓝 x] fun y => ‖v y‖⁻¹ • v y := by
        filter_upwards [hL'.isClosed.isOpen_compl.mem_nhds hx] with y hy
        rw [hwv y hy]
      rw [gaugeTransform_congr h1])).2
        (h.mono_measure (Measure.restrict_mono (compl_subset_compl.2 hLL') le_rfl))
  rw [charge_sub_charge_eq_finsum he hτ hA hA0 hB hB0 hEA hEB hw hL' hwL hwr
    (fun i => hmem 2 i (h2 i)) fun i => hmem 4 i (h4 i)]
  exact ht.exists_finsum_eq_card_mul hw hwt (finite_setOf_eq_zero hw hwr hL' hwL)

end FurtherProofs.PropertyP
