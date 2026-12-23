/-
The volume of an embedded horoball neighbourhood of a cusp.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspSlope
import Canon.Lemmas.Hyperbolic.LatticeArea

/-!
# The volume of a cusp neighbourhood

If the elements of the group that move a point of a horoball into it are those of a rank two group
of translations by the lattice `ℤ a + ℤ b` of its coordinate, the largest measurable part of the
horoball that is disjoint from its translates has the volume of the cusp neighbourhood,
`|Im (conj a * b)| / 2`: half the area of the horospherical torus.

## Main results

* `Hyperbolic.iSup_volume_horoball_eq`.
-/

open Matrix Set MeasureTheory ComplexConjugate

noncomputable section

namespace Hyperbolic

/-- **The volume of a cusp neighbourhood** is half the area of its horospherical torus. -/
theorem iSup_volume_horoball_eq {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {g : SpecialLinearGroup (Fin 2) ℂ} {a b : ℂ} {m l : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hab : LinearIndependent ℝ ![a, b]) (hmΓ : m ∈ S.Γ) (hlΓ : l ∈ S.Γ)
    (hm : ∀ p, m (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, l (g • p) = g • UpperHalfSpace.shift b p)
    (hsep : ∀ γ ∈ S.Γ, (γ '' horoball g ∩ horoball g).Nonempty → γ ∈ Subgroup.closure {m, l}) :
    (⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧ B ⊆ horoball g ∧
        ∀ γ ∈ S.Γ, γ ≠ 1 → Disjoint (γ '' B) B}, volume B) =
      ENNReal.ofReal (|(conj a * b).im| / 2) := by
  obtain ⟨A, hA, hAv, hAcov, hAuniq⟩ :=
    Complex.exists_measurableSet_volume_eq_of_linearIndependent hab
  set F₀ : Set UpperHalfSpace := moebius g '' {p | p.z ∈ A ∧ 1 < p.t} with hF₀
  have hF₀v : volume F₀ = ENNReal.ofReal (|(conj a * b).im| / 2) := by
    rw [hF₀, UpperHalfSpace.volume_image_isometryEquiv,
      UpperHalfSpace.volume_setOf_z_mem_and_lt_t hA one_pos, hAv,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    norm_num [div_eq_mul_inv]
  have hF₀sub : F₀ ⊆ horoball g := image_mono fun p hp => hp.2
  refine le_antisymm (iSup₂_le fun B ⟨hBm, hBsub, hB⟩ => ?_)
    (hF₀v ▸ le_iSup₂_of_le F₀ ⟨?_, hF₀sub, ?_⟩ le_rfl)
  · set H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) := Subgroup.closure {m, l}
    have hHΓ : H ≤ S.Γ := (Subgroup.closure_le _).2 (by rintro x (rfl | rfl) <;> assumption)
    have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
    have : Countable S.Γ := countable_of_finite_closedBall fun c r =>
      ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
        fun γ hγ => ⟨γ.2, hγ⟩
    have : Countable H := (Subgroup.inclusion_injective hHΓ).countable
    have : MeasurableConstSMul H UpperHalfSpace := ⟨fun γ => γ.1.continuous.measurable⟩
    have hinv : ∀ γ : H, ∀ p, γ.1 p ∈ horoball g ↔ p ∈ horoball g := by
      have key : ∀ η : H, ∀ p ∈ horoball g, η.1 p ∈ horoball g := by
        rintro ⟨η, hη⟩ _ ⟨q, hq, rfl⟩
        obtain ⟨x, y, rfl⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow hm hl).1 hη
        exact ⟨UpperHalfSpace.shift (x * a + y * b) q, hq,
          (zpow_mul_zpow_apply_smul hm hl x y q).symm⟩
      intro γ p
      refine ⟨fun h => ?_, key γ p⟩
      simpa using key γ⁻¹ _ h
    have hHm : MeasurableSet (horoball g) :=
      UpperHalfSpace.measurableSet_image_isometryEquiv (moebius g)
        (measurableSet_lt measurable_const (continuous_subtype_val.snd.measurable))
    have : SMulInvariantMeasure H UpperHalfSpace (volume.restrict (horoball g)) := by
      refine ⟨fun γ s hs => ?_⟩
      have e : (fun p => γ • p) ⁻¹' s ∩ horoball g = γ.1 ⁻¹' (s ∩ horoball g) := by
        ext p
        exact and_congr Iff.rfl (hinv γ p).symm
      rw [Measure.restrict_apply (measurable_const_smul γ hs),
        Measure.restrict_apply hs, e]
      exact (UpperHalfSpace.measurePreserving_isometryEquiv γ.1).measure_preimage
        (hs.inter hHm).nullMeasurableSet
    have hzm : MeasurableSet {p : UpperHalfSpace | p.z ∈ A} :=
      continuous_subtype_val.fst.measurable hA
    have h := measure_le_of_forall_disjoint_of_covers (G := H) (μ := volume.restrict (horoball g))
      hBm (fun γ hγ => hB γ (hHΓ γ.2) fun h => hγ (Subtype.ext h))
      (UpperHalfSpace.measurableSet_image_isometryEquiv (moebius g) hzm) fun p => ?_
    · rw [Measure.restrict_apply hBm, inter_eq_self_of_subset_left hBsub,
        Measure.restrict_apply (UpperHalfSpace.measurableSet_image_isometryEquiv _ hzm)] at h
      refine h.trans (le_of_eq ?_)
      rw [← hF₀v, hF₀, horoball]
      show volume (moebius g '' _ ∩ moebius g '' {p | 1 < p.t}) = _
      rw [← image_inter (moebius g).injective]
      rfl
    · obtain ⟨x, y, hxy⟩ := hAcov (g⁻¹ • p).z
      refine ⟨⟨m ^ x * l ^ y, (mem_closure_pair_iff_exists_zpow_mul_zpow hm hl).2 ⟨x, y, rfl⟩⟩,
        UpperHalfSpace.shift (x * a + y * b) (g⁻¹ • p), hxy, ?_⟩
      show g • _ = (m ^ x * l ^ y) p
      conv_rhs => rw [← smul_inv_smul g p]
      exact (zpow_mul_zpow_apply_smul hm hl x y _).symm
  · exact UpperHalfSpace.measurableSet_image_isometryEquiv _
      (UpperHalfSpace.measurableSet_setOf_z_mem_and_lt_t hA 1)
  · intro γ hγ hne
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨q, hq, hqp⟩
    obtain ⟨x, y, rfl⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow hm hl).1
      (hsep γ hγ ⟨_, ⟨_, hF₀sub ⟨p, hp, rfl⟩, rfl⟩, hqp ▸ hF₀sub ⟨q, hq, rfl⟩⟩)
    rw [moebius_apply, moebius_apply, zpow_mul_zpow_apply_smul hm hl] at hqp
    obtain rfl := MulAction.injective g hqp
    obtain ⟨rfl, rfl⟩ := hAuniq _ hp.1 x y hq.1
    exact hne (by simp)

end Hyperbolic

end
