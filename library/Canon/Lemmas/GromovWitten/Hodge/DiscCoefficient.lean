/-
The coefficients of regular differentials in the discs at the marks.
-/
import Canon.Lemmas.GromovWitten.Functions.PairingLimits
import Canon.Lemmas.GromovWitten.Hodge.Bundle
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Near

/-!
# Regular differentials near the marks

On the curves of a model family the regular differentials with given coordinates in the frame of the
Hodge bundle have coefficients which are continuous on an annulus about each mark.  So their pairing
with polar parts at the marks is continuous.

## Main results

* `GromovWitten.continuousOn_coefficient_hodgeFrame`: continuity of the coefficients.
-/

open Set Filter Topology Metric RiemannSurface StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r}

/-- **The coefficients near the marks** of the regular differentials with given coordinates are
continuous. -/
theorem continuousOn_coefficient_hodgeFrame (i : Fin n) (y : Fin g → ℂ) :
    ContinuousOn (fun q : (Fin F.paramDim → ℂ) × ℂ => coefficient (discCoord F hN q.1 i)
      ((discCoord F hN q.1 i).symm q.2) ((hodgeFrame F hN q.1).symm y :
        atlas ℂ (F.curveFamily hN q.1).carrier → ℂ → ℂ))
      (frameDomain F hN ×ˢ {ζ | 3 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 2}) := by
  rintro ⟨a, ζ⟩ ⟨ha, hζ⟩
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hu' := tendsto_nhds_of_tendsto_nhdsWithin hu
  have hu1 : Tendsto (fun k => (u k).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hu'
  have hu2 : Tendsto (fun k => (u k).2) atTop (𝓝 ζ) := (continuous_snd.tendsto _).comp hu'
  obtain ⟨h, H⟩ := exists_isModelLimit hN ha.1 hu1
  have T := tendsToForm_hodgeFrame H ha (tendsto_const_nhds (x := y))
  -- a closed disc in the annulus
  have hopen : IsOpen {ζ : ℂ | 3 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hζ)
  have htgt : ∀ b, ∀ v ∈ {ζ : ℂ | 3 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 2}, v ∈ (discCoord F hN b i).target ∧
      (discCoord F hN b i).symm v = familyPoint F hN b ((F.coord (.inr i)).symm v) := fun b v hv =>
    coreCoordinate_symm hN b (F.closedBall_subset _ (mem_closedBall_zero_iff.2 hv.2.le))
      (F.testSet_subset_core (by norm_num) (F.symm_mem_testSet hv.1 hv.2.le))
  have hz := (discCoord F hN a i).right_inv (htgt a ζ hζ).1
  refine T ((discCoord F hN a i).symm ζ) ?_ (discCoord F hN a i) r
    (fun k => discCoord F hN (u k).1 i) ((discCoord F hN a i).map_target (htgt a ζ hζ).1) ?_
    (fun k => (discCoord F hN (u k).1 i).symm (u k).2) fun V hV => ?_
  · rw [(htgt a ζ hζ).2, range_specialPoint]
    exact corePoint_notMem_special F hN a (F.symm_mem_testSet hζ.1 hζ.2.le)
  · rw [hz]
    refine H.isCoordinateLimit (e := F.coord (.inr i)) ?_ hr fun v hv => ⟨?_, ?_⟩
    · exact F.coord_mem _
    · exact F.closedBall_subset _ (mem_closedBall_zero_iff.2 (hsub hv).2.le)
    · exact F.symm_mem_testSet (hsub hv).1 (hsub hv).2.le
  · have h1 := (((discCoord F hN a i).continuousAt_symm (htgt a ζ hζ).1).tendsto.comp
      hu2).eventually hV
    filter_upwards [h1, hu2.eventually (hopen.mem_nhds hζ), H.apply_corePoint] with k h2 h3 h4
    refine ⟨_, h2, ?_⟩
    rw [Function.comp_apply, (htgt a _ h3).2, (htgt _ _ h3).2]
    exact h4 _ (F.symm_mem_testSet h3.1 h3.2.le)

end GromovWitten
