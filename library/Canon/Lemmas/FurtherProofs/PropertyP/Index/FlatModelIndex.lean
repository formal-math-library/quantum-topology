import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndNear
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OddPair
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusFlat
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusTube
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TrivialSlices

/-!
# The index at flat models

A flat model of a connection on a manifold with torus ends has a limit on the tori which is trivial
as a connection of rotations.  So the index of its deformation operator is that at the trivial
connection plus twice its charge.

## Main results

* `FurtherProofs.PropertyP.IsFlatModel.apply_tube`,
  `FurtherProofs.PropertyP.IsFlatModel.apply_eq_sum`: the model on the ends.
* `FurtherProofs.PropertyP.IsFlatModel.index_deformationOperator_eq`: the index.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Gauge.CurvatureEstimates FarTopology.InstantonClosed
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {κ : Type}
  {τ : M → ℝ} {Φ : κ → TorusEnd e G} {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {σ : κ → Fin 3 ⊕ G → ℤˣ} {v : κ → Space 4 → ℍ[ℝ]} {B : Fin 4 → M → ℍ[ℝ]}

/-- The flat form does not depend on the time. -/
theorem IsFlatModel.flatForm_add (hB : IsFlatModel Φ he q σ v B) (k : κ) (i : Fin 4) (y : Space 4)
    (t : ℝ) : flatForm (v k) i (y + t • basisVec 0) = flatForm (v k) i y := by
  rw [flatForm, flatForm, hB.add_time, ← fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => (v k z)⁻¹)]
  simp only [hB.add_time]

/-- It has no component in the direction of the time. -/
theorem IsFlatModel.flatForm_zero (hB : IsFlatModel Φ he q σ v B) (k : κ) (y : Space 4) :
    flatForm (v k) 0 y = 0 := by
  have hS : IsOpen (slab univ) := isOpen_slab isOpen_univ
  have h0 : DifferentiableAt ℝ (fun z => (v k z)⁻¹) y := differentiableAt_of_contDiffOn hS
    (contDiffOn_inv_of_norm_eq_one (hB.isSignedGauge k).contDiffOn (hB.isSignedGauge k).norm_eq_one)
      (mem_univ (y 0))
  have h1 := h0.hasFDerivAt.hasLineDerivAt (basisVec 0)
  have h2 : HasDerivAt (fun t : ℝ => (v k (y + t • basisVec 0))⁻¹) 0 0 := by
    simp only [hB.add_time]
    exact hasDerivAt_const _ _
  rw [flatForm, HasDerivAt.unique h1 h2, mul_zero]

open TorusSlices in
/-- A flat model on the end. -/
theorem IsFlatModel.apply_tube (hB : IsFlatModel Φ he q σ v B) (hq : ∀ g, q g ≠ 0)
    {p : ℝ × TorusSlices Φ} (hp : 1 ≤ p.1) (i : Fin 4) : B i (tube Φ p) =
      ∑ l : Fin 3, turn Φ p.2 l.succ i • flatSlice Φ v l p.2 := by
  obtain ⟨k, ⟨t, x⟩, rfl⟩ := exists_cover_eq p
  have h0 : 0 < t := one_pos.trans_le hp
  have h1 : torusPoint (Φ k).length (t, x) 0 = t := torusPoint_apply_zero _
  have h2 : tube Φ (cover Φ k (t, x)) = (Φ k).coord (torusPoint (Φ k).length (t, x)) := by
    rw [TorusEnd.coord, torusCoord_torusPoint (Φ k).length_pos]
    exact tube_point h0 k x
  have h3 : torusPoint (Φ k).length (t, x) = torusPoint (Φ k).length (1, x) +
      (t - 1) • basisVec 0 := by
    have h4 : torusPoint (Φ k).length (t - 1, 0) = (t - 1) • basisVec 0 := by simp [torusPoint]
    rw [← h4, ← map_add, Prod.mk_add_mk, add_sub_cancel, add_zero]
  rw [h2, (Φ k).apply_coord_eq_sum (he := he) (A := B) (by rw [h1]; exact h0) i,
    torusCoord_torusPoint (Φ k).length_pos, Fin.sum_univ_succ,
    hB.form_eq k _ 0 (by rw [h1]; exact hp), hB.flatForm_zero, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hB.form_eq k _ l.succ (by rw [h1]; exact hp), h3, hB.flatForm_add]
  exact congrArg₂ (· • ·) (congrFun (congrFun (turn_point he k x) l.succ) i).symm
    (flatSlice_point hB.isSignedGauge hq l k x).symm

open TorusSlices in
/-- A flat model in the coordinates of the ends. -/
theorem IsFlatModel.apply_eq_sum (hB : IsFlatModel Φ he q σ v B) (hq : ∀ g, q g ≠ 0)
    {j : OpenPartialHomeomorph (ℝ × TorusSlices Φ) M}
    (hj : IsProductEnd G (frame Φ) e τ (turn Φ) j) (hjt : ∀ p, j p = tube Φ p) {x : M}
    (hx : 1 ≤ τ x) (i : Fin 4) :
    B i x = ∑ l : Fin 3, turn Φ (j.symm x).2 l.succ i • flatSlice Φ v l (j.symm x).2 := by
  have h1 : x ∈ j.target := hj.target_eq ▸ one_pos.trans_le hx
  have h2 : (j.symm x).1 = τ x := (hj.height _ (hj.source_eq ▸ j.map_target h1).1).symm.trans
    (congrArg τ (j.right_inv h1))
  rw [← hB.apply_tube hq (h2 ▸ hx), ← hjt, j.right_inv h1]

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Flat models have finite energy. -/
theorem IsFlatModel.integrable_energyDensity (hB : IsFlatModel Φ he q σ v B)
    (h : IsEndSystem τ Φ) : Integrable (energyDensity he B) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine hB.isConnection.continuous_energyDensity.integrable_of_hasCompactSupport
    ((h.isCompact_le 1).of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => ?_)
      (isClosed_le h.contMDiff.continuous continuous_const)))
  by_contra hx1
  exact hx (hB.energyDensity_eq_zero h.toIsTorusTime (not_le.1 hx1))

open TorusSlices in
/-- **The index at a flat model.** -/
theorem IsFlatModel.index_deformationOperator_eq [Fintype G] [IsKleinFour G] [Finite κ] [Nonempty κ]
    (hB : IsFlatModel Φ he q σ v B) (h : IsEndSystem τ Φ) {ht : IsTwist e q}
    (hq : HasNoInvariants q) {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential he 0) ⊤ (frameVolume e)} {hB' : IsConnection I q B}
    {hm : MemLp (deformationPotential he B) ⊤ (frameVolume e)} :
    IsFredholm (deformationOperator ht hB' hm) ∧
      ((deformationOperator ht hB' hm).toLinearMap.index : ℝ) =
        (deformationOperator ht h0 hm0).toLinearMap.index + 2 * charge he B := by
  obtain ⟨c, rfl⟩ : ∃ c : CommGroup G, c.toGroup = ‹Group G› :=
    ⟨{ ‹Group G› with mul_comm := mul_comm_of_exponent_two (by simp) }, rfl⟩
  obtain ⟨j, hj, hjt⟩ := exists_isProductEnd he h.toIsTorusTime
  obtain ⟨o, f, hf⟩ := exists_orientedFrame (isLocalFrameOn_frame (Φ := Φ))
  obtain ⟨a, b, p, p', hp⟩ := (isTwist (Φ := Φ) ht).exists_isOddPair
  obtain ⟨C, hC⟩ := (h.hasTranslations he).exists_structureFunction_le he (h.isCompact_le 1)
  have hinj : ∀ f' (_ : f' = frame Φ) (h1 : IsTwist f' q) (h2 : IsLocalFrameOn (𝓡 3) _ ∞ f' univ),
      Function.Injective (sliceOperator h1 h2) := by
    rintro _ rfl h1 h2
    exact injective_sliceOperator ht hq
  have hform := fun x (hx : 1 ≤ τ x) i => hB.apply_eq_sum ht.ne_zero hj hjt hx i
  have hzero : ∀ r i, MemLp (fun x => B i x - ∑ l : Fin 3, turn Φ (j.symm x).2 l.succ i •
      flatSlice Φ v l (j.symm x).2) r ((frameVolume e).restrict {x | 1 ≤ τ x}) := fun r i =>
    (MemLp.zero (ε := ℍ[ℝ])).ae_eq (ae_restrict_of_forall_mem
      (isClosed_le continuous_const h.contMDiff.continuous).measurableSet fun x hx =>
        (sub_eq_zero.2 (hform x hx i)).symm)
  have hT := isTrivialisation_flatSlice hB.isSignedGauge ht.ne_zero
  have hβ := isConnection_flatSlice hB.isSignedGauge ht.ne_zero
  have ht' := isTwist (Φ := Φ) ht
  rw [← hf] at hj hT ht'
  exact hj.index_deformationOperator_eq ht' (h.isExhaustion he) h.smul hC hp
    (hinj _ hf ht' f.isFrame) hT hβ (hB.integrable_energyDensity h)
    (fun ε hε => ⟨1, fun x hx i => by
      rw [hform x hx.le, sub_self, norm_zero]
      exact hε.le⟩) (hzero 2) (hzero 4)

end FurtherProofs.PropertyP
