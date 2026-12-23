/-
Finitely many solutions of dimension zero on a bundle over a four-orbifold with conical points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FiniteClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Relative
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals
import Canon.Lemmas.FurtherProofs.Orbifold.ThinComplement

/-!
# Finitely many solutions on one bundle

A regular datum on a four-orbifold without isolated points of the strata has finitely many solutions
of dimension zero.  Gauge transformations extend over such points if they carry a smooth connection
to another, so there are finitely many solutions with these points, too.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.isGaugeEquivalent_pull_iff`: gauge
  equivalence without the points.
* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.finite_quotient`,
  `FurtherProofs.Orbifold.ModTwoSlice.IsConical.finite_quotient_outer`: finitely many solutions
  with and without the points.
-/

open scoped Quaternion Topology
open Set TopologicalSpace
open FurtherProofs.InstantonKnot (formMap formMap_formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

namespace QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} [Finite ι] {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} {A B : M → FormSpace}

/-- **Connections are gauge equivalent** if they are so without the points. -/
theorem isGaugeEquivalent_pull_iff (p : Puncture W' W j q K) (hA : F.IsConnection A)
    (hB : F.IsConnection B) :
    F'.IsGaugeEquivalent (p.pull A) (p.pull B) ↔ F.IsGaugeEquivalent A B := by
  refine ⟨fun ⟨u, hu, h⟩ => ?_, p.isBundleMap.isGaugeEquivalent p.source_eq⟩
  borelize E
  have hs := p.isBundleMap.symm p.isPositive
  have h1 : InstantonKnot.IsThin T.cover (proj ⁻¹' j.target)ᶜ := by
    rw [← preimage_compl, p.target_eq, compl_compl]
    exact T.isThin_of_finite (by norm_num) (finite_range q)
  -- the way back
  have h2 (C : M → FormSpace) {x : M} (hx : x ∈ j.target) : formMap (p.matrix (j.symm x))⁻¹
      (p.turn (j.symm x)).symm.symm (p.pull C (j.symm x)) +
        -formMap (p.matrix (j.symm x))⁻¹ (p.turn (j.symm x) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
          (p.shift (j.symm x)) = C x := by
    have h3 := (p.isBundleMap.det_pos p.isPositive (j.map_target hx)).ne'.isUnit
    rw [pull, map_add, LinearIsometryEquiv.symm_symm, add_neg_cancel_right, formMap_formMap,
      Matrix.nonsing_inv_mul _ h3, j.right_inv hx]
    simp
  obtain ⟨v, hv, -, hvA⟩ := exists_mem_gaugeGroup_of_isThin h1 hA hB
    (v := fun x => (p.turn (j.symm x)).symm.symm (u (j.symm x)))
    (fun x hx => hs.isSmoothAt_comp hx (hu.1.isSmoothAt _)) (fun x _ => by simp [hu.2])
    fun i x hx => by
      have h3 := hs.gaugeTransform_eq (A := p.pull A) hx (hu.1.isDiffAt _)
        (ne_zero_of_mem_gaugeGroup hu _)
      rw [h, h2 B hx] at h3
      rw [← h3, gaugeTransform_apply, h2 A hx]
      have h4 : p.turn (j.symm x) (u (j.symm x)) ≠ 0 := by simp [ne_zero_of_mem_gaugeGroup hu]
      simp [mul_add, ← mul_assoc, mul_inv_cancel₀ h4]
  exact ⟨v, hv, hvA⟩

end QuaternionBundle.Ends.Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ ι : Type} [Finite κ] [Finite ι] {N : κ → ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}
  {W : F.Ends (fun k => (N k).datum) ε} {N₀ : ModTwoSlice} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {C : Set M}
  {ν : ℕ} {P : Family F Unit}

namespace ModTwoSlice.IsConical

/-- **Finitely many solutions of dimension zero without the points**, up to gauge
transformations. -/
theorem finite_quotient_outer (h : IsConical F W G N₀ q c r O C ν) (hν : 0 < ν)
    {j : OpenPartialHomeomorph O M} {K : Set M} {T' : MetricFrame I O 4} {F' : QuaternionBundle T'}
    {W' : F'.Ends (Sum.elim (fun k => (N k).datum) fun _ => N₀.datum) (Sum.elim ε fun _ => 1)}
    {p : Puncture W' W j q K} (hj : ∀ y, j y = y) (hCK : Disjoint C K) (hP : P.IsCylindrical W)
    (hPr : P.IsRegularBelow W C univ 0) {P' : Family F' Unit} (hP' : p.IsPulled P' P)
    (hPc : P'.IsCylindrical W') (hPC : ∀ S, j ⁻¹' C ⊆ S → P'.IsWithin S) (x) :
    Finite (Quotient ((P'.problem fun _ _ => ()).setoid
      (W'.ofDimension (P'.problem fun _ _ => ()) x 0))) := by
  have := sigmaCompactSpace_quotient I O
  have hN (k : κ) := (N k).isMorse
  have hr := hP'.isRegularBelow (fun _ => h.isLink.term_eq_zero) (fun k => (hN k).isRegular)
    (fun _ => N₀.isRegular) (fun _ => h.isLink.subsingleton) h.exists_time_pos hP hPc hCK hPC hPr
  exact hr.finite_quotient hPc h.hasIndexStep hν h.isSharp h.hasSignChart h.not_isClopenOnStrata
    (fun U hU hne => p.exists_pos_time h.exists_time_pos hU hne) (h.exists_time_pos_outer p hj).2
      (Sum.rec hN fun _ => N₀.isMorse) x

/-- **Finitely many solutions of dimension zero** on each bundle, up to gauge transformations. -/
theorem finite_quotient (h : IsConical F W G N₀ q c r O C ν) (hν : 0 < ν) (hP : P.IsCylindrical W)
    (hPq : ∀ i, ∀ᶠ x in 𝓝 (q i), (P.metric ()).toFun x = 1) (hPr : P.IsRegularBelow W C univ 0)
    (x : ∀ k, (N k).datum.CriticalClass) :
    Finite (Quotient ((P.problem fun _ _ => ()).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 0))) := by
  obtain ⟨K, T', F', W', j, p, hK, hCK, hj, -⟩ := W.exists_puncture_of_isRelative h.injective
    h.isConeAt h.mem_iff (K := interior {x | (P.metric ()).toFun x = 1})
      (fun i => interior_mem_nhds.2 (hPq i)) h.isClosed h.mem h.notMem
  have := sigmaCompactSpace_quotient I O
  have h0 (i : ι) := h.isLink.term_eq_zero
  -- the datum without the points
  obtain ⟨P', hP', hPS, hPc⟩ := p.exists_isPulled_of_isOpen h0 h.isClosed hCK hPr.isWithin
    isOpen_interior hK fun _ => interior_subset
  replace hPc := hPc hP
  obtain ⟨s, hs⟩ := p.exists_pull_mem_withLimits h0
  have h1 := h.finite_quotient_outer hν hj hCK hP hPr hP' hPc hPS (Sum.rec x s)
  set Q := P.problem fun _ _ => ()
  set Q' := P'.problem fun _ _ => ()
  have h2 (z : Q.solutions (W.ofDimension Q x 0)) :
      ((), p.pull z.1.2) ∈ Q'.solutions (W'.ofDimension Q' (Sum.rec x s) 0) := by
    obtain ⟨⟨l, A⟩, h3, h4, h5⟩ := z
    have hA := h3.isField.1
    exact ⟨(hP'.isSolution_iff hA).2 h3, (hs _ _ hA).1 h4, (hP'.hasDimension_iff h0
      (fun k => (N k).isMorse.isRegular) (fun _ => N₀.isRegular) h.exists_time_pos hP hPc
        contDiff_const h3 h4).2 h5⟩
  refine .of_injective (fun z : Quotient (Q.setoid _) => (⟦⟨_, h2 z.out⟩⟧ : Quotient (Q'.setoid _)))
    fun z w hzw => ?_
  rw [← z.out_eq, ← w.out_eq]
  exact Quotient.sound ⟨rfl, (p.isGaugeEquivalent_pull_iff z.out.2.1.isField.1
    w.out.2.1.isField.1).1 (Quotient.exact hzw).2⟩

end ModTwoSlice.IsConical

end FurtherProofs.Orbifold
