/-
A bundle over a closed bifold as a disjoint union of slices with data of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Excision.Division
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalPoints
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.EndSigns

/-!
# Bundles over bifolds in slices

A closed bifold is the disjoint union of parts.  If a perturbation is regular over each part, then
the parts are slices with data of instanton homology, with the automorphisms which are gauge
transformations over a given set.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.finite_criticalClass`: local perturbations which are regular
  have finitely many critical classes.
* `FurtherProofs.Orbifold.Official.BifoldSlice.exists_division`
-/

open scoped Manifold Quaternion
open Set
open FarTopology.Excision (OrbifoldField)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- **There are finitely many critical classes** for regular perturbations which do not mix the
components. -/
theorem finite_criticalClass (hl : N.term.IsLocal) (hr : N.term.IsRegular) :
    Finite N.CriticalClass := by
  rcases isEmpty_or_nonempty N.CriticalClass with _ | _
  · infer_instance
  · have := fun k => (N.component k).term.finite_criticalClass (isRegular_component hl hr k)
    exact .of_injective _ (bijective_componentClass hl).1

namespace AreLocalParts

variable {ι : Type*} {P : ι → SliceDatum J} {j : ∀ i, OpenPartialHomeomorph (P i).Slice N.Slice}
  (h : AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j)
include h

omit [J.Boundaryless] in
/-- A perturbation which is given on connected parts does not mix the components. -/
theorem isLocal [∀ i, ConnectedSpace (P i).Slice] : N.term.IsLocal := by
  intro C hC A B hA hB hAB x hx
  obtain ⟨⟨i, y⟩, hy⟩ := h.bijective.2 ⟨0, x⟩
  obtain rfl : j i y = x := eq_of_heq (Sigma.mk.inj_iff.1 hy).2
  have h1 : A ∘ j i = B ∘ j i := funext fun z => hAB <| eq_univ_iff_forall.1
    ((hC.preimage (h.isClopenPart i).isOpenEmbedding.continuous).eq_univ ⟨y, hx⟩) z
  have h2 := h.toFun_comp i hA
  rw [h1, h.toFun_comp i hB] at h2
  exact (congrFun h2 y).symm

end AreLocalParts

end SliceDatum

namespace Official

/-- **A bundle over a closed bifold in slices**: the perturbation is regular over each part. -/
theorem BifoldSlice.exists_division {N : BifoldSlice} (ξ : OrbifoldField N.metric)
    {S : SliceTerm N.quaternions} {O : Set N.Slice}
    (hs : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ) {ι : Type}
    {P : ι → SliceDatum (𝓡 3)} [∀ i, ConnectedSpace (P i).Slice]
    {j : ∀ i, OpenPartialHomeomorph (P i).Slice N.Slice}
    (h : SliceDatum.AreLocalParts P (fun _ : Fin 1 => N.datum S) (fun _ => 0) j)
    (hS : ∀ i, (P i).term.IsSmoothTerm) (hr : ∀ i, (P i).term.IsRegular)
    (hR : ∀ i x, (P i).perturbation.problem.IsRegularTo
      {z | z.2 ∈ (P i).cylinder.withLimits x} 2)
    (hG : ∀ i, (P i).IsSymmetryGroup ((P i).bundle.innerOver {y | j i y ∈ O})) :
    Nonempty (N.Division ξ S O ι) := by
  have h0 (i : ι) (x : (P i).Slice) : ∃ k : OpenPartialHomeomorph N.Slice (P i).Slice,
      x ∈ k.target ∧ N.frame.IsPositive (P i).frame k := ⟨(j i).symm,
    (h.isClopenPart i).mem_source x,
    (h.isClopenPart i).isIdentification.symm.toIsIdentification.isPositive⟩
  have h1 (i : ι) : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (P i).Slice))ᶜ :=
    IsSlight.compl_regular (h0 i) (by simp) rfl hs
  have h2 (i : ι) : ∃ u : (P i).UnitForm, u.IsSmooth ∧
      ∀ y, u.toFun y = (unitForm ξ S).toFun (j i y) := by
    have h3 : (MetricBundle.trivial (P i).frame ℝ).forms.IsSmooth ((unitForm ξ S).toFun ∘ j i) :=
      MetricBundle.isSmooth_iff.2 fun y => ((h.isClopenPart i).isIdentification.toIsIdentification
        |>.trivial.forms.isSmoothAt_comp_iff ((h.isClopenPart i).mem_source y)).2
          (MetricBundle.isSmooth_iff.1 (isSmooth_unitForm ξ S) _)
    obtain ⟨u, hu⟩ := SliceDatum.exists_unitForm_of_isSmooth h3 fun y =>
      (unitForm ξ S).norm_eq_one _
    exact ⟨u, show (MetricBundle.trivial (P i).frame ℝ).forms.IsSmooth u.toFun from hu ▸ h3,
      congrFun hu⟩
  choose u hu hu' using h2
  have h3 (i : ι) := (hG i).exists_floerSlice
    (ξ.isLocallyDouble.of_isPositive (h0 i)) (h1 i) (hS i) (hr i) (hR i)
    (((P i).exists_keeps_detectsAt (h1 i) (Γ := Empty) (u := fun g => g.elim) (c := fun g => g.elim)
      (fun g => g.elim) fun g => g.elim).imp fun _ h => ⟨h.1, fun S hS => (h.2.1 S hS).1,
        fun a ha h0 => h.2.2 a ha h0 fun g => g.elim⟩)
    (SliceDatum.exists_isClock (h1 i) (hr i)) (hu i)
  choose M T hM using h3
  obtain rfl : P = fun i => (M i).datum := funext fun i => (congrArg Sigma.fst (hM i)).symm
  have h4 (i : ι) := Prod.mk_inj.1 (eq_of_heq (Sigma.mk.inj_iff.1 (hM i)).2)
  have h5 : (N.datum S).term.IsRegular := h.areRestrictions.isRegular hr
  obtain ⟨D, h6, h7, -⟩ := (h.isSymmetryGroup hG).exists_normalSigns h5 (unitForm ξ S)
  have := SliceDatum.finite_criticalClass h.isLocal h5
  obtain ⟨ε, ς, h8⟩ := SliceDatum.LabelSigns.IsNormal.exists_areContinuedSigns h5
    (D.areNormalSigns.isNormalLine (by norm_num))
  exact ⟨{ slice := M
           part := j
           symmetry := T
           group_eq := fun i => (h4 i).1
           signs := D
           unitForm_eq := h6
           isKeptBy := h7 _
           hasParts := ⟨h, fun i y => (congrArg (fun u => u.toFun y) (h4 i).2).trans
             ((hu' i y).trans (congrArg (fun u => u.toFun (j i y)) h6.symm))⟩
           weight := ε
           weightedSigns := ς
           areContinuedSigns := h8 }⟩

end Official

end FurtherProofs.Orbifold
