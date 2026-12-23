/-
Isomorphic bordisms have the same index of real one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Models
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeOperator

/-!
# The index of real one-forms on isomorphic bordisms

The index of an operator of Dirac type is carried along isometries.  An isomorphism of bordisms is
an isometry if the metric of the one is pulled back to the other, and far out this changes nothing.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.isFredholm_diracOperator`: the index
  is carried along isometries.
* `FurtherProofs.InstantonKnot.Bordism.IsIsomorphism.hasFormIndex`: isomorphic bordisms.
-/

open scoped Manifold ContDiff Topology ENNReal Quaternion
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {γ : Fin n → V →L[ℝ] W} {β : M → V →L[ℝ] W}
  {β' : N → V →L[ℝ] W}

/-- The index of an operator of Dirac type is carried along isometries. -/
theorem MetricBundle.IsIdentification.isFredholm_diracOperator (h : F'.IsIdentification F j)
    (hs : j.source = univ) (ht : j.target = univ) (hβ : MemLp β ∞ T.volume)
    (hβ' : MemLp β' ∞ T'.volume) (hb : ∀ x, β' x = β (j x))
    (hf : IsFredholm (F'.diracOperator γ (fieldMulL T'.volume β' hβ'))) :
    IsFredholm (F.diracOperator γ (fieldMulL T.volume β hβ)) ∧
      (F.diracOperator γ (fieldMulL T.volume β hβ)).toLinearMap.index =
        (F'.diracOperator γ (fieldMulL T'.volume β' hβ')).toLinearMap.index := by
  have h4 := FloerAnalysis.isFredholm_equiv_comp hf (h.jetEquiv hs ht).toContinuousLinearEquiv
    (h.lpEquiv W hs ht).symm.toContinuousLinearEquiv
  have h5 : ((h.lpEquiv W hs ht).symm.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L
      F'.diracOperator γ (fieldMulL T'.volume β' hβ') ∘L
      ((h.jetEquiv hs ht).toContinuousLinearEquiv : _ →L[ℝ] _) =
        F.diracOperator γ (fieldMulL T.volume β hβ) :=
    ContinuousLinearMap.ext fun J =>
      (congrArg (h.lpEquiv W hs ht).symm (h.diracOperator_jetEquiv hs ht γ hβ hβ' hb J)).trans
        ((h.lpEquiv W hs ht).symm_apply_apply _)
  rwa [h5] at h4

end General

namespace Bordism

variable {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {X X' : Bordism N N'} {j : OpenPartialHomeomorph X.Space X'.Space}
  {U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Isomorphic bordisms have the same index** of real one-forms. -/
theorem IsIsomorphism.hasFormIndex (h : X.IsIsomorphism X' j U) {k : ℤ} (hk : X.HasFormIndex k) :
    X'.HasFormIndex k := by
  let := borel X.Space
  have : BorelSpace X.Space := ⟨rfl⟩
  let := borel X'.Space
  have : BorelSpace X'.Space := ⟨rfl⟩
  obtain ⟨k', hk'⟩ := X'.exists_hasFormIndex
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨m'⟩ := X'.nonempty_model
  obtain ⟨r, hr, h1, h2⟩ := h.exists_isEquivalence m m'
  have hs := m.ends.isEndSystem
  have hs' := m'.ends.isEndSystem
  have hj := h2.diffeomorph.isLocalDiffeomorph
  have hS : (m'.frame.pull hj).IsIdentification m'.frame j :=
    m'.frame.isIdentification_pull hj fun _ _ => rfl
  obtain ⟨δ₁, hδ₁, h3⟩ := hk m
  obtain ⟨δ₂, hδ₂, h4⟩ := hk' m'
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₁ hδ₂)
  have e := hs.isExponent_signedTime.const_mul (-δ)
  have e' := hs'.isExponent_signedTime.const_mul (-δ)
  obtain ⟨R₁, g1⟩ := hs.hasSlope_const_mul_signedTime (-δ)
  obtain ⟨R₂, g2⟩ := hs'.hasSlope_const_mul_signedTime (-δ)
  obtain ⟨h5, h6⟩ := h3 δ hδ (lt_min_iff.1 hδ').1 _ e ⟨R₁, g1⟩
  obtain ⟨-, h7⟩ := h4 δ hδ (lt_min_iff.1 hδ').2 _ e' ⟨R₂, g2⟩
  have hd (x) (i) : frameDeriv (m'.frame.pull hj).frame i
      ((fun y => -δ * signedTime m'.ends.time m'.endAt y) ∘ j) x =
        frameDeriv m'.frame.frame i (fun y => -δ * signedTime m'.ends.time m'.endAt y) (j x) :=
    hS.frameDeriv_comp (h2.mem_source x) i (e'.contMDiff.mdifferentiableAt (by simp))
  have e'' : (m'.frame.pull hj).IsExponent
      ((fun y => -δ * signedTime m'.ends.time m'.endAt y) ∘ j) :=
    ⟨e'.contMDiff.comp h2.contMDiff, e'.exists_bound.imp fun C hC x i => (hd x i).symm ▸ hC _ i⟩
  set R := max r (max R₁ R₂)
  have hR : r ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R := by simp [R]
  have hj' : j.trans j.symm = .refl X.Space := by
    refine OpenPartialHomeomorph.ext _ _ h2.symm_apply_apply h2.symm_apply_apply ?_
    rw [OpenPartialHomeomorph.trans_source, h.source_eq, j.symm_source, h.target_eq]
    simp
  have hT : (m'.frame.pull hj).IsPositive m.frame (.refl X.Space) :=
    hj' ▸ hS.isPositive.trans h2.isPositive.symm
  have ho : IsOpen {x | R < m.ends.time x} := isOpen_lt continuous_const hs.contMDiff.continuous
  have hK : IsCompact {x | R < m.ends.time x}ᶜ := by
    rw [compl_ofPred]
    simpa only [not_lt] using hs.isCompact_le R
  have h8 (i) (x) (hx : R < m.ends.time x) : m.frame.frame i x = (m'.frame.pull hj).frame i x := by
    have hx' : x ∈ (j.restr {x | m.ends.time x ≤ r}ᶜ).source := by
      rw [j.restr_source, (hs.isCompact_le r).isClosed.isOpen_compl.interior_eq]
      exact ⟨h2.mem_source x, not_le.2 (hR.1.trans_lt hx)⟩
    rw [← hS.mfderiv_symm_mfderiv (h2.mem_source x) (m.frame.frame i x),
      ← hS.mfderiv_symm_mfderiv (h2.mem_source x) ((m'.frame.pull hj).frame i x)]
    exact congrArg _ ((h2.isIdentification.mfderiv_frame i x hx').trans
      (hS.mfderiv_frame i x (h2.mem_source x)).symm)
  have hF : (trivial m.frame ℝ).IsIdentification (trivial (m'.frame.pull hj) ℝ)
      (.ofSet {x | R < m.ends.time x} ho) :=
    ((MetricFrame.isIdentification_iff_of_eqOn fun x _ => rfl).2 h8).trivial
  have h9 := hasSameIndex_forms (U := fun _ => .refl ℝ ℝ) hT
    (fun _ _ _ _ _ _ => contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)) ho hK hF fun _ _ => rfl
  obtain ⟨h10, h11⟩ := h9.isFredholm_fieldMulL hK (e.memLp_symbolAt (valueSymbol ℝ))
    (e''.memLp_symbolAt (valueSymbol ℝ)) (fun x hx => Finset.sum_congr rfl fun i _ => by
      obtain ⟨l, p, hp, rfl⟩ := hs.exists_map_eq ((hr.trans hR.1).trans_lt hx)
      have hp' : R < endSign ι κ l * p.1 := hx.trans_eq (hs.apply_map l p hp)
      refine congrArg (· • valueSymbol ℝ i) ((hd _ i).trans ((?_ : _ = _).trans
        (g1 l p (hR.2.1.trans_lt hp') i).symm))
      rw [← g2 l p (hR.2.2.trans_lt hp') i]
      exact congrArg _ (h1 l p.1 p.2 (hR.1.trans_lt hp'))) h5
  have h12 := (hS.trivial (V := ℝ)).forms.isFredholm_diracOperator h2.source_eq h2.target_eq
    (e'.memLp_symbolAt (valueSymbol ℝ)) (e''.memLp_symbolAt (valueSymbol ℝ))
    (fun x => Finset.sum_congr rfl fun i _ => congrArg (· • valueSymbol ℝ i) (hd x i)) h10
  have h13 : k' = k := h7.symm.trans (h12.2.trans (h11.trans h6))
  exact h13 ▸ hk'

end Bordism

end FurtherProofs.InstantonKnot
