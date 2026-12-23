/-
Forms of surfaces on a four-manifold with ends can be integrated over solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SeenForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.EndField

/-!
# Surfaces on four-manifolds with ends

Let the parts of the ends after some time belong to fields of connections of the slices.  The form
of a surface up to the time `D` sees the connections up to this time only, so that it can be
integrated over solutions.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SliceFields.surfaceForm θ β D`: the form of a
  surface which is dual to `β`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SliceFields.surfaceForm_apply`: its values.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SliceFields.exists_isIntegrand`: it can be
  integrated.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SliceFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {a b : ℝ}
  (θ : W.SliceFields a b) (β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) {D : ℝ}
  (hD : b ≤ D)

/-- The two-form of the surface which is dual to `β`, up to the time `D`. -/
def surfaceForm : SectionForm M FormSpace 2 :=
  F.seenForm {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a D)} {x | W.time x ≤ D}
    ((θ.field D hD).surfaceForm β)

variable {β} (hβD : tsupport β ⊆ {x | W.time x < D})
include hβD

private theorem isSeenOn_surfaceForm :
    F.IsSeenOn {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a D)} {x | W.time x ≤ D}
      ((θ.field D hD).surfaceForm β) := by
  have hτ := W.isEndSystem.contMDiff.continuous
  have h1 : {x | W.time x < D} ⊆ {x | W.time x ≤ D} := ofPred_subset_ofPred.2 fun x => le_of_lt
  exact ConnectionField.isSeenOn_surfaceForm (isOpen_lt hτ continuous_const)
    (fun x hx => (θ.seesOnly D hD x hx).trans h1) hβD
      (hβD.trans (interior_maximal h1 (isOpen_lt hτ continuous_const)))

/-- The values of the form of a surface. -/
theorem surfaceForm_apply {A : M → FormSpace} (hA : F.IsConnection A)
    (hA' : A ∈ W.irreducibleOn (Ioo a D)) {v : Fin 2 → M → FormSpace}
    (hv : ∀ i, F.IsConnection (v i)) :
    θ.surfaceForm β hD A v = (θ.field D hD).surfaceForm β A v :=
  seenForm_apply (θ.isSeenOn_surfaceForm hD hβD) ⟨hA, hA'⟩ hv

/-- **Forms of surfaces can be integrated** over solutions. -/
theorem exists_isIntegrand [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] (ha : 0 ≤ a)
    (hβ : IsBivector T β) {S : Set (M → FormSpace)}
    (hS : ∀ A ∈ S, F.IsNeighbourhood (W.irreducibleOn (Icc a D)) A) :
    ∃ Ω', F.IsIntegrand S (θ.surfaceForm β hD) Ω' := by
  have hτ := W.isEndSystem.contMDiff.continuous
  have hO : IsOpen {x | W.time x < D} := isOpen_lt hτ continuous_const
  have h1 : {x | W.time x < D} ⊆ {x | W.time x ≤ D} := ofPred_subset_ofPred.2 fun x => le_of_lt
  have h𝒟 (A) (hA : A ∈ {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a D)}) (u)
      (hu : u ∈ F.gaugeGroup) : F.gaugeTransform u A ∈
        {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a D)} := by
    refine ⟨hA.1.gaugeTransform hu, fun k t ht => ?_⟩
    have h3 (y) : (ε k * t, y) ∈ (W.endAt k).map.source := ((W.endAt k).mem_source_map _).2 (by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
      exact ha.trans_lt ht.1)
    rw [sliceForm_gaugeTransform (W.endAt k).isIdentification h3 hu.1]
    exact mem_irreducibles_gaugeTransform (hA.2 k t ht)
      (mem_gaugeGroup_slice (W.endAt k).isIdentification h3 hu)
  have h2 : tsupport ((MetricBundle.trivial T ℝ).forms.divergence β) ⊆ tsupport β := by
    refine closure_minimal (fun x hx => by_contra fun hx' => hx ?_) (isClosed_tsupport β)
    exact (congrArg traceForm (MetricBundle.gradient_eq_zero_of_notMem_tsupport hx')).trans
      (map_zero traceForm)
  exact ⟨_, isIntegrand_seenForm (W.isEndSystem.isCompact_le D) (fun A hA => ⟨hA.1, h𝒟 A hA⟩)
    (ConnectionField.isExtDeriv_surfaceForm hO hβD hβ)
    (ConnectionField.isBasic_surfaceForm hO hβD h𝒟)
    ((ConnectionField.isBasic_curveForm hO (h2.trans hβD) h𝒟).const_smul _)
    (θ.isSeenOn_surfaceForm hD hβD) (fun A A' v v' hA hA' hv hv' h h' => congrArg ((-2 : ℝ) • ·)
      (ConnectionField.isSeenOn_curveForm hO (fun x hx => (θ.seesOnly D hD x hx).trans h1)
        (h2.trans hβD) ((h2.trans hβD).trans h1) hA hA' hv hv' h h')) fun A hA => by
    obtain ⟨K, hK, m, δ, hδ, h⟩ := hS A hA
    exact ⟨K, hK, m, δ, hδ, fun B hB hBA => ⟨hB, fun k t ht => h B hB hBA k t ⟨ht.1.le, ht.2.le⟩⟩⟩⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SliceFields
