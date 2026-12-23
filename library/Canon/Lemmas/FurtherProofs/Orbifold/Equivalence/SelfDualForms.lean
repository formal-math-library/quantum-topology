/-
Equivalences of bundles of functions and self-dual forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameMatrix

/-!
# Equivalences of bundles of functions and self-dual forms

A diffeomorphism of oriented orbifolds carries functions and self-dual forms to such.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isEquivalence`: the equivalence of bundles.
-/

open scoped Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [OrbifoldSpace I' X'] {T : MetricFrame I X 4}
  {T' : MetricFrame I' X' 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X}

/-- **Bundles of functions and self-dual forms.**  A diffeomorphism which keeps the orientation is
covered by an isomorphism of the bundles, if they consist of functions and self-dual forms wherever
the diffeomorphism is not an identification. -/
theorem exists_isEquivalence (hs : j.source = univ) (ht : j.target = univ) (hj : T'.IsPositive T j)
    {O' : Set X'} {hO' : IsOpen O'}
    (h' : T'.selfDualAlgebra.AgreesAlong F'.toMetricBundle (.ofSet O' hO'))
    {O : Set X} {hO : IsOpen O}
    (h : T.selfDualAlgebra.AgreesAlong F.toMetricBundle (.ofSet O hO))
    {U : Set X'} {hU : IsOpen U}
    (hi : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen U hU))
    (hOU : ∀ x ∉ U, x ∈ O' ∧ j x ∈ O) {K : Set X'} (hK : IsCompact K) (hKU : Kᶜ ⊆ U) :
    ∃ V, F'.IsEquivalence F j V K := by
  obtain ⟨V, h1, h2, h3⟩ := hj.exists_isCovered_selfDualAlgebra
  have h4 {x : X'} (hx : x ∈ U) : V x = .refl ℝ ℍ[ℝ] := by
    obtain ⟨e, he⟩ := hi x ⟨hs ▸ mem_univ x, hx⟩
    refine h3 x (hs ▸ mem_univ x) e (he.toIsLift.congr fun y hy => ⟨hs ▸ mem_univ _, rfl⟩) ?_
    rw [he.toFrameLift.derivMatrix_eq_one]
    exact .one
  refine ⟨V, hs, ht, hj, .of_forall fun x hx => ?_, h1, hK, ?_, fun {x} hx => h4 (hKU hx)⟩
  · by_cases hxU : x ∈ U
    · refine ⟨_, ?_, j.restrOpen U hU, ⟨hx, hxU⟩, .rfl, hi.isCovered⟩
      filter_upwards [hU.mem_nhds hxU] with y hy using (h4 hy).symm
    · obtain ⟨h5, h6⟩ := hOU x hxU
      have h7 := h'.isCovered.symm.trans (h2.trans h.isCovered)
      refine ⟨_, ?_, _, ?_, ?_, h7⟩
      · exact .of_forall fun y => LinearIsometryEquiv.ext fun p => rfl
      · exact ⟨h5, hx, h6⟩
      · exact .rfl
  · exact (hi.restrOpen hK.isClosed.isOpen_compl).of_eqOnSource ⟨by
      rw [j.restr_source, hK.isClosed.isOpen_compl.interior_eq]
      exact ((inter_assoc _ _ _).trans (congrArg _ (inter_eq_right.2 hKU))).symm, fun _ _ => rfl⟩

end FurtherProofs.Orbifold.QuaternionBundle
