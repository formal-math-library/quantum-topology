/-
The slices of a bifold with collars of tori.
-/
import Canon.Lemmas.FurtherProofs.Excision.Division
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CoveredAt
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Collared
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldDual
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree

/-!
# Slices of bifolds with collars

A bundle over a closed bifold of dimension three is a disjoint union of slices.  If the bifold has
collars of two copies of a surface, along which the two-form of the unit vector field is the area
form, then the slices have collars.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldSlice.Division.isFormNear`: the two-form of the field.
* `FurtherProofs.Orbifold.Official.BifoldSlice.Division.isDivision`: the bifold in slices.
* `FurtherProofs.Orbifold.Official.BifoldSlice.Division.isCollared`: **the collars.**
-/

open scoped Manifold Quaternion
open Set
open FarTopology.Excision (OrbifoldField)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldSlice.Division

open Join

variable {N : BifoldSlice} {ξ : OrbifoldField N.metric} {S : SliceTerm N.quaternions}
  {O : Set N.Slice} {ι : Type} (D : N.Division ξ S O ι)

/-- **The two-form of the field** gives the one-forms of the slices. -/
theorem isFormNear (k : ι) (p : ℝ × (D.slice k).Space) :
    (D.symmetry k).IsFormNear N.frame.cylinder (Prod.map id (D.part k))
      (fieldDual N.convex_domain ξ) p := by
  have h0 := D.hasParts.isClopenPart k
  have h1 := MetricFrame.IsIdentification.cylinder
    (MetricBundle.IsIdentification.toIsIdentification h0.isIdentification)
  refine fun j hp hj _ => ⟨_, (MetricFrame.IsIdentification.isPulledBackAt h1
    ⟨mem_univ _, h0.mem_source p.2⟩).congr hp hj,
    fun i => dualForm_zero _ i, fun i => (congrFun (selfDual_dualForm _) i).trans ?_⟩
  have h2 := D.hasParts.toFun_unitForm k p.2
  rw [D.unitForm_eq] at h2
  exact (congrArg (fun v => v i) (h2.trans (toFun_unitForm ξ S _))).symm

/-- The same in an orbifold which contains a part of the cylinder. -/
theorem isFormNear_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
    {i : OpenPartialHomeomorph (ℝ × N.Slice) M} (hi : N.frame.cylinder.IsPositive T i)
    {θ : M → Matrix (Fin 4) (Fin 4) ℝ} (k : ι) {p : ℝ × (D.slice k).Space}
    (hp : (p.1, D.part k p.2) ∈ i.source) (hθ : IsPulledBackAt N.frame.cylinder T i θ
      (p.1, D.part k p.2) (fieldDual N.convex_domain ξ (p.1, D.part k p.2))) :
    (D.symmetry k).IsFormNear T (fun q => i (q.1, D.part k q.2)) θ p :=
  (D.isFormNear k p).comp (continuousAt_id.prodMap
    ((D.part k).continuousAt ((D.hasParts.isClopenPart k).mem_source p.2))) hp hi hθ

variable {m : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hm : ∀ y p q, m y (p * q) = m y p * m y q)
include hm

/-- **The bifold consists of the slices**, also with an isomorphic bundle. -/
theorem isDivision {T : MetricFrame (𝓡 3) N.Slice 3} {F : QuaternionBundle T}
    (hT : N.frame.IsPositive T (.refl N.Slice))
    (hF : N.quaternions.IsCovered F.toMetricBundle (.refl _) m) :
    IsDivision D.slice F (fun k => D.part k) fun k x => m (D.part k x) where
  isCoveredAt k x := by
    have h1 := D.hasParts.isClopenPart k
    have h2 := ((MetricBundle.IsIdentification.agreesAlong h1.isIdentification).agreesAt
      (h1.mem_source x)).isCoveredAt
    exact (hF.isCoveredAt hT (mem_univ (D.part k x))).trans h2 rfl
  map_mul k x := hm _
  bijective := by
    refine ⟨fun p q h => D.hasParts.bijective.1 (Sigma.ext rfl (heq_of_eq h)), fun y => ?_⟩
    obtain ⟨p, hp⟩ := D.hasParts.bijective.2 ⟨0, y⟩
    exact ⟨p, eq_of_heq (Sigma.mk.inj_iff.1 hp).2⟩

/-- **The slices have collars**, if the two-form of the field is the area form along them. -/
theorem isCollared {F : QuaternionBundle N.frame}
    (hF : N.quaternions.IsCovered F.toMetricBundle (.refl _) m) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {Q : Type} [TopologicalSpace Q]
    [OrbifoldSpace J Q] {TQ : MetricFrame J Q 2} {G : QuaternionBundle TQ}
    {u : Bool → OpenPartialHomeomorph (ℝ × Q) N.Slice} (hu : IsPair u)
    (hG : ∀ o, G.cylinder.AgreesAlong F.toMetricBundle (u o)) (hO : O = {y | ∀ o s, u o (0, s) ≠ y})
    (ht : ∀ o p, IsPulledBackAt TQ.cylinder.cylinder N.frame.cylinder (tube (u o))
      (fieldDual N.convex_domain ξ) p areaForm) :
    IsCollared G F u D.symmetry (fun k => D.part k) (fun k x => m (D.part k x))
      (fieldDual N.convex_domain ξ) where
  isPair := hu
  agreesAlong := hG
  isDivision := D.isDivision hm (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive hF
  group_eq k := by
    subst hO
    exact D.group_eq k
  isOrientingForm := isOrientingForm_fieldDual _ _ N.isOriented
  isPulledBackAt := ht
  isFormNear := D.isFormNear

end FurtherProofs.Orbifold.Official.BifoldSlice.Division
