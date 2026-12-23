/-
The complex orientation of an operator over a bifold on weighted Sobolev spaces.
-/
import Canon.Lemmas.TopologicalTheories.Excision.OrientingStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SectionMaps
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.ComplexFramings
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.WeightedLines

/-!
# Complex orientations on weighted Sobolev spaces

A unit vector field makes the weighted Sobolev spaces of sections over the cylinder on a closed
bifold complex vector spaces.  So a complex linear operator has a complex orientation of its
determinant line there.  It is the complex orientation on the smooth sections.

## Main definition

* `FurtherProofs.Orbifold.Official.sobolevI`: the complex structure.

## Main results

* `FurtherProofs.Orbifold.Official.sobolevI_sobolevI`: it squares to minus one.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.eventually_extend_classI`: complex linear
  operators.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.eventually_isComplexOrientation_iff`: the
  complex orientations.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Module UniformSpace InstantonWeb InstantonFloer.Admissible
open FarTopology.Excision (OrbifoldField orientingI orientingI_orientingI pairIHom pairI_pairI)
open Supplements (unitFieldEquiv)
open Supplements.DeterminantLine (IsComplexOrientation IsInducedBy Line
  isInducedBy_iff_isComplexOrientation)
open FurtherProofs.InstantonKnot.Official (ActsOnValues IsSectionMap actsOnValues_pairI
  pairI_mem_testSections sobolevSubmodule testSections_subset testSubmodule)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

section Structure

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} (ξ : OrbifoldField g)

/-- The complex structure acts on the values. -/
private theorem actsOnValues_field : ActsOnValues fun (u : FramePairPath A) t => ξ.pairI (u t) :=
  actsOnValues_pairI (unitFieldEquiv.symm ξ)

/-- The complex structure on sections up to null sets. -/
def classI : SectionClass A →ₗ[ℝ] SectionClass A :=
  (nullPaths A).mapQ _ ((pairIHom ξ).compLeft ℝ) fun u hu i => by
    obtain ⟨T, -, hT⟩ := actsOnValues_field ξ
    filter_upwards [hu i] with p hp
    exact (hT u i p).trans ((congrArg (T i p) hp).trans (map_zero _))

variable (ho : A.IsOriented) {P : BifoldBundle A} {ε : ℝ} {k : ℕ}

include ho

/-- The complex structure is continuous for the Sobolev norms. -/
private theorem isSectionMap_pairI : IsSectionMap P P ((pairIHom ξ).compLeft ℝ) :=
  ActsOnValues.isSectionMap (actsOnValues_field ξ) fun _ h =>
    pairI_mem_testSections ho (unitFieldEquiv.symm ξ) h

/-- The complex structure keeps the Sobolev spaces. -/
theorem classI_mem {u : SectionClass A} (hu : u ∈ sobolevSpace P ε k) :
    classI ξ u ∈ sobolevSpace P ε k := by
  obtain ⟨v, φ, rfl, hφ, hv⟩ := hu
  exact ⟨_, _, rfl, fun n => (isSectionMap_pairI ξ ho).mem_testSections (hφ n),
    (isSectionMap_pairI ξ ho).tendsToIn (.inr hφ) hv⟩

/-- The complex structure squares to minus one on the Sobolev spaces. -/
theorem classI_classI {u : SectionClass A} (hu : u ∈ sobolevSpace P ε k) :
    classI ξ (classI ξ u) = -u := by
  obtain ⟨v, φ, rfl, hφ, hv⟩ := hu
  have h := isSectionMap_pairI (P := P) ξ ho
  refine (Submodule.Quotient.eq _).2 fun i => ?_
  filter_upwards [hv.1 i, h.ae_tendsto (h.ae_tendsto hv.1) i] with p h1 h2
  have h3 (n : ℕ) : (pairIHom ξ).compLeft ℝ ((pairIHom ξ).compLeft ℝ (φ n)) = -φ n :=
    funext fun t => pairI_pairI ξ ((hφ n).1 t)
  simp only [h3] at h2
  exact sub_eq_zero.2 (tendsto_nhds_unique h2 h1.neg)

variable (P) in
/-- **The complex structure** of a unit vector field on the weighted Sobolev spaces. -/
def sobolevI [CompactSpace M] (ε : ℝ) (k : ℕ) :
    sobolevSubmodule P ε k →ₗ[ℝ] sobolevSubmodule P ε k :=
  (classI ξ).restrict fun _ => classI_mem ξ ho

/-- **The complex structure** squares to minus one. -/
theorem sobolevI_sobolevI [CompactSpace M] (u : sobolevSubmodule P ε k) :
    sobolevI ξ ho P ε k (sobolevI ξ ho P ε k u) = -u :=
  Subtype.ext (classI_classI ξ ho u.2)

end Structure

namespace IsSlidingFamily

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair g ho hA hB) →L[ℝ]
    Completion (SmoothPair g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A} [IsManifold I ∞ M]
  [BoundarylessManifold I M] (h : IsSlidingFamily g ho hA hB K D)

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

include h

/-- The operators on the Sobolev spaces are limits of those on smooth sections. -/
private theorem eventually_isImage_iff : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p q : EReal)
    {u w : SectionClass A}, u ∈ sobolevSpace P δ 1 →
      (IsImage P δ (D p q) u w ↔ w = extend P δ (D p q) u) := by
  obtain ⟨hT, -⟩ := id h
  have hΦ := isSlowSpace_referenceOperator hT
  filter_upwards [self_mem_nhdsWithin, h.eventually_realises_fasterSpaces hΦ]
    with δ hδ h1 p q u w hu
  obtain ⟨J, c, h₀, h₁, hJ, -⟩ := exists_isCompletion (P := P) g ho hA hB δ
  have hD (φ) (hφ : φ ∈ testSections P) := h.mem_testSections p q hφ
  have hL (φ : testSubmodule P) := (((h1 hδ p q).2.eq_iff (jetValue_testSection hΦ hδ (hJ φ))
    ⟨D p q φ, testSections_subset_fasterPart hΦ (hD φ φ.2)⟩).1 rfl).trans
      (jetValue_testSection hΦ hδ (hJ ⟨_, hD φ φ.2⟩)).symm
  obtain ⟨x, rfl⟩ := h₁.range_eq.ge hu
  rw [h₁.extend_eq h₀ hD hL]
  exact h₁.isImage_iff h₀ hD hL x w

variable (ξ : OrbifoldField g) {p q : EReal}

/-- **Complex linear operators** are complex linear on the Sobolev spaces. -/
theorem eventually_extend_classI (hD : ∀ φ ∈ testSections P,
      D p q (fun t => ξ.pairI (φ t)) = fun t => ξ.pairI (D p q φ t)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ sobolevSpace P ε 1,
      extend P ε (D p q) (classI ξ u) = classI ξ (extend P ε (D p q) u) := by
  filter_upwards [h.eventually_isImage_iff] with ε h1 u hu
  refine ((h1 p q (classI_mem ξ ho hu)).1 ?_).symm
  obtain ⟨v, v', φ, rfl, hv', hφ, h2, h3⟩ := (h1 p q hu).2 rfl
  have hF := isSectionMap_pairI (P := P) ξ ho
  refine ⟨_, _, _, rfl, congrArg (classI ξ) hv', fun n => hF.mem_testSections (hφ n),
    hF.tendsToIn (.inr hφ) h2, ?_⟩
  have h4 := hF.tendsToIn (.inl rfl) h3
  exact (funext fun n => hD _ (hφ n) : (fun n => D p q ((pairIHom ξ).compLeft ℝ (φ n))) =
    fun n => (pairIHom ξ).compLeft ℝ (D p q (φ n))) ▸ h4

/-- **The complex orientation on the Sobolev spaces** is that on the smooth sections, for a complex
linear operator. -/
theorem eventually_isComplexOrientation_iff (hD : ∀ u ∈ weightedSections P,
      D p q (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (D p q u t))
    (L : IsLinearMap ℝ fun u : orientingSubmodule P => D p q u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (L' : IsLinearMap ℝ fun u : sobolevSubmodule P ε 1 => extend P ε (D p q) u)
        (e : Ray ℝ (Line L (orientingSubmodule P)) ≃ Ray ℝ (Line L' (sobolevSubmodule P ε 0))),
        (∀ b, IsFraming P (D p q) b → ∀ o, IsInducedBy b o ↔ IsInducedBy (classBorder b) (e o)) →
          ∀ o, IsComplexOrientation (orientingI ξ ho P) (orientingI ξ ho P) o ↔
            IsComplexOrientation (sobolevI ξ ho P ε 1) (sobolevI ξ ho P ε 0) (e o) := by
  refine (h.exists_isComplexFraming (unitFieldEquiv.symm ξ) hD).elim fun c hc => ?_
  have h1 := (h.isComplexFraming_iff (unitFieldEquiv.symm ξ) p q).1 hc
  have h2 (u : SectionClass A) : mapClass (fun u t => ξ.pairI (u t)) u = classI ξ u :=
    congrArg (classI ξ) (Quotient.out_eq u)
  filter_upwards [hc.2, h.eventually_extend_classI ξ fun φ hφ => hD φ (testSections_subset hφ)]
    with ε h3 h4 L' e he o
  have h5 : IsInducedBy c o ↔ IsComplexOrientation (orientingI ξ ho P) (orientingI ξ ho P) o :=
    isInducedBy_iff_isComplexOrientation (K' := (pairIHom ξ).compLeft ℝ) (fun _ => rfl)
      (fun _ => rfl) (orientingI_orientingI ξ ho) (orientingI_orientingI ξ ho) (fun _ => rfl) hD
        h1.2 o
  have h6 : IsInducedBy (classBorder c) (e o) ↔
      IsComplexOrientation (sobolevI ξ ho P ε 1) (sobolevI ξ ho P ε 0) (e o) :=
    isInducedBy_iff_isComplexOrientation (K' := classI ξ) (fun u => h2 u) (fun u => h2 u)
      (sobolevI_sobolevI ξ ho) (sobolevI_sobolevI ξ ho) (fun _ => rfl)
        (fun u hu => (congrArg (extend P ε (D p q)) (h2 u)).trans (h4 u hu)) h3 (e o)
  exact h5.symm.trans ((he c hc.isFraming.1 o).trans h6)

end IsSlidingFamily

end FurtherProofs.Orbifold.Official
