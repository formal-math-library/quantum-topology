/-
Conjugations of the boundary operator as linear equivalences that keep degrees.
-/
import Canon.Lemmas.FurtherNotions.BVBFVTests.BoundaryConjugation

/-!
# Conjugations of the boundary operator as linear equivalences

A conjugation of the boundary operator is a linear equivalence of the formal functionals symmetric
in the letters, and it keeps degrees in both directions.

## Main results

* `FurtherNotions.BVBFVTests.hasDegree_of_isBoundaryConjugation`: a functional has the degree of its
  image.
* `FurtherNotions.BVBFVTests.exists_linearEquiv_of_isBoundaryConjugation`.
* `FurtherNotions.BVBFVTests.exists_inverse_of_isBoundaryConjugation`: the inverse is a conjugation.
-/

open BVBFV
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.BVBFVTests

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} [T2Space N] [CompactSpace N] {G : GaugeData n M N}
  {V : Interaction n M ι}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {oN : Manifold.Orientation (𝓡 n) N}
  {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
    List ((G.boundaryData η).variables ι).Point → StateRing}

/-- The functionals of degree `m`. -/
def degreeSubmodule (W : GradedSpace) (m : ℤ) : Submodule StateRing (List W.Point → StateRing) where
  carrier := {F | HasDegree m F}
  add_mem' hF hF' l hl := (congrArg₂ (· + ·) (hF l hl) (hF' l hl)).trans (add_zero 0)
  zero_mem' _ _ := rfl
  smul_mem' a _ hF l hl := (congrArg (a * ·) (hF l hl)).trans (mul_zero a)

/-- A conjugation of the boundary operator **keeps degrees in both directions**. -/
theorem hasDegree_of_isBoundaryConjugation (hu : IsBoundaryConjugation G η V oN u)
    {F : List ((G.boundaryData η).variables ι).Point → StateRing}
    (hF : F ∈ symmetricFunctionals ι (G.boundaryData η)) {m : ℤ} (h : HasDegree m (u F)) :
    HasDegree m F := by
  let S := symmetricFunctionals ι (G.boundaryData η)
  have hS : IsUnipotentOn u (S ⊓ degreeSubmodule _ m) :=
    { map_mem := fun F hF => ⟨⟨(hu F hF.1.1 hF.1.2).1, (hu F hF.1.1 hF.1.2).2.1⟩,
        (hu F hF.1.1 hF.1.2).2.2.2.2.1 m hF.2⟩
      map_add := fun F hF F' hF' => (hu F hF.1.1 hF.1.2).2.2.1 F' hF'.1.1 hF'.1.2
      map_smul := fun F hF => (hu F hF.1.1 hF.1.2).2.2.2.1
      coeff_zero := fun F hF => (hu F hF.1.1 hF.1.2).2.2.2.2.2.1
      mem_of_X_smul_mem := fun F hF => ⟨mem_symmetricFunctionals_of_X_smul_mem hF.1,
        fun l hl => PowerSeries.X_mul_cancel ((hF.2 l hl).trans (mul_zero _).symm)⟩
      seriesSum_mem := fun F hF => ⟨seriesSum_mem_symmetricFunctionals fun k => (hF k).1,
        fun l hl => PowerSeries.ext fun j => by
          simp [seriesSum, (hF _).2 l hl]⟩ }
  have hb := bijOn_of_isBoundaryConjugation hu
  obtain ⟨F', hF', h'⟩ := hS.surjOn ⟨hb.mapsTo hF, h⟩
  exact hb.injOn hF'.1 hF h' ▸ hF'.2

/-- **A conjugation of the boundary operator is a linear equivalence** of the formal functionals
symmetric in the letters, of degree zero in both directions. -/
theorem exists_linearEquiv_of_isBoundaryConjugation (hu : IsBoundaryConjugation G η V oN u) :
    ∃ U : symmetricFunctionals ι (G.boundaryData η) ≃ₗ[StateRing]
        symmetricFunctionals ι (G.boundaryData η),
      (∀ F, (U F).1 = u F.1) ∧ ∀ F m, HasDegree m (U F).1 ↔ HasDegree m F.1 := by
  have hb := bijOn_of_isBoundaryConjugation hu
  let U : symmetricFunctionals ι (G.boundaryData η) →ₗ[StateRing]
      symmetricFunctionals ι (G.boundaryData η) :=
    { toFun := fun F => ⟨u F.1, hb.mapsTo F.2⟩
      map_add' := fun F F' => Subtype.ext ((hu F.1 F.2.1 F.2.2).2.2.1 F'.1 F'.2.1 F'.2.2)
      map_smul' := fun a F => Subtype.ext ((hu F.1 F.2.1 F.2.2).2.2.2.1 a) }
  refine ⟨LinearEquiv.ofBijective U ⟨fun F F' h => Subtype.ext (hb.injOn F.2 F'.2
    (congrArg Subtype.val h)), fun F => ?_⟩, fun _ => rfl, fun F m =>
      ⟨hasDegree_of_isBoundaryConjugation hu F.2, (hu F.1 F.2.1 F.2.2).2.2.2.2.1 m⟩⟩
  obtain ⟨F', hF', h⟩ := hb.surjOn F.2
  exact ⟨⟨F', hF'⟩, Subtype.ext h⟩

/-- **The inverse of a conjugation of the boundary operator is a conjugation**, if the operator
keeps the functionals. -/
theorem exists_inverse_of_isBoundaryConjugation (hu : IsBoundaryConjugation G η V oN u)
    (hΩ : ∀ F ∈ symmetricFunctionals ι (G.boundaryData η),
      boundaryOperator V (G.boundaryData G.eta) oN F ∈ symmetricFunctionals ι (G.boundaryData η)) :
    ∃ v, IsBoundaryConjugation { G with eta := η } G.eta V oN v ∧
      (∀ F ∈ symmetricFunctionals ι (G.boundaryData η), v (u F) = F) ∧
      ∀ F ∈ symmetricFunctionals ι (G.boundaryData η), u (v F) = F := by
  have hb := bijOn_of_isBoundaryConjugation hu
  set S := symmetricFunctionals ι (G.boundaryData η)
  let v := Function.invFunOn u S
  have hv : ∀ F ∈ S, v F ∈ S := fun F hF => Function.invFunOn_mem (hb.surjOn hF)
  have huv : ∀ F ∈ S, u (v F) = F := fun F hF => Function.invFunOn_eq (hb.surjOn hF)
  have hvu : ∀ F ∈ S, v (u F) = F := fun F hF =>
    hb.injOn (hv _ (hb.mapsTo hF)) hF (huv _ (hb.mapsTo hF))
  refine ⟨v, fun F hF hw => ?_, hvu, huv⟩
  have hF' : F ∈ S := ⟨hF, hw⟩
  have h := hu (v F) (hv F hF').1 (hv F hF').2
  refine ⟨(hv F hF').1, (hv F hF').2, fun F₁ hF₁ hw₁ => ?_, fun a => ?_, fun m hm => ?_,
    fun l => ?_, ?_⟩
  · have hF₁' : F₁ ∈ S := ⟨hF₁, hw₁⟩
    exact (congrArg v ((congrArg₂ (· + ·) (huv F hF') (huv F₁ hF₁')).symm.trans
      (h.2.2.1 _ (hv F₁ hF₁').1 (hv F₁ hF₁').2).symm)).trans
        (hvu _ (S.add_mem (hv F hF') (hv F₁ hF₁')))
  · exact (congrArg v ((congrArg (a • ·) (huv F hF')).symm.trans (h.2.2.2.1 a).symm)).trans
      (hvu _ (S.smul_mem a (hv F hF')))
  · exact hasDegree_of_isBoundaryConjugation hu (hv F hF') ((huv F hF').symm ▸ hm)
  · exact (h.2.2.2.2.2.1 l).symm.trans (congrArg (fun f => PowerSeries.coeff 0 (f l)) (huv F hF'))
  · refine Eq.trans ?_ (hvu _ (hΩ _ (hv F hF')))
    exact congrArg v (h.2.2.2.2.2.2.trans (congrArg _ (huv F hF'))).symm

end FurtherNotions.BVBFVTests
