/-
Pieces of two orbifolds over which the bundles are those of the same Hopf map.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Along

/-!
# Pieces with the same Hopf map

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfAlong.exists_isCovered`: the bundles are
  isomorphic over the pieces.
-/

open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {F₁ : Type*} [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F₁ K} [J.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [FiniteDimensional ℝ F₂] {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ F₂ K'}
  [J'.Boundaryless] {M' : Type*} [TopologicalSpace M'] [ChartedSpace K' M'] [IsManifold J' ∞ M']
  {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}

/-- **Pieces with the same Hopf map** have isomorphic bundles. -/
theorem QuaternionBundle.IsHopfAlong.exists_isCovered {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {o : Manifold.Orientation J M} {o' : Manifold.Orientation J' M'}
    {ψ : M → ℂ × ℂ} {ψ' : M' → ℂ × ℂ} {j : OpenPartialHomeomorph M X}
    {j' : OpenPartialHomeomorph M' X'} (h : F.IsHopfAlong o ψ j) (h' : F'.IsHopfAlong o' ψ' j')
    {g : OpenPartialHomeomorph M M'} (hg : ContMDiffOn J J' ∞ g g.source)
    (hg' : ContMDiffOn J' J ∞ g.symm g.target) (hψ : ∀ x ∈ g.source, ψ' (g x) = ψ x)
    (ho : ∀ x ∈ g.source, o.PreservesAt o' g x) : ∃ V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, V x (p * q) = V x p * V x q) ∧ T.IsPositive T' (j.symm.trans (g.trans j')) ∧
        F.IsCovered F'.toMetricBundle (j.symm.trans (g.trans j')) V := by
  obtain ⟨_, T₁, F₁, U, V, hF, hT, hV, hj⟩ := h
  obtain ⟨_, T₂, F₂, U', V', hF', hT', hV', hj'⟩ := h'
  have h1 {A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hA : ∀ p q, A (p * q) = A p * A q) (p q : ℍ[ℝ]) :
      A.symm (p * q) = A.symm p * A.symm q := A.injective (by simp [hA])
  refine ⟨_, fun x p q => ?_, hT.symm.trans ((hF.isOver.isPositive hF'.isHopfMap hF'.isHopfSpace
    hF.isHopfSpace hF'.isOver hg hg' hψ ho).trans hT'), hj.symm.trans
      ((hF.toIsHopfBy.isCovered hF'.isHopfMap hF'.isHopfSpace hF.isHopfSpace hF'.toIsHopfBy hg hg'
        hψ).trans hj')⟩
  simp [h1 (hV _), h1 (hF.map_mul _), hF'.map_mul, hV']

end FurtherProofs.Orbifold
