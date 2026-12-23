/-
Diffeomorphisms of manifolds with a surface of cone angle `π`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeManifold

/-!
# Maps of manifolds with a surface of cone angle `π`

Two orbifolds over a manifold whose projections are branched double covers for the same local
equations are the same: the identity is a local diffeomorphism.  So is a diffeomorphism of manifolds
which carries local equations to local equations up to factors and complex conjugation.

## Main results

* `FurtherProofs.Orbifold.ConeStructure.isLocalDiffeomorphAt`: orbifolds over a manifold.
* `FurtherProofs.Orbifold.ConeManifold.isLocalDiffeomorphAt`: diffeomorphisms of manifolds.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I' Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] {D : ConeStructure J M}

open OrbifoldSpace in
/-- **Orbifolds over a manifold** with the same branched double covers are the same. -/
theorem ConeStructure.isLocalDiffeomorphAt (hX : IsSharp I X) (hY : IsSharp I' Y)
    {j : OpenPartialHomeomorph X Y} {x : X} (hx : x ∈ j.source) {π : X → M} {π' : Y → M}
    (hj : ∀ u ∈ j.source, π' (j u) = π u) (hπ' : InjOn π' j.target)
    (h : D.IsCoverAt I (π ∘ proj) (lift x : Cover I X))
    (h' : D.IsCoverAt I' (π' ∘ proj) (lift (j x) : Cover I' Y)) (hE : finrank ℝ E = finrank ℝ F)
    (hE' : finrank ℝ E' = finrank ℝ F) : IsLocalDiffeomorphAt I I' j x := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h.exists_openPartialHomeomorph h' (by
    simp only [comp_apply, proj_lift, hj x hx]) hE hE'
  have hs := φ.isOpen_inter_preimage (j.open_target.preimage (continuous_proj (I := I') (X := Y)))
  refine hX.isLocalDiffeomorphAt hY (φ := φ.restrOpen _
    ((j.open_source.preimage (continuous_proj (I := I) (X := X))).inter hs))
    (h3.mono inter_subset_left) (h4.mono inter_subset_left) ⟨h1, ?_, h1, ?_⟩ h2 fun u hu =>
      ⟨hu.2.1, hπ' hu.2.2.2 (j.map_source hu.2.1) ((h5 u hu.1).trans (hj _ hu.2.1).symm)⟩
  · rwa [mem_preimage, proj_lift]
  · rw [mem_preimage, mem_preimage, h2, proj_lift]
    exact j.map_source hx

end

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M}
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {K' : Type*}
  [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} [J'.Boundaryless] {M' : Type}
  [TopologicalSpace M'] [ChartedSpace K' M'] [IsManifold J' ∞ M'] [T2Space M']
  [SigmaCompactSpace M'] {D' : ConeStructure J' M'}

/-- **Diffeomorphisms of manifolds** which carry equations to equations are diffeomorphisms of the
orbifolds. -/
theorem ConeManifold.isLocalDiffeomorphAt {ψ : M → M'} {x : M}
    (hψ : IsLocalDiffeomorphAt J J' ∞ ψ x) {k : D.Index} {l : D'.Index} (hk : x ∈ D.source k)
    (hl : ψ x ∈ D'.source l) (h : IsConformalAt J (D'.equation l ∘ ψ) (D.equation k) x) :
    OrbifoldSpace.IsLocalDiffeomorphAt (X := ConeManifold D) (Y := ConeManifold D') 𝓘(ℝ, F)
      𝓘(ℝ, F') ψ x := by
  have hF : finrank ℝ F = finrank ℝ F' :=
    (hψ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  have h1 (y : OrbifoldSpace.Cover 𝓘(ℝ, F) (ConeManifold D)) (hy : OrbifoldSpace.proj y = x) :
      D'.IsCoverAt 𝓘(ℝ, F) (ψ ∘ OrbifoldSpace.proj (X := ConeManifold D)) y := by
    subst hy
    exact (isCoverAt y).postcomp hψ hk hl h
  obtain ⟨Φ, hx, hΦ⟩ := hψ
  let j : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D') := Φ.toOpenPartialHomeomorph
  refine (D'.isLocalDiffeomorphAt isSharp isSharp (j := j) hx (π := ψ) (π' := id)
    (fun u hu => (hΦ hu).symm) (injOn_id _) (h1 _ (OrbifoldSpace.proj_lift _))
      (isCoverAt _) hF rfl).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_source.mem_nhds hx] with u hu using hΦ hu

end FurtherProofs.Orbifold
