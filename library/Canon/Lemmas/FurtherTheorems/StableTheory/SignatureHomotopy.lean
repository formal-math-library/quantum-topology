/-
The signature of a closed manifold under homotopy equivalences.
-/
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.RelativeCohomology.Homotopy

/-!
# The signature under homotopy equivalences

A homotopy equivalence of closed oriented manifolds which carries the fundamental class to the
fundamental class is an isometry of the intersection forms, so the signatures agree.

## Main results

* `FurtherTheorems.StableTheory.isSignature_of_homotopyEquiv`.
-/

open CategoryTheory Module AlgebraicTopology Manifold
open scoped ContinuousMap

noncomputable section

namespace FurtherTheorems.StableTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [BoundarylessManifold I M'] {o' : Manifold.Orientation I M'} {k : ℕ} {s : ℤ}

/-- The cup square of a cocycle vanishes on a boundary. -/
theorem cupSquare_boundary {X : Type} [TopologicalSpace X] {n : ℕ} {S : Set X}
    (φ : relativeCocycles ℝ X ℝ S n) (w : singularChain X (n + n + 1)) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) n n φ.1 φ.1)
      (singularChainBoundary X (n + n + 1) w) = 0 := by
  have h : singularCoboundary ℝ X ℝ (n + n) (cochainCup (LinearMap.mul ℝ ℝ) n n φ.1 φ.1) = 0 :=
    mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 φ.2.2)
  rw [IntersectionForm.linearCombination_singularChainBoundary_real, h,
    Finsupp.linearCombination_zero, LinearMap.zero_apply]

/-- **The signature is invariant** under a homotopy equivalence of closed oriented manifolds which
carries the fundamental class to the fundamental class. -/
theorem isSignature_of_homotopyEquiv (h : IsSignature k o s) (e : M ≃ₕ M')
    {y : singularChain M (2 * k + 2 * k)} {z : singularChain M' (2 * k + 2 * k)}
    (hy : IsFundamentalCycle o y) (hz : IsFundamentalCycle o' z)
    (hw : ∃ w, singularChainBoundary M' (2 * k + 2 * k + 1) w =
      singularChainPush (2 * k + 2 * k) e.toFun y - z) : IsSignature k o' s := by
  obtain ⟨y', Q, hy', hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  obtain ⟨w, hw⟩ := hw
  obtain ⟨v, hv⟩ := hy'.exists_boundary_eq_sub hy
  have hM : I.boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have hM' : I.boundary M' = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have hf : Set.MapsTo e.toFun (I.boundary M) (I.boundary M') := by
    rw [hM]; exact Set.mapsTo_empty _ _
  have hg : Set.MapsTo e.invFun (I.boundary M') (I.boundary M) := by
    rw [hM']; exact Set.mapsTo_empty _ _
  let F := LinearEquiv.ofBijective (relativeCohomology.map ℝ ℝ (2 * k) e.toFun hf)
    (relativeCohomology.bijective_map_of_homotopyEquiv ℝ ℝ (2 * k) e.toFun e.invFun hf hg
      (e.left_inv.elim fun H => ⟨⟨H, fun t => by rw [hM]; exact Set.mapsTo_empty _ _⟩⟩)
      (e.right_inv.elim fun H => ⟨⟨H, fun t => by rw [hM']; exact Set.mapsTo_empty _ _⟩⟩))
  refine isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨z, Q.comp F.toLinearMap, hz, fun φ => ?_, ?_⟩
  · show Q (relativeCohomology.map ℝ ℝ (2 * k) e.toFun hf (Submodule.Quotient.mk φ)) = _
    have h1 := cupSquare_boundary φ w
    rw [hw, map_sub, sub_eq_zero, linearCombination_singularChainPush] at h1
    rw [relativeCohomology.map_mk, hQ, ← h1]
    refine Eq.trans ?_ (congrArg (fun θ => Finsupp.linearCombination ℤ θ y) (funext fun σ =>
      cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom e.toFun)) (LinearMap.mul ℝ ℝ) _ _
        φ.1 φ.1 σ))
    have h2 := cupSquare_boundary (relativeCocycleMap ℝ ℝ (2 * k) e.toFun hf φ) v
    rw [hv, map_sub, sub_eq_zero] at h2
    exact h2.symm
  · have h1 : QuadraticMap.Equivalent (Q.comp F.toLinearMap) Q :=
      ⟨{ F with map_app' := fun _ => rfl }⟩
    have h2 : QuadraticMap.Equivalent (-(Q.comp F.toLinearMap)) (-Q) :=
      ⟨{ F with map_app' := fun _ => rfl }⟩
    rw [h1.sigPos_eq, ← sigPos_neg (Q := Q.comp F.toLinearMap), h2.sigPos_eq, sigPos_neg]

end FurtherTheorems.StableTheory

end
