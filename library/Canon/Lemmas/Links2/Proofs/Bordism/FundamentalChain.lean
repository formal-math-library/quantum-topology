/-
Fundamental chains of the bordisms of the proofs and of the official bordisms.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Lemmas.FiniteGauge.CylinderPhase
import Canon.Lemmas.Links2.Proofs.Bordism.Structure

/-!
# Fundamental chains of bordisms

The manifold of a bordism of the proofs from `X` to `Y` is that of the official bordism, with the
sign `(-1) ^ m` on the orientation, for ends of dimension `m`.  So a chain is a fundamental chain in
the proofs exactly when the same chain with this sign is an official one.

## Main definitions

* `Published2.Links.Bordism.officialChain`: a chain of a bordism as a chain of the official bordism.

## Main results

* `Published2.Links.Bordism.isFundamentalCycle_officialChain_iff`: the fundamental chains are the
  same up to the sign.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Module

noncomputable section

namespace Published2.Links.Bordism

section Push

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M M' : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- A diffeomorphism of manifolds over two models that preserves the orientations and the boundary
carries fundamental cycles to fundamental cycles. -/
theorem isFundamentalCycle_push (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ)
    (hb : ∀ x, I'.IsBoundaryPoint (ψ x) ↔ I.IsBoundaryPoint x) {n : ℕ} (hn : finrank ℝ E' = n)
    {z : singularChain M n} (hz : Manifold.IsFundamentalCycle o z) :
    Manifold.IsFundamentalCycle o' (singularChainPush n ⟨ψ, ψ.continuous⟩ z) := by
  obtain ⟨hn', hbd, hloc⟩ := hz
  have hi : ∀ x, I'.IsInteriorPoint (ψ x) ↔ I.IsInteriorPoint x := fun x => by
    rw [I'.isInteriorPoint_iff_not_isBoundaryPoint, I.isInteriorPoint_iff_not_isBoundaryPoint, hb]
  refine ⟨hn, ?_, fun x' hx' => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ (fun x hx => (hb x).2 hx) hbd
  · obtain ⟨x, rfl⟩ := ψ.surjective x'
    have hx := (hi x).1 hx'
    exact Manifold.IsLocalCycleAt.push hn' (⟨ψ, ψ.continuous⟩ : C(M, M')) hx hx'
      (ψ.mdifferentiable (by simp) x) (hψ x) (fun y hy => ψ.injective hy) (hloc x hx)

end Push

open Unoriented.BordismB (collarCoords collarCoords_inr_zero)

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m} (W : Canon.Bordism X Y)

/-- The identity from a bordism to the official one as a continuous map. -/
def officialMap : C(W.carrier, (official W).carrier) :=
  ⟨officialDiffeomorph W, (officialDiffeomorph W).continuous⟩

/-- The identity from the official bordism to the bordism as a continuous map. -/
def officialMapSymm : C((official W).carrier, W.carrier) :=
  ⟨(officialDiffeomorph W).symm, (officialDiffeomorph W).symm.continuous⟩

/-- Carrying a chain along a homeomorphism and back gives the chain. -/
theorem push_push_of_leftInverse {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {n : ℕ}
    {f : C(M, N)} {g : C(N, M)} (h : Function.LeftInverse g f) (z : singularChain M n) :
    singularChainPush n g (singularChainPush n f z) = z := by
  rw [← singularChainPush_comp, show g.comp f = ContinuousMap.id M from ContinuousMap.ext h,
    singularChainPush_id']

/-- A singular chain of a bordism of the proofs as a singular chain of the official bordism. -/
def officialChain (n : ℕ) :
    Canon.singularChains W.carrier n ≃+ singularChain (official W).carrier n :=
  (otherChainEquiv W.carrier n).symm.trans
    { toFun := singularChainPush n (officialMap W)
      invFun := singularChainPush n (officialMapSymm W)
      left_inv := push_push_of_leftInverse (officialDiffeomorph W).symm_apply_apply
      right_inv := push_push_of_leftInverse (officialDiffeomorph W).apply_symm_apply
      map_add' := map_add _ }

/-- The boundary of a chain is its official boundary. -/
theorem officialChain_boundary {n : ℕ} (c : Canon.singularChains W.carrier (n + 1)) :
    singularChainBoundary (official W).carrier (n + 1) (officialChain W (n + 1) c) =
      officialChain W n (Canon.singularBoundary W.carrier n c) :=
  (singularChainBoundary_singularChainPush (n + 1) (officialMap W) _).trans
    (congrArg (singularChainPush n (officialMap W)) (otherChainEquiv_symm_boundary c).symm)

/-- Carrying a chain into a bordism is carrying it into the official bordism. -/
theorem officialChain_pushChain {Z : Type} [TopologicalSpace Z] (f : C(Z, W.carrier)) {n : ℕ}
    (c : Canon.singularChains Z n) :
    officialChain W n (Canon.pushChain f n c) =
      singularChainPush n ((officialMap W).comp f) ((otherChainEquiv Z n).symm c) := by
  have h := otherChainEquiv_mapDomain f ((otherChainEquiv Z n).symm c)
  rw [AddEquiv.apply_symm_apply, ← AddEquiv.eq_symm_apply] at h
  rw [singularChainPush_comp]
  exact congrArg (singularChainPush n (officialMap W)) h.symm

/-- A chain represents an orientation with a sign exactly when the chain with this sign represents
the orientation. -/
theorem isFundamentalCycle_signed_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {n : ℕ}
    {z : singularChain M n} :
    Manifold.IsFundamentalCycle (signed m o) z ↔
      Manifold.IsFundamentalCycle o ((-1 : ℤ) ^ m • z) := by
  rcases Nat.even_or_odd m with h | h
  · rw [signed_of_even h, h.neg_one_pow, one_smul]
  · rw [signed_of_odd h, h.neg_one_pow, neg_one_smul]
    exact ⟨fun hz => o.neg_neg ▸ hz.neg, fun hz => neg_neg z ▸ hz.neg⟩

/-- The boundary of a bordism is that of the official bordism. -/
theorem isBoundaryPoint_officialPoint_iff {w : W.carrier} :
    (𝓡∂ (m + 1)).IsBoundaryPoint (officialPoint W w) ↔
      (Canon.collarModel m).IsBoundaryPoint w := by
  have h := Manifold.EuclideanProdOverHalfSpace.boundary_eq (collarCoords m)
    (collarCoords_inr_zero m) (P := W.carrier)
  exact (Set.ext_iff.1 h (officialPoint W w)).trans (officialPoint W).injective.mem_set_image

/-- **Fundamental chains.**  A chain of a bordism, with ends of dimension `m`, represents the
official orientation exactly when the chain with the sign `(-1) ^ m` represents the orientation of
the proofs. -/
theorem isFundamentalCycle_officialChain_iff {c : Canon.singularChains W.carrier (m + 1)} :
    Manifold.IsFundamentalCycle (official W).orientation (officialChain W (m + 1) c) ↔
      Canon.IsFundamentalCycle W.orientation ((-1 : ℤ) ^ m • c) := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1)) = m + 1 := by
    simp
  have hn' : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
  have h₁ : Manifold.IsFundamentalCycle (official W).orientation (officialChain W (m + 1) c) ↔
      Manifold.IsFundamentalCycle (signed m (Manifold.Orientation.ofOther W.orientation))
        ((otherChainEquiv W.carrier (m + 1)).symm c) := by
    constructor
    · intro h
      have h' := isFundamentalCycle_push (officialDiffeomorph W).symm
        (Manifold.ModelChange.preserves_equiv_symm
          (Manifold.contMDiffOn_euclideanProdHalfSpace (collarCoords m) (collarCoords_inr_zero m)
            1 _)
          (Manifold.contMDiffOn_euclideanProdHalfSpace_symm (collarCoords m)
            (collarCoords_inr_zero m) 1 _) (signed m (Manifold.Orientation.ofOther W.orientation)))
        (fun w => by
          rw [← isBoundaryPoint_officialPoint_iff W]
          exact iff_of_eq (congrArg _ ((officialPoint W).apply_symm_apply w))) hn h
      exact (congrArg (Manifold.IsFundamentalCycle _) (push_push_of_leftInverse
        (f := officialMap W) (g := officialMapSymm W) (officialDiffeomorph W).symm_apply_apply
          ((otherChainEquiv W.carrier (m + 1)).symm c))).mp h'
    · exact isFundamentalCycle_push (officialDiffeomorph W)
        (Manifold.ModelChange.preserves_equiv _ _ _)
        (fun w => isBoundaryPoint_officialPoint_iff W) hn'
  rw [h₁, isFundamentalCycle_signed_iff, Manifold.isFundamentalCycle_iff_other, map_zsmul,
    AddEquiv.apply_symm_apply, and_iff_right hn]
  exact Iff.rfl

end Published2.Links.Bordism

end
