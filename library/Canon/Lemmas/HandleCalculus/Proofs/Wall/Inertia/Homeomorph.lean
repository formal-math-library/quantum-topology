/-
Counts of closed four-manifolds along homeomorphisms that preserve orientation.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleOverEuclidean
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Orientation
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Counts
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Manifold.Orientation.ModelChange

/-!
# Counts along homeomorphisms

A homeomorphism that preserves orientation carries fundamental cycles to fundamental cycles, so
it carries the intersection form to the intersection form.  Hence it keeps the counts, and so
does an equivalence of closed four-manifolds.

## Main results

* `HandleCalculus.Wall.HasCounts.of_homeomorph`: the counts along a homeomorphism.
* `HandleCalculus.Wall.HasCounts.of_equiv`: the counts along an equivalence.
-/

open Set Function Manifold AlgebraicTopology SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {M N : ClosedFour} {P Q : ℤ}

/-- A preserving homeomorphism carries fundamental cycles to fundamental cycles. -/
private theorem push_fundamentalCycle (h : M.carrier ≃ₜ N.carrier)
    (hh : M.orientation.HomeomorphPreserves N.orientation h) {μ : singularChain M.carrier (2 + 2)}
    (hμ : IsFundamentalCycle M.orientation μ) :
    IsFundamentalCycle N.orientation
      (singularChainPush (2 + 2) (h : C(M.carrier, N.carrier)) μ) := by
  let eM := (OverEuclidean.diffeomorph 4 M.carrier ∞).toHomeomorph
  let eN := (OverEuclidean.diffeomorph 4 N.carrier ∞).toHomeomorph
  have hM : (OverEuclidean.orientation 4 M.orientation).HomeomorphPreserves M.orientation
      eM.symm :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => (OverEuclidean.diffeomorph 4 M.carrier ∞).symm.mdifferentiable (by simp) x)
      fun x _ => ModelChange.preserves_equiv_symm _ _ M.orientation x
  have hN : N.orientation.HomeomorphPreserves (OverEuclidean.orientation 4 N.orientation) eN :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => (OverEuclidean.diffeomorph 4 N.carrier ∞).mdifferentiable (by simp) x)
      fun x _ => ModelChange.preserves_equiv _ _ N.orientation x
  have hE : (OverEuclidean.orientation 4 M.orientation).HomeomorphPreserves
      (OverEuclidean.orientation 4 N.orientation) ((eM.symm.trans h).trans eN) :=
    (hM.trans_of_isInteriorPoint hh fun _ _ => BoundarylessManifold.isInteriorPoint)
      |>.trans_of_isInteriorPoint hN fun _ _ => BoundarylessManifold.isInteriorPoint
  exact (OverEuclidean.isFundamentalCycle_iff (m := 4) N.orientation _).1
    (IsFundamentalCycle.push_of_homeomorphPreserves (m := 3) _ hE
      ((OverEuclidean.isFundamentalCycle_iff (m := 4) M.orientation μ).2 hμ))

/-- **The counts are kept by a homeomorphism that preserves orientation.** -/
theorem HasCounts.of_homeomorph (h : M.carrier ≃ₜ N.carrier)
    (hh : M.orientation.HomeomorphPreserves N.orientation h) (hM : HasCounts M P Q) :
    HasCounts N P Q := by
  obtain ⟨hfin, B, p, q, hB, hs, rfl, rfl⟩ := hM
  obtain ⟨B', hB', -⟩ := existsUnique_form N.orientation
  let e₁ := singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 h
  let e₂ := singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 h
  have key : ∀ x, B' (e₂ x) (e₂ x) = B x x := fun x =>
    hB.apply_map hB' (h : C(M.carrier, N.carrier)) h.symm
      (ContinuousMap.ext h.symm_apply_apply) (fun z hz => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
        exact hz.elim)
      (fun _ hμ => push_fundamentalCycle h hh hμ) x x
  refine ⟨Module.Finite.equiv e₁, B', p, q, hB', ?_, ?_, ?_⟩
  · exact (hasSquares_iff_of_correspondence (g := LinearMap.id) surjective_id
      (f := e₂.toLinearMap) e₂.surjective key).1 hs
  all_goals rw [e₁.finrank_eq]

/-- **The counts are kept by an equivalence.** -/
theorem HasCounts.of_equiv (e : M.Equiv N) (hM : HasCounts M P Q) : HasCounts N P Q :=
  let ⟨ψ, hψ, _⟩ := e
  hM.of_homeomorph ψ.toHomeomorph (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => ψ.mdifferentiable (by simp) x) fun x _ => hψ x)

end HandleCalculus.Wall
