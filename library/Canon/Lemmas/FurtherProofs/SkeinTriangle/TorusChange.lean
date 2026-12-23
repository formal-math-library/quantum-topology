/-
The triple step of the example as changes in a host.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Host
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TongueAngles
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleStep

/-!
# The triple step of the example in a host

The product of a circle and a sphere with its four fibres is a host of the changes of a crossing.
The triple step of the example takes place in its ball.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.isHostChange`
-/

open scoped Manifold ContDiff Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations}

/-- **The triple step of the example** consists of the three changes of a crossing. -/
theorem IsTripleStep.isHostChange {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
    {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
    {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
    {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
    (hG : IsTripleStep Q B S τ G j) (hQ : IsAngular h U f Q) (hB : IsTorusBall B)
    (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    {C : ConeStructure (𝓡 3) CircleSphere}
    (hC : ∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y)
    {ε m : ℝ} (hm : 1 ≤ m) {c : ZMod 3} {Ψ : Circle × ℂ → CircleSphere}
    {r : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΨ : IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ)
    (hr : IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ r) {a b : ℝ} (ha : a ≤ τ 2)
    (hb : τ 0 + 1 ≤ b) :
    ShowsPicture Q (-c - 1) C ε m Ψ ∧ ShowsChanges Q (-c - 1) D ε m Ψ τ ∧
      IsHostChange (X := torusSlice.Slice) torusSlice.bundle G S (.refl CircleSphere) ε m Ψ
        a b := by
  have hΨB {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) :
      Ψ (tonguePoint ε p) = B (Knot.saddleTurn c (r p • p)) :=
    hr.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp)
  refine ⟨fun p k hp hk => ?_, fun i t p k _ hi hp hk => ?_, hG.isPositiveOver,
    ⟨j, fun p _ => hG.apply_eq p, fun t _ x _ hxt => ?_, hG.isIdentification.toIsIdentification,
      hG.isIdentification.toIsIdentification.isPositive, hG.isIdentification.isCovered⟩,
    {p | p.2.1 ≠ -1}, ?_, fun t _ p hp => ?_, hG.agreesAlong _ _ fun p hp => hp⟩
  · refine hQ.isConformalAt_still_tongue hr hB.isLocalDiffeomorph hB.injective.injOn
      hΨ.isLocalDiffeomorph.contMDiff hp ?_
    rw [(by decide : ∀ c : ZMod 3, -c - 1 - 1 + c + 1 = 2) c]
    exact ((hC k _ (hΨB hp ▸ hk)).comp hB.isLocalDiffeomorph.contMDiff).trans (hBQ _)
  · refine hQ.isConformalAt_moving_tongue hr hB.isLocalDiffeomorph hB.injective.injOn
      hΨ.isLocalDiffeomorph.contMDiff hp ?_
    rw [show -c - 1 + ((i : ℕ) : ZMod 3) + c + 1 = (i : ℕ) by ring]
    refine hG.isConformalAt_moving (q := Knot.saddleTurn c (r p • p)) hi
      (((Knot.saddleTurn c).norm_map _).trans_lt ?_) (hΨB hp ▸ hk)
    clear * - hr hp
    obtain ⟨⟩ := hr
    first
      | with_reducible solve_by_elim
      | exact mem_ball_zero_iff.1 (by with_reducible solve_by_elim)
      | with_reducible assumption
  · rw [hG.source_eq]
    rintro ht ⟨q, hq, hqx⟩
    have h1 : ‖(Knot.saddleTurn c).symm q‖ ≤ 1 :=
      ((Knot.saddleTurn c).symm.norm_map q).trans_le (mem_closedBall_zero_iff.1 hq)
    refine hxt ⟨ha.trans ht.1, ht.2.trans hb⟩
      ⟨_, mem_closedBall_zero_iff.2 h1, hΨ.injective (Eq.trans ?_ hqx)⟩
    rw [hΨB (h1.trans hm), hr.eq_one h1, one_smul, LinearIsometryEquiv.apply_symm_apply]
  · exact isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  · show (Ψ (tonguePoint ε p)).1 ≠ -1
    rw [hΨB hp]
    exact hB.fst_ne _

end FurtherProofs.SkeinTriangle
