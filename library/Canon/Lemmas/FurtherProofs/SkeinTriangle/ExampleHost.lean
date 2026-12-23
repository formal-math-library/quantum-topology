/-
The example of three changes as a host.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusBallAngles
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusChange
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusHost

/-!
# The example of three changes as a host

The quotient of the three-torus is a host of the changes of a crossing, which take place at given
times.  The ball may be turned, so that the changes begin with any of the three pictures.

## Main result

* `FurtherProofs.SkeinTriangle.IsAngular.exists_isTripleStep`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace

/-- The end of the tongue covers the ball. -/
theorem image_tonguePoint_of_isTongueEnd {Y : Type} [TopologicalSpace Y]
    {B : EuclideanSpace ℝ (Fin 3) → Y} {c : ZMod 3} {ε m : ℝ} (hm : 1 ≤ m) {Ψ : Circle × ℂ → Y}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ ρ) :
    Ψ '' (tonguePoint ε '' closedBall 0 1) = B '' closedBall 0 1 := by
  rw [image_image, image_congr (g := B ∘ Knot.saddleTurn c) fun p hp => ?_, image_comp,
    LinearIsometryEquiv.image_closedBall, map_zero]
  rw [h.eventually_eq.self_of_nhdsSet p (closedBall_subset_closedBall hm hp),
    h.eq_one (mem_closedBall_zero_iff.1 hp), one_smul]

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations}

/-- **The example.**  For all times of three changes, and for each first picture `d - 1`, there is a
bundle of three changes in the quotient of the three-torus, which is a host of them. -/
theorem IsAngular.exists_isTripleStep (hQ : IsAngular h U f Q) {τ : Fin 3 → ℝ} (h₁ : τ 2 + 1 < τ 1)
    (h₀ : τ 1 + 1 < τ 0) (d : ZMod 3) :
    ∃ (B : EuclideanSpace ℝ (Fin 3) → CircleSphere)
      (S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3) (C : ConeStructure (𝓡 3) CircleSphere)
      (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere))
      (R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (G : QuaternionBundle R) (j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)),
      IsTorusBall B ∧ (∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q) ∧
      S.IsOriented torusOrientation ∧ IsTripleStep Q B S τ G j ∧
      (∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y) ∧
      ∀ m ≥ 5, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ Ψ ρ,
        IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ ∧
        IsTongueEnd (B ∘ Knot.saddleTurn (-d - 1)) ε m Ψ ρ ∧
        ShowsPicture Q d C ε m Ψ ∧ ShowsChanges Q d D ε m Ψ τ ∧
        ∀ a b, a ≤ τ 2 → τ 0 + 1 ≤ b → IsHostChange (X := torusSlice.Slice) torusSlice.bundle G S
          (.refl CircleSphere) ε m Ψ a b := by
  obtain ⟨B, hB, hBQ⟩ := exists_isTorusBall_isConformalAt hQ.isSaddleRadius hQ.isEquationSystem
    hQ.subset_iUnion hQ.exists_isRootAt
  have hBQ (q) : IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q := by
    have h1 := saddleMap_mem_cone_iff hQ.isSaddleRadius q
    by_cases h2 : q ∈ longArcs
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ.subset_iUnion (h1.2 h2))
      exact (hBQ i q hi).trans (hQ.isConformalAt_still hi).symm
    · exact .of_ne_zero (.of_forall fun _ => hB.isEquation.contMDiff _)
        (.of_forall fun _ => (Q.isEquation_still 2).contMDiff _)
        (mt (hB.isEquation.eq_zero_iff q).1 h2) fun h3 => h2 (h1.1
          ((hQ.isSaddleRadius.turnEquation_eq_zero_iff 2 (0, q)).1
            (((Q.isEquation_still 2).eq_zero_iff q).1 h3)))
  obtain ⟨S, hS⟩ := InstantonKnot.MetricFrame.exists_isOriented torusOrientation
    finrank_euclideanSpace_fin three_pos
  obtain ⟨D, R, G, j, hG⟩ := exists_tripleStep hB hBQ hS h₁ h₀
  let C : ConeStructure (𝓡 3) CircleSphere :=
    { zeros := {y | ∃ i, corner i = y.2}
      Index := Unit
      source := fun _ => univ
      equation := fun _ => torusEquation
      isEquationSystem := isEquation_torusEquation.isEquationSystem fun _ => isOpen_univ
      exists_mem_source := fun _ => ⟨(), trivial⟩ }
  have hC (k) (y) (_ : y ∈ C.source k) : IsConformalAt (𝓡 3) (C.equation k) torusEquation y :=
    .refl _ _
  refine ⟨B, S, C, D, R, G, j, hB, hBQ, hS, hG, hC, fun m hm => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := exists_isHost_torusSlice hB hS hC (-d - 1) hm
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨Ψ, ρ, hΨ, hρ⟩ := H ε hε hεε
  have h1 (a b : ℝ) (ha : a ≤ τ 2) (hb : τ 0 + 1 ≤ b) :=
    hG.isHostChange hQ hB hBQ hC (by linarith) hΨ hρ ha hb
  rw [show -(-d - 1) - 1 = d by ring] at h1
  exact ⟨Ψ, ρ, hΨ, hρ, (h1 _ _ le_rfl le_rfl).1, (h1 _ _ le_rfl le_rfl).2.1, fun a b ha hb =>
    (h1 a b ha hb).2.2⟩

end FurtherProofs.SkeinTriangle
