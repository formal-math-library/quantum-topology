/-
The duality of the obstructions of a map with discs respects the circle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CentredObstructions
import Canon.Lemmas.GromovWitten.FixedMaps.JoinAction
import Canon.Lemmas.GromovWitten.FixedMaps.JoinDuality

/-!
# The circle and the duality of the obstructions

The obstructions of a fixed map with discs are the dual space of a space of differentials on the
closed part, and the obstructions of the discs.  The circle acts on all of them, and this is an
isomorphism of representations.

## Main result

* `GromovWitten.FixedMaps.joinDuality_generator`
-/

open Complex Filter Matrix Metric Module RiemannSurface Set Topology
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

attribute [local instance] sphereChartedSpace

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {A : AssembledMap Γ m} (C : NodeCover A.map) {P Q : ℕ} {ε : ℝ} {μ : Fin h → ℕ}
  {β : Fin h → puncturedSections →ₗ[ℝ] (Fin 3 → ℂ)}

theorem joinPairing_overlapGenerator (hμ : ∀ j, 0 < μ j)
    (h3 : ∀ j s i, β j (discGenerator P Q (μ j) s) i = discWeight P Q (μ j) i * I * β j s i)
    {V : Submodule ℂ (Fin 3 → ℂ)} (p : OverlapSections C) {θ θ' : A.map.centredForms V}
    (hθ : θ'.1 = A.discAction (-(P + Q)) (braneWeights P Q 1) θ) :
    joinPairing C V β (overlapGenerator C P Q μ p) θ = -(I * joinPairing C V β p θ') := by
  have h4 : closedPairing C V (overlapGenerator C P Q μ p).1 θ =
      -(I * closedPairing C V p.1 θ') := by
    rw [closedPairing_apply, closedPairing_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 := markPairing_polarAction A.map.mdifferentiable A.map.toFun_node C.finite_union
      C.disjoint_union (finite_range _) (A.isTorusField (-(P + Q))) (A.torusField_mem _)
      (braneWeights P Q 1 i) (p.1 i) (θ.1 i) C.disjoint_snd
    have h6 := LinearMap.congr_fun (map_smul (markPairing A.map.curve.node A.map.toFun
      (lineDegree i) (discMarks A.map) A.map.mdifferentiable.continuous (finite_range _)
        C.disjoint_snd (C.fst ∪ C.snd)) I (polarAction A.map.mdifferentiable C.finite_union
          C.disjoint_union (A.isTorusField (-(P + Q))) (braneWeights P Q 1 i) _ (p.1 i))) (θ.1 i)
    refine h6.trans ((congrArg (I * ·) h5).trans ((mul_neg _ _).trans ?_))
    rw [hθ]
    rfl
  have h5 : nodePairing A.map V (fun j => β j ((overlapGenerator C P Q μ p).2 j)) θ =
      -(I * nodePairing A.map V (fun j => β j (p.2 j)) θ') := by
    rw [nodePairing_apply, nodePairing_apply, A.map.discResidues_apply, A.map.discResidues_apply,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h6 : β j ((overlapGenerator C P Q μ p).2 j) i =
        (μ j : ℝ)⁻¹ • (discWeight P Q (μ j) i * I * β j (p.2 j) i) :=
      (congrFun (map_smul (β j) (μ j : ℝ)⁻¹ (discGenerator P Q (μ j) (p.2 j))) i).trans
        (congrArg ((μ j : ℝ)⁻¹ • ·) (h3 j _ i))
    have h7 : (μ j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hμ j).ne'
    rw [h6, hθ, A.discResidue_discAction, discWeight_eq, real_smul, ofReal_inv, ofReal_natCast]
    field_simp
  refine (congrArg₂ (· - ·) h4 h5).trans ?_
  rw [neg_sub_neg, ← mul_sub, ← neg_sub, mul_neg]
  rfl

/-- **The duality of the obstructions respects the circle.** -/
theorem joinDuality_generator (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)
    (hF : ∀ j : Fin h, A.map.toFun (A.map.curve.mark (j.castAdd n)) = (0 : ℂ))
    (h1 : ∀ j, ∀ s : (interiorSections P Q (μ j)).toSubmodule,
      β j s - centreValue P Q (μ j) s ∈ centreLine P Q)
    (h2 : ∀ j, ∀ s ∈ (boundarySections P Q ε (μ j)).toSubmodule, β j s = 0)
    (h3 : ∀ j s i, β j (discGenerator P Q (μ j) s) i = discWeight P Q (μ j) i * I * β j s i)
    (hV : ∀ v ∈ centreLine P Q, (fun i => braneWeights P Q 1 i.rev * v i) ∈ centreLine P Q)
    (x : JoinObstructions C P Q ε μ) :
    joinDuality C hP hQ hμ hF h1 h2 (joinObstructionGenerator hP hQ hμ ε C x) =
      (I • (NaturalRepresentation.centredObstructions Γ m (-(P + Q)) (braneWeights P Q 1) _
          hV).action A (joinDuality C hP hQ hμ hF h1 h2 x).1,
        fun j => (μ j : ℝ)⁻¹ • discH1Generator hP hQ ε (hμ j)
          ((joinDuality C hP hQ hμ hF h1 h2 x).2 j)) := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact Prod.ext (LinearMap.ext fun θ => (joinPairing_overlapGenerator C hμ h3 p
    (θ' := ⟨_, A.discAction_mem_centredForms _ hV θ.2⟩) rfl).trans (mul_neg I _).symm)
      (funext fun _ => rfl)

end GromovWitten.FixedMaps
