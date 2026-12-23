import Canon.AlgebraicTopology.StableHomotopy.HomotopyOrbits
import Canon.Lemmas.FoundationalLemmas.HomotopyFixedPoints.PointedJoin

/-!
# Values of the pre-homotopy fixed points

Two values that tell the homotopy fixed points apart from the fixed points. On a discrete level
they are the fixed points, by evaluation at any point of `EG`. For `EG₊` itself, placed in level
`0` with its free action, only the base point is fixed, while the identity of `EG` is a homotopy
fixed point other than the base point.
-/

universe u

namespace FoundationalLemmas.HomotopyFixedPoints

open GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- On a discrete level, evaluation at any point of `EG` is a bijection from the homotopy fixed
points onto the fixed points. -/
theorem bijective_eval_of_discrete (X : GSpectrum.{u} G) {n : ℕ} [DiscreteTopology (X.space n)]
    (e : MilnorJoin G) :
    (∀ f : X.preHomotopyFixedPoints.space n, ∀ g, X.act n g (f.1 e) = f.1 e) ∧
      Function.Injective (fun f : X.preHomotopyFixedPoints.space n => f.1 e) ∧
        ∀ x : X.space n, (∀ g, X.act n g x = x) →
          ∃ f : X.preHomotopyFixedPoints.space n, f.1 e = x := by
  have hc : ∀ (f : X.preHomotopyFixedPoints.space n) a b, f.1 a = f.1 b := fun f a b =>
    PreconnectedSpace.constant inferInstance f.1.continuous
  refine ⟨fun f g => (f.2 g e).symm.trans (hc f _ e), fun f f' h => Subtype.ext ?_, fun x hx =>
    ⟨⟨ContinuousMap.const _ x, fun g _ => (hx g).symm⟩, rfl⟩⟩
  exact ContinuousMap.ext fun a => (hc f a e).trans (h.trans (hc f' e a))

/-- The identity of `EG` as a homotopy fixed point of `EG₊`. -/
noncomputable def tautologicalFixedPoint (G : Type u) [Group G] [TopologicalSpace G]
    [ContinuousMul G] : (joinSpectrum G).preHomotopyFixedPoints.space 0 :=
  ⟨⟨PointedJoin.ofJoin, continuous_inl⟩, fun _ _ => rfl⟩

/-- The identity of `EG` is a homotopy fixed point other than the base point. -/
theorem tautologicalFixedPoint_ne_base (G : Type u) [Group G] [TopologicalSpace G]
    [ContinuousMul G] :
    tautologicalFixedPoint G ≠ (joinSpectrum G).preHomotopyFixedPoints.base 0 := fun h =>
  Sum.inl_ne_inr (congrArg (fun f => (f.1 (MilnorJoin.vertex 1) : PointedJoin G)) h)

end FoundationalLemmas.HomotopyFixedPoints
