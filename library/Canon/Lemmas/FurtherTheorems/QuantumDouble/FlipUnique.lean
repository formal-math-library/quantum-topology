import Canon.Lemmas.Checks.Cluster.InternalEdges
import Canon.Lemmas.Cluster.LaurentSkewField
import Canon.Lemmas.Cluster.ScaledSkew
import Canon.FurtherTheorems.QuantumModularAction

/-!
# The quantum mutation of a flip is unique

A quantum mutation is determined by the mutation of feeds.  For a flip of an ideal triangulation
the direction and the bijection of the indices are determined by the edges.

## Main results

* `FurtherTheorems.QuantumDouble.eq_of_isQuantumMutation`: uniqueness for a mutation of feeds.
* `FurtherTheorems.QuantumDouble.eq_of_isQuantumFlip`: uniqueness for a flip.
-/

namespace FurtherTheorems.QuantumDouble

open CategoryTheory Opposite Cluster Cluster.Feed Cluster.Feed.SkewField QuantumModularAction

/-- Two maps of quantum spaces with one chart are equal when their pullbacks agree on the
generators and on `q ^ (1 / N)`. -/
theorem quantumTorus_hom_ext {A B : QuantumTorusCat} {φ ψ : op A ⟶ op B}
    (hX : ∀ k, TorusHom.toRingHom φ.unop (X B.2 k) = TorusHom.toRingHom ψ.unop (X B.2 k))
    (hq : TorusHom.toRingHom φ.unop (qRoot B.2) = TorusHom.toRingHom ψ.unop (qRoot B.2)) :
    φ = ψ := by
  let : Fintype B.1 := Fintype.ofFinite B.1
  classical
  exact Quiver.Hom.unop_inj (Subtype.ext (LaurentSkewField.ringHom_ext (q := laurentRoot)
    (S := Matrix.of (QuantumTorus.scaledSkew B.2))
    (QuantumTorus.scaledSkew_antisymm B.2) hX hq))

/-- **The quantum mutation is determined by the mutation of feeds.** -/
theorem eq_of_isQuantumMutation {I J : Type} [Finite I] [Finite J] {f : Feed I} {g : Feed J} {k : I}
    {μ : I ≃ J} {φ ψ : quantumTori f ⟶ quantumTori g} (hφ : IsQuantumMutation f g k μ φ)
    (hψ : IsQuantumMutation f g k μ ψ) : φ = ψ := by
  refine Prod.ext (quantumTorus_hom_ext (fun j => ?_) (hφ.2.1.trans hψ.2.1.symm))
    (quantumTorus_hom_ext (fun j => ?_) (hφ.2.2.1.trans hψ.2.2.1.symm))
  · obtain ⟨j, rfl⟩ := μ.surjective j
    exact (hφ.2.2.2 j).1.trans (hψ.2.2.2 j).1.symm
  · rcases j with j | j <;> obtain ⟨j, rfl⟩ := μ.surjective j
    · exact (hφ.2.2.2 j).2.2.trans (hψ.2.2.2 j).2.2.symm
    · exact (hφ.2.2.2 j).2.1.trans (hψ.2.2.2 j).2.1.symm

/-- **The quantum mutation attached to a flip is unique**: the direction and the bijection of the
indices are determined by the edges of the two triangulations. -/
theorem eq_of_isQuantumFlip {S E : Type*} {F : Type} [TopologicalSpace S] [Fintype F]
    [DecidableEq F] {T T' : Surface.IdealTriangulation S F E} {e : E}
    {φ ψ : quantumTori (triangulationFeed T 2) ⟶ quantumTori (triangulationFeed T' 2)}
    (hφ : IsQuantumFlip T T' e φ) (hψ : IsQuantumFlip T T' e ψ) : φ = ψ := by
  obtain ⟨-, d, μ, hd, hμ, hφ⟩ := hφ
  obtain ⟨-, d', μ', hd', hμ', hψ⟩ := hψ
  have key : ∀ (T : Surface.IdealTriangulation S F E) (v w : InnerVertex T.side 2) (c : E),
      IsOnEdge T v c → IsOnEdge T w c → v = w := by
    intro T v w c ⟨_, _, _, hc, hp, hv⟩ ⟨_, _, _, hc', hp', hw⟩
    obtain ⟨i, hi⟩ := Checks.exists_equiv_innerVertex_two T.side
    exact i.injective (Subtype.ext ((hi v _ _ hv.symm hp).trans (hc.trans
      (hc'.symm.trans (hi w _ _ hw.symm hp').symm))))
  obtain rfl := key T d d' e hd hd'
  obtain rfl : μ = μ' := Equiv.ext fun v => by
    obtain ⟨⟨f, p⟩, hv⟩ := Quot.exists_rep v.1
    have h : IsOnEdge T v (T.side f (Checks.midpointSide p)) :=
      ⟨f, _, p, rfl, (Checks.faceWeight_eq_zero_iff _ _).2 rfl, hv.symm⟩
    exact key T' _ _ _ (hμ v _ h) (hμ' v _ h)
  exact eq_of_isQuantumMutation hφ hψ

end FurtherTheorems.QuantumDouble
