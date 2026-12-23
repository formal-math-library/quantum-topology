/-
The action of a homomorphism of the fundamental group is the action of the principal bundle with
this holonomy.
-/
import Canon.Lemmas.FiniteGauge.ClosedAction
import Canon.Lemmas.FiniteGauge.HolonomyAction
import Canon.Lemmas.FiniteGauge.InvariantLink

/-!
# The action of a homomorphism and the action of a principal bundle

The lemmas on finite gauge theory give a homomorphism `γ` from the fundamental group of a space to
the group, and a singular `3`-chain, the number `FiniteGauge.holonomyAction₃`; the official action
`FiniteGauge.PrincipalBundleB.closedAction` is the number of a principal bundle over a closed
oriented `3`-manifold.  On a connected manifold the two agree: the action of a bundle is the action
of its holonomy at any point, on the fundamental cycle, and every homomorphism is the holonomy of a
bundle.
-/

universe v

open AlgebraicTopology
open scoped Manifold

namespace Published3.Links.FiniteGauge

open _root_.FiniteGauge

variable {Γ : Type v} [Group Γ] {ω : Γ → Γ → Γ → Circle}

/-- The action of the holonomy of a principal bundle at a point `e` over `x`, on a chain without
boundary carried by a path-connected set which contains `x`, is the number of the bundle on the
chain, for every choice of a point in every fibre. -/
theorem holonomyAction₃_holonomy_eq_chainWeight {X : Type} [TopologicalSpace X]
    (P : PrincipalBundleB Γ X) (hω : groupCohomology.IsMulCocycle₃B ω) {x : X}
    (e : P.proj ⁻¹' {x}) (S : ∀ y, P.proj ⁻¹' {y}) {A : Set X} (hA : IsPathConnected A)
    (hx : x ∈ A) {w : singularChain X 3} (hwA : w ∈ singularChainsIn X A 3)
    (hw : singularChainBoundary X 3 w = 0) :
    holonomyAction₃ ω x (P.holonomy e) w = P.chainWeight ω S w := by
  classical
  let S' : ∀ y, P.proj ⁻¹' {y} := Function.update S x e
  have hS : S' x = e := Function.update_self ..
  have hτ : ∀ p : Path x x,
      P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        ((P.toPathTransport S').toFun p)⁻¹ := fun p => by
    rw [← hS]
    exact P.holonomy_fromPath S' p
  rw [holonomyAction₃_eq_chainPhase hω x _ (P.toPathTransport S') hτ hA hx hwA hw,
    P.chainWeight_eq_of_boundary_eq_zero hω S S' hw]
  rfl

variable {X : BordismB.ClosedOrientedManifold 3} [ConnectedSpace X.carrier]

/-- **The action of a bundle is the action of its holonomy.**  For a principal bundle over a
connected closed oriented `3`-manifold and a point `e` of its fibre over `x`, the official action
of the bundle on a fundamental cycle is the action, on the same cycle, of the holonomy at `e`. -/
theorem holonomyAction₃_holonomy_eq_closedAction (P : PrincipalBundleB Γ X.carrier)
    (hω : groupCohomology.IsMulCocycle₃B ω) {x : X.carrier} (e : P.proj ⁻¹' {x})
    (S : ∀ y, P.proj ⁻¹' {y}) (z : BordismB.FundamentalCycle X) :
    holonomyAction₃ ω x (P.holonomy e) z.chain = P.closedAction ω hω S z := by
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact holonomyAction₃_holonomy_eq_chainWeight P hω e S isPathConnected_univ (Set.mem_univ x)
    (mem_singularChainsIn_univ _)
    (Manifold.IsFundamentalCycle.boundary_eq_zero z.isFundamentalCycle)

/-- **Every homomorphism is covered.**  On a connected closed oriented `3`-manifold the action of a
homomorphism `γ` of the fundamental group, on a fundamental cycle, is the official action of a
principal bundle with holonomy `γ`. -/
theorem exists_closedAction_eq_holonomyAction₃ (hω : groupCohomology.IsMulCocycle₃B ω)
    (x : X.carrier) (γ : FundamentalGroup X.carrier x →* Γ) :
    ∃ (P : PrincipalBundleB Γ X.carrier) (e : P.proj ⁻¹' {x}), P.holonomy e = γ ∧
      ∀ (S : ∀ y, P.proj ⁻¹' {y}) (z : BordismB.FundamentalCycle X),
        P.closedAction ω hω S z = holonomyAction₃ ω x γ z.chain := by
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨P, e, rfl⟩ := PrincipalBundleB.exists_holonomy_eq
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) X.carrier) γ
  exact ⟨P, e, rfl, fun S z => (holonomyAction₃_holonomy_eq_closedAction P hω e S z).symm⟩

end Published3.Links.FiniteGauge
