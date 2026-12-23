/-
Zero-framed tubes of links: the parallels bound singular chains in the complement.
-/
import Canon.Knot.Framing
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# The parallels of zero-framed tubes bound

## Main results

* `AlgebraicTopology.exists_boundary_eq_loopChain_iff`: a closed curve in a path connected space
  bounds a singular 2-chain exactly when its class in the abelianised fundamental group is trivial.
* `Knot.Tube.isZeroFramed_iff_exists_boundary`: a tube is zero-framed exactly when each parallel
  bounds a singular 2-chain in the complement of its component.
-/

open scoped Manifold

namespace AlgebraicTopology

/-- **Null-homologous curves.**  A closed curve in a path connected space is the boundary of a
singular 2-chain exactly when its class in the abelianised fundamental group is trivial. -/
theorem exists_boundary_eq_loopChain_iff {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {x : X} {g : FundamentalGroup X x} {c : C(Circle, X)}
    (hg : FundamentalGroup.RepresentsLoop g c) :
    (∃ w : singularChain X 2, singularChainBoundary X 2 w = loopChain c) ↔
      Abelianization.of g = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have h := cycleClass_loopChain hg
    rw [← hw, singularChainLinearEquivFinsupp_symm_singularChainBoundary] at h
    exact (QuotientGroup.eq_one_iff g).2 ((Hurewicz.loopClass_eq_zero_iff _ _ _).1
      (h.symm.trans (cycleClass_d ℤ 1 _)))
  · intro h
    simpa using exists_boundary_eq_sum_loopChain {()} (fun _ => 1) (fun _ => c) (fun _ => g)
      (fun _ _ => hg) (by simp [h])

end AlgebraicTopology

namespace Knot.Tube

open AlgebraicTopology

/-- **Zero-framed tubes** are those whose parallels `t ↦ T i (t, 1)` bound: each of them is the
boundary of a singular 2-chain in the complement of its component. -/
theorem isZeroFramed_iff_exists_boundary {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}
    [∀ i, PathConnectedSpace ↥(Set.range (L i))ᶜ] (T : Tube L)
    (c : ∀ i, C(Circle, ↥(Set.range (L i))ᶜ))
    (hc : ∀ i (t : ℝ), (c i (Circle.exp t) : M) = T i (t, 1)) :
    T.IsZeroFramed ↔ ∀ i, ∃ w : singularChain ↥(Set.range (L i))ᶜ 2,
      singularChainBoundary ↥(Set.range (L i))ᶜ 2 w = loopChain (c i) := by
  exact forall_congr' fun i => (exists_boundary_eq_loopChain_iff
    (FundamentalGroup.representsLoop_fromPath (T.parallelLoop i) (c i) fun s =>
      Subtype.ext (hc i _))).symm

end Knot.Tube
