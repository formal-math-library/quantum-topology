/-
Bends off a set, and the steps between good sides.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Uniqueness

/-!
# Bends off a set

A bend off `N` is a bend whose chart misses `N`. Two good sides of a good domain `N` differ by a
step when one is moved to the other off `N` or is a bend of it off `N`.

## Main definitions and results

* `HandleCalculus.IsBendOff N U V`, `HandleCalculus.IsGoodSideStep g N U V`;
* `HandleCalculus.isBendOff_of_isBirth`: inserted births of different signs off `N` bend off it.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace HandleCalculus

open Canon Canon.BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- In a smooth chart off `N` about the ball of radius `128`, `U` and `V` are the negative sides of
the model functions of a birth with the signs `1` and `-1`; outside the chart they agree. -/
def IsBendOff (N U V : Set M) : Prop :=
  ∃ ψ : OpenPartialHomeomorph M Space, ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
    Disjoint ψ.source N ∧ closedBall 0 128 ⊆ ψ.target ∧
    (∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)) ∧
    ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)

variable [IsManifold (𝓡 3) ∞ M]

/-- `U` and `V` are good sides of `N`, and `U` is moved to `V` off `N` or bent to it off `N`. -/
def IsGoodSideStep (g : M → ℝ) (N U V : Set M) : Prop :=
  IsGoodSide g N U ∧ IsGoodSide g N V ∧ (IsFlowMovableOff 3 N U V ∨ IsBendOff N U V)

/-- An inserted birth of different signs in a chart off `N` bends off `N` the negative side of a
function which is the height less a constant in the chart. -/
theorem isBendOff_of_isBirth {G G' : M → ℝ} {s s' a c : ℝ} {ψ : OpenPartialHomeomorph M Space}
    {N : Set M} (hb : IsBirth G G' s s' a c ψ) (hN : Disjoint ψ.source N) (hss : s ≠ s')
    {h : M → ℝ} (hlevel : ∀ x ∈ ψ.source, h x = G x - c) :
    IsBendOff N {x | h x < 0} {x | h x + (G' x - G x) < 0} := by
  have ha := hb.scale_pos
  obtain ⟨T, hTflat, hTheight⟩ : ∃ T : Space ≃ₗᵢ[ℝ] Space,
      (∀ p, flat 1 (-1) (T p) = flat s s' p) ∧ ∀ p, height 1 (-1) 0 (T p) = height s s' 0 p := by
    rcases sq_eq_one_iff.1 hb.sq with rfl | rfl <;> rcases sq_eq_one_iff.1 hb.sq' with rfl | rfl
    · exact absurd rfl hss
    · exact ⟨LinearIsometryEquiv.refl ℝ Space, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨Bridge.Stable.swapYZ, fun p => Bridge.Stable.flat_swapYZ 1 (-1) p,
        fun p => Bridge.Stable.height_swapYZ 1 (-1) 0 p⟩
    · exact absurd rfl hss
  refine ⟨ψ.transHomeomorph T.toHomeomorph, ?_, by simpa using hN, fun y hy => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact transHomeomorph_mem_maximalAtlas_of_contDiff hb.mem_atlas _
      T.toContinuousLinearEquiv.contDiff T.symm.toContinuousLinearEquiv.contDiff
  · rw [mem_closedBall_zero_iff] at hy
    show T.symm y ∈ ψ.target
    exact hb.closedBall_subset (mem_closedBall_zero_iff.2 ((T.symm.norm_map y).le.trans hy))
  · replace hx : x ∈ ψ.source := by simpa using hx
    have e : ψ.transHomeomorph T.toHomeomorph x = T (ψ x) := rfl
    simp only [mem_ofPred_eq, e, hTflat, hTheight, hlevel x hx]
    rw [hb.eq_flat x hx, hb.eq_height x hx]
    constructor <;> constructor <;> intro h' <;> nlinarith
  · simp [hb.eq_outside x (by simpa using hx)]

end HandleCalculus

end
