/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Family.Loops
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cocycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.TorusPiece
import Canon.Lemmas.FurtherTheory.RhoInvariant.Turn
import Canon.Lemmas.FundamentalGroup.FlatTorus

/-!
# The signatures of the two pieces of the 4-torus

The 3-torus bounds the product of a disc with `T²` and the product of a torus with a hole with `T²`.
The first deforms to its boundary, so its signature is zero over every system.  The second turns
about the last circle, so its signature is zero over a system with a central value other than `1`
there.

## Main results

* `FurtherTheory.RhoInvariant.isEquivariantL2Signature_discPiece`: the disc.
* `FurtherTheory.RhoInvariant.isEquivariantL2Signature_torusPiece`: a piece that turns.
* `FurtherTheory.RhoInvariant.pathConnectedSpace_disc`,
  `FurtherTheory.RhoInvariant.pathConnectedSpace_puncturedTorus`: the pieces are connected.
-/

open Set Metric Topology CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour.InfiniteRank
open Manifold (FlatTorus)
open Manifold.FlatTorus (coordLoop)
open FundamentalGroup (puncturedTorus mem_puncturedTorus_of_le fromPath)

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {Γ : Type} [Group Γ]

section Disc

/-- The disc in the torus is a disc. -/
def discHomeomorph : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closure puncturedTorusᶜ :=
  (isOpenEmbedding_halfAnglePlane.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr closure_compl_puncturedTorus.symm)

/-- The disc in coordinates. -/
theorem coe_discHomeomorph (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (discHomeomorph v : Circle × Circle) = halfAnglePlane v :=
  rfl

/-- The disc is path connected. -/
theorem pathConnectedSpace_disc : PathConnectedSpace (closure puncturedTorusᶜ) := by
  have := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
      (nonempty_closedBall.2 zero_le_one))
  exact discHomeomorph.surjective.pathConnectedSpace discHomeomorph.continuous

/-- The deformation of the disc to a point of its edge. -/
def discPush :
    C(ℝ × (closure puncturedTorusᶜ × FlatTorus 2), closure puncturedTorusᶜ × FlatTorus 2) :=
  let c : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  ⟨fun p => (discHomeomorph ⟨(1 - c p.1) • (discHomeomorph.symm p.2.1 : EuclideanSpace ℝ (Fin 2)) +
      c p.1 • EuclideanSpace.single 0 1,
    convex_closedBall _ _ (discHomeomorph.symm p.2.1).2 (by simp)
      (sub_nonneg.2 (projIcc (0 : ℝ) 1 zero_le_one p.1).2.2)
      (projIcc (0 : ℝ) 1 zero_le_one p.1).2.1 (sub_add_cancel _ _)⟩, p.2.2), by fun_prop⟩

/-- **The disc piece** has signature zero over every system: it deforms to its boundary. -/
theorem isEquivariantL2Signature_discPiece (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    {a : singularCochain (closure puncturedTorusᶜ × FlatTorus 2) Γ 1} (ha : IsGroupCocycle a)
    {z : singularChain (closure puncturedTorusᶜ × FlatTorus 2) 4}
    (hz : singularChainBoundary (closure puncturedTorusᶜ × FlatTorus 2) 4 z ∈
      singularChainsIn (closure puncturedTorusᶜ × FlatTorus 2)
        (boundary 4 (closure puncturedTorusᶜ × FlatTorus 2)) 3) :
    IsEquivariantL2Signature a z 0 := by
  have h1 : ∀ x, discPush (1, x) ∈ boundary 4 (closure puncturedTorusᶜ × FlatTorus 2) := fun x => by
    rw [mem_boundary_torusPiece isFlatSideAt_disc, frontier_disc, range_edgeCircle]
    exact ⟨EuclideanSpace.single 0 1, by simp, by simp [discPush, coe_discHomeomorph]⟩
  refine isEquivariantL2Signature_zero_of_coboundary hΓ ha hz fun φ hφ => ⟨1, one_ne_zero, ?_⟩
  obtain ⟨w, -, hw⟩ := exists_coboundary_eq_of_deformation ha (H := discPush)
    (fun x => by simp [discPush]) h1 (T := ∅) (fun x hx => hx.elim) hφ.2 hφ.1
  exact ⟨w, by rw [hw, MulOpposite.op_one, one_smul]⟩

end Disc

section HoledTorus

/-- A point of the circle can be moved to `-1` so that its real part does not grow. -/
theorem exists_path_re_le (a : Circle) :
    ∃ γ : Path a (Circle.exp Real.pi), ∀ t, (γ t : ℂ).re ≤ (a : ℂ).re := by
  have h1 := Complex.neg_pi_lt_arg (a : ℂ)
  have h2 := Complex.arg_le_pi (a : ℂ)
  have hpi := Real.pi_pos
  obtain ⟨s, hs, hse⟩ : ∃ s : ℝ, (s = Real.pi ∧ 0 ≤ Complex.arg a ∨ s = -Real.pi ∧
      Complex.arg a < 0) ∧ Circle.exp s = Circle.exp Real.pi := by
    rcases le_or_gt 0 (Complex.arg a) with h | h
    · exact ⟨_, Or.inl ⟨rfl, h⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨rfl, h⟩, Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩⟩
  refine ⟨⟨⟨fun t => Circle.exp (Complex.arg a + t * (s - Complex.arg a)), by fun_prop⟩, by simp,
    by simp [hse]⟩, fun t => ?_⟩
  show ((Circle.exp (Complex.arg a + t * (s - Complex.arg a)) : Circle) : ℂ).re ≤ _
  conv_rhs => rw [← Circle.exp_arg a]
  rw [Circle.re_exp, Circle.re_exp, ← Real.cos_abs, ← Real.cos_abs (Complex.arg a)]
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [abs_of_nonneg h, abs_of_nonneg (by nlinarith)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h (by nlinarith) (by nlinarith)
  · rw [abs_of_neg h, abs_of_nonpos (by nlinarith)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith) (by nlinarith)

/-- The torus with a hole is path connected. -/
theorem pathConnectedSpace_puncturedTorus : PathConnectedSpace puncturedTorus := by
  refine isPathConnected_iff_pathConnectedSpace.1
    ⟨(Circle.exp Real.pi, Circle.exp Real.pi), ?_, fun {p} hp => ?_⟩
  · show (1 + 3 * ((Circle.exp Real.pi : Circle) : ℂ).re) *
      (1 + 3 * ((Circle.exp Real.pi : Circle) : ℂ).re) ≤ 4
    rw [Circle.re_exp, Real.cos_pi]
    norm_num
  · obtain ⟨γ, hγ⟩ := exists_path_re_le p.1
    obtain ⟨δ, hδ⟩ := exists_path_re_le p.2
    exact JoinedIn.symm ⟨γ.prod δ, fun t => mem_puncturedTorus_of_le hp (hγ t) (hδ t)⟩

variable {P : Set (Circle × Circle)} {a : singularCochain (P × FlatTorus 2) Γ 1}

/-- The turn of the last circle. -/
def turnLast (P : Set (Circle × Circle)) : C(ℝ × (P × FlatTorus 2), P × FlatTorus 2) :=
  ⟨fun p => (p.2.1, p.2.2 + FlatTorus.proj (p.1 • EuclideanSpace.single 1 1)),
    (continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).add
      (FlatTorus.continuous_proj.comp (by fun_prop)))⟩

/-- The value of a system along the turn. -/
theorem trackValue_turnLast (hP : frontier P = range edgeCircle) (hc : IsClosed P)
    {φ : FundamentalGroup (FlatTorus 3) 0 →* Γ}
    (hφ : InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom (torusEdge hP hc))).app
      (op ⦋1⦌) σ)) 0 φ) :
    trackValue a (turnLast P) (torusEdge hP hc 0) =
      (φ (fromPath (Path.Homotopic.Quotient.mk (coordLoop 2))))⁻¹ := by
  have h := hφ (coordLoop 2)
  rw [FarTopology.Rho.pathSimplex_eq_ofPath] at h
  refine Eq.trans ?_
    ((FarTopology.Rank.pullCochain_ofPath (torusEdge hP hc) (coordLoop 2)).symm.trans h)
  refine congrArg a (seg_eq_ofPath _ _ _ _ fun t => ?_)
  refine Prod.ext (Subtype.ext (congrArg (fun u => edgeCircle (AddCircle.toCircle u)) ?_))
    (funext fun j => ?_)
  · show (0 : AddCircle (1 : ℝ)) =
      (((t : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 : ℝ)
    simp
  · show (0 : AddCircle (1 : ℝ)) + ((((1 - (t : ℝ)) • (0 : ℝ) + (t : ℝ) • (1 : ℝ)) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) j : ℝ) =
      (((t : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) j.succ : ℝ)
    fin_cases j <;> simp

/-- **A piece turns**: a system with a central value other than `1` on the last circle has signature
zero. -/
theorem isEquivariantL2Signature_torusPiece [PathConnectedSpace P]
    (hP : frontier P = range edgeCircle) (hc : IsClosed P)
    {φ : FundamentalGroup (FlatTorus 3) 0 →* Γ} (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (ha : IsGroupCocycle a)
    (hφ : InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom (torusEdge hP hc))).app
      (op ⦋1⦌) σ)) 0 φ)
    (hφ2 : φ (fromPath (Path.Homotopic.Quotient.mk (coordLoop 2))) ∈ Subgroup.center Γ)
    (hφ1 : φ (fromPath (Path.Homotopic.Quotient.mk (coordLoop 2))) ≠ 1)
    {z : singularChain (P × FlatTorus 2) 4}
    (hz : singularChainBoundary (P × FlatTorus 2) 4 z ∈
      singularChainsIn (P × FlatTorus 2) (boundary 4 (P × FlatTorus 2)) 3) :
    IsEquivariantL2Signature a z 0 := by
  have := Manifold.FlatTorus.pathConnectedSpace 2
  have h := trackValue_turnLast hP hc hφ
  refine isEquivariantL2Signature_zero_of_turn (H := turnLast P) hΓ ha hz (fun p => ?_)
    (fun p => ?_) (x := torusEdge hP hc 0) (h ▸ inv_mem hφ2) (h ▸ inv_ne_one.2 hφ1)
  · exact Prod.ext rfl (by simp [turnLast, FlatTorus.proj_zero])
  · exact Prod.ext rfl (by simp [turnLast, FlatTorus.proj_single_one])

end HoledTorus

end FurtherTheory.RhoInvariant

end
