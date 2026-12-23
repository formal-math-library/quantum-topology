/-
A braid cobordism has the orientation of its strands.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidDiagram
import Canon.Lemmas.Lasagna.CableBraid.Reduction.OrientedCarrier

/-!
# The orientation of a braid cobordism

The points and the framing determine a braid cobordism: its orientation is (outwards, along the
strand), since this is so at the inner sphere and every annulus is connected.

## Main results

* `Lasagna.Diagram.IsBraid.isBraidDiagram`: a braid cobordism is the diagram of its strands.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module Set

noncomputable section

namespace Lasagna

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The parametrisation of a half ball has differential `1/2` on the closed ball. -/
theorem IsHalfBall.fderiv_eq {φ : Ball (Manifold.Orientation.euclidean 4)} (h : IsHalfBall φ)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) :
    fderiv ℝ φ.toFun p = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨U, hU, hcU, hs, -⟩ := φ.exists_open'
  have hd : DifferentiableAt ℝ φ.toFun p :=
    ((contMDiffOn_iff_contDiffOn.1 hs).contDiffAt
      (hU.mem_nhds (hcU (mem_closedBall_zero_iff.2 hp)))).differentiableAt (by simp)
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ p (mem_closedBall_zero_iff.2 hp)
  exact hu.eq hd.hasFDerivAt.hasFDerivWithinAt
    (((hasFDerivAt_id p).const_smul (1 / 2 : ℝ)).hasFDerivWithinAt.congr (fun q hq => h q hq)
      (h p (mem_closedBall_zero_iff.2 hp)))

/-- The vectors of the sphere are orthogonal to the radius. -/
theorem inner_radialField (ρ : ℝ)
    (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ⟪(v.proj : EuclideanSpace ℝ (Fin 4)), (show EuclideanSpace ℝ (Fin 4) from
      (radialField ρ v).2)⟫ = 0 := by
  have h : (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) v.proj v.2) ∈
      (ℝ ∙ (v.proj : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 3) v.proj]
    exact ⟨v.2, rfl⟩
  have h' := Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
  have e : (show EuclideanSpace ℝ (Fin 4) from (radialField ρ v).2) = ρ •
      (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) v.proj v.2) :=
    DFunLike.congr_fun ((((hasFDerivAt_id (𝕜 := ℝ) (v.proj : EuclideanSpace ℝ (Fin 4))).const_smul
      ρ).hasMFDerivAt).mfderiv) _
  rw [e, real_inner_smul_right, h', mul_zero]

/-- Two diagrams with half balls agree in orientation at the inner sphere. -/
theorem agreeAt_of_crosses {K : SphereLink} {φ φ' : Ball (Manifold.Orientation.euclidean 4)}
    (hφ : IsHalfBall φ) (hφ' : IsHalfBall φ')
    {S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))} (hS : S.Crosses φ K) (hS' : S'.Crosses φ' K)
    {v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hv : v ∈ K.tangents) :
    S.AgreeAt S' ((1 / 2 : ℝ) • (v.proj : EuclideanSpace ℝ (Fin 4))) := by
  obtain ⟨a, ha, hm⟩ := hS.2.1 v hv
  obtain ⟨a', ha', hm'⟩ := hS'.2.1 v hv
  have hp : ‖(v.proj : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := (norm_eq_of_mem_sphere v.proj).le
  have hsm : ∀ {ψ : Ball (Manifold.Orientation.euclidean 4)}, IsHalfBall ψ →
      ψ.sphereMap = fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (1 / 2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) := fun h =>
    funext fun q => h q (sphere_subset_closedBall q.2)
  have htan : tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (1 / 2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4))) v = radialField (1 / 2) v :=
    tangentMap_comp_at (f := Subtype.val)
      (g := fun y : EuclideanSpace ℝ (Fin 4) => (1 / 2 : ℝ) • y) v
      (differentiableAt_id.const_smul (1 / 2 : ℝ)).mdifferentiableAt
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
  rw [hsm hφ, htan, mfderiv_eq_fderiv, hφ.fderiv_eq hp,
    hφ _ (mem_closedBall_zero_iff.2 hp)] at hm
  rw [hsm hφ', htan, mfderiv_eq_fderiv, hφ'.fderiv_eq hp,
    hφ' _ (mem_closedBall_zero_iff.2 hp)] at hm'
  refine ⟨(1 / 2 : ℝ) • a, (1 / 2 : ℝ) • a', (radialField (1 / 2) v).2,
    innerSL ℝ (v.proj : EuclideanSpace ℝ (Fin 4)), hm, hm', inner_radialField _ v, ?_, ?_⟩
  · rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    positivity
  · rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    positivity

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L}

/-- **A braid cobordism is the diagram of its strands.** -/
theorem Diagram.IsBraid.isBraidDiagram {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (h : E.IsBraid T b) :
    IsBraidDiagram T b.path E := by
  obtain ⟨hb, hc, hn⟩ := h
  obtain ⟨E₀, hb₀, hc₀, hf₀, hn₀⟩ := b.isBraidPath.exists_isBraidDiagram T
  refine ⟨hb, hc, (Surface.frames_eq_of_carrier_eq (hc.trans hc₀.symm) fun x hx => ?_).trans hf₀, hn⟩
  rw [hc] at hx
  obtain ⟨a, r, θ, hr, rfl⟩ := mem_strandCylinders_iff.1 hx
  refine ⟨strandSheet T b.path a '' (Icc (1 / 2 : ℝ) 1 ×ˢ univ), ?_, ?_, ⟨(r, θ), ⟨hr, trivial⟩, rfl⟩,
    _, ⟨(1 / 2, 0), ⟨⟨le_rfl, by norm_num⟩, trivial⟩, rfl⟩, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hc ▸ strandSheet_mem_strandCylinders a hq.1 q.2
  · exact (((convex_Icc _ _).prod convex_univ).isPreconnected).image _
      (contDiff_strandSheet T a (b.isBraidPath.1 a)).continuous.continuousOn
  · have e : strandSheet T b.path a (1 / 2, 0) =
        (1 / 2 : ℝ) • (strandCurve T a 0 : EuclideanSpace ℝ (Fin 4)) := by
      have h1 := (b.isBraidPath.2.1 a).1
      simp only [strandSheet, strandCurve, tubeFun, mul_zero]
      rw [h1]
    rw [e]
    exact agreeAt_of_crosses hb hb₀ (E.crosses' ()) (E₀.crosses' ())
      (v := ⟨strandCurve T a 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) 0 (1 : ℝ)⟩)
      ⟨a, 0, 1, one_pos, rfl⟩

end Lasagna

end
