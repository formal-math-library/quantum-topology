/-
Generators of the group of a torus without a point that run along its factors.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.FirstGenerators
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.SumGenerators

/-!
# The generators along the factors of the torus

When the surface `Σ` is a sphere, its connected sum `Σ#` with the torus is a torus.  The group of
`Σ# ∖ {w}` is then free on two loops, one along each factor of the torus, and their commutator is
the loop around `w`.
-/

open Set Topology FundamentalGroup unitInterval
open FurtherTheory.LagrangianFloer FurtherTheory.LagrangianFloer.TorusSum

noncomputable section

namespace FurtherNotions.TorusFactors

/-- The loop at `i` once around the circle is the counterclockwise circle. -/
theorem representsLoop_fullCircle :
    RepresentsLoop (fromPath (.mk fullCircle)) (ContinuousMap.id Circle) := by
  let L₁ : Path (Real.pi / 2) (3 * Real.pi / 2) :=
    { toFun t := Real.pi + 2 * Real.arctan (2 * t - 1)
      continuous_toFun := by fun_prop
      source' := by norm_num [Real.arctan_neg]; ring
      target' := by norm_num; ring }
  let L₂ : Path (3 * Real.pi / 2) (5 * Real.pi / 2) :=
    { toFun t := 2 * Real.pi + 2 * Real.arctan (2 * t - 1)
      continuous_toFun := by fun_prop
      source' := by norm_num [Real.arctan_neg]; ring
      target' := by norm_num; ring }
  have h1 : ∀ t, Circle.exp ((L₁.trans L₂) t) = fullCircle t := fun t => by
    refine (congrArg (fun p : Path _ _ => p t)
      (Path.map_trans L₁ L₂ Circle.exp.continuous)).trans ?_
    refine Path.trans_apply_congr (fun t => ?_) (fun t => ?_) t
    · show Circle.exp (Real.pi + 2 * Real.arctan (2 * t - 1)) =
        -Circle.exp (2 * Real.arctan (2 * t - 1))
      rw [Circle.exp_add, show Circle.exp Real.pi = -1 from Circle.ext (by simp), neg_one_mul]
    · show Circle.exp (2 * Real.pi + 2 * Real.arctan (2 * t - 1)) =
        Circle.exp (2 * Real.arctan (1 - 2 * (1 - t)))
      rw [Circle.exp_add, Circle.exp_two_pi, one_mul]
      ring_nf
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap fullCircle
  refine representsLoop_iff_exists_homotopic.2 ⟨fullCircle, ℓ, rfl, fun t => (hℓ t).symm,
    homotopic_of_square ⟨fun p => Circle.exp ((1 - p.1) * (L₁.trans L₂) p.2 +
      p.1 * (2 * Real.pi * p.2)), by fun_prop⟩ (fun s => ?_) (fun t => ?_) fun t => ?_⟩
  · show Circle.exp _ = Circle.exp _
    rw [Path.source, Path.target]
    refine Eq.symm ((congrArg Circle.exp ?_).trans (Circle.exp_add_two_pi _))
    simp
    ring
  · simp [hℓ, h1]
  · simp

variable {Y : Type*} [TopologicalSpace Y] [T1Space Y] {b : ℂ × ℝ → Y} {U : Set Y}

variable (b U) in
/-- The closed curve in `Σ# ∖ {w}` along the first factor of the torus. -/
def first : C(Circle, part b U {1 / 2}) :=
  (gridInclusion b U (J := {1 / 2}) rfl).comp (row corner corner_ne)

variable (b U) in
/-- The closed curve in `Σ# ∖ {w}` along the second factor of the torus. -/
def second : C(Circle, part b U {1 / 2}) :=
  (gridInclusion b U (J := {1 / 2}) rfl).comp (column corner corner_ne)

/-- **The torus without a point**: when the group of `Σ# ∖ {w}` is free on two generators, there are
generators along the two factors of the torus, and their commutator is the loop around `w`. -/
theorem exists_generators (hb : IsOpenEmbedding b) (hU : ∀ x, b x ∈ U ↔ x.2 = 0)
    [PathConnectedSpace ↥(U \ {b 0})] {y : ↥(U \ {b 0})}
    (e₀ : FreeGroup (Fin 1 ⊕ Fin 1) ≃* FundamentalGroup _ (inclusion b U {1 / 2} y)) :
    ∃ e : FreeGroup (Fin 1 ⊕ Fin 1) ≃* FundamentalGroup _ (inclusion b U {1 / 2} y),
      RepresentsLoop (e (Surface.surfaceRelator 1)) (meridian b U) ∧
      RepresentsLoop (e (.of (.inl 0))) (first b U) ∧
      RepresentsLoop (e (.of (.inr 0))) (second b U) := by
  have h := fits_surface hU
  have : Subsingleton (FundamentalGroup _ y) :=
    (surjective_lift (g := 0) hb h e₀ (c := isEmptyElim) isEmptyElim).subsingleton
  let q := PathConnectedSpace.somePath y (nearBall hb h rfl)
  have : Subsingleton (FundamentalGroup _ (nearBall hb h rfl)) :=
    (fundamentalGroupMulEquivOfPath q).symm.injective.subsingleton
  obtain ⟨e, -, he1, he2⟩ := TorusSum.exists_generators (g := 0) hb h
    (.ofBijective (1 : _ →* _) ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨1, Subsingleton.elim _ _⟩⟩)
  have hc : gridClass hb h rfl (fromPath (.mk centreLoop)) = 1 := by
    obtain ⟨c, hc⟩ := exists_representsLoop (nearBall hb h rfl)
      ((discInclusion hb fun z => (hU (z, 0)).2 rfl).comp starCircle)
    obtain ⟨p, hp⟩ := exists_path_centreLoop hb h _ hc
    rw [← hp, Subsingleton.elim (fundamentalGroupMulEquivOfPath p c) 1, map_one]
  let Q := fundamentalGroupMulEquivOfPath (q.map (map_continuous (inclusion b U {1 / 2})))
  have key : ∀ {x γ}, RepresentsLoop (e x) γ → RepresentsLoop ((e.trans Q.symm) x) γ :=
    fun {x γ} hx => (representsLoop_mulEquivOfPath_iff _).1
      (show RepresentsLoop (Q (Q.symm (e x))) γ from (Q.apply_symm_apply _).symm ▸ hx)
  refine ⟨_, key ?_, key ?_, key ?_⟩
  · have h1 := (representsLoop_meridian hb h).conj
      (gridClass hb h rfl (fromPath (.mk columnLoop)) * gridClass hb h rfl (fromPath (.mk rowLoop)))
    rw [fromPath_outerLoop] at h1
    convert h1 using 1
    rw [surfaceRelator_succ_eq]
    simp only [Surface.surfaceRelator, List.ofFn_zero, List.prod_nil, map_one, one_mul, map_mul,
      map_inv, he1, he2, hc]
    group
  · exact he1 ▸ (representsLoop_fullCircle.map (row corner corner_ne)).map_of_eq _
      (gridInclusion_gridBase hb h rfl)
  · exact he2 ▸ (representsLoop_fullCircle.map (column corner corner_ne)).map_of_eq _
      (gridInclusion_gridBase hb h rfl)

end FurtherNotions.TorusFactors

end
