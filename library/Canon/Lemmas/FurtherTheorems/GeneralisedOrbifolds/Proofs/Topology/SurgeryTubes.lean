/-
The surgeries of the chain of surgeries are exchanges of solid tori along tubes.
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.SurgeryMap
import Canon.Homfly.GraphBasis.Proofs.Manifold.TubeCoords
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Geometry.Conifold.SolidTorusTopology
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Topology.SolidTorus

/-!
# Surgeries along one tube

A surgery along one tube, given on the copies of the bordisms, is an exchange of two solid tori
along a tube.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isTubeSurgery_surgeryMap`
-/

open Set Function Filter Module BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The coordinates `(θ, x, y) ↦ (exp (i θ), x + i y)` of the open solid torus. -/
def torusCoord (p : ℝ × ℝ × ℝ) : Circle × ℂ := (Circle.exp p.1, ⟨p.2.1, p.2.2⟩)

/-- The differential of the coordinates of the solid torus. -/
theorem hasMFDerivAt_torusCoord (p : ℝ × ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) torusCoord p
      (((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod
        ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 1) (Circle.exp ∘ Prod.fst) p
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) :=
    (Manifold.mdifferentiableAt_circleExp p.1).hasMFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.hasMFDerivAt
  exact h1.prodMk ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.hasMFDerivAt

/-- The coordinates of the solid torus preserve the orientations. -/
theorem preserves_torusCoord :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).Preserves
      (Surface.circleOrientation.prod PlanarDomain.planeOrientation) torusCoord := fun p => by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) RibbonGraphB.finrank_space
    ConifoldTransition.finrank_solidTorus (Basis.ofEquivFun RibbonGraphB.spaceCoord)
    (ConifoldTransition.solidTorusFrame (torusCoord p)) rfl ?_ ?_
  · refine Eq.trans ?_ (Orientation.prod_reindex_orientation (E := EuclideanSpace ℝ (Fin 1))
      (F := ℂ) finrank_euclideanSpace_fin Complex.finrank_real_complex
      (Surface.circleFrame (Circle.exp p.1)) Complex.basisOneI _)
    exact congrArg (Orientation.prod (R := ℝ) (E := EuclideanSpace ℝ (Fin 1)) (F := ℂ)
      (Surface.circleOrientation.toFun (Circle.exp p.1)))
      (PlanarDomain.planeOrientation_toFun ⟨p.2.1, p.2.2⟩)
  · have e : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) torusCoord p
        (Basis.ofEquivFun RibbonGraphB.spaceCoord i)) =
        ConifoldTransition.solidTorusFrame (torusCoord p) := by
      rw [(hasMFDerivAt_torusCoord p).mfderiv]
      funext i
      obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 1) (n := 2)).surjective i
      refine Eq.trans ?_ (ConifoldTransition.solidTorusFrame_apply (torusCoord p) s).symm
      rcases s with s | s
      · fin_cases s
        exact (congrArg _ RibbonGraphB.spaceBasis_apply.1).trans (Prod.ext
          ((Surface.circleTangent_exp p.1).trans (one_smul ℝ _)).symm
          (map_zero Complex.equivRealProdCLM.symm))
      · fin_cases s
        · exact (congrArg _ RibbonGraphB.spaceBasis_apply.2.1).trans (Prod.ext
            (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1))
            (congrFun Complex.coe_basisOneI 0).symm)
        · exact (congrArg _ RibbonGraphB.spaceBasis_apply.2.2).trans (Prod.ext
            (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1))
            (congrFun Complex.coe_basisOneI 1).symm)
    exact lt_of_lt_of_eq one_pos ((congrArg (Basis.det _) e).trans (Basis.det_self _)).symm

open SkeinStructure.GraphBasis in
/-- **A surgery along one tube is an exchange of solid tori.** -/
theorem isTubeSurgery_surgeryMap {S S' : ClosedOrientedManifold 2} {V V' : BordismB S S'}
    {τ : Circle × ℂ → V.toOther.carrier} {σ : Circle × ℂ → V'.toOther.carrier}
    {f : V.toOther.carrier → V'.toOther.carrier}
    (h : V.toOther.IsSurgeryAlong V'.toOther (fun _ : Fin 1 => τ) (fun _ => σ) f) :
    IsTubeSurgery V V' (V.toOtherPoint.symm ∘ τ) (V'.toOtherPoint.symm ∘ σ) (surgeryMap f) := by
  have hτ := isOrientedTube_of_surgery h
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ (V.toOtherPoint.symm ∘ τ) :=
    fun p => (hτ.isLocalDiffeomorph p).comp _ _ (V.toOtherDiffeomorph.symm.isLocalDiffeomorph _)
  have hcore : ∀ {W : BordismB S S'} {ρ : Circle × ℂ → W.toOther.carrier},
      {x | ∀ z, x ≠ (W.toOtherPoint.symm ∘ ρ) (z, 0)} = (coreSet ρ)ᶜ := fun {W ρ} => by
    ext x
    refine ⟨fun hx hm => ?_, fun hx z hz => hx ⟨_, ⟨z, rfl⟩, hz.symm⟩⟩
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hm
    exact hx z hz.symm
  have hx : ∀ {x : V.carrier}, (∀ z, x ≠ (V.toOtherPoint.symm ∘ τ) (z, 0)) → x ∉ coreSet τ :=
    fun {x} hx => hcore.le hx
  refine ⟨hl, V.toOtherPoint.symm.injective.comp hτ.isOpenEmbedding.injective, fun p => ?_,
    fun p => (h.gluing.newTube_isLocalDiffeomorph 0 p).comp _ _
      (V'.toOtherDiffeomorph.symm.isLocalDiffeomorph _),
    V'.toOtherPoint.symm.injective.comp (h.gluing.newTube_isOpenEmbedding 0).injective,
    fun x h' => isLocalDiffeomorphAt_surgeryMap h (hx h'),
    fun x h' => preservesAt_surgeryMap h (hx h'), hcore ▸ injOn_surgeryMap h,
    by rw [hcore, hcore]; exact image_surgeryMap h, fun z u r hr => ?_, ?_, ?_⟩
  · obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    have e : torusCoord (θ, p.2.re, p.2.im) = p := Prod.ext hθ rfl
    rw [← e]
    exact Manifold.Orientation.PreservesAt.of_comp_right (preserves_torusCoord _)
      (preservesAt_tubeCoord hτ _) (hl.contMDiff.mdifferentiable (by simp) _)
      (hasMFDerivAt_torusCoord _).mdifferentiableAt
  · have hru : (r : ℂ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero u)
    refine congrArg V'.toOtherPoint.symm ?_
    change f (V.toOtherPoint (V.toOtherPoint.symm (τ (z, r * u)))) = σ (u, r * z)
    rw [Equiv.apply_symm_apply]
    refine (h.gluing.gluing 0 z _ hru).trans (congrArg σ (Prod.ext ?_ ?_))
    · change Circle.exp (Complex.arg (r * u)) = u
      rw [Complex.arg_real_mul _ hr, Circle.exp_arg]
    · change (‖(r : ℂ) * u‖ : ℂ) * z = r * z
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  · obtain ⟨ε, hε, hO⟩ := Manifold.exists_forall_halfLineCoord_lt_mem isOpen_interior fun y =>
      mem_interior_iff_mem_nhds.2 (surgeryMap_inCollar h y)
    exact ⟨ε, hε, fun p hp => (interior_subset (hO p hp) :)⟩
  · obtain ⟨ε, hε, hO⟩ := Manifold.exists_forall_halfLineCoord_lt_mem isOpen_interior fun y =>
      mem_interior_iff_mem_nhds.2 (surgeryMap_outCollar h y)
    exact ⟨ε, hε, fun p hp => (interior_subset (hO p hp) :)⟩

end FurtherTheorems.GeneralisedOrbifolds
