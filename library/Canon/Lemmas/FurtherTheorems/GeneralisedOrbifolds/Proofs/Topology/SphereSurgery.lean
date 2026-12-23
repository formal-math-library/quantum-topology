/-
A surgery along an unknotted tube of the 3-sphere that gives the 3-sphere again.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CoreTwist
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Topology.SurgeryTubes
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.LensSpace.UnknotSurgery

/-!
# A surgery of the 3-sphere that gives the 3-sphere

Write the points of the 3-sphere as pairs `(a, b)` of complex numbers.  The twist
`(a, b) ↦ (a, b |a| / a)` of the complement of the circle `a = 0` exchanges the circles of the tubes
`(z, x) ↦ (x z, z)` and `(u, y) ↦ (y u, u⁻¹)` about this circle, up to the norm.  So it is a surgery
of the 3-sphere along an unknotted tube, and the result is the 3-sphere.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isTubeSurgery_sphere`
-/

open BordismB Function Metric Module Set WRT.Clifford
open FurtherTheory.TwistEigenvalue Knot.SphereTube
open FurtherProofs.RationalSurgery.FarFloer.LensSpace
open scoped Manifold ContDiff Topology

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The coordinates `(t, x + i y) ↦ (t, x, y)`. -/
def lineCoords : (ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.equivRealProdCLM

/-- The coordinates preserve the orientations. -/
theorem preservesAt_lineCoords (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) lineCoords
      x := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex RibbonGraphB.finrank_space Manifold3.realComplexBasis
    (Basis.ofEquivFun RibbonGraphB.spaceCoord) Manifold3.stdOrientationRealComplex_eq rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℝ × ℝ) lineCoords x
      (Manifold3.realComplexBasis i)) = fun i => lineCoords (Manifold3.realComplexBasis i) := by
    funext i
    rw [mfderiv_eq_fderiv, lineCoords.fderiv]
    rfl
  have h' := RibbonGraphB.det_spaceBasis fun i => lineCoords (Manifold3.realComplexBasis i)
  rw [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two] at h'
  have h1 : (0 : ℝ) < RibbonGraphB.det3 (lineCoords ((1 : ℝ), (0 : ℂ)))
      (lineCoords ((0 : ℝ), (1 : ℂ))) (lineCoords ((0 : ℝ), Complex.I)) := by
    simp [lineCoords, RibbonGraphB.det3]
  exact lt_of_lt_of_eq h1 (h'.symm.trans
    (congrArg (Basis.ofEquivFun RibbonGraphB.spaceCoord).det hfun.symm))

/-- The covering `(t, w) ↦ (exp (i t), w)` of the open solid torus preserves the orientations. -/
theorem preserves_circleExp_prod :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Surface.circleOrientation.prod PlanarDomain.planeOrientation)
      (Prod.map Circle.exp (id : ℂ → ℂ)) := fun x =>
  (preserves_torusCoord (lineCoords x)).comp (preservesAt_lineCoords x)
    (hasMFDerivAt_torusCoord _).mdifferentiableAt lineCoords.differentiableAt.mdifferentiableAt

variable {L : Knot.Link (𝓡 3) S3 1}

/-- The circle form of a tube of the 3-sphere that preserves the orientation preserves it. -/
theorem preserves_circleTube {T : Knot.Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves
      (Manifold.sphereOrientation 3) (T.circleTube 0) := fun p => by
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
  have e : Prod.map Circle.exp (id : ℂ → ℂ) (t, p.2) = p := Prod.ext ht rfl
  rw [← e]
  exact Manifold.Orientation.PreservesAt.of_comp_right (preserves_circleExp_prod (t, p.2))
    ((T.circleTube_comp_exp 0).symm ▸ hT 0 (t, p.2))
    ((T.isLocalDiffeomorph_circleTube 0).contMDiff.mdifferentiable (by simp) _)
    ((hasMFDerivAt_torusCoord _).mdifferentiableAt.comp (t, p.2)
      lineCoords.differentiableAt.mdifferentiableAt)

/-- The tube `(z, x) ↦ (z ^ k x, z)` of the circle `a = 0`, up to the norm. -/
def axisTube (k : ℤ) (p : Circle × ℂ) : S3 :=
  sphereSwap ((tube k).circleTube 0 p)

/-- The coordinates of a point of the tube. -/
theorem coord_axisTube (k : ℤ) (z : Circle) (x : ℂ) :
    coord₁ (axisTube k (z, x) : EuclideanSpace ℝ (Fin 4)) =
        ((√(1 + ‖x‖ ^ 2))⁻¹ : ℝ) * ((z ^ k : Circle) * x) ∧
      coord₂ (axisTube k (z, x) : EuclideanSpace ℝ (Fin 4)) = ((√(1 + ‖x‖ ^ 2))⁻¹ : ℝ) * z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [axisTube, Knot.Tube.circleTube_exp]
  have hw : ((Circle.exp t ^ k : Circle) : ℂ) * x = twist k (t, x) := by
    rw [twist, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul, mul_assoc]
  rw [hw, Circle.coe_exp]
  exact ⟨(zCoord_sphereSwap _).trans (wCoord_tubeFun k (t, x)),
    (wCoord_sphereSwap _).trans (zCoord_tubeFun k (t, x))⟩

/-- The core of a tube of the axis is the axis. -/
theorem exists_eq_axisTube_iff (k : ℤ) (y : S3) :
    (∃ z, y = axisTube k (z, 0)) ↔ coord₁ (y : EuclideanSpace ℝ (Fin 4)) = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨z, rfl⟩
    rw [(coord_axisTube k z 0).1, mul_zero, mul_zero]
  · have h2 : ‖coord₂ (y : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      have h3 := normSq_add y
      rw [← norm_coord₁_sq, ← norm_coord₂_sq, h, norm_zero, zero_pow two_ne_zero, zero_add] at h3
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = coord₂ (y : EuclideanSpace ℝ (Fin 4)) :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 h2⟩, rfl⟩
    refine ⟨z, ext_coord ?_ ?_⟩
    · rw [(coord_axisTube k z 0).1, mul_zero, mul_zero, h]
    · rw [(coord_axisTube k z 0).2, hz]
      simp

/-- The twist exchanges the circles of two tubes of the axis. -/
theorem coreTwist_axisTube (z u : Circle) {r : ℝ} (hr : 0 < r) :
    coreTwist (-1) (axisTube 1 (z, r * u)) = axisTube (-1) (u⁻¹, r * z) := by
  have hn : ∀ v : Circle, ‖(r : ℂ) * v‖ = r := fun v => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h1 : coord₁ (axisTube 1 (z, r * u) : EuclideanSpace ℝ (Fin 4)) =
      ((√(1 + r ^ 2))⁻¹ * r : ℝ) * (z * u : Circle) := by
    rw [(coord_axisTube 1 z _).1, hn, zpow_one, Circle.coe_mul]
    push_cast
    ring
  have hd : PlanarDomain.dir (coord₁ (axisTube 1 (z, r * u) : EuclideanSpace ℝ (Fin 4))) =
      z * u := by
    rw [h1]
    exact PlanarDomain.dir_mul_coe (by positivity) _
  refine ext_coord ?_ ?_
  · rw [coord₁_coreTwist, h1, (coord_axisTube (-1) _ _).1, hn, zpow_neg_one, inv_inv,
      Circle.coe_mul]
    push_cast
    ring
  · rw [coord₂_coreTwist, hd, (coord_axisTube 1 z _).2, (coord_axisTube (-1) _ _).2, hn, hn,
      mul_assoc, ← Circle.coe_mul, zpow_neg_one, mul_inv_rev, mul_inv_cancel_comm_assoc]

/-- The exchange of the coordinates as a diffeomorphism of the sphere. -/
def swapDiffeo : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv := sphereSwap
  contMDiff_toFun := contMDiff_sphereSwap
  contMDiff_invFun := by
    rw [show ⇑sphereSwap.symm = sphereSwap from funext fun x =>
      sphereSwap.symm_apply_eq.2 (sphereSwap_sphereSwap x).symm]
    exact contMDiff_sphereSwap

/-- The tubes of the axis are local diffeomorphisms. -/
theorem isLocalDiffeomorph_axisTube (k : ℤ) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (axisTube k) := fun p =>
  ((tube k).isLocalDiffeomorph_circleTube 0 p).comp _ _ (swapDiffeo.isLocalDiffeomorph _)

/-- The tubes of the axis are injective. -/
theorem injective_axisTube (k : ℤ) : Injective (axisTube k) :=
  sphereSwap.injective.comp ((tube k).injective_circleTube 0)

/-- The tubes of the axis preserve the orientations. -/
theorem preserves_axisTube (k : ℤ) :
    (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves
      (Manifold.sphereOrientation 3) (axisTube k) := fun p =>
  (preserves_sphereSwap _).comp (preserves_circleTube (preservesOrientation_tube k) p)
    (contMDiff_sphereSwap.mdifferentiable (by simp) _)
    (((tube k).isLocalDiffeomorph_circleTube 0).contMDiff.mdifferentiable (by simp) p)

/-- The 3-sphere is the bordism `BordismB.sphere 2`, with its orientation. -/
theorem exists_diffeomorph_sphere :
    ∃ Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier,
      (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation Φ :=
  ⟨Manifold.OverHalfSpace.diffeomorph (2 + 1) S3 ∞, Manifold.ModelChange.preserves_equiv _ _ _⟩

/-- The inversion of the circle of a tube. -/
def flipTube : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1⁻¹, p.2)
  invFun p := (p.1⁻¹, p.2)
  left_inv p := Prod.ext (inv_inv p.1) rfl
  right_inv p := Prod.ext (inv_inv p.1) rfl
  contMDiff_toFun := contMDiff_fst.inv.prodMk contMDiff_snd
  contMDiff_invFun := contMDiff_fst.inv.prodMk contMDiff_snd

/-- **A surgery of the 3-sphere along an unknotted tube that gives the 3-sphere.** -/
theorem exists_isTubeSurgery_sphere :
    ∃ (τ σ : Circle × ℂ → (BordismB.sphere 2).carrier)
      (ψ : (BordismB.sphere 2).carrier → (BordismB.sphere 2).carrier),
      IsTubeSurgery (BordismB.sphere 2) (BordismB.sphere 2) τ σ ψ := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_sphere
  have hd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) Φ x := Φ.mdifferentiable (by simp)
  have hd' : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 3) Φ.symm x := Φ.symm.mdifferentiable (by simp)
  have hc : ∀ k x, (∀ z, x ≠ Φ (axisTube k (z, 0))) ↔
      coord₁ (Φ.symm x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun k x => by
    rw [Ne, ← exists_eq_axisTube_iff k, not_exists]
    exact forall_congr' fun z => not_congr Φ.symm_apply_eq.symm
  have ht : ∀ x, (∀ z, x ≠ Φ (axisTube 1 (z, 0))) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (coreTwist (-1)) (Φ.symm x) := fun x hx =>
    isLocalDiffeomorphAt_coreTwist (-1) ((hc 1 x).1 hx)
  have hi : LeftInverse (coreTwist 1) (coreTwist (-1)) := fun x => by
    rw [coreTwist_coreTwist, add_neg_cancel, coreTwist_zero]
  refine ⟨Φ ∘ axisTube 1, Φ ∘ axisTube (-1) ∘ flipTube, Φ ∘ coreTwist (-1) ∘ Φ.symm,
    fun p => (isLocalDiffeomorph_axisTube 1 p).comp _ _ (Φ.isLocalDiffeomorph _),
    Φ.injective.comp (injective_axisTube 1),
    fun p => (hΦ _).comp (preserves_axisTube 1 p) (hd _)
      ((isLocalDiffeomorph_axisTube 1).contMDiff.mdifferentiable (by simp) p),
    fun p => (flipTube.isLocalDiffeomorph p).comp _ _
      ((isLocalDiffeomorph_axisTube (-1) _).comp _ _ (Φ.isLocalDiffeomorph _)),
    Φ.injective.comp ((injective_axisTube (-1)).comp flipTube.injective),
    fun x hx => (Φ.symm.isLocalDiffeomorph x).comp _ _
      ((ht x hx).comp _ _ (Φ.isLocalDiffeomorph _)),
    fun x hx => (hΦ _).comp ((preservesAt_coreTwist (-1) ((hc 1 x).1 hx)).comp
      (hΦ.diffeomorph_symm x) ((ht x hx).mdifferentiableAt (by simp)) (hd' x)) (hd _)
      (((ht x hx).mdifferentiableAt (by simp)).comp x (hd' x)),
    (Φ.injective.comp (hi.injective.comp Φ.symm.injective)).injOn, ?_, fun z u r hr => ?_,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩
  · ext x
    refine Iff.trans ?_ ((hc (-1) x).symm.trans (inv_surjective (G := Circle)).forall)
    refine ⟨?_, fun hx => ⟨Φ (coreTwist 1 (Φ.symm x)), (hc 1 _).2 ?_, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [coord₁_coreTwist] using (hc 1 y).1 hy
    · simpa [coord₁_coreTwist] using hx
    · simp [coreTwist_coreTwist, coreTwist_zero]
  · exact (congrArg (fun y => Φ (coreTwist (-1) y)) (Φ.symm_apply_apply _)).trans
      (congrArg Φ (coreTwist_axisTube z u hr))

end FurtherTheorems.GeneralisedOrbifolds
