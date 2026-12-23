/-
Closed surface groups of genus at least two are word-hyperbolic.
-/
import Canon.Lemmas.Hyperbolic.FuchsianSurfaceExample
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.SvarcMilnor
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.HalfSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Geometry.Hyperbolic.PlaneIsometry
import Canon.Lemmas.Teichmuller.Penner.IsometryPlane

/-!
# Closed surface groups are word-hyperbolic

The hyperbolic plane is geodesic and, as a plane in hyperbolic 3-space, satisfies the four-point
condition.  A discrete faithful cocompact representation of the surface group lets it act properly
and cocompactly on the plane, so the Švarc–Milnor lemma applies.

## Main results

* `UpperHalfPlane.dist_add_dist_le_max`: the four-point condition for the hyperbolic plane.
* `Group.isWordHyperbolic_surfaceGroup`: closed surface groups of genus `g ≥ 2` are
  word-hyperbolic.
-/

open Set Metric
open scoped MatrixGroups UpperHalfPlane

namespace UpperHalfPlane

/-- The vertical plane of hyperbolic 3-space is an isometric copy of the hyperbolic plane. -/
theorem dist_pleatedVerticalPlane (z w : ℍ) :
    dist (Hyperbolic.Pleated.verticalPlane z) (Hyperbolic.Pleated.verticalPlane w) = dist z w := by
  have h : (‖((z : ℂ) - w)‖) = √(Complex.normSq ((z.re : ℂ) - w.re) + (z.im - w.im) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    simp [sq]
  rw [UpperHalfPlane.dist_eq z w, Complex.dist_eq, h, Hyperbolic.UpperHalfSpace.dist_eq]
  rfl

/-- The four-point condition: the hyperbolic plane is Gromov hyperbolic. -/
theorem dist_add_dist_le_max :
    ∀ x y z w : ℍ,
      dist x z + dist y w ≤ max (dist x y + dist z w) (dist x w + dist y z) + 6 := by
  intro x y z w
  simpa only [dist_pleatedVerticalPlane] using Hyperbolic.dist_add_dist_le_max
      (Hyperbolic.Pleated.verticalPlane x) (Hyperbolic.Pleated.verticalPlane y) (Hyperbolic.Pleated.verticalPlane z)
      (Hyperbolic.Pleated.verticalPlane w)

/-- Two points of the hyperbolic plane are joined by a segment parametrised by arc length. -/
theorem exists_segment_dist (a b : ℍ) :
    ∃ g : ℝ → ℍ, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t| := by
  obtain ⟨M, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I a
  obtain ⟨θ, hθ⟩ := Teichmuller.exists_rot_re_eq_zero (M⁻¹ • b)
  set N := M * (Teichmuller.rot θ)⁻¹
  have hI : M • UpperHalfPlane.I = N • imAxis 0 := by
    have h0 : imAxis 0 = UpperHalfPlane.I :=
      UpperHalfPlane.ext (Complex.ext (by simp [imAxis]) (by simp [imAxis]))
    conv_lhs => rw [← inv_smul_smul (Teichmuller.rot θ) UpperHalfPlane.I, Teichmuller.rot_smul_I]
    rw [h0, mul_smul]
  obtain ⟨τ, hτ⟩ : ∃ τ, imAxis τ = Teichmuller.rot θ • M⁻¹ • b :=
    ⟨Real.log (Teichmuller.rot θ • M⁻¹ • b).im, UpperHalfPlane.ext (Complex.ext hθ.symm
      (Real.exp_log (Teichmuller.rot θ • M⁻¹ • b).im_pos))⟩
  have hb : b = N • imAxis τ := by
    rw [hτ, mul_smul, inv_smul_smul, smul_inv_smul]
  have hd : dist (M • UpperHalfPlane.I) b = |τ| := by
    rw [hI, hb, dist_smul, isometry_imAxis.dist_eq, Real.dist_eq, zero_sub, abs_neg]
  rcases le_total 0 τ with h | h
  · refine ⟨fun s => N • imAxis s, hI.symm, by simp only [hd, abs_of_nonneg h, ← hb],
      fun s _ t _ => ?_⟩
    rw [dist_smul, isometry_imAxis.dist_eq, Real.dist_eq]
  · refine ⟨fun s => N • imAxis (-s), by simp only [neg_zero, hI], by
      simp only [hd, abs_of_nonpos h, neg_neg, ← hb], fun s _ t _ => ?_⟩
    rw [dist_smul, isometry_imAxis.dist_eq, Real.dist_eq, ← abs_neg]
    congr 1
    ring

end UpperHalfPlane

namespace Group

/-- The fundamental group of a closed orientable surface of genus at least two is
word-hyperbolic. -/
theorem isWordHyperbolic_surfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    IsWordHyperbolic (PresentedGroup {Surface.surfaceRelator g}) := by
  obtain ⟨ρ, hinj, hdisc, C, hC, hcov⟩ := Hyperbolic.FuchsianSurface.exists_cocompact_rep hg
  let Γ := ρ.range.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  have : DiscreteTopology Γ := GarsideBaxter.Fuchsian.discreteTopology_comap_mk ρ.range
  let : MulAction (PresentedGroup {Surface.surfaceRelator g}) ℍ :=
    MulAction.compHom ℍ (Matrix.ProjectiveSpecialLinearGroup.toPGL.comp ρ)
  have hsmul : ∀ (γ : PresentedGroup {Surface.surfaceRelator g}) (M : SL(2, ℝ)) (w : ℍ),
      (M : PSL(2, ℝ)) = ρ γ → γ • w = M • w := by
    intro γ M w hM
    show Matrix.ProjectiveSpecialLinearGroup.toPGL (ρ γ) • w = _
    rw [← hM]
    exact UpperHalfPlane.pglMk_smul _ w
  choose L hL using fun γ => QuotientGroup.mk_surjective (ρ γ)
  have hiso : ∀ γ : PresentedGroup {Surface.surfaceRelator g}, Isometry fun w : ℍ => γ • w :=
    fun γ => by simpa only [hsmul γ (L γ) _ (hL γ)] using isometry_smul ℍ (L γ)
  let φ : PresentedGroup {Surface.surfaceRelator g} →* (ℍ ≃ᵢ ℍ) :=
    { toFun := fun γ => ⟨MulAction.toPerm γ, hiso γ⟩
      map_one' := IsometryEquiv.ext fun w =>
        show (1 : PresentedGroup {Surface.surfaceRelator g}) • w = w from one_smul _ w
      map_mul' := fun a b => IsometryEquiv.ext fun w =>
        show (a * b) • w = a • b • w from mul_smul a b w }
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn
    (f := fun c : SL(2, ℝ) => dist UpperHalfPlane.I (c • UpperHalfPlane.I))
    (Continuous.continuousOn (continuous_const.dist (continuous_id.smul continuous_const)))
  refine isWordHyperbolic_of_orbit φ (o := UpperHalfPlane.I) UpperHalfPlane.dist_add_dist_le_max (by norm_num)
    UpperHalfPlane.exists_segment_dist (D := D) (fun z => ?_) fun r => ?_
  · obtain ⟨e, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
    obtain ⟨γ, M, c, hc, hM, rfl⟩ := hcov e
    refine ⟨γ, ?_⟩
    show dist _ (γ • UpperHalfPlane.I) ≤ D
    rw [hsmul γ M _ hM, mul_smul, dist_smul, dist_comm]
    exact (le_abs_self _).trans (hD c hc)
  · have hK := isCompact_closedBall UpperHalfPlane.I r
    let l : PresentedGroup {Surface.surfaceRelator g} → Γ := fun γ => ⟨L γ, γ, (hL γ).symm⟩
    refine Set.Finite.of_finite_image (f := l) ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := Γ) (isCompact_singleton (x := UpperHalfPlane.I)) hK).subset ?_)
      fun a _ b _ hab => hinj ((hL a).symm.trans
        ((congrArg (fun m : Γ => (m.1 : PSL(2, ℝ))) hab).trans (hL b)))
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨γ • UpperHalfPlane.I, ⟨_, rfl, (hsmul γ (L γ) _ (hL γ)).symm⟩, ?_⟩
    rw [mem_closedBall, dist_comm]
    exact hγ

end Group
