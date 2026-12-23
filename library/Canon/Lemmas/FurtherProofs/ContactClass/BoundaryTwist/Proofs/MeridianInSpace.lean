/-
The meridian of a tube that is read in space links the core once.
-/
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.SurfaceSign
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.WoundAnnulus

/-!
# Meridians in space

A tube with the orientation of the manifold is read in space by a map that preserves orientation.
Its meridian links the core once.

## Main result

* `FurtherProofs.ContactClass.linkingWith_meridian`
-/

open Set Filter Function Topology Knot FloerAnalysis OpenPartialHomeomorph
open scoped Manifold Real unitInterval ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {p : N.carrier} {φ : N.carrier → EuclideanSpace ℝ (Fin 3)}

/-- The disc is moved into its interior by the identity to first order. -/
private theorem hasFDerivAt_squeeze :
    HasFDerivAt (fun x : ℝ × ℂ => (x.1, univUnitBall x.2)) (ContinuousLinearMap.id ℝ (ℝ × ℂ))
      (0, 0) := by
  have h0 : HasFDerivAt (univUnitBall : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hd : DifferentiableAt ℝ (fun x : ℂ => (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) 0 :=
      (((differentiable_id.norm_sq ℂ).const_add 1).differentiableAt.sqrt (by simp)).inv (by simp)
    have h := hd.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
    rw [show (univUnitBall : ℂ → ℂ) = fun x => (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x from
      funext univUnitBall_apply]
    simpa [Pi.smul_def'] using h
  exact hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := (univUnitBall : ℂ → ℂ)) (f := Prod.snd)
    ((0 : ℝ), (0 : ℂ)) h0 hasFDerivAt_snd)

/-- **The meridian links the core once.** -/
theorem linkingWith_meridian (hφ : IsSpaceChart N p φ) (hT : ∀ t w, ‖w‖ ≤ 1 → T 0 (t, w) ≠ p)
    (hTo : T.PreservesOrientation N.orientation) (hκ : ContDiff ℝ 1 fun t => φ (K 0 t))
    (hpκ : Periodic (fun t => φ (K 0 t)) (2 * π)) (μ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hμ : ∀ z : Circle, μ z = φ (T 0 (0, z))) (hμκ : ∀ z, μ z ∉ range fun t => φ (K 0 t)) :
    linkingWith hκ hpκ μ hμκ = 1 := by
  have hball : ∀ w : ℂ, ‖univUnitBall w‖ ≤ 1 := fun w => by
    have := (univUnitBall (E := ℂ)).map_source (x := w) (by
      rw [univUnitBall_source]; trivial)
    rw [univUnitBall_target, mem_ball_zero_iff] at this
    exact this.le
  set G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun x => φ (T 0 x) with hG
  have hGs : ∀ x : ℝ × ℂ, ‖x.2‖ ≤ 1 → ContDiffAt ℝ ∞ G x := fun x hx =>
    contMDiffAt_iff_contDiffAt.1
      ((hφ.isLocalDiffeomorphAt _ (hT x.1 x.2 hx)).contMDiffAt.comp x (T.contMDiff_self 0 x))
  set F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun x => G (x.1, univUnitBall x.2) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun x =>
    ContDiffAt.comp x (g := G) (f := fun x : ℝ × ℂ => (x.1, univUnitBall x.2)) (hGs _ (hball _))
      (contDiff_fst.prodMk (contDiff_univUnitBall.comp contDiff_snd)).contDiffAt
  -- the frame of the tube at the core
  have hD : 0 < GaussLinking.det3 (coords3 (fderiv ℝ F (0, 0) (1, 0)))
      (coords3 (fderiv ℝ F (0, 0) (0, 1))) (coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) := by
    have h1 : fderiv ℝ F (0, 0) = fderiv ℝ G (0, 0) := by
      have h2 : HasFDerivAt G (fderiv ℝ G (0, 0)) ((0 : ℝ), univUnitBall (0 : ℂ)) := by
        rw [univUnitBall_apply_zero]
        exact ((hGs (0, 0) (by simp)).differentiableAt (by simp)).hasFDerivAt
      exact (HasFDerivAt.comp (f := fun x : ℝ × ℂ => (x.1, univUnitBall x.2)) (0, 0) h2
        hasFDerivAt_squeeze).fderiv
    rw [h1, det3_coords3]
    have h2 := (hφ.preservesAt _ (hT 0 0 (by simp))).comp (hTo 0 (0, 0))
      ((hφ.isLocalDiffeomorphAt _ (hT 0 0 (by simp))).contMDiffAt.mdifferentiableAt (by simp))
      ((T.contMDiff_self 0 (0, 0)).mdifferentiableAt (by simp))
    obtain ⟨hfin, hpres⟩ := (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 h2
    have h3 := (hpres (Manifold3.realComplexBasis.reindex
      (finCongr Manifold3.finrank_real_prod_complex.symm))).1 (by
        show Canon.IsPositiveFrame Manifold3.stdOrientationRealComplex _
        rw [Manifold3.stdOrientationRealComplex_eq]
        exact Canon.isPositiveFrame_orientation_self _)
    have h4 := (isPositiveFrame_euclidean_iff _ fun i =>
      fderiv ℝ G (0, 0) (Manifold3.realComplexBasis i)).1.1 (by
        refine Eq.mp (congrArg (Canon.IsPositiveFrame _) (funext fun i => ?_)) h3
        rw [← mfderiv_eq_fderiv, Canon.frameMap, Module.Basis.reindex_apply]
        rfl)
    rwa [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two] at h4
  have hint := linkingIntegral_core_meridian (F := F) (hFs.of_le (WithTop.coe_le_coe.2 le_top))
    (fun t w => congrArg φ (T.periodic 0 t _)) (fun s t w w' h => by
      obtain ⟨-, h1, h2⟩ := T.injective (hφ.injOn (hT s _ (hball w)) (hT t _ (hball w')) h)
      exact ⟨univUnitBall.injOn (by rw [univUnitBall_source]; trivial)
        (by rw [univUnitBall_source]; trivial) h1, h2⟩) hD.ne'
  rw [Real.sign_of_pos hD, mul_one] at hint
  -- the meridian is pushed into the tube
  have harg : ∀ w, φ (T 0 (0, w)) = spaceTube T φ (1, w) := fun w => by
    rw [← Circle.exp_zero, spaceTube_exp]
  have hoff : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → φ (T 0 (0, w)) ∉ range fun t => φ (K 0 t) := by
    rintro w h0 h1 ⟨t, ht⟩
    have h2 : K 0 t = T 0 (0, w) :=
      hφ.injOn (T.core 0 t ▸ hT t 0 (by simp)) (hT 0 w h1) ht
    exact T.apply_notMem_range 0 0 h0 ⟨t, h2⟩
  have hsq : ∀ z : Circle, univUnitBall (z : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) * z := fun z => by
    rw [univUnitBall_apply, Circle.norm_coe, Complex.real_smul]
    norm_num
  have hs0 : 0 < (√2)⁻¹ := by positivity
  have hs1 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  let r : I → ℝ := fun u => (1 - u) * (√2)⁻¹ + u
  have hr0 : ∀ u, 0 < r u := fun u => by
    rcases u.2.2.eq_or_lt with hu | hu
    · simp [r, hu]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hu) hs0) u.2.1
  have hr1 : ∀ (u : I) (z : Circle), ‖(r u : ℂ) * z‖ ≤ 1 := fun u z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr0 u).le]
    have := mul_le_mul_of_nonneg_left hs1 (sub_nonneg.2 u.2.2)
    simp only [r]
    linarith
  have hH : ∀ (u : I) (z : Circle), spaceTube T φ (1, (r u : ℂ) * z) ∉ range fun t => φ (K 0 t) :=
    fun u z => harg _ ▸ hoff _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hr0 u).ne')
      (Circle.coe_ne_zero z)) (hr1 u z)
  let H : C(I × Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun x => spaceTube T φ (1, (r x.1 : ℂ) * x.2),
    continuous_spaceTube hφ hT (by fun_prop) fun x => hr1 x.1 x.2⟩
  rw [← linkingWith_eq_of_homotopy hκ hpκ (ℓ := H.comp ⟨fun z => (0, z), by fun_prop⟩)
    (fun z => hH 0 z) hμκ H (fun x => hH x.1 x.2) (fun z => rfl) fun z => by
      rw [hμ, harg]
      simp [H, r]]
  have h1 := linkingWith_mul_eq hκ hpκ (γ := fun θ => F (0, Complex.exp (θ * Complex.I)))
    ((hFs.comp (contDiff_const.prodMk (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)))).of_le (by simp))
    (H.comp ⟨fun z => (0, z), by fun_prop⟩) (fun z => hH 0 z) fun θ => by
      show spaceTube T φ (1, (r 0 : ℂ) * Circle.exp θ) = φ (T 0 (0, univUnitBall _))
      rw [← harg, ← Circle.coe_exp, hsq]
      simp [r]
  have hcore : (fun s => F (s, 0)) = fun t => φ (K 0 t) := funext fun s => by
    show φ (T 0 (s, univUnitBall 0)) = _
    rw [univUnitBall_apply_zero, T.core]
  rw [hcore] at hint
  have h2 := mul_right_cancel₀ (by positivity) ((h1.trans hint).trans (one_mul _).symm)
  exact_mod_cast h2

end FurtherProofs.ContactClass

end
