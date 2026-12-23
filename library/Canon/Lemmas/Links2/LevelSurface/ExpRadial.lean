/-
The product neighbourhood of the unit sphere given by exponential radii.
-/
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The exponential radial map

The map `(x, t) ↦ eᵗ • x` is a diffeomorphism of the product of the unit sphere and the line onto
the complement of the origin.  It preserves orientation when the sphere has even dimension.
-/

open Function Metric Module Set
open scoped ContDiff Manifold

noncomputable section

namespace Published2.LevelSurface

variable {n : ℕ}

/-- The map `(x, t) ↦ eᵗ • x` from the product of the unit sphere and the line. -/
def expRadial (q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))

/-- The norm of `eᵗ • x` is `eᵗ`. -/
theorem norm_expRadial (q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ) :
    ‖expRadial q‖ = Real.exp q.2 := by
  rw [expRadial, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The function `‖y‖² - 1` has the sign of `t` at the point `eᵗ • x`. -/
theorem sign_expRadial (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (t : ℝ) :
    SignType.sign (‖expRadial (x, t)‖ ^ 2 - 1) = SignType.sign t := by
  rw [norm_expRadial]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [sign_neg ht, sign_neg (sub_neg.2 (pow_lt_one₀ (Real.exp_pos t).le (Real.exp_lt_one_iff.2 ht)
      two_ne_zero))]
  · simp
  · rw [sign_pos ht, sign_pos (sub_pos.2 (one_lt_pow₀ (Real.one_lt_exp_iff.2 ht) two_ne_zero))]

/-- The points `eᵗ • x` are the non-zero vectors. -/
theorem range_expRadial :
    range (expRadial (n := n)) = {0}ᶜ := by
  ext y
  refine ⟨?_, fun hy => ⟨(Schoenflies.sphereRetraction n y, Real.log ‖y‖), ?_⟩⟩
  · rintro ⟨q, rfl⟩ h
    exact (Real.exp_pos q.2).ne' ((norm_expRadial q).symm.trans (norm_eq_zero.2 h))
  · rw [expRadial, Real.exp_log (norm_pos_iff.2 hy), Schoenflies.coe_sphereRetraction hy, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

theorem injective_expRadial : Injective (expRadial (n := n)) := fun p q h => by
  have h2 : p.2 = q.2 := Real.exp_injective (by rw [← norm_expRadial, h, norm_expRadial])
  refine Prod.ext (Subtype.ext (smul_right_injective _ (Real.exp_ne_zero p.2) ?_)) h2
  exact h.trans (by rw [expRadial, h2])

/-- The map `(x, t) ↦ eᵗ • x` is the radial map `(s, x) ↦ (1 + s) • x` in another parameter. -/
theorem expRadial_eq :
    expRadial (n := n) = Manifold.radial ∘ Prod.map (fun t => Real.exp t - 1) id ∘ Prod.swap := by
  funext q
  simp [expRadial, Manifold.radial]

/-- The map `(x, t) ↦ eᵗ • x` is smooth. -/
theorem contMDiff_expRadial :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (expRadial (n := n)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)

/-- The map `(x, t) ↦ eᵗ • x` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_expRadial :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (expRadial (n := n)) := by
  have hne : ∀ q, expRadial (n := n) q ≠ 0 := fun q =>
    (range_expRadial (n := n)).subset (mem_range_self q)
  let Φ : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ) (EuclideanSpace ℝ (Fin (n + 1))) ∞ :=
    { toFun := expRadial
      invFun := fun y => (Schoenflies.sphereRetraction n y, Real.log ‖y‖)
      source := univ
      target := {0}ᶜ
      map_source' := fun q _ => hne q
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => by
        refine injective_expRadial ?_
        change Real.exp (Real.log ‖expRadial q‖) •
          (Schoenflies.sphereRetraction n (expRadial q) : EuclideanSpace ℝ (Fin (n + 1))) = _
        rw [Real.exp_log (norm_pos_iff.2 (hne q)), Schoenflies.coe_sphereRetraction (hne q),
          smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne q)), one_smul]
      right_inv' := fun y (hy : y ≠ 0) => by
        change Real.exp (Real.log ‖y‖) •
          (Schoenflies.sphereRetraction n y : EuclideanSpace ℝ (Fin (n + 1))) = y
        rw [Real.exp_log (norm_pos_iff.2 hy), Schoenflies.coe_sphereRetraction hy,
          smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
      open_source := isOpen_univ
      open_target := isOpen_compl_singleton
      contMDiffOn_toFun := contMDiff_expRadial.contMDiffOn
      contMDiffOn_invFun := fun y (hy : y ≠ 0) =>
        ((Manifold.contMDiffAt_sphereRetraction hy).prodMk
          ((contDiffAt_norm ℝ hy).log (norm_ne_zero_iff.2 hy)).contMDiffAt).contMDiffWithinAt }
  exact fun q => ⟨Φ, mem_univ q, fun _ _ => rfl⟩

/-- The map `(x, t) ↦ eᵗ • x` preserves orientation when the sphere has even dimension: the
direction of the line, the outward normal, may then come last. -/
theorem preserves_expRadial (hn : 0 < n) (he : Even n) :
    ((Manifold.sphereOrientation n).prod Manifold.lineOrientation).Preserves
      (Manifold.Orientation.euclidean (n + 1)) (expRadial (n := n)) := by
  intro q
  have hφ : HasDerivAt (fun t => Real.exp t - 1) (Real.exp q.2) q.2 :=
    (Real.hasDerivAt_exp q.2).sub_const 1
  have hφo : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation
      (fun t => Real.exp t - 1) q.2 := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hφ.hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.det, LinearMap.det_ring, Real.exp_pos]
  have hφd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => Real.exp t - 1) q.2 :=
    hφ.differentiableAt.mdifferentiableAt
  have hs : ((Manifold.sphereOrientation n).prod Manifold.lineOrientation).PreservesAt
      (Manifold.lineOrientation.prod (Manifold.sphereOrientation n)) Prod.swap q :=
    Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simpa using he) q
  have hsd : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 n)) Prod.swap q :=
    mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
  have hpd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n))
      (Prod.map (fun t => Real.exp t - 1)
        (id : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _)) q.swap :=
    hφd.prodMap mdifferentiableAt_id
  rw [expRadial_eq]
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.preservesAt_radial hn (by simp [Real.exp_pos]))
    (Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.PreservesAt.prodMap hφo
      (Manifold.Orientation.preservesAt_id _ _) hφd mdifferentiableAt_id) hs hpd hsd)
    ((Manifold.contMDiff_radial _).mdifferentiableAt (by simp)) (hpd.comp q hsd)

/-- The reflection `t ↦ -t` reverses the orientation of the line. -/
theorem preserves_neg_line :
    Manifold.lineOrientation.Preserves (-Manifold.lineOrientation) (fun t : ℝ => -t) := fun t => by
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (finrank_self ℝ) (finrank_self ℝ)
    (Basis.singleton (Fin 1) ℝ) (Basis.singleton (Fin 1) ℝ) rfl rfl ?_
  have h : (Basis.singleton (Fin 1) ℝ).det (fun i =>
      fderiv ℝ (fun t : ℝ => -t) t (Basis.singleton (Fin 1) ℝ i)) = -1 := by
    simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  rw [mfderiv_eq_fderiv]
  exact h.trans_lt (by norm_num)

end Published2.LevelSurface
