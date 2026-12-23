/-
Hopf links in balls of the 3-sphere, carried to each other.
-/
import Canon.Lemmas.InstantonFloer.HopfBall
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Manifold.Orientation.Sphere

/-!
# Hopf links in balls of the 3-sphere

## Main result

* `FurtherProofs.SingularCube.exists_diffeomorph_hopfBall`: the Hopf links of two balls away from
  a set that does not separate the 3-sphere are carried to each other.
-/

open Metric Set SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {n n' : ℕ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}

/-- The expansion of the open unit ball onto space. -/
private def spread (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  OpenPartialHomeomorph.univUnitBall.symm p

/-- The expansion carries the ball of radius one half into the unit ball. -/
private theorem norm_spread_le {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1 / 2) :
    ‖spread p‖ ≤ 1 := by
  have h1 : ‖p‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg p]
  have h2 : 0 < √(1 - ‖p‖ ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [spread, OpenPartialHomeomorph.univUnitBall_symm_apply, norm_smul, norm_inv,
    Real.norm_of_nonneg h2.le, inv_mul_le_one₀ h2]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The part of a ball in which its Hopf link lies is that of an embedding of space which preserves
the orientation, up to a reflection of the disk in its real axis. -/
private theorem exists_embedding (B : HopfBall K) :
    ∃ (i : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (τ : ℂ ≃ₗᵢ[ℝ] ℂ),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ Function.Injective i ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) i ∧
      (∀ v, i v ∈ B '' closedBall 0 1) ∧ (∀ s : ℝ, τ s = s) ∧
      (∀ θ, B (ballCircle θ) = i (spread (ballCircle θ))) ∧
      ∀ w, ‖w‖ ≤ 1 → B (ballDisk (τ w)) = i (spread (ballDisk w)) := by
  let u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.univUnitBall
  have hu1 (v) : u v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ball_subset_closedBall (u.map_source (mem_univ v))
  have hus (p) (hp : ‖p‖ ≤ 1 / 2) : u (spread p) = p :=
    u.right_inv (mem_ball_zero_iff.2 (hp.trans_lt (by norm_num)))
  have hul : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u := fun v =>
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn u
      OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn (mem_univ v)
  have hsurj (f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (hf : Function.Injective f) : Function.Surjective f :=
    LinearMap.injective_iff_surjective (f := f.toLinearMap).1 hf
  have hBl (p) (hp : ‖p‖ ≤ 1) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B p :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun _ => B.contMDiff _)
      ⟨B.mfderiv_injective hp, hsurj _ (B.mfderiv_injective hp)⟩
  let i := B ∘ u
  have hil : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i := fun v =>
    (hul v).comp (hg := hBl _ (mem_closedBall_zero_iff.1 (hu1 v)))
  have hinj : Function.Injective i := fun v w h =>
    u.injOn (mem_univ v) (mem_univ w) (B.injOn (hu1 v) (hu1 w) h)
  have hsign (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (h0 : (Manifold.Orientation.euclidean 3).PreservesAt o i 0) (v) :
      (Manifold.Orientation.euclidean 3).PreservesAt o i v :=
    h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => hil x) (mem_univ 0) (mem_univ v)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3)
    (Manifold.sphereOrientation 3) ((hil 0).mfderivToContinuousLinearEquiv (by simp)).bijective
      with h0 | h0
  · refine ⟨i, LinearIsometryEquiv.refl ℝ ℂ, hil, hinj, hsign _ h0,
      fun v => ⟨u v, hu1 v, rfl⟩, fun s => rfl, fun θ => ?_, fun w hw => ?_⟩
    · exact congrArg B (hus _ (norm_ballCircle_le_half θ)).symm
    · exact congrArg B (hus _ (norm_ballDisk_le_half hw)).symm
  · let R := (ℝ ∙ (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection
    have hRp (p : EuclideanSpace ℝ (Fin 3)) : R p = !₂[p 0, p 1, -p 2] := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      ext k
      fin_cases k <;> simp [two_mul, EuclideanSpace.inner_single_left]
    have huR (p) (hp : ‖p‖ ≤ 1 / 2) : u (R (spread p)) = R p := by
      rw [← hus (R p) (by rwa [R.norm_map])]
      simp only [spread, OpenPartialHomeomorph.univUnitBall_symm_apply, map_smul, R.norm_map]
    refine ⟨i ∘ R, Complex.conjLIE, fun v => ?_, hinj.comp R.injective, fun v => ?_,
      fun v => ⟨u (R v), hu1 _, rfl⟩, Complex.conj_ofReal, fun θ => ?_, fun w hw => ?_⟩
    · exact (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (hg := hil _)
    · exact (Manifold.Orientation.PreservesAt.of_neg_right (hsign _ h0 (R v))).comp
        (Manifold.Orientation.euclidean_reverses_reflection _ (by simp) v)
        ((hil _).mdifferentiableAt (by simp)) R.differentiable.mdifferentiable.mdifferentiableAt
    · refine congrArg B (((hRp _).trans ?_).symm.trans (huR _ (norm_ballCircle_le_half θ)).symm)
      simp [ballCircle]
    · refine congrArg B (((hRp _).trans ?_).symm.trans (huR _ (norm_ballDisk_le_half hw)).symm)
      simp [ballDisk, neg_div]

/-- **Any two Hopf links in balls of the 3-sphere** away from a closed set that does not separate it
are carried to each other by a diffeomorphism that fixes this set. -/
theorem exists_diffeomorph_hopfBall (B : HopfBall K) (B' : HopfBall K')
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : IsClosed A)
    (hc : IsPreconnected Aᶜ) (hB : ∀ p, ‖p‖ ≤ 1 → B p ∉ A) (hB' : ∀ p, ‖p‖ ≤ 1 → B' p ∉ A) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      (∀ x ∈ A, Φ x = x) ∧
      Φ '' (range fun θ => B (ballCircle θ)) = (range fun θ => B' (ballCircle θ)) ∧
      Φ '' ((fun w => B (ballDisk w)) '' sphere 0 1) = (fun w => B' (ballDisk w)) '' sphere 0 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Φ (B (ballDisk s)) = B' (ballDisk s) := by
  obtain ⟨i, τ, hi, hinj, ho, hiB, hτ, hcirc, hdisk⟩ := exists_embedding B
  obtain ⟨i', τ', hi', hinj', ho', hiB', hτ', hcirc', hdisk'⟩ := exists_embedding B'
  have hW {m : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {B : HopfBall K} {i : EuclideanSpace ℝ (Fin 3) → _} (hB : ∀ p, ‖p‖ ≤ 1 → B p ∉ A)
      (hiB : ∀ v, i v ∈ B '' closedBall 0 1) (v) : i v ∈ Aᶜ := by
    obtain ⟨p, hp, h⟩ := hiB v
    exact h ▸ hB p (mem_closedBall_zero_iff.1 hp)
  obtain ⟨g, hg, ⟨C, -, hC, hgC⟩, hgi⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Manifold.sphereOrientation 3) hA.isOpen_compl hc
    (fun x _ => BoundarylessManifold.isInteriorPoint) hi hinj ho (hW hB hiB) hi' hinj' ho'
    (hW hB' hiB')
  have h1 (θ : ℝ) : g (B (ballCircle θ)) = B' (ballCircle θ) := by
    rw [hcirc, hcirc',
      hgi _ (mem_closedBall_zero_iff.2 (norm_spread_le (norm_ballCircle_le_half θ)))]
  have h2 (w : ℂ) (hw : ‖w‖ ≤ 1) : g (B (ballDisk (τ w))) = B' (ballDisk (τ' w)) := by
    rw [hdisk w hw, hdisk' w hw,
      hgi _ (mem_closedBall_zero_iff.2 (norm_spread_le (norm_ballDisk_le_half hw)))]
  refine ⟨g, hg _, fun x hx => hgC x fun h => hC h hx, ?_, ?_, fun s hs => ?_⟩
  · rw [← range_comp]
    exact congrArg range (funext h1)
  · have h3 (τ : ℂ ≃ₗᵢ[ℝ] ℂ) : τ '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
      rw [τ.image_sphere, map_zero]
    conv_lhs => rw [← h3 τ, image_image, image_image]
    conv_rhs => rw [← h3 τ', image_image]
    exact image_congr fun w hw => h2 w (mem_sphere_zero_iff_norm.1 hw).le
  · have := h2 s (by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact hs.2)
    rwa [hτ, hτ'] at this

end FurtherProofs.SingularCube
