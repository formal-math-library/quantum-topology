/-
A link in a manifold diffeomorphic to the 3-sphere comes from a link of space.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.FloerLinks.Ball.ChartExists
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.Pole.Rotation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SeenLink

/-!
# Markings

A closed oriented 3-manifold that is diffeomorphic to the 3-sphere has a diffeomorphism from the
sphere that keeps orientation and takes the pole off a given link, so that the link is seen in
space.

## Main statements

* `FurtherTheorems.LinksInSpheres.exists_marking`.
-/

open BordismB Manifold Metric Set
open scoped ContDiff

namespace FurtherTheorems.LinksInSpheres

private abbrev S₃ : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The stereographic projection is smooth off the pole. -/
theorem contDiffAt_stereoProj {y : EuclideanSpace ℝ (Fin 4)} (hy : y 3 ≠ 1) :
    ContDiffAt ℝ ∞ Knot.stereoProj y := by
  have hc : ∀ j : Fin 4, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z j) y :=
    fun j => (contDiff_euclidean.1 contDiff_id j).contDiffAt
  refine ((contDiffAt_const.sub (hc 3)).inv (sub_ne_zero.2 (Ne.symm hy))).smul
    (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  exacts [hc 0, hc 1, hc 2]

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The 3-sphere has a diffeomorphism that reverses orientation. -/
theorem exists_reverses : ∃ r : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S₃,
    (sphereOrientation 3).Preserves (-sphereOrientation 3) r := by
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.reflection
  have hdet : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
    have h1 := (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
    exact h1.trans_lt (by norm_num)
  exact ⟨⟨sphereEquiv A, (contMDiff_sphereEquiv (n := 3) A).of_le le_top,
    (contMDiff_sphereEquiv (n := 3) A.symm).of_le le_top⟩, (reverses_sphereEquiv_iff 3 A).2 hdet⟩

/-- A diffeomorphism from the sphere can be chosen to keep orientation. -/
theorem exists_preserves {M : ClosedOrientedManifold 3}
    (hM : Nonempty (M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S₃)) :
    ∃ e : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier, (sphereOrientation 3).Preserves M.orientation e := by
  obtain ⟨φ⟩ := hM
  have : PreconnectedSpace S₃ := Subtype.preconnectedSpace (isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 1)
  rcases Orientation.preserves_or_neg_of_diffeomorph (sphereOrientation 3) M.orientation φ.symm
    with h | h
  · exact ⟨φ.symm, h⟩
  · obtain ⟨r, hr⟩ := exists_reverses
    refine ⟨r.trans φ.symm, hr.diffeomorph_trans (Orientation.preserves_neg_neg_iff.1 ?_)⟩
    have h2 : -(-sphereOrientation 3) = sphereOrientation 3 :=
      Manifold.Orientation.ext fun x => neg_neg ((sphereOrientation 3).toFun x)
    rwa [h2]

/-- A point of the sphere at height one is the pole. -/
theorem eq_pole {y : S₃} (h : (y : EuclideanSpace ℝ (Fin 4)) 3 = 1) : y = Lasagna.Pole.pole := by
  have h1 := Knot.norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
  rw [norm_eq_of_mem_sphere, h] at h1
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · have h2 : ((y : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 = 0 := by nlinarith
    simpa [Lasagna.Pole.pole] using h2
  · have h2 : ((y : EuclideanSpace ℝ (Fin 4)) 1) ^ 2 = 0 := by nlinarith
    simpa [Lasagna.Pole.pole] using h2
  · have h2 : ((y : EuclideanSpace ℝ (Fin 4)) 2) ^ 2 = 0 := by nlinarith
    simpa [Lasagna.Pole.pole] using h2
  · simpa [Lasagna.Pole.pole] using h

/-- An oriented link in a closed oriented 3-manifold diffeomorphic to the 3-sphere is seen in space
through a diffeomorphism from the sphere that keeps orientation. -/
theorem exists_marking {M : ClosedOrientedManifold 3}
    (hM : Nonempty (M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S₃))
    (K : Lasagna.OrientedFramedLink (𝓡 3) M.carrier) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (e : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier), (sphereOrientation 3).Preserves M.orientation e ∧
        IsLinkSeen K.tangents (fun x => e (Knot.stereoInv x)) L := by
  obtain ⟨e₀, he₀⟩ := exists_preserves hM
  obtain ⟨n, K', -, -, -, -, -, hK, -⟩ := K.exists_parametrization'
  obtain ⟨v, hv⟩ := FloerLinks.Ball.nonempty_compl_curves (fun i t => e₀.symm (K' i t))
    (fun i => e₀.symm.contMDiff.comp (K'.contMDiff i)) Real.two_pi_pos
    fun i t => congrArg e₀.symm (K'.periodic i t)
  let e : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier := (Lasagna.Pole.sphereTurn v).symm.trans e₀
  have he : (sphereOrientation 3).Preserves M.orientation e :=
    (Lasagna.Pole.preserves_sphereTurn v).diffeomorph_symm.diffeomorph_trans he₀
  -- the curves seen in the sphere miss the pole
  have hpole : ∀ i t, ((e.symm (K' i t) : S₃) : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := fun i t h =>
    hv (mem_iUnion.2 ⟨i, t, (Lasagna.Pole.sphereTurn_eq_pole_iff v _).1 (eq_pole h)⟩)
  have hinv : ∀ i t, e (Knot.stereoInv (Knot.stereoProj (e.symm (K' i t) : S₃))) = K' i t := by
    intro i t
    have h1 : Knot.stereoInv (Knot.stereoProj (e.symm (K' i t) : S₃)) = e.symm (K' i t) :=
      Subtype.ext (Knot.stereoInv_stereoProj (norm_eq_of_mem_sphere _) (hpole i t))
    rw [h1, e.apply_symm_apply]
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun t => Knot.stereoProj (e.symm (K' i t) : S₃)) := fun i t => by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun t => ((e.symm (K' i t) : S₃) : EuclideanSpace ℝ (Fin 4))) :=
      contMDiff_coe_sphere.comp (e.symm.contMDiff.comp (K'.contMDiff i))
    exact ContMDiffAt.comp (g := Knot.stereoProj) t
      (contDiffAt_stereoProj (hpole i t)).contMDiffAt (h1 t)
  let L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
    { toFun := fun i t => Knot.stereoProj (e.symm (K' i t) : S₃)
      contMDiff' := hsm
      periodic' := fun i t => by
        show Knot.stereoProj _ = Knot.stereoProj _
        rw [K'.periodic i t]
      mfderiv_ne_zero' := fun i t h => by
        refine K'.mfderiv_ne_zero i t ?_
        have h1 : K' i = (e ∘ Knot.stereoInv) ∘
            fun t => Knot.stereoProj (e.symm (K' i t) : S₃) := funext fun t => (hinv i t).symm
        rw [h1, mfderiv_comp t ((e.contMDiff.comp Knot.contMDiff_stereoInv).mdifferentiable
          (by simp) _) ((hsm i).mdifferentiable (by simp) t), h]
        exact ContinuousLinearMap.comp_zero _
      injective' := fun i j s t h => by
        refine K'.injective ?_
        rw [← hinv i s, ← hinv j t]
        exact congrArg (fun x => e (Knot.stereoInv x)) h }
  refine ⟨n, L, e, he, ?_⟩
  have hL : ∀ i, (fun r => e (Knot.stereoInv (L i r))) = K' i := fun i => funext (hinv i)
  rw [IsLinkSeen, hK]
  ext w
  refine exists_congr fun i => exists_congr fun t => exists_congr fun a =>
    and_congr_right fun _ => ?_
  have h1 : ∀ γ : ℝ → M.carrier, γ = K' i → (w = ⟨K' i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K' i) t
      (1 : ℝ)⟩ ↔ w = ⟨γ t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)⟩) := by
    rintro _ rfl
    rfl
  exact h1 _ (hL i)

end FurtherTheorems.LinksInSpheres
