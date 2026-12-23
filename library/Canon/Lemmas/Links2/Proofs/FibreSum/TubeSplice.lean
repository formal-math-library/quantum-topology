/-
Two three-manifolds spliced along tubes and their fibre sum.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.PreservesAt
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Splice
import Canon.Published2.FibreSum

/-!
# Splicing along tubes

The proofs splice two closed oriented 3-manifolds along a framed knot in each of them: the exteriors
of the knots are glued along the punctured tubes by `(z, w) ↦ (z, w⁻¹)`.  This is the fibre sum
along the two tubes when the discs of the second one are conjugated.

## Main results

* `Published2.Links.FibreSum.exists_tubeSplice_iff`
-/

open Set
open scoped Manifold ContDiff ComplexConjugate

namespace Published2.Links.FibreSum

variable {M : Type*} {τ : Circle × ℂ → M}

/-- The core of a tube is the image of the points with second coordinate zero. -/
theorem image_eq_coreCircle : τ '' {p | p.2 = 0} = Canon.coreCircle τ := by
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, rfl, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), rfl, rfl⟩

/-- Conjugating the discs of a tube does not change its core. -/
theorem image_conj_eq_coreCircle :
    (fun p : Circle × ℂ => τ (p.1, conj p.2)) '' {p | p.2 = 0} = Canon.coreCircle τ := by
  rw [image_eq_coreCircle]
  simp [Canon.coreCircle]

/-- The inversion in the unit circle, conjugated, is the inverse. -/
theorem conj_inversion (w : ℂ) : conj (EuclideanGeometry.inversion 0 1 w) = w⁻¹ := by
  rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.inv_def, Complex.normSq_eq_norm_sq,
    one_div, inv_pow, mul_comm]

/-- Conjugating the discs of a tube does not change that it is a local diffeomorphism. -/
theorem isLocalDiffeomorph_conj [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun p : Circle × ℂ => τ (p.1, conj p.2) :=
  fun p => (((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
    Complex.conjCLE.toDiffeomorph).isLocalDiffeomorph p).comp _ _ (h _)

/-- **Splicing is the fibre sum.**  Let `τ₁` and `τ₂` be maps of the open solid torus to two closed
oriented 3-manifolds.  A third one is spliced from the two along `τ₁` and `τ₂` exactly when both are
tubes of framed knots and it is the fibre sum along `τ₁` and the tube `τ₂` with conjugated discs. -/
theorem exists_tubeSplice_iff (M₁ M₂ N : Canon.ClosedOrientedManifold 3)
    (τ₁ : Circle × ℂ → M₁.carrier) (τ₂ : Circle × ℂ → M₂.carrier) :
    (∃ S : Canon.TubeSplice M₁ M₂ N, S.tube₁ = τ₁ ∧ S.tube₂ = τ₂) ↔
      Canon.IsFramedLinkTubes M₁.orientation (fun _ : Fin 1 => τ₁) ∧
        Canon.IsFramedLinkTubes M₂.orientation (fun _ : Fin 1 => τ₂) ∧
          Published2.FibreSum.IsFibreSum (𝓡 1) (.ofOther M₁.orientation) (.ofOther M₂.orientation)
            τ₁ (fun p => τ₂ (p.1, conj p.2)) (.ofOther N.orientation) := by
  constructor
  · rintro ⟨S, rfl, rfl⟩
    have h1 := S.isFramedLinkTubes₁.tube 0
    have h2 := S.isFramedLinkTubes₂.tube 0
    refine ⟨S.isFramedLinkTubes₁, S.isFramedLinkTubes₂, ?_⟩
    rw [Published2.FibreSum.IsFibreSum, image_eq_coreCircle, image_conj_eq_coreCircle]
    refine ⟨h1.isLocalDiffeomorph, h1.isOpenEmbedding.injective,
      isLocalDiffeomorph_conj h2.isLocalDiffeomorph, fun p q h => ?_, S.map₁, S.map₂,
      fun x => S.isLocalDiffeomorphAt₁ x x.2, S.injOn₁, fun x => S.isLocalDiffeomorphAt₂ x x.2,
      S.injOn₂, fun x hx => (ManifoldOrientation.preservesAt_otherEquiv_symm_iff _ _ _ _).2
        (S.preservesOrientationAt₁ x hx), fun x hx =>
        (ManifoldOrientation.preservesAt_otherEquiv_symm_iff _ _ _ _).2
          (S.preservesOrientationAt₂ x hx), S.cover, ?_, fun k x hx => ?_⟩
    · have e := Prod.ext_iff.1 (h2.isOpenEmbedding.injective h)
      exact Prod.ext e.1 (star_injective e.2)
    · apply Subset.antisymm
      · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, e⟩
        obtain ⟨p, rfl⟩ := S.mem_range_of_eq x hx y hy e.symm
        exact ⟨_, ⟨p, fun hp => hx ⟨p.1, congrArg S.tube₁ (Prod.ext rfl hp.symm)⟩, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨⟨_, h1.notMem hp, rfl⟩, _, h2.notMem (inv_ne_zero hp), (S.map_tube p hp).symm⟩
    · rw [conj_inversion]
      exact S.map_tube (k, x) hx
  · rintro ⟨h1, h2, h⟩
    rw [Published2.FibreSum.IsFibreSum, image_eq_coreCircle, image_conj_eq_coreCircle] at h
    obtain ⟨-, -, -, -, j₁, j₂, hd1, hi1, hd2, hi2, ho1, ho2, hc, hm, ht⟩ := h
    refine ⟨⟨τ₁, τ₂, h1, h2, j₁, j₂, fun x hx => hd1 ⟨x, hx⟩, fun x hx => hd2 ⟨x, hx⟩, fun x hx =>
      (ManifoldOrientation.preservesAt_otherEquiv_symm_iff _ _ _ _).1 (ho1 x hx), fun x hx =>
      (ManifoldOrientation.preservesAt_otherEquiv_symm_iff _ _ _ _).1 (ho2 x hx), hi1, hi2,
      fun p hp => ?_, fun x hx y hy e => ?_, hc⟩, rfl, rfl⟩
    · rw [← conj_inversion]
      exact ht p.1 p.2 hp
    · obtain ⟨_, ⟨p, hp, rfl⟩, e'⟩ := hm.subset ⟨⟨x, hx, rfl⟩, y, hy, e.symm⟩
      exact ⟨p, hi1 ((h1.tube 0).notMem hp) hx e'⟩

end Published2.Links.FibreSum
