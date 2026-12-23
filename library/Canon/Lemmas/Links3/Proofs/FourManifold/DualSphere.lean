/-
Dual spheres of plumbed discs and geometric duals.
-/
import Canon.Lemmas.DiscEmbedding.Tower.FirstStage
import Canon.Lemmas.Manifold.Intersection
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Published3.FourManifold.GeometricDual

/-!
# Dual spheres of plumbed discs

The proofs of the disc embedding theorem work with a family of immersed discs with normal fibres,
and with spheres dual to these discs.  Such a sphere is a smooth sphere which is geometrically dual
to one disc of the family, and the one common point is inside the disc and lies off certain segments
(`Published3.Links.DualSphere.isDualSphere_iff`).
-/

open Set Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.DualSphere

open DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- The closed disc as a subset of the complex plane. -/
def toComplex (y : ClosedBall 2) : ℂ := Complex.orthonormalBasisOneI.repr.symm y.val

/-- The discs of a family of plumbed discs, as maps of the closed disc. -/
def discMap (P : PairedDiscs J M ι) (j : ι) (y : ClosedBall 2) : M := P.toFun j (toComplex y, 0)

theorem toComplex_injective : Function.Injective toComplex := fun _ _ h =>
  ClosedBall.ext (Complex.orthonormalBasisOneI.repr.symm.injective h)

/-- The closed disc consists of the complex numbers of norm at most one. -/
theorem range_toComplex : range toComplex = closedBall 0 1 := by
  ext z
  rw [mem_closedBall_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact (Complex.orthonormalBasisOneI.repr.symm.norm_map _).trans_le y.norm_val_le
  · intro h
    refine ⟨.mk (Complex.orthonormalBasisOneI.repr z)
      ((Complex.orthonormalBasisOneI.repr.norm_map z).trans_le h), ?_⟩
    exact Complex.orthonormalBasisOneI.repr.symm_apply_apply z

/-- The inclusion of the closed disc in the complex plane has bijective differentials. -/
theorem hasMFDerivAt_toComplex (y : ClosedBall 2) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ, Function.Bijective L ∧
      HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) toComplex y L := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  exact ⟨_, Complex.orthonormalBasisOneI.repr.symm.bijective.comp
    (ClosedBall.bijective_mfderiv_val y), L.hasMFDerivAt.comp y
      ((ClosedBall.contMDiff_val y).mdifferentiableAt (by simp)).hasMFDerivAt⟩

variable {P : PairedDiscs J M ι} {X : Set M} {i : ι}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- At a common point of a disc and a sphere the two are transverse exactly when the sphere has no
tangent vector in common with the disc. -/
theorem surjective_sumDeriv_iff (y : ClosedBall 2) :
    Function.Surjective (sumDeriv (𝓡∂ 2) (𝓡 2) J (discMap P i) g y p) ↔
      ∀ (u : ℂ) (v : EuclideanSpace ℝ (Fin 2)),
        (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (P.toFun i) (toComplex y, 0) (u, 0)) =
          mfderiv (𝓡 2) J g p v → v = 0 := by
  have hd : (toComplex y, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius :=
    ⟨closedBall_subset_ball one_lt_two (range_toComplex.subset (mem_range_self y)),
      mem_ball_self P.radius_pos⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (P.toFun i) (toComplex y, 0) :=
    ((P.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hd)).mdifferentiableAt
      (by simp)
  obtain ⟨L, hL, h2⟩ := hasMFDerivAt_toComplex y
  let F : ℂ × ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ × ℂ) J (P.toFun i) (toComplex y, 0)
  let F₁ : ℂ →L[ℝ] EM := F.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)
  let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EM := mfderiv (𝓡 2) J g p
  have hF : Function.Bijective F := P.bijective_mfderiv i _ hd
  have hF₁ : Function.Injective F₁ := hF.1.comp LinearMap.inl_injective
  have h3 : ∀ u v, sumDeriv (𝓡∂ 2) (𝓡 2) J (discMap P i) g y p (u, v) = F₁ (L u) + G v := by
    intro u v
    have h := (h1.hasMFDerivAt.comp y
      ((ContinuousLinearMap.inl ℝ ℂ ℂ).hasMFDerivAt.comp y h2)).mfderiv
    rw [sumDeriv_apply]
    exact congrArg (fun φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EM => φ u + G v) h
  have := (LinearEquiv.ofBijective F.toLinearMap hF).finiteDimensional
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ EM := by
    rw [← (LinearEquiv.ofBijective F.toLinearMap hF).finrank_eq]
    simp [Complex.finrank_real_complex]
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank, injective_iff_map_eq_zero]
  change _ ↔ ∀ u v, F₁ u = G v → v = 0
  constructor
  · intro h u v huv
    obtain ⟨w, hw⟩ := hL.2 (-u)
    exact congrArg Prod.snd (h (w, v) (by rw [h3, hw, map_neg, huv, neg_add_cancel]))
  · rintro h ⟨w, v⟩ hwv
    rw [h3] at hwv
    have hv : v = 0 := h (-L w) v (by rw [map_neg]; exact neg_eq_of_add_eq_zero_right hwv)
    rw [hv, map_zero, add_zero] at hwv
    have hw : w = 0 := hL.1 ((hF₁ (hwv.trans (map_zero F₁).symm)).trans (map_zero L).symm)
    rw [hv, hw]
    rfl

/-- **Dual spheres.**  A dual sphere of the disc `i` in a family of plumbed discs is a smooth sphere
in the interior, off the set `X`, which is geometrically dual to this disc in the official sense.
It meets the disc at the image of the inner point `x`, which lies on none of the segments that end
at the double points. -/
theorem isDualSphere_iff {x : ℂ} : P.IsDualSphere X i g p x ↔
    ContMDiff (𝓡 2) J ∞ g ∧ (∀ a, g a ∈ J.interior M \ X) ∧
      IsGeometricDual (𝓡∂ 2) (𝓡 2) J (discMap P) i g ∧ P.toFun i (x, 0) = g p ∧ ‖x‖ < 1 ∧
        ∀ k ∈ P.couples, k.2.1 = i → ∀ t ∈ Icc (-P.halfLength) P.halfLength,
          x ≠ k.2.2 + (t : ℂ) := by
  have hy : ∀ y : ℂ, y ∈ closedBall 0 1 → ∃ y', toComplex y' = y := fun y h =>
    range_toComplex.superset h
  constructor
  · intro h
    obtain ⟨x', rfl⟩ := hy x (mem_closedBall_zero_iff.2 h.norm_lt.le)
    have h1 : ∀ a j y, discMap P j y = g a → a = p ∧ j = i ∧ y = x' := fun a j y e => by
      obtain ⟨h1, h2, h3⟩ := h.eq_imp a j _ (range_toComplex.subset (mem_range_self y)) e
      exact ⟨h1, h2, toComplex_injective h3⟩
    refine ⟨h.contMDiff, h.mem, ⟨fun y a e => ?_, ⟨(x', p), h.apply_eq, fun q e => ?_⟩,
      fun j hj y a e => hj (h1 a j y e).2.1⟩, h.apply_eq, h.norm_lt, h.ne_segment⟩
    · obtain ⟨rfl, -, rfl⟩ := h1 a i y e
      exact (surjective_sumDeriv_iff y).2 h.transverse
    · obtain ⟨h2, -, h3⟩ := h1 _ _ _ e
      exact Prod.ext h3 h2
  · rintro ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7, h8⟩
    obtain ⟨x', rfl⟩ := hy x (mem_closedBall_zero_iff.2 h7.le)
    refine ⟨h1, h2, h6, h7, fun a j y hy' e => ?_, h8, (surjective_sumDeriv_iff x').1 (h3 x' p h6)⟩
    obtain ⟨y', rfl⟩ := hy y hy'
    obtain rfl : j = i := by
      by_contra hj
      exact h5 j hj y' a e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h4.unique (y₁ := (y', a)) (y₂ := (x', p)) e h6)
    exact ⟨rfl, rfl, rfl⟩

end Published3.Links.DualSphere
