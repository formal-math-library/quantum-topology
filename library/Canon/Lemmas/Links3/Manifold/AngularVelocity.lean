/-
The angular velocity of a moving orthonormal frame in terms of the vectors of the frame.
-/
import Canon.Lemmas.Links3.LieGroup.MaurerCartan
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Published3.Manifold.AngularVelocity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The angular velocity of a moving orthonormal frame

Let `g` be a differentiable map from a manifold to the orthogonal maps of `ℝ³`, and let `f₀`, `f₁`,
`f₂` be the images of the standard basis by `g`, a moving orthonormal frame.  The angular velocity
along a tangent vector has the components `⟪df₁, f₂⟫`, `⟪df₂, f₀⟫` and `⟪df₀, f₁⟫`.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix

namespace Published3

/-- A skew-symmetric endomorphism of `ℝ³` is the cross product with its axial vector. -/
theorem apply_eq_cross_axialVector {a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ v w, ⟪a v, w⟫ = -⟪v, a w⟫) (v : EuclideanSpace ℝ (Fin 3)) :
    a v = WithLp.toLp 2 ((axialVector a).ofLp ⨯₃ v.ofLp) := by
  have he : ∀ i j : Fin 3, a (EuclideanSpace.single j 1) i = -a (EuclideanSpace.single i 1) j := by
    intro i j
    have h := ha (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h0 : ∀ i : Fin 3, a (EuclideanSpace.single i 1) i = 0 := fun i => by
    have := he i i
    linarith
  conv_lhs => rw [hv]
  rw [map_sum, Fin.sum_univ_three]
  ext i
  simp only [map_smul, axialVector, cross_apply]
  fin_cases i
  · simp [h0, he 1 0, he 2 0, he 2 1]
    ring
  · simp [h0, he 1 0, he 2 0, he 2 1]
    ring
  · simp [h0, he 1 0, he 2 0, he 2 1]
    ring

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The product rule for the inner product of two maps to `ℝ³`. -/
private theorem mvfderiv_inner {f₁ f₂ : M → EuclideanSpace ℝ (Fin 3)} {x : M}
    (h₁ : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f₁ x)
    (h₂ : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f₂ x) (v : TangentSpace J x) :
    mvfderiv J (fun y => ⟪f₁ y, f₂ y⟫) x v =
      ⟪f₁ x, mvfderiv J f₂ x v⟫ + ⟪mvfderiv J f₁ x v, f₂ x⟫ := by
  have h : HasMFDerivAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (fun y => (f₁ y, f₂ y)) x ((mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f₁ x).prod
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f₂ x)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h₁.hasMFDerivAt.prodMk h₂.hasMFDerivAt
  have h' := (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))).hasFDerivAt
    (f₁ x, f₂ x)).hasMFDerivAt).comp x h
  exact congrArg (fun T : TangentSpace J x →L[ℝ] ℝ => T v) h'.mfderiv

variable {g : M → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ} {x : M}

/-- The map `g` itself is differentiable, as a map to the endomorphisms. -/
private theorem mdifferentiableAt_val (hg : MDifferentiableAt J
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x) :
    MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (fun y => (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) x :=
  (Units.hasMFDerivAt_val (𝕜 := ℝ) (g x)).mdifferentiableAt.comp x hg

/-- The derivative of the image `g w` of a vector `w` under the moving frame is the image by `g`
of the value of `g⁻¹ dg` on `w`. -/
theorem mvfderiv_frame_apply (hg : MDifferentiableAt J
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x)
    (v : TangentSpace J x) (w : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv J (fun y =>
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w) x v =
      (g x : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (pullbackMaurerCartan J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
          g x ![v] w) := by
  have h1 := congrArg (fun T : TangentSpace J x →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v)
    (Manifold.mvfderiv_clm_comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) w)
      (mdifferentiableAt_val hg))
  refine h1.trans ?_
  rw [pullbackMaurerCartan_units_apply hg]
  have h2 := Units.mul_inv_cancel_left (g x) (mvfderiv J (fun y =>
    (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) x v)
  exact (congrArg (fun a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => a w)
    h2).symm

/-- For a moving orthonormal frame `g` the values of `g⁻¹ dg` are skew-symmetric. -/
theorem inner_pullbackMaurerCartan_left (hg : MDifferentiableAt J
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x)
    (ho : ∀ y w w', ⟪(g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w,
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w'⟫ = ⟪w, w'⟫)
    (v : TangentSpace J x) (w w' : EuclideanSpace ℝ (Fin 3)) :
    ⟪pullbackMaurerCartan J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        g x ![v] w, w'⟫ =
      -⟪w, pullbackMaurerCartan J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        g x ![v] w'⟫ := by
  have hd : ∀ u : EuclideanSpace ℝ (Fin 3), MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) u) x := fun u =>
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) u).differentiableAt.mdifferentiableAt.comp
      x (mdifferentiableAt_val hg)
  have h := mvfderiv_inner (hd w) (hd w') v
  have hc : (fun y => ⟪(g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w,
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w'⟫) = fun _ => ⟪w, w'⟫ :=
    funext fun y => ho y w w'
  have h0 : mvfderiv J (fun _ : M => ⟪w, w'⟫) x v = 0 :=
    congrArg (fun T : TangentSpace J x →L[ℝ] ℝ => T v) (mfderiv_const (c := ⟪w, w'⟫) (x := x))
  rw [hc, h0, mvfderiv_frame_apply hg, mvfderiv_frame_apply hg, ho, ho] at h
  linarith

/-- **The components of the angular velocity** of a moving orthonormal frame `f₀, f₁, f₂`, the
images of the standard basis by `g`, are the inner products `⟪df₁, f₂⟫`, `⟪df₂, f₀⟫` and
`⟪df₀, f₁⟫`. -/
theorem angularVelocity_eq_inner (hg : MDifferentiableAt J
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x)
    (ho : ∀ y w w', ⟪(g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w,
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w'⟫ = ⟪w, w'⟫)
    (v : TangentSpace J x) :
    angularVelocity J g x v =
      (let f : Fin 3 → M → EuclideanSpace ℝ (Fin 3) := fun i y =>
        (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single i 1)
      !₂[⟪mvfderiv J (f 1) x v, f 2 x⟫, ⟪mvfderiv J (f 2) x v, f 0 x⟫,
        ⟪mvfderiv J (f 0) x v, f 1 x⟫]) := by
  set θ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    pullbackMaurerCartan J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x ![v]
    with hθ
  have hi : ∀ i j : Fin 3, ⟪mvfderiv J (fun y =>
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single j 1))
        x v, (g x : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace.single i 1)⟫ = θ (EuclideanSpace.single j 1) i := by
    intro i j
    rw [mvfderiv_frame_apply hg, ho]
    simp [EuclideanSpace.inner_single_right, hθ]
  have hs : ∀ i j : Fin 3, θ (EuclideanSpace.single j 1) i = -θ (EuclideanSpace.single i 1) j := by
    intro i j
    have h := inner_pullbackMaurerCartan_left hg ho v (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, hθ] using h
  show axialVector θ = _
  simp only [hi]
  ext i
  fin_cases i
  · simp [axialVector, hs 1 2]
    ring
  · simp [axialVector, hs 2 0]
    ring
  · simp [axialVector, hs 0 1]
    ring

/-- A vector `g w` that is at rest in the moving orthonormal frame `g` has the derivative
`g (ω × w)`, with `ω` the angular velocity. -/
theorem mvfderiv_frame_apply_eq_cross (hg : MDifferentiableAt J
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) g x)
    (ho : ∀ y w w', ⟪(g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w,
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w'⟫ = ⟪w, w'⟫)
    (v : TangentSpace J x) (w : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv J (fun y =>
      (g y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w) x v =
      (g x : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ((angularVelocity J g x v).ofLp ⨯₃ w.ofLp)) :=
  (mvfderiv_frame_apply hg v w).trans (congrArg _
    (apply_eq_cross_axialVector (inner_pullbackMaurerCartan_left hg ho v) w))

end Published3
