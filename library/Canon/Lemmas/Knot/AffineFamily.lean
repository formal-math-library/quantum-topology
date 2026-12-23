/-
Isotopies of links in a normed space from families of affine maps: translations, rotations,
reflections in hyperplanes, and the links of coplanar round circles.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Analysis.PlaneRotation
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Euclidean.Projection

/-!
# Isotopies from families of affine maps

A smooth family of injective affine maps of a normed space moves a link through links.  This file
turns such families into isotopies: each component may be moved by its own family, as long as the
components stay disjoint.  The motions used are translations, rotations in a plane, and the
passage from the reflection in one hyperplane to the reflection in another.

## Main results

* `InnerProductGeometry.reflection_orthogonal_singleton_apply`,
  `InnerProductGeometry.reflection_mk'_orthogonal_singleton_apply`: the reflection
  `Submodule.reflection` in the hyperplane orthogonal to a unit vector `v` is `y ↦ y - 2 ⟪v, y⟫ v`,
  and the reflection `EuclideanGeometry.reflection` in the affine hyperplane through `p`
  orthogonal to `v` is `x ↦ x - 2 ⟪v, x - p⟫ v`.
* `Knot.Link.mapAffine`: the image of a link under an injective affine map.
* `Knot.Link.isotopic_of_affineFamily`: componentwise affine motions that keep the components
  disjoint give an isotopy.
* `Knot.Link.isotopic_of_linearFamily`: one family of injective affine maps for all components.
* `Knot.Link.isotopic_of_translation`, `Knot.Link.isotopic_of_planeRotation_add`: a link is
  isotopic to its translates and to its images under plane rotations followed by translations.
* `Knot.Link.isotopic_of_reflections`: the mirror images of a link in any two hyperplanes are
  isotopic.
* `Knot.Link.isotopic_of_rotation_first_axis_add`, `Knot.Link.isotopic_of_rotation_third_axis_add`,
  `Knot.Link.isotopic_of_halfTurn_first_axis`: a link in `ℝ³` is isotopic to its images under the
  rotations about the first and the third coordinate axis.
* `Knot.Link.isotopic_of_xyCircle`: two links of unit circles `Knot.xyCircle (c i)` of the plane
  `z = 0` centred on the first axis, with the same number of components, are isotopic; the circles
  are lifted to pairwise different heights, moved, and lowered again.
* `Knot.Link.reorient_isotopic_of_xyCircle`: reversing some of the circles of such a link gives an
  isotopic link; each circle to be reversed is turned over about the first axis.
-/

open scoped Manifold ContDiff InnerProductSpace

/-! ### Reflections in hyperplanes, in terms of a unit normal vector -/

namespace InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflection in a subspace whose orthogonal complement is the line spanned by a unit vector
`v` is `y ↦ y - 2 ⟪v, y⟫ v`. -/
theorem reflection_apply_of_orthogonal_eq_span (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {v : E} (hv : ‖v‖ = 1) (hK : Kᗮ = ℝ ∙ v) (y : E) :
    K.reflection y = y - (2 * ⟪v, y⟫_ℝ) • v := by
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hz : y - ⟪v, y⟫_ℝ • v ∈ K := by
    rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
    intro u hu
    rw [hK, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [inner_smul_left, inner_sub_right, inner_smul_right, hvv]
    simp
  have hyz : y - (y - ⟪v, y⟫_ℝ • v) ∈ Kᗮ := by
    rw [sub_sub_cancel, hK]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  rw [Submodule.reflection_apply, Submodule.eq_starProjection_of_mem_orthogonal hz hyz]
  module

/-- The reflection in the hyperplane orthogonal to a unit vector `v` of a real inner product
space is `y ↦ y - 2 ⟪v, y⟫ v`. -/
theorem reflection_orthogonal_singleton_apply {v : E} (hv : ‖v‖ = 1) (y : E) :
    (ℝ ∙ v)ᗮ.reflection y = y - (2 * ⟪v, y⟫_ℝ) • v :=
  reflection_apply_of_orthogonal_eq_span _ hv (Submodule.orthogonal_orthogonal _) y

/-- The reflection in the affine hyperplane through the point `p` orthogonal to a unit vector `v`
is `x ↦ x - 2 ⟪v, x - p⟫ v`. -/
theorem reflection_mk'_orthogonal_singleton_apply {v : E} (hv : ‖v‖ = 1) (p x : E)
    [(AffineSubspace.mk' p (ℝ ∙ v)ᗮ).direction.HasOrthogonalProjection] :
    EuclideanGeometry.reflection (AffineSubspace.mk' p (ℝ ∙ v)ᗮ) x
      = x - (2 * ⟪v, x - p⟫_ℝ) • v := by
  have hK : (AffineSubspace.mk' p (ℝ ∙ v)ᗮ).directionᗮ = ℝ ∙ v := by
    rw [AffineSubspace.direction_mk', Submodule.orthogonal_orthogonal]
  rw [EuclideanGeometry.reflection_apply_of_mem _ x (AffineSubspace.self_mem_mk' p _),
    vsub_eq_sub, vadd_eq_add, reflection_apply_of_orthogonal_eq_span _ hv hK]
  abel

/-- The reflection of `ℝ³` in the plane `z = 0`, the plane orthogonal to the third basis vector,
is `(x, y, z) ↦ (x, y, -z)`. -/
theorem reflection_orthogonal_single_two (p : EuclideanSpace ℝ (Fin 3)) :
    (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection p
      = !₂[p 0, p 1, -p 2] := by
  rw [reflection_orthogonal_singleton_apply (by simp)]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  ring

end InnerProductGeometry

/-! ### Affine families -/

namespace Knot

namespace Link

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The image of a link in a normed space under an injective affine map `x ↦ A x + b`. -/
def mapAffine (K : Link 𝓘(ℝ, F) F n) (A : F →L[ℝ] F) (hA : Function.Injective A) (b : F) :
    Link 𝓘(ℝ, F) F n :=
  ofContDiff (fun i t => A (K i t) + b)
    (fun i => (A.contDiff.comp (K.contDiff i)).add contDiff_const)
    (fun i t => by
      show A (K i (t + 2 * Real.pi)) + b = A (K i t) + b
      rw [K.periodic i t])
    (fun i t => by
      have hK : HasDerivAt (K i) (deriv (K i) t) t :=
        (((K.contDiff i).differentiable (by simp)) t).hasDerivAt
      have hd : HasDerivAt (fun t => A (K i t) + b) (A (deriv (K i) t)) t :=
        (A.hasFDerivAt.comp_hasDerivAt t hK).add_const _
      rw [hd.deriv]
      intro h0
      apply K.deriv_ne_zero i t
      apply hA
      rw [h0, map_zero])
    (fun _ _ _ _ h => K.injective (hA (add_right_cancel h)))

/-- The components of the image of a link under an affine map. -/
@[simp] theorem mapAffine_apply (K : Link 𝓘(ℝ, F) F n) (A : F →L[ℝ] F)
    (hA : Function.Injective A) (b : F) (i : Fin n) (t : ℝ) :
    K.mapAffine A hA b i t = A (K i t) + b := rfl

/-- Let the `i`-th component of a link `K` be moved by the affine maps `x ↦ A i u x + b i u`, which
depend smoothly on `u` and are injective for `u` in `[0, 1]`, in such a way that distinct components
stay disjoint.  Then the links at `u = 0` and at `u = 1` are isotopic. -/
theorem isotopic_of_affineFamily (K L L' : Link 𝓘(ℝ, F) F n) (A : Fin n → ℝ → F →L[ℝ] F)
    (b : Fin n → ℝ → F) (hA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × F => A i p.1 p.2)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Injective (A i u))
    (hdisj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t,
      A i u (K i s) + b i u = A j u (K j t) + b j u → i = j)
    (h0 : ∀ i t, L i t = A i 0 (K i t) + b i 0) (h1 : ∀ i t, L' i t = A i 1 (K i t) + b i 1) :
    L.IsotopicB L' := by
  refine isotopic_of_curveFamily L L' (fun u i t => A i u (K i t) + b i u) (fun i => ?_)
    (fun u _ i t => ?_) (fun u hu i t => ?_) (fun u hu i j s t h => ?_) (fun i t => (h0 i t).symm)
    (fun i t => (h1 i t).symm)
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, K i p.2) :=
      contDiff_fst.prodMk ((K.contDiff i).comp contDiff_snd)
    exact ((hA i).comp h).add ((hb i).comp contDiff_fst)
  · show A i u (K i (t + 2 * Real.pi)) + b i u = A i u (K i t) + b i u
    rw [K.periodic i t]
  · have hK : HasDerivAt (K i) (deriv (K i) t) t :=
      (((K.contDiff i).differentiable (by simp)) t).hasDerivAt
    have hd : HasDerivAt (fun t => A i u (K i t) + b i u) (A i u (deriv (K i) t)) t :=
      ((A i u).hasFDerivAt.comp_hasDerivAt t hK).add_const _
    rw [hd.deriv]
    intro h0'
    apply K.deriv_ne_zero i t
    apply hinj u hu i
    rw [h0', map_zero]
  · have hij : i = j := hdisj u hu i j s t h
    subst hij
    refine ⟨rfl, ?_⟩
    have h' : K i s = K i t := hinj u hu i (add_right_cancel h)
    exact (K.injective h').2

/-- Let a link `K` be moved by the affine maps `x ↦ A u x + b u`, which depend smoothly on `u` and
are injective for `u` in `[0, 1]`.  Then the links at `u = 0` and at `u = 1` are isotopic. -/
theorem isotopic_of_linearFamily (K L L' : Link 𝓘(ℝ, F) F n) (A : ℝ → F →L[ℝ] F) (b : ℝ → F)
    (hA : ContDiff ℝ ∞ fun p : ℝ × F => A p.1 p.2) (hb : ContDiff ℝ ∞ b)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, Function.Injective (A u))
    (h0 : ∀ i t, L i t = A 0 (K i t) + b 0) (h1 : ∀ i t, L' i t = A 1 (K i t) + b 1) :
    L.IsotopicB L' :=
  isotopic_of_affineFamily K L L' (fun _ => A) (fun _ => b) (fun _ => hA) (fun _ => hb)
    (fun u hu _ => hinj u hu)
    (fun u hu _ _ _ _ h => (K.injective (hinj u hu (add_right_cancel h))).1) h0 h1

/-- A link is isotopic to each of its translates. -/
theorem isotopic_of_translation {L L' : Link 𝓘(ℝ, F) F n} (v : F)
    (h : ∀ i t, L' i t = L i t + v) : L.IsotopicB L' := by
  refine isotopic_of_linearFamily L L L' (fun _ => ContinuousLinearMap.id ℝ F) (fun u => u • v)
    contDiff_snd (contDiff_id.smul contDiff_const) (fun _ _ => Function.injective_id)
    (fun i t => ?_) (fun i t => ?_)
  · simp
  · simp [h]

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- A link is isotopic to its image under a rotation in the plane of an orthonormal pair of
vectors followed by a translation: the rotations by the angles `u φ` followed by the translations
by `u v` give the isotopy. -/
theorem isotopic_of_planeRotation_add {L L' : Link 𝓘(ℝ, E) E n} {a b : E} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ : ℝ) (v : E)
    (h : ∀ i t, L' i t = InnerProductGeometry.planeRotation a b φ (L i t) + v) :
    L.IsotopicB L' := by
  refine isotopic_of_linearFamily L L L'
    (fun u => InnerProductGeometry.planeRotation a b (u * φ)) (fun u => u • v) ?_
    (contDiff_id.smul contDiff_const)
    (fun u _ => (InnerProductGeometry.planeRotationEquiv a b ha hb hab (u * φ)).injective)
    (fun i t => ?_) (fun i t => ?_)
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × E => (p.1 * φ, p.2) :=
      (contDiff_fst.mul contDiff_const).prodMk contDiff_snd
    have h2 := (InnerProductGeometry.contDiff_planeRotation a b (n := ∞)).comp h1
    exact h2
  · simp
  · simp [h]

/-- A link is isotopic to its image under a rotation in the plane of an orthonormal pair of
vectors. -/
theorem isotopic_of_planeRotation {L L' : Link 𝓘(ℝ, E) E n} {a b : E} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ : ℝ)
    (h : ∀ i t, L' i t = InnerProductGeometry.planeRotation a b φ (L i t)) : L.IsotopicB L' :=
  isotopic_of_planeRotation_add ha hb hab φ 0 fun i t => by rw [h, add_zero]

/-- The mirror images of a link in two hyperplanes whose unit normals `v₀`, `v₁` make an angle of
at most a right angle are isotopic: the normal is moved along the segment from `v₀` to `v₁` and
normalised, the point of the hyperplane likewise. -/
theorem isotopic_of_reflections_of_inner_nonneg (K L L' : Link 𝓘(ℝ, E) E n) {v₀ v₁ : E}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hc : 0 ≤ ⟪v₀, v₁⟫_ℝ) (p₀ p₁ : E)
    (h0 : ∀ i t, L i t = K i t - (2 * ⟪v₀, K i t - p₀⟫_ℝ) • v₀)
    (h1 : ∀ i t, L' i t = K i t - (2 * ⟪v₁, K i t - p₁⟫_ℝ) • v₁) : L.IsotopicB L' := by
  have h00 : ⟪v₀, v₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv₀, one_pow]
  have h11 : ⟪v₁, v₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv₁, one_pow]
  have h10 : ⟪v₁, v₀⟫_ℝ = ⟪v₀, v₁⟫_ℝ := real_inner_comm _ _
  have hc1 : ⟪v₀, v₁⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm v₀ v₁
    rwa [hv₀, hv₁, one_mul] at this
  -- the moving normal, its squared length and the moving level
  set w : ℝ → E := fun u => (1 - u) • v₀ + u • v₁ with hw
  set N : ℝ → ℝ := fun u => ⟪w u, w u⟫_ℝ with hN
  set d : ℝ → ℝ := fun u => (1 - u) * ⟪v₀, p₀⟫_ℝ + u * ⟪v₁, p₁⟫_ℝ with hd
  have hNpos : ∀ u, 0 < N u := by
    intro u
    have e : N u = (1 - u) ^ 2 + u ^ 2 + 2 * (u * (1 - u)) * ⟪v₀, v₁⟫_ℝ := by
      simp only [hN, hw, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        h00, h11, h10, RCLike.conj_to_real]
      ring
    rw [e]
    rcases le_total 0 (u * (1 - u)) with h | h
    · nlinarith [mul_nonneg h hc, sq_nonneg (u - 1 / 2)]
    · nlinarith [mul_le_mul_of_nonpos_left hc1 h]
  have hwc : ContDiff ℝ ∞ w :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hNc : ContDiff ℝ ∞ N := hwc.inner ℝ hwc
  have hdc : ContDiff ℝ ∞ d :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  refine isotopic_of_linearFamily K L L'
    (fun u => ContinuousLinearMap.id ℝ E - (2 / N u) • (innerSL ℝ (w u)).smulRight (w u))
    (fun u => (2 * d u / N u) • w u) ?_ ?_ (fun u _ => ?_) (fun i t => ?_) (fun i t => ?_)
  · have e : (fun p : ℝ × E => (ContinuousLinearMap.id ℝ E
        - (2 / N p.1) • (innerSL ℝ (w p.1)).smulRight (w p.1)) p.2)
        = fun p : ℝ × E => p.2 - (2 / N p.1 * ⟪w p.1, p.2⟫_ℝ) • w p.1 := by
      funext p
      simp [mul_smul]
    rw [e]
    have hw1 : ContDiff ℝ ∞ fun p : ℝ × E => w p.1 := hwc.comp contDiff_fst
    have hN1 : ContDiff ℝ ∞ fun p : ℝ × E => N p.1 := hNc.comp contDiff_fst
    exact contDiff_snd.sub
      (((contDiff_const.div hN1 fun p => (hNpos p.1).ne').mul (hw1.inner ℝ contDiff_snd)).smul hw1)
  · exact ((contDiff_const.mul hdc).div hNc fun u => (hNpos u).ne').smul hwc
  · -- each map of the family is an involution
    have hinv : ∀ x : E, (ContinuousLinearMap.id ℝ E
        - (2 / N u) • (innerSL ℝ (w u)).smulRight (w u))
        ((ContinuousLinearMap.id ℝ E - (2 / N u) • (innerSL ℝ (w u)).smulRight (w u)) x) = x := by
      intro x
      have hNu : N u ≠ 0 := (hNpos u).ne'
      have hNu' : ⟪w u, w u⟫_ℝ = N u := rfl
      simp only [sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_sub_right, inner_smul_right, hNu']
      have e : (2 / N u) • (⟪w u, x⟫_ℝ - 2 / N u * (⟪w u, x⟫_ℝ * N u)) • w u
          = -((2 / N u) • ⟪w u, x⟫_ℝ • w u) := by
        have : 2 / N u * (⟪w u, x⟫_ℝ * N u) = 2 * ⟪w u, x⟫_ℝ := by
          field_simp
        rw [this]
        module
      rw [e]
      abel
    intro x y hxy
    rw [← hinv x, ← hinv y]
    exact congrArg _ hxy
  · rw [h0]
    have hw0 : w 0 = v₀ := by simp [hw]
    have hN0 : N 0 = 1 := by simp only [hN, hw0, h00]
    have hd0 : d 0 = ⟪v₀, p₀⟫_ℝ := by simp [hd]
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      hw0, hN0, hd0, inner_sub_right]
    module
  · rw [h1]
    have hw1 : w 1 = v₁ := by simp [hw]
    have hN1 : N 1 = 1 := by simp only [hN, hw1, h11]
    have hd1 : d 1 = ⟪v₁, p₁⟫_ℝ := by simp [hd]
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      hw1, hN1, hd1, inner_sub_right]
    module

/-- The mirror images of a link in any two hyperplanes are isotopic.  Here the mirror image in the
hyperplane through `p` with unit normal `v` is the composition with `x ↦ x - 2 ⟪v, x - p⟫ v`. -/
theorem isotopic_of_reflections (K L L' : Link 𝓘(ℝ, E) E n) {v₀ v₁ : E}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (p₀ p₁ : E)
    (h0 : ∀ i t, L i t = K i t - (2 * ⟪v₀, K i t - p₀⟫_ℝ) • v₀)
    (h1 : ∀ i t, L' i t = K i t - (2 * ⟪v₁, K i t - p₁⟫_ℝ) • v₁) : L.IsotopicB L' := by
  rcases le_total 0 ⟪v₀, v₁⟫_ℝ with hc | hc
  · exact isotopic_of_reflections_of_inner_nonneg K L L' hv₀ hv₁ hc p₀ p₁ h0 h1
  · refine isotopic_of_reflections_of_inner_nonneg K L L' hv₀ (v₁ := -v₁) (by rwa [norm_neg])
      (by rw [inner_neg_right]; linarith) p₀ p₁ h0 (fun i t => ?_)
    rw [h1, inner_neg_left]
    module

end InnerProductSpace

end Link

end Knot

/-! ### Rotations about the coordinate axes of `ℝ³` -/

namespace Knot

/-- The rotation of `ℝ³` by the angle `φ` about the first coordinate axis, in coordinates:
`(x, y, z) ↦ (x, y cos φ - z sin φ, y sin φ + z cos φ)`. -/
theorem planeRotation_single_one_two (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    InnerProductGeometry.planeRotation (EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 2 (1 : ℝ)) φ p
      = !₂[p 0, p 1 * Real.cos φ - p 2 * Real.sin φ, p 1 * Real.sin φ + p 2 * Real.cos φ] := by
  rw [InnerProductGeometry.planeRotation_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left] <;> ring

/-- The rotation of `ℝ³` by the angle `φ` about the third coordinate axis, in coordinates:
`(x, y, z) ↦ (x cos φ - y sin φ, x sin φ + y cos φ, z)`. -/
theorem planeRotation_single_zero_one (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    InnerProductGeometry.planeRotation (EuclideanSpace.single 0 (1 : ℝ))
        (EuclideanSpace.single 1 (1 : ℝ)) φ p
      = !₂[p 0 * Real.cos φ - p 1 * Real.sin φ, p 0 * Real.sin φ + p 1 * Real.cos φ, p 2] := by
  rw [InnerProductGeometry.planeRotation_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left] <;> ring

namespace Link

variable {n : ℕ}

/-- A link in `ℝ³` is isotopic to its image under the rotation by the angle `φ` about the first
coordinate axis followed by the translation by `v`. -/
theorem isotopic_of_rotation_first_axis_add
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (φ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3))
    (h : ∀ i t, L' i t = !₂[L i t 0, L i t 1 * Real.cos φ - L i t 2 * Real.sin φ,
      L i t 1 * Real.sin φ + L i t 2 * Real.cos φ] + v) : L.IsotopicB L' :=
  isotopic_of_planeRotation_add (a := EuclideanSpace.single 1 (1 : ℝ))
    (b := EuclideanSpace.single 2 (1 : ℝ)) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left]) φ v
    fun i t => by rw [h, planeRotation_single_one_two]

/-- A link in `ℝ³` is isotopic to its image under the rotation by the angle `φ` about the third
coordinate axis followed by the translation by `v`. -/
theorem isotopic_of_rotation_third_axis_add
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (φ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3))
    (h : ∀ i t, L' i t = !₂[L i t 0 * Real.cos φ - L i t 1 * Real.sin φ,
      L i t 0 * Real.sin φ + L i t 1 * Real.cos φ, L i t 2] + v) : L.IsotopicB L' :=
  isotopic_of_planeRotation_add (a := EuclideanSpace.single 0 (1 : ℝ))
    (b := EuclideanSpace.single 1 (1 : ℝ)) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left]) φ v
    fun i t => by rw [h, planeRotation_single_zero_one]

/-- A link in `ℝ³` is isotopic to its image under the half turn `(x, y, z) ↦ (x, -y, -z)` about
the first coordinate axis. -/
theorem isotopic_of_halfTurn_first_axis
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : ∀ i t, L' i t = !₂[L i t 0, -(L i t 1), -(L i t 2)]) : L.IsotopicB L' := by
  refine isotopic_of_rotation_first_axis_add Real.pi 0 fun i t => ?_
  rw [h, Real.cos_pi, Real.sin_pi, add_zero]
  ext j
  fin_cases j <;> simp

end Link

end Knot

/-! ### Links of coplanar round circles -/

namespace Knot

namespace Link

variable {n : ℕ}

/-- If two unit circles of the plane `z = 0` centred on the first axis are disjoint, their centres
are more than `2` apart. -/
theorem two_lt_abs_sub_of_xyCircle
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n → ℝ)
    (hL : ∀ i t, L i t = xyCircle (c i) t) {i j : Fin n} (hij : i ≠ j) : 2 < |c i - c j| := by
  by_contra hle
  rw [not_lt, abs_le] at hle
  -- the two circles meet above the midpoint of their centres
  have hδ : ((c j - c i) / 2) ^ 2 + √(1 - ((c j - c i) / 2) ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hle.1, hle.2])]
    ring
  obtain ⟨s, hc, hs⟩ := exists_cos_eq_sin_eq hδ
  have h : L i s = L j (Real.pi - s) := by
    rw [hL, hL]
    ext k
    fin_cases k
    · show c i + Real.cos s = c j + Real.cos (Real.pi - s)
      rw [Real.cos_pi_sub, hc]
      ring
    · show Real.sin s = Real.sin (Real.pi - s)
      rw [Real.sin_pi_sub]
    · rfl
  exact hij (L.injective h).1

/-- Two links whose components are unit circles of the plane `z = 0` centred on the first axis, run
counterclockwise, are isotopic, whatever the centres and their order: the `i`-th circle is lifted
to the height `u (1 - u) i`, moved along the first axis, and lowered again. -/
theorem isotopic_of_xyCircle
    (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c c' : Fin n → ℝ)
    (hL : ∀ i t, L i t = xyCircle (c i) t) (hL' : ∀ i t, L' i t = xyCircle (c' i) t) :
    L.IsotopicB L' := by
  refine isotopic_of_affineFamily L L L' (fun _ _ => ContinuousLinearMap.id ℝ _)
    (fun i u => u • (!₂[c' i - c i, 0, 0] : EuclideanSpace ℝ (Fin 3))
      + (u * (1 - u)) • (!₂[0, 0, (i : ℝ)] : EuclideanSpace ℝ (Fin 3)))
    (fun _ => contDiff_snd)
    (fun i => (contDiff_id.smul contDiff_const).add
      ((contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const))
    (fun _ _ _ => Function.injective_id) (fun u hu i j s t h => ?_) (fun i t => ?_)
    (fun i t => ?_)
  · by_contra hij
    have h0 : c i + Real.cos s + (u * (c' i - c i) + u * (1 - u) * 0)
        = c j + Real.cos t + (u * (c' j - c j) + u * (1 - u) * 0) := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      simpa [hL, xyCircle] using this
    have h2 : (0 : ℝ) + (u * 0 + u * (1 - u) * (i : ℝ)) = 0 + (u * 0 + u * (1 - u) * (j : ℝ)) := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      simpa [hL, xyCircle] using this
    have hcs := Real.cos_le_one s
    have hcs' := Real.neg_one_le_cos s
    have hct := Real.cos_le_one t
    have hct' := Real.neg_one_le_cos t
    have hgap := two_lt_abs_sub_of_xyCircle L c hL hij
    have hgap' := two_lt_abs_sub_of_xyCircle L' c' hL' hij
    have hne : (i : ℝ) ≠ (j : ℝ) := fun h' => hij (Fin.ext (by exact_mod_cast h'))
    have hu0 : u * (1 - u) = 0 := by
      have h3 : u * (1 - u) * ((i : ℝ) - (j : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h4
      · exact absurd (sub_eq_zero.1 h4) hne
    rcases mul_eq_zero.1 hu0 with hu' | hu'
    · rw [hu'] at h0
      rw [lt_abs] at hgap
      rcases hgap with hg | hg <;> linarith
    · have hu1 : u = 1 := by linarith
      rw [hu1] at h0
      rw [lt_abs] at hgap'
      rcases hgap' with hg | hg <;> linarith
  · simp
  · rw [hL, hL']
    ext k
    fin_cases k <;> simp [xyCircle]
    ring

/-- Reversing some of the circles of a link of unit circles of the plane `z = 0` centred on the
first axis gives an isotopic link: each circle to be reversed is turned over about the first
axis. -/
theorem reorient_isotopic_of_xyCircle
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n → ℝ)
    (hL : ∀ i t, L i t = xyCircle (c i) t) (ε : Fin n → Bool) : (L.reorient ε).IsotopicB L := by
  have ha : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hb : ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hab : inner ℝ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  refine (isotopic_of_affineFamily L L (L.reorient ε)
    (fun i u => InnerProductGeometry.planeRotation (EuclideanSpace.single 1 (1 : ℝ))
      (EuclideanSpace.single 2 (1 : ℝ)) (u * (bif ε i then Real.pi else 0)))
    (fun _ _ => 0) (fun i => ?_) (fun _ => contDiff_const)
    (fun u _ i => (InnerProductGeometry.planeRotationEquiv _ _ ha hb hab _).injective)
    (fun u _ i j s t h => ?_) (fun i t => ?_) (fun i t => ?_)).symm
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        (p.1 * (bif ε i then Real.pi else 0), p.2) :=
      (contDiff_fst.mul contDiff_const).prodMk contDiff_snd
    have h2 := (InnerProductGeometry.contDiff_planeRotation
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 2 (1 : ℝ)) (n := ∞)).comp h1
    exact h2
  · by_contra hij
    have h0 : c i + Real.cos s = c j + Real.cos t := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      simpa [planeRotation_single_one_two, hL, xyCircle] using this
    have hgap := two_lt_abs_sub_of_xyCircle L c hL hij
    have hcs := Real.cos_le_one s
    have hcs' := Real.neg_one_le_cos s
    have hct := Real.cos_le_one t
    have hct' := Real.neg_one_le_cos t
    rw [lt_abs] at hgap
    rcases hgap with hg | hg <;> linarith
  · simp
  · show L i (flip (ε i) t) = _
    rw [add_zero, planeRotation_single_one_two, hL, hL]
    cases ε i
    · ext k
      fin_cases k <;> simp [flip, xyCircle]
    · ext k
      fin_cases k <;> simp [flip, xyCircle]

end Link

end Knot
