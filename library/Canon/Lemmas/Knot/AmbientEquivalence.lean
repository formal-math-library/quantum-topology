/-
Orientation-preserving diffeomorphisms of a normed space carry links to isotopic links.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# Ambient equivalence of links

Two parametrized links `L`, `L'` in a finite-dimensional real normed space are *ambient
equivalent* if an orientation-preserving diffeomorphism of the space carries each component of
`L` to the corresponding component of `L'`, up to orientation-preserving diffeomorphisms of the
parametrizing circles.  This file proves that ambient equivalence is the same relation as
isotopy.

The new half is that an orientation-preserving diffeomorphism `Φ` of the space carries every link
to an isotopic one.  A translation moves `Φ 0` to the origin; the radial family
`x ↦ t⁻¹ • Φ (t • x)` joins `Φ` to its differential at the origin
(`Surface.Plane.exists_radial_family`); and the matrix of a linear automorphism of positive
determinant is joined to the identity matrix by a smooth path of matrices of positive determinant
(`Surface.Plane.exists_matrix_path`), along which the image of a link is an isotopy of links.

## Main results

* `Knot.Link.FixesIsotopyClasses f`: every link whose image under `f` is a link is isotopic to
  that image.
* `Knot.Link.isotopic_mapEquiv_of_det_pos`: a linear automorphism of positive determinant carries
  every link to an isotopic link.
* `Knot.Link.isotopic_mapDiffeo_of_det_pos`: so does a diffeomorphism whose Jacobian determinant
  is positive everywhere.
* `Knot.Link.isotopic_iff_exists_diffeomorph`: isotopy is ambient equivalence.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The map `f` of a normed space fixes the isotopy class of every link: whenever the link `L'`
is the image of the link `L` under `f`, the two are isotopic. -/
def FixesIsotopyClasses (f : F → F) : Prop :=
  ∀ ⦃n : ℕ⦄ (L L' : Link 𝓘(ℝ, F) F n), (∀ i t, L' i t = f (L i t)) → L'.IsotopicB L

section Matrix

variable [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F)

/-- A matrix of nonzero determinant is the matrix of a linear automorphism. -/
theorem exists_continuousLinearEquiv_toLin {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) :
    ∃ e : F ≃L[ℝ] F, ∀ x, e x = Matrix.toLin b b M x := by
  have h : (LinearMap.toContinuousLinearMap (Matrix.toLin b b M)).det ≠ 0 := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin]
    exact hM
  exact ⟨(LinearMap.toContinuousLinearMap
    (Matrix.toLin b b M)).toContinuousLinearEquivOfDetNeZero h, fun x => rfl⟩

/-- A path of invertible matrices that ends at the identity matrix: the linear map of its first
matrix fixes the isotopy class of every link. -/
theorem fixesIsotopyClasses_toLin_of_path (G : ℝ → Matrix ι ι ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ fun u => G u i j)
    (hdet : ∀ u ∈ Set.Icc (0 : ℝ) 1, (G u).det ≠ 0) (h1 : G 1 = 1) :
    FixesIsotopyClasses (Matrix.toLin b b (G 0)) := by
  intro n L L' h
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, Function.Injective (Matrix.toLin b b (G u)) := by
    intro u hu x y hxy
    obtain ⟨e, he⟩ := exists_continuousLinearEquiv_toLin b (hdet u hu)
    exact e.injective (by rw [he, he, hxy])
  refine isotopic_of_curveFamily L' L (fun u i t => Matrix.toLin b b (G u) (L i t))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hrepr : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => b.repr (L i p.2) k := fun k =>
      (LinearMap.toContinuousLinearMap (b.coord k)).contDiff.comp
        ((L.contDiff i).comp contDiff_snd)
    simp only [Matrix.toLin_apply, Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun j _ => (ContDiff.sum fun k _ =>
      ((hG j k).comp contDiff_fst).mul (hrepr k)).smul contDiff_const
  · intro u _ i t
    simp only [L.periodic i t]
  · intro u hu i t
    have hd : HasDerivAt (fun s => LinearMap.toContinuousLinearMap (Matrix.toLin b b (G u)) (L i s))
        (LinearMap.toContinuousLinearMap (Matrix.toLin b b (G u)) (deriv (L i) t)) t :=
      (LinearMap.toContinuousLinearMap (Matrix.toLin b b (G u))).hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    have hd' : deriv (fun s => Matrix.toLin b b (G u) (L i s)) t =
        Matrix.toLin b b (G u) (deriv (L i) t) := hd.deriv
    rw [hd']
    intro h0
    exact L.deriv_ne_zero i t (hinj u hu (by rw [h0, map_zero]))
  · intro u hu i j s t hst
    exact L.injective (hinj u hu hst)
  · intro i t
    exact (h i t).symm
  · intro i t
    simp [h1]

/-- The linear map of a matrix of positive determinant fixes the isotopy class of every link: the
matrix is joined to the identity matrix by a smooth path of matrices of positive determinant. -/
theorem fixesIsotopyClasses_toLin_of_det_pos {M : Matrix ι ι ℝ} (hM : 0 < M.det) :
    FixesIsotopyClasses (Matrix.toLin b b M) := by
  obtain ⟨G, hG, hdet, h0, h1⟩ := Surface.Plane.exists_matrix_path hM
  rw [← h0]
  exact fixesIsotopyClasses_toLin_of_path b G hG (fun u _ => (hdet u).ne') h1

end Matrix

variable [FiniteDimensional ℝ F]

/-- A linear automorphism of positive determinant of a finite-dimensional real normed space
carries every link to an isotopic link. -/
theorem isotopic_mapEquiv_of_det_pos (L : Link 𝓘(ℝ, F) F n) (e : F ≃L[ℝ] F)
    (he : 0 < (e : F →L[ℝ] F).det) : (L.mapEquiv e).IsotopicB L := by
  classical
  let b := Module.finBasis ℝ F
  have hM : 0 < (LinearMap.toMatrix b b (e : F →ₗ[ℝ] F)).det := by
    rw [LinearMap.det_toMatrix]
    exact he
  refine fixesIsotopyClasses_toLin_of_det_pos b hM L (L.mapEquiv e) fun i t => ?_
  rw [Matrix.toLin_toMatrix]
  rfl

/-- An orientation-preserving diffeomorphism of a finite-dimensional real normed space, one whose
Jacobian determinant is positive everywhere, carries every link to an isotopic link. -/
theorem isotopic_mapDiffeo_of_det_pos (L : Link 𝓘(ℝ, F) F n)
    (Φ : F ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F) (hΦ : ∀ x, 0 < (fderiv ℝ Φ x).det) :
    (L.mapDiffeo Φ).IsotopicB L := by
  -- move `Φ 0` to the origin
  set f : F ≃ₜ F := Φ.toHomeomorph.trans (Homeomorph.addRight (-Φ 0)) with hf
  have hfapp : ∀ x, f x = Φ x + -Φ 0 := fun x => rfl
  have hΦ1 : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 Φ.contMDiff
  have hΦ2 : ContDiff ℝ ∞ Φ.symm := contMDiff_iff_contDiff.1 Φ.symm.contMDiff
  have hf1 : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ fun x => Φ x + -Φ 0
    exact hΦ1.add contDiff_const
  have hf2 : ContDiff ℝ ∞ f.symm := by
    change ContDiff ℝ ∞ fun x => Φ.symm (x + - -Φ 0)
    exact hΦ2.comp (contDiff_id.add contDiff_const)
  have hf3 : ∀ x, 0 < LinearMap.det (fderiv ℝ f x : F →ₗ[ℝ] F) := by
    intro x
    change 0 < LinearMap.det (fderiv ℝ (fun x => Φ x + -Φ 0) x : F →ₗ[ℝ] F)
    rw [fderiv_add_const]
    exact hΦ x
  have hf0 : f 0 = 0 := by
    rw [hfapp]
    exact add_neg_cancel _
  obtain ⟨R, hR, hRs, hR0, hR1⟩ := Surface.Plane.exists_radial_family ⟨hf1, hf2, hf3⟩ hf0
  -- the linear part
  set A : F ≃L[ℝ] F := (fderiv ℝ f 0).toContinuousLinearEquivOfDetNeZero (hf3 0).ne' with hA
  have hAapp : ∀ x, A x = fderiv ℝ f 0 x := fun x => rfl
  have hAdet : 0 < (A : F →L[ℝ] F).det := by
    rw [hA, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hf3 0
  have hlin : (L.mapEquiv A).IsotopicB L := isotopic_mapEquiv_of_det_pos L A hAdet
  -- the radial family
  have hinjd : ∀ u x, Function.Injective (fderiv ℝ (R u) x) := by
    intro u x
    have h := ((hR u).1.2.2 x).ne'
    have h2 : Function.Injective ((fderiv ℝ (R u) x).toContinuousLinearEquivOfDetNeZero h) :=
      ContinuousLinearEquiv.injective _
    exact h2
  have hrad : (L.mapEquiv A).IsotopicB ((L.mapDiffeo Φ).translate (-Φ 0)) := by
    refine isotopic_of_curveFamily _ _ (fun u i t => R u (L i t)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, L i p.2) :=
        contDiff_fst.prodMk ((L.contDiff i).comp contDiff_snd)
      exact hRs.comp h
    · intro u _ i t
      simp only [L.periodic i t]
    · intro u _ i t
      have hd : HasDerivAt (fun s => R u (L i s)) (fderiv ℝ (R u) (L i t) (deriv (L i) t)) t :=
        (((hR u).1.1.differentiable (by simp)) (L i t)).hasFDerivAt.comp_hasDerivAt t
          ((L.contDiff i).differentiable (by simp) t).hasDerivAt
      rw [hd.deriv]
      intro h0
      exact L.deriv_ne_zero i t (hinjd u (L i t) (by rw [h0, map_zero]))
    · intro u _ i j s t hst
      exact L.injective ((R u).injective hst)
    · intro i t
      rw [hR0, mapEquiv_apply, hAapp]
    · intro i t
      rw [hR1, translate_apply, mapDiffeo_apply, hfapp]
  exact ((translate_isotopic (L.mapDiffeo Φ) (-Φ 0)).symm.trans hrad.symm).trans hlin

/-- **Isotopy is ambient equivalence.** Two links in a finite-dimensional real normed space are
isotopic if and only if some orientation-preserving diffeomorphism `ψ` of the space, together
with orientation-preserving diffeomorphisms `φ i` of the parametrizing circles (smooth maps of
the line with positive derivative that commute with the translation by `2π`), carries the first
to the second: `ψ ∘ L i = L' i ∘ φ i` for every component. -/
theorem isotopic_iff_exists_diffeomorph {L L' : Link 𝓘(ℝ, F) F n} :
    L.IsotopicB L' ↔ ∃ (φ : Fin n → ℝ → ℝ) (ψ : F ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F),
      (∀ i, ContDiff ℝ ∞ (φ i)) ∧ (∀ i t, 0 < deriv (φ i) t) ∧
      (∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
      (∀ x, 0 < (fderiv ℝ ψ x).det) ∧ ∀ i t, ψ (L i t) = L' i (φ i t) := by
  constructor
  · intro h
    obtain ⟨Φ, hΦ, rfl⟩ := h.exists_mapDiffeo
    exact ⟨fun _ t => t, Φ, fun _ => contDiff_id, fun _ t => by simp, fun _ _ => rfl, hΦ,
      fun _ _ => rfl⟩
  · rintro ⟨φ, ψ, hφ, hpos, hper, hψ, h⟩
    have h1 : L.IsotopicB (L.mapDiffeo ψ) := (isotopic_mapDiffeo_of_det_pos L ψ hψ).symm
    have h2 : L'.IsotopicB (L.mapDiffeo ψ) :=
      isotopic_of_reparam φ hφ hpos hper fun i t => by rw [mapDiffeo_apply, h]
    exact h1.trans h2.symm

end Link

end Knot
