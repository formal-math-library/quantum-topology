/-
The shear parameters of a hyperbolic structure as cross-ratios of ideal vertices in the upper
half-space.
-/
import Canon.Teichmuller.Shear
import Canon.Lemmas.Hyperbolic.PleatedExamples
import Canon.Lemmas.Hyperbolic.ShearBend
import Canon.Lemmas.Teichmuller.ShearRigidity

/-!
# Shear parameters and cross-ratios

The upper half-plane sits in the upper half-space as the vertical half-plane over the real axis,
and the inclusion is equivariant for the inclusion of `SL(2, ℝ)` in `SL(2, ℂ)`
(`verticalPlane_sl2_smul`).  A face of an ideal triangulation developed in the upper half-plane
in the normal form has the ideal vertices `0`, `∞`, `-1` in the upper half-space
(`hasIdealVertex_of_isStandardFace`).  For a hyperbolic structure with shear parameters `x`
along the edges of an ideal triangulation, the cross-ratio of the four ideal vertices of two
lifted faces that meet along a lift of the edge `e` is `x e`
(`exists_crossRatio_of_isShearCoordinates`): the shear parameters of the structure are the
exponential shear-bend parameters of the pleated surface without bending that it defines.
-/

open Topology Filter Matrix

open scoped OnePoint MatrixGroups UpperHalfPlane

namespace Hyperbolic

namespace Pleated

open Surface Teichmuller UpperHalfSpace

/-- The real part of the image of a point under a Möbius transformation. -/
theorem sl2_smul_re (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).re = ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) /
      ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
  have h3 : (g • z).re = ((g • z : ℍ) : ℂ).re := rfl
  rw [h3, sl2_smul_coe, Complex.div_re, ← add_div]
  congr 1
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring

/-- The inclusion of the upper half-plane in the upper half-space is equivariant for the
inclusion of `SL(2, ℝ)` in `SL(2, ℂ)`. -/
theorem verticalPlane_sl2_smul (g : SL(2, ℝ)) (z : ℍ) :
    verticalPlane (g • z) = SpecialLinearGroup.map Complex.ofRealHom g • verticalPlane z := by
  have hg : ∀ i j, (SpecialLinearGroup.map Complex.ofRealHom g) i j = ((g i j : ℝ) : ℂ) :=
    fun i j => rfl
  have e1 : ((g 1 0 : ℝ) : ℂ) * ((z.re : ℝ) : ℂ) + ((g 1 1 : ℝ) : ℂ) =
      ((g 1 0 * z.re + g 1 1 : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : ((g 0 0 : ℝ) : ℂ) * ((z.re : ℝ) : ℂ) + ((g 0 1 : ℝ) : ℂ) =
      ((g 0 0 * z.re + g 0 1 : ℝ) : ℂ) := by
    push_cast
    ring
  apply UpperHalfSpace.ext
  · rw [Geodesic.smul_z, hg, hg, hg, hg]
    simp only [verticalPlane, mk_z, mk_t]
    rw [e1, e2, Complex.conj_ofReal, Complex.conj_ofReal, Complex.normSq_ofReal,
      Complex.normSq_ofReal, sl2_smul_re]
    push_cast
    ring
  · rw [Geodesic.smul_t, hg, hg]
    simp only [verticalPlane, mk_z, mk_t]
    rw [e1, Complex.normSq_ofReal, Complex.normSq_ofReal, sl2_smul_im]
    congr 1
    ring

variable {α : Type*} {l : Filter α}

/-- Points of the upper half-plane that tend to a real number `a` tend, in the upper half-space,
to the point `a` of the sphere at infinity. -/
theorem tendsto_verticalPlane_idealNhds_coe {c : α → ℍ} {a : ℝ}
    (h : Tendsto (fun y => (c y : ℂ)) l (𝓝 (a : ℂ))) :
    Tendsto (fun y => verticalPlane (c y)) l (idealNhds (((a : ℝ) : ℂ) : OnePoint ℂ)) := by
  rw [tendsto_idealNhds_coe_iff]
  have hre : Tendsto (fun y => (c y : ℂ).re) l (𝓝 a) := by
    have h1 := (Complex.continuous_re.tendsto (a : ℂ)).comp h
    rwa [Complex.ofReal_re] at h1
  have him : Tendsto (fun y => (c y : ℂ).im) l (𝓝 0) := by
    have h1 := (Complex.continuous_im.tendsto (a : ℂ)).comp h
    rwa [Complex.ofReal_im] at h1
  exact ((Complex.continuous_ofReal.tendsto a).comp hre).prodMk_nhds him

/-- Points of the upper half-plane whose imaginary parts tend to infinity tend, in the upper
half-space, to the point `∞` of the sphere at infinity. -/
theorem tendsto_verticalPlane_idealNhds_infty {c : α → ℍ}
    (h : Tendsto (fun y => (c y).im) l atTop) :
    Tendsto (fun y => verticalPlane (c y)) l (idealNhds ∞) :=
  tendsto_idealNhds_infty_of_t h

/-- A parametrisation of the standard ideal triangle of the upper half-plane that puts the
corner `k` at `0`, seen in the upper half-space, has the ideal vertices `0`, `∞`, `-1` at the
corners `k`, `k + 1`, `k + 2`. -/
theorem hasIdealVertex_of_isStandardFace {c : idealTriangle → ℍ} {k : Fin 3}
    (h : IsStandardFace c k) :
    HasIdealVertex (fun y => verticalPlane (c y)) k ((0 : ℂ) : OnePoint ℂ) ∧
      HasIdealVertex (fun y => verticalPlane (c y)) (k + 1) ∞ ∧
      HasIdealVertex (fun y => verticalPlane (c y)) (k + 2) ((-1 : ℂ) : OnePoint ℂ) := by
  obtain ⟨-, -, h0, h1, h2⟩ := h
  refine ⟨?_, tendsto_verticalPlane_idealNhds_infty h1, ?_⟩
  · have h3 := tendsto_verticalPlane_idealNhds_coe (a := 0) (by simpa using h0)
    rw [Complex.ofReal_zero] at h3
    exact h3
  · have h3 := tendsto_verticalPlane_idealNhds_coe (a := -1) (by simpa using h2)
    rw [Complex.ofReal_neg, Complex.ofReal_one] at h3
    exact h3

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- **The shear parameters of a hyperbolic structure are cross-ratios.**  Let `x` be the shear
parameters of the hyperbolic structure with developing map `dev` along the edges of the ideal
triangulation `T`, and let `J`, `J'` be two lifted faces that meet along a lift of an edge, the
side `k` of the first and the side `k'` of the second.  Seen in the upper half-space, the
developed faces have ideal vertices, and the cross-ratio of the three vertices of the first
face and of the vertex of the second face off the edge is the shear parameter of the edge: in
the normal form the four vertices are `0`, `∞`, `-1` and the shear parameter. -/
theorem exists_crossRatio_of_isShearCoordinates {T : IdealTriangulation S F E} {p : X → S}
    {dev : X → ℍ} {x : E → ℝ} (hx : IsShearCoordinates T p dev x) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') {J J' : idealTriangle → X}
    (hJ : IsFaceLift T p f J) (hJ' : IsFaceLift T p f' J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      T.faceMap f y = T.faceMap f' y' → J y = J' y') :
    ∃ zm zp zl zr : OnePoint ℂ,
      HasIdealVertex (fun y => verticalPlane (dev (J y))) k zm ∧
      HasIdealVertex (fun y => verticalPlane (dev (J y))) (k + 1) zp ∧
      HasIdealVertex (fun y => verticalPlane (dev (J y))) (k + 2) zl ∧
      HasIdealVertex (fun y => verticalPlane (dev (J' y))) (k' + 2) zr ∧
      zl ≠ zp ∧ zl ≠ zm ∧ zr ≠ zp ∧ zr ≠ zm ∧
      ((x (T.side f k) : ℝ) : ℂ) =
        -(idealBracket zl zp * idealBracket zr zm) / (idealBracket zl zm * idealBracket zr zp) := by
  obtain ⟨-, -, hpos, -, -, hint⟩ := hx
  obtain ⟨h, a, b⟩ := hint f f' k k' hne hs J J' hJ hJ' hadj
  obtain ⟨n, c, d⟩ := hint f' f k' k hne.symm hs.symm J' J hJ' hJ
    (fun y' y hy' hy e => (hadj y y' hy hy' e.symm).symm)
  rw [← hs] at d
  have ht : 0 < x (T.side f k) := hpos _
  have ht' : ((x (T.side f k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have key := smul_eq_shearInversion_smul_smul ht a b c d
  -- the vertices of the first face, in the normal form
  obtain ⟨v0, v1, v2⟩ := hasIdealVertex_of_isStandardFace a
  -- the vertex of the second face off the edge, in the normal form
  have e2 : ∀ y : idealTriangle, ((h • dev (J' y) : ℍ) : ℂ) =
      -((x (T.side f k) : ℝ) : ℂ) / ((n • dev (J' y) : ℍ) : ℂ) := by
    intro y
    have h1 : ((n • dev (J' y) : ℍ) : ℂ) =
        -((x (T.side f k) : ℝ) : ℂ) / ((h • dev (J' y) : ℍ) : ℂ) := by
      rw [key, shearInversion_smul_coe ht]
    have h2 := UpperHalfPlane.ne_zero (h • dev (J' y))
    rw [h1]
    field_simp
  have hc2 : Tendsto (fun y : idealTriangle => ((h • dev (J' y) : ℍ) : ℂ))
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single (k' + 2) 1)))
      (𝓝 ((x (T.side f k) : ℝ) : ℂ)) := by
    have h3 : Tendsto (fun w : ℂ => -((x (T.side f k) : ℝ) : ℂ) / w) (𝓝 (-1))
        (𝓝 (-((x (T.side f k) : ℝ) : ℂ) / -1)) :=
      (continuousAt_const.div continuousAt_id (by norm_num)).tendsto
    rw [neg_div_neg_eq, div_one] at h3
    exact (h3.comp c.2.2.2.2).congr fun y => (e2 y).symm
  have v3 : HasIdealVertex (fun y => verticalPlane (h • dev (J' y))) (k' + 2)
      (((x (T.side f k) : ℝ) : ℂ) : OnePoint ℂ) := tendsto_verticalPlane_idealNhds_coe hc2
  -- back to the developed faces themselves
  have back : ∀ z : ℍ, verticalPlane z =
      (SpecialLinearGroup.map Complex.ofRealHom h)⁻¹ • verticalPlane (h • z) := by
    intro z
    rw [verticalPlane_sl2_smul, inv_smul_smul]
  have hinj := MulAction.injective
    (SpecialLinearGroup.toGL (SpecialLinearGroup.map Complex.ofRealHom h)⁻¹) (β := OnePoint ℂ)
  refine ⟨_, _, _, _, (v0.smul _).congr fun y => back _, (v1.smul _).congr fun y => back _,
    (v2.smul _).congr fun y => back _, (v3.smul _).congr fun y => back _,
    hinj.ne (OnePoint.coe_ne_infty _), hinj.ne ?_, hinj.ne (OnePoint.coe_ne_infty _), hinj.ne ?_,
    ?_⟩
  · rw [Ne, OnePoint.coe_eq_coe]
    norm_num
  · rw [Ne, OnePoint.coe_eq_coe]
    exact ht'
  · rw [crossRatio_smul, idealBracket_coe_infty, idealBracket_coe_coe, idealBracket_coe_coe,
      idealBracket_coe_infty]
    ring

end Pleated

end Hyperbolic
