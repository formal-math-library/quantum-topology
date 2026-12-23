/-
Surfaces with boundary a knot, in cap position.
-/
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.StandardCap.Conformal
import Canon.Lemmas.Knot.StandardCap.Segment
import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Canon.Lemmas.Surface.DiscType
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Surfaces in cap position

Let `K` be a knot of `ℝ³` and `F` a set which near each point of `K` is a smooth surface with
boundary curve `K`, for instance a Seifert surface of `K`.  Then `K` is isotopic to a knot `k` in
standard cap position (it runs along the right half of the unit circle of the plane `z = 0` and
is otherwise on the left of the plane `x = 0`), and a smooth transformation of `ℝ³` carries `K`
to `k` and `F` to a set which, on the right of a plane `x = -η`, is the flat unit disc of the
plane `z = 0` (`Knot.exists_isotopic_flatCap_chart`).  Two surfaces in this position, one of
them turned by a half turn, can be cut along the plane `x = 0` and glued; this is how a spanning
surface of a connected sum is made from spanning surfaces of the summands.

The knot and the surface are moved together, by diffeomorphisms of `ℝ³` and at the end by a
conformal map defined off one point:

* a rigid motion puts a point of the knot with the largest first coordinate at the origin, with
  the tangent there along the second coordinate axis
  (`Knot.exists_isotopic_supporting_homeomorph`);
* a diffeomorphism supported near the origin, read off a chart of the surface at the origin,
  makes the knot straight and the surface a half-plane near the origin
  (`Knot.IsSurfaceWithEdgeAt.exists_diffeomorph_flat`);
* a twist about the second axis (`Knot.Twist.exists_twist`) turns that half-plane to the
  half-plane `z = 0`, `x ≤ 0`, and a homothety makes the flat part large
  (`Knot.exists_isotopic_segment_flat_homeomorph`);
* the conformal map `Knot.StandardCap.capMap 1` bends the axis to the unit circle and the
  half-plane to the unit disc.
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace PlaneDiffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An orientation-preserving diffeomorphism of a normed space, as a diffeomorphism of the
manifold. -/
def IsOrientedDiffeo.toDiffeomorph {F : E ≃ₜ E} (hF : IsOrientedDiffeo F) :
    E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toEquiv := F.toEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.2 hF.contDiff
  contMDiff_invFun := contMDiff_iff_contDiff.2 hF.contDiff_symm

@[simp] theorem IsOrientedDiffeo.toDiffeomorph_apply {F : E ≃ₜ E} (hF : IsOrientedDiffeo F)
    (x : E) : hF.toDiffeomorph x = F x := rfl

end PlaneDiffeo

namespace Knot

/-! ### Transport of surfaces -/

/-- A chart of `ℝ³` composed with the inverse of a smooth transformation of `ℝ³` is a chart. -/
theorem symm_trans_mem_maximalAtlas
    {e φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ contDiffGroupoid ∞ (𝓡 3))
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) :
    e.symm.trans φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) :=
  StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _
    (StructureGroupoid.compatible_of_mem_maximalAtlas
      (StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ he) hφ)

/-- The image under a chart `e.symm.trans φ` of the image of a set under `e`. -/
theorem image_symm_trans_eq
    {e φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {F T : Set (EuclideanSpace ℝ (Fin 3))} (h : φ '' (φ.source ∩ F) = φ.target ∩ T) :
    (e.symm.trans φ) '' ((e.symm.trans φ).source ∩ e '' (e.source ∩ F)) =
      (e.symm.trans φ).target ∩ T := by
  apply Subset.antisymm
  · rintro _ ⟨q, ⟨hq, x, ⟨hx, hxF⟩, rfl⟩, rfl⟩
    have hx' : x ∈ φ.source := by
      have := hq.2
      simp only [mem_preimage, OpenPartialHomeomorph.symm_symm] at this
      rwa [e.left_inv hx] at this
    refine ⟨(e.symm.trans φ).map_source hq, ?_⟩
    have h1 : (e.symm.trans φ) (e x) = φ x := by
      show φ (e.symm (e x)) = φ x
      rw [e.left_inv hx]
    rw [h1]
    exact (h ▸ mem_image_of_mem φ ⟨hx', hxF⟩ : φ x ∈ φ.target ∩ T).2
  · rintro y ⟨hy, hyT⟩
    have hy1 : y ∈ φ.target := hy.1
    have hy2 : φ.symm y ∈ e.source := hy.2
    obtain ⟨x, ⟨hx, hxF⟩, hxy⟩ := (h ▸ (⟨hy1, hyT⟩ : y ∈ φ.target ∩ T) :
      y ∈ φ '' (φ.source ∩ F))
    have hx2 : φ.symm y = x := by rw [← hxy, φ.left_inv hx]
    rw [hx2] at hy2
    refine ⟨e x, ⟨⟨e.map_source hy2, ?_⟩, x, ⟨hy2, hxF⟩, rfl⟩, ?_⟩
    · simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
      rw [e.left_inv hy2]
      exact hx
    · show φ (e.symm (e x)) = y
      rw [e.left_inv hy2, hxy]

/-- A smooth transformation of `ℝ³` defined near `p` carries a set that is a smooth surface near
`p` to a set that is a smooth surface near the image of `p`. -/
theorem IsSurfaceAt.image_of_mem_groupoid
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ contDiffGroupoid ∞ (𝓡 3)) {F : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ e.source) (h : IsSurfaceAt F p) :
    IsSurfaceAt (e '' (e.source ∩ F)) (e p) := by
  obtain ⟨φ, hφ, hpφ, hF⟩ := h
  refine ⟨e.symm.trans φ, symm_trans_mem_maximalAtlas he hφ, ⟨e.map_source hp, ?_⟩,
    image_symm_trans_eq hF⟩
  simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
  rw [e.left_inv hp]
  exact hpφ

/-- A smooth transformation of `ℝ³` defined near `p` carries a set that is, near `p`, a smooth
surface with boundary curve `C` to a set that is, near the image of `p`, a smooth surface with
boundary curve the image of `C`. -/
theorem IsSurfaceWithEdgeAt.image_of_mem_groupoid
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ contDiffGroupoid ∞ (𝓡 3)) {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ e.source) (h : IsSurfaceWithEdgeAt F C p) :
    IsSurfaceWithEdgeAt (e '' (e.source ∩ F)) (e '' (e.source ∩ C)) (e p) := by
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := h
  refine ⟨e.symm.trans φ, symm_trans_mem_maximalAtlas he hφ, ⟨e.map_source hp, ?_⟩,
    image_symm_trans_eq hF, image_symm_trans_eq hC⟩
  simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
  rw [e.left_inv hp]
  exact hpφ

/-- A homeomorphism of `ℝ³` which is smooth with smooth inverse is a smooth transformation of
`ℝ³`, defined everywhere. -/
theorem toOpenPartialHomeomorph_mem_contDiffGroupoid
    (f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f.symm) : f.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡 3) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid] using hf.contDiffOn
  · simpa [contDiffPregroupoid] using hf'.contDiffOn


/-! ### A twist about an axis -/

namespace Twist

/-- The rotation of `ℝ³` of angle `a` about the second coordinate axis. -/
def rotY (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos a * v 0 + Real.sin a * v 2, v 1, -Real.sin a * v 0 + Real.cos a * v 2]

theorem rotY_apply_zero (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotY a v 0 = Real.cos a * v 0 + Real.sin a * v 2 := rfl

theorem rotY_apply_one (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : rotY a v 1 = v 1 := rfl

theorem rotY_apply_two (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotY a v 2 = -Real.sin a * v 0 + Real.cos a * v 2 := rfl

/-- A rotation about the second axis preserves the norm. -/
theorem norm_sq_rotY (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖rotY a v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [StandardCap.norm_sq_eq, StandardCap.norm_sq_eq, rotY_apply_zero, rotY_apply_one,
    rotY_apply_two]
  have h := Real.cos_sq_add_sin_sq a
  linear_combination (v 0 ^ 2 + v 2 ^ 2) * h

/-- The rotation of angle `-a` undoes the rotation of angle `a`. -/
theorem rotY_neg_rotY (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : rotY (-a) (rotY a v) = v := by
  have h := Real.cos_sq_add_sin_sq a
  ext i
  fin_cases i
  · show Real.cos (-a) * (rotY a v 0) + Real.sin (-a) * (rotY a v 2) = v 0
    rw [Real.cos_neg, Real.sin_neg, rotY_apply_zero, rotY_apply_two]
    linear_combination (v 0) * h
  · rfl
  · show -Real.sin (-a) * (rotY a v 0) + Real.cos (-a) * (rotY a v 2) = v 2
    rw [Real.cos_neg, Real.sin_neg, rotY_apply_zero, rotY_apply_two]
    linear_combination (v 2) * h

/-- A rotation about the second axis fixes the points of that axis. -/
theorem rotY_of_axis (a : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (h0 : v 0 = 0) (h2 : v 2 = 0) :
    rotY a v = v := by
  ext i
  fin_cases i
  · show Real.cos a * v 0 + Real.sin a * v 2 = v 0
    rw [h0, h2]
    simp
  · rfl
  · show -Real.sin a * v 0 + Real.cos a * v 2 = v 2
    rw [h0, h2]
    simp

/-- The rotation of angle zero is the identity. -/
theorem rotY_zero (v : EuclideanSpace ℝ (Fin 3)) : rotY 0 v = v := by
  ext i
  fin_cases i
  · show Real.cos 0 * v 0 + Real.sin 0 * v 2 = v 0
    simp
  · rfl
  · show -Real.sin 0 * v 0 + Real.cos 0 * v 2 = v 2
    simp

/-- Rotating a smoothly moving point by a smoothly varying angle gives a smoothly moving
point. -/
theorem contDiff_rotY_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {g : X → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => rotY (f x) (g x) := by
  rw [contDiff_euclidean]
  have hc : ContDiff ℝ ∞ fun x => Real.cos (f x) := Real.contDiff_cos.comp hf
  have hs : ContDiff ℝ ∞ fun x => Real.sin (f x) := Real.contDiff_sin.comp hf
  have hg' : ∀ j : Fin 3, ContDiff ℝ ∞ fun x => g x j := fun j => contDiff_euclidean.1 hg j
  intro i
  fin_cases i
  · exact (hc.mul (hg' 0)).add (hs.mul (hg' 2))
  · exact hg' 1
  · exact (hs.neg.mul (hg' 0)).add (hc.mul (hg' 2))

/-- The twist of `ℝ³` about the second coordinate axis by an angle that is a smooth function
`θ` of the square of the distance to the origin: each sphere about the origin is turned about
the axis by its own angle. -/
def twist (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun v := rotY (θ (‖v‖ ^ 2)) v
  invFun v := rotY (-θ (‖v‖ ^ 2)) v
  left_inv v := by
    show rotY (-θ (‖rotY (θ (‖v‖ ^ 2)) v‖ ^ 2)) (rotY (θ (‖v‖ ^ 2)) v) = v
    rw [norm_sq_rotY, rotY_neg_rotY]
  right_inv v := by
    show rotY (θ (‖rotY (-θ (‖v‖ ^ 2)) v‖ ^ 2)) (rotY (-θ (‖v‖ ^ 2)) v) = v
    rw [norm_sq_rotY]
    have := rotY_neg_rotY (-θ (‖v‖ ^ 2)) v
    rwa [neg_neg] at this
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_rotY_comp (hθ.comp (contDiff_id.norm_sq ℝ)) contDiff_id
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_rotY_comp (hθ.comp (contDiff_id.norm_sq ℝ)).neg contDiff_id

theorem twist_apply (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (v : EuclideanSpace ℝ (Fin 3)) :
    twist θ hθ v = rotY (θ (‖v‖ ^ 2)) v := rfl

/-- For a point `(c, s)` of the unit circle there is an angle with cosine `c` and sine `s`. -/
theorem exists_cos_sin_eq {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ a : ℝ, Real.cos a = c ∧ Real.sin a = s := by
  have hn : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    have h1 : ‖(⟨c, s⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      linarith
    have h2 : (0 : ℝ) ≤ ‖(⟨c, s⟩ : ℂ)‖ := norm_nonneg _
    nlinarith
  have hz : (⟨c, s⟩ : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨Complex.arg ⟨c, s⟩, ?_, ?_⟩
  · rw [Complex.cos_arg hz, hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

/-- **A twist about an axis.**  For `r > 0` and a point `(c, s)` of the unit circle there is a
diffeomorphism of `ℝ³` which fixes the points of the second coordinate axis and the points at
distance at least `r` from the origin, preserves the distance to the origin, and on the ball of
radius `r / 2` is the rotation `(x, y, z) ↦ (c x + s z, y, -s x + c z)` about that axis. -/
theorem exists_twist {r c s : ℝ} (hr : 0 < r) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ v, v 0 = 0 → v 2 = 0 → T v = v) ∧ (∀ v, r ≤ ‖v‖ → T v = v) ∧ (∀ v, ‖T v‖ = ‖v‖) ∧
      ∀ v, ‖v‖ ≤ r / 2 → T v = !₂[c * v 0 + s * v 2, v 1, -s * v 0 + c * v 2] := by
  obtain ⟨a, hc, hs⟩ := exists_cos_sin_eq hcs
  set θ : ℝ → ℝ := fun σ => a * Real.smoothTransition ((r ^ 2 - σ) / (r ^ 2 - (r / 2) ^ 2))
    with hθdef
  have hd : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _))
  refine ⟨twist θ hθ, fun v h0 h2 => ?_, fun v hv => ?_, fun v => ?_, fun v hv => ?_⟩
  · rw [twist_apply]
    exact rotY_of_axis _ h0 h2
  · have h1 : r ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hr.le hv 2
    have h2 : θ (‖v‖ ^ 2) = 0 := by
      rw [hθdef]
      show a * Real.smoothTransition ((r ^ 2 - ‖v‖ ^ 2) / (r ^ 2 - (r / 2) ^ 2)) = 0
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_zero]
    rw [twist_apply, h2]
    exact rotY_zero v
  · have h1 : ‖twist θ hθ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [twist_apply]
      exact norm_sq_rotY _ v
    have h2 : (0 : ℝ) ≤ ‖twist θ hθ v‖ := norm_nonneg _
    have h3 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg _
    nlinarith
  · have h1 : ‖v‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
    have h2 : θ (‖v‖ ^ 2) = a := by
      rw [hθdef]
      show a * Real.smoothTransition ((r ^ 2 - ‖v‖ ^ 2) / (r ^ 2 - (r / 2) ^ 2)) = a
      rw [Real.smoothTransition.one_of_one_le, mul_one]
      rw [le_div_iff₀ hd]
      linarith
    rw [twist_apply, h2]
    unfold rotY
    rw [hc, hs]

end Twist


/-! ### Flattening a surface at a point of its boundary knot -/

/-- A vector of `ℝ³` whose first two coordinates vanish is a multiple of the third basis
vector. -/
theorem eq_smul_single_two {y : EuclideanSpace ℝ (Fin 3)} (h0 : y 0 = 0) (h1 : y 1 = 0) :
    y = y 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i
  · simp [h0]
  · simp [h1]
  · simp

/-- A vector of `ℝ³` whose first and third coordinates vanish is a multiple of the second basis
vector. -/
theorem eq_smul_single_one {y : EuclideanSpace ℝ (Fin 3)} (h0 : y 0 = 0) (h2 : y 2 = 0) :
    y = y 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i
  · simp [h0]
  · simp
  · simp [h2]

/-- **The half-plane cut out by a linear chart.**  Let `A` be an invertible linear map of `ℝ³`
which carries the second basis vector into the third coordinate axis.  Then the vectors `w` with
`(A w)₀ = 0` and `(A w)₁ = 0` lie on the second coordinate axis, and the vectors `w` with
`(A w)₀ = 0` and `(A w)₁ ≥ 0` form a half-plane bounded by that axis: those whose first and third
coordinates are a non-negative multiple of a fixed unit vector `(u₀, u₂)` of the plane. -/
theorem exists_halfPlane_of_linear
    (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hBA : ∀ x, B (A x) = x) (hAB : ∀ x, A (B x) = x)
    (h0 : A (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = 0)
    (h1 : A (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = 0) :
    ∃ u₀ u₂ : ℝ, u₀ ^ 2 + u₂ ^ 2 = 1 ∧
      (∀ w, A w 0 = 0 → A w 1 = 0 → w 0 = 0 ∧ w 2 = 0) ∧
      ∀ w, (A w 0 = 0 ∧ 0 ≤ A w 1) ↔ ∃ a, 0 ≤ a ∧ w 0 = a * u₀ ∧ w 2 = a * u₂ := by
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with he₁
  set f₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with hf₂
  obtain ⟨c, hAe⟩ : ∃ c : ℝ, A e₁ = c • f₂ := ⟨_, eq_smul_single_two h0 h1⟩
  have hne : c ≠ 0 := by
    intro h
    have h2 : A e₁ = 0 := by rw [hAe, h, zero_smul]
    have h3 : e₁ = 0 := by rw [← hBA e₁, h2, map_zero]
    have h4 : e₁ 1 = 1 := by simp [he₁]
    rw [h3] at h4
    simp at h4
  -- the kernel of the two functionals is the second axis
  have key : ∀ w, A w 0 = 0 → A w 1 = 0 → w = (A w 2 / c) • e₁ := by
    intro w hw0 hw1
    have hAw : A w = A w 2 • f₂ := eq_smul_single_two hw0 hw1
    have h2 : A ((A w 2 / c) • e₁) = A w := by
      rw [map_smul, hAe, smul_smul, div_mul_cancel₀ _ hne]
      exact hAw.symm
    calc w = B (A w) := (hBA w).symm
      _ = B (A ((A w 2 / c) • e₁)) := by rw [h2]
      _ = (A w 2 / c) • e₁ := hBA _
  have key' : ∀ w, A w 0 = 0 → A w 1 = 0 → w 0 = 0 ∧ w 2 = 0 := by
    intro w hw0 hw1
    have h := key w hw0 hw1
    constructor
    · rw [h]
      simp [he₁]
    · rw [h]
      simp [he₁]
  -- the direction of the half-plane
  set d : EuclideanSpace ℝ (Fin 3) := B e₁ with hd
  have hAd : A d = e₁ := hAB e₁
  have hAd0 : A d 0 = 0 := by rw [hAd]; simp [he₁]
  have hAd1 : A d 1 = 1 := by rw [hAd]; simp [he₁]
  have hρ : 0 < d 0 ^ 2 + d 2 ^ 2 := by
    by_contra hcon
    have h2 : d 0 ^ 2 + d 2 ^ 2 = 0 :=
      le_antisymm (not_lt.1 hcon) (by positivity)
    have hd0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 2)]
    have hd2 : d 2 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 2)]
    have h3 : d = d 1 • e₁ := eq_smul_single_one hd0 hd2
    have h4 : A d 1 = 0 := by
      rw [h3, map_smul]
      simp [h1]
    rw [hAd1] at h4
    exact one_ne_zero h4
  set ρ : ℝ := Real.sqrt (d 0 ^ 2 + d 2 ^ 2) with hρdef
  have hρpos : 0 < ρ := Real.sqrt_pos.2 hρ
  have hρsq : ρ ^ 2 = d 0 ^ 2 + d 2 ^ 2 := Real.sq_sqrt hρ.le
  refine ⟨d 0 / ρ, d 2 / ρ, ?_, key', fun w => ⟨?_, ?_⟩⟩
  · rw [div_pow, div_pow, ← add_div, ← hρsq, div_self (pow_pos hρpos 2).ne']
  · rintro ⟨hw0, hw1⟩
    have h2 : A (w - A w 1 • d) 0 = 0 := by
      rw [map_sub, map_smul]
      simp [hw0, hAd0]
    have h3 : A (w - A w 1 • d) 1 = 0 := by
      rw [map_sub, map_smul]
      simp [hAd1]
    obtain ⟨h4, h5⟩ := key' _ h2 h3
    refine ⟨A w 1 * ρ, mul_nonneg hw1 hρpos.le, ?_, ?_⟩
    · have : w 0 = A w 1 * d 0 := by
        have h6 : (w - A w 1 • d) 0 = w 0 - A w 1 * d 0 := by simp
        rw [h6] at h4
        linarith
      rw [this]
      field_simp
    · have : w 2 = A w 1 * d 2 := by
        have h6 : (w - A w 1 • d) 2 = w 2 - A w 1 * d 2 := by simp
        rw [h6] at h5
        linarith
      rw [this]
      field_simp
  · rintro ⟨a, ha, hw0, hw2⟩
    have h2 : (w - (a / ρ) • d) 0 = 0 := by
      have h6 : (w - (a / ρ) • d) 0 = w 0 - a / ρ * d 0 := by simp
      rw [h6, hw0]
      field_simp
      ring
    have h3 : (w - (a / ρ) • d) 2 = 0 := by
      have h6 : (w - (a / ρ) • d) 2 = w 2 - a / ρ * d 2 := by simp
      rw [h6, hw2]
      field_simp
      ring
    have h4 := eq_smul_single_one h2 h3
    have h5 : w = (a / ρ) • d + (w - (a / ρ) • d) 1 • e₁ := by
      rw [← h4]
      abel
    have h6 : A w = (a / ρ) • e₁ + (w - (a / ρ) • d) 1 • A e₁ := by
      conv_lhs => rw [h5]
      rw [map_add, map_smul, map_smul, hAd]
    have he0 : e₁ 0 = 0 := by simp [he₁]
    have he1 : e₁ 1 = 1 := by simp [he₁]
    constructor
    · rw [h6]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, he0, mul_zero, add_zero]
    · rw [h6]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, he1, mul_zero, add_zero,
        mul_one]
      positivity

/-- **Flattening a surface at a point of its boundary knot.**  Let `K` be a knot of `ℝ³` that
passes through the origin at the parameter `0`, with velocity a positive multiple `s` of the
second basis vector, and lies in the half-space `x ≤ 0`, and let `F` be a set which near the
origin is a smooth surface with boundary curve `K`.  Then there is an orientation-preserving
diffeomorphism `Φ` of `ℝ³` fixing the origin such that, inside a small ball about the origin,
the image of the knot lies on the second coordinate axis and the image of `F` is a half-plane
bounded by that axis, spanned with it by a unit vector `(u₀, u₂)` of the plane of the other two
coordinates.  The image of the knot is still in the half-space `x ≤ 0` and still has velocity
`s` times the second basis vector at the parameter `0`. -/
theorem IsSurfaceWithEdgeAt.exists_diffeomorph_flat
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSurfaceWithEdgeAt F K.carrier 0) (h0 : K 0 0 = 0) (hx : ∀ t, K 0 t 0 ≤ 0) {s : ℝ}
    (hT : HasDerivAt (K 0) (s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0) (hs : 0 < s) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (δ u₀ u₂ : ℝ),
      0 < δ ∧ u₀ ^ 2 + u₂ ^ 2 = 1 ∧ (∀ x, 0 < (fderiv ℝ Φ x).det) ∧ Φ 0 = 0 ∧
      (∀ t, Φ (K 0 t) 0 ≤ 0) ∧
      HasDerivAt (fun t => Φ (K 0 t)) (s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 ∧
      (∀ v ∈ K.carrier, Φ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ → Φ v 0 = 0 ∧ Φ v 2 = 0) ∧
      Φ '' F ∩ ball 0 δ = {w | ∃ a, 0 ≤ a ∧ w 0 = a * u₀ ∧ w 2 = a * u₂} ∩ ball 0 δ := by
  have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier := by
    rw [← h0]
    exact mem_iUnion.2 ⟨0, mem_range_self 0⟩
  have hcar : ∀ t, K 0 t ∈ K.carrier := fun t => mem_iUnion.2 ⟨0, mem_range_self t⟩
  obtain ⟨φ, hφ, h0φ, hφF, hφK⟩ := hF
  have hφs : ContDiffOn ℝ ∞ φ φ.source := by
    have h := contMDiffOn_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with he₁
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ φ 0 with hA
  set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fderiv ℝ φ.symm (φ 0) with hB
  have hBA : ∀ x, B (A x) = x := fderiv_chart_symm_comp hφ h0φ
  have hAB : ∀ x, A (B x) = x := fderiv_chart_comp_symm hφ h0φ
  have hφd : HasFDerivAt φ A 0 := (differentiableAt_chart hφ h0φ).hasFDerivAt
  -- membership in the surface and in the knot, read in the chart
  have hmemF : ∀ v ∈ φ.source, v ∈ F ↔ φ v 0 = 0 ∧ 0 ≤ φ v 1 := by
    intro v hv
    constructor
    · intro hvF
      exact (hφF ▸ mem_image_of_mem φ ⟨hv, hvF⟩ :
        φ v ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}).2
    · intro h
      obtain ⟨v', ⟨hv', hv'F⟩, hvv'⟩ := (hφF ▸ (⟨φ.map_source hv, h⟩ :
        φ v ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}) :
        φ v ∈ φ '' (φ.source ∩ F))
      rwa [← φ.injOn hv' hv hvv']
  have hmemK : ∀ v ∈ φ.source, v ∈ K.carrier ↔ φ v 0 = 0 ∧ φ v 1 = 0 := by
    intro v hv
    constructor
    · intro hvK
      exact (hφK ▸ mem_image_of_mem φ ⟨hv, hvK⟩ :
        φ v ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}).2
    · intro h
      obtain ⟨v', ⟨hv', hv'K⟩, hvv'⟩ := (hφK ▸ (⟨φ.map_source hv, h⟩ :
        φ v ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}) :
        φ v ∈ φ '' (φ.source ∩ K.carrier))
      rwa [← φ.injOn hv' hv hvv']
  have hc0 : φ 0 0 = 0 := ((hmemK 0 h0φ).1 hmem).1
  have hc1 : φ 0 1 = 0 := ((hmemK 0 h0φ).1 hmem).2
  -- the knot stays in the domain of the chart near the parameter `0`
  have hKc : Continuous (K 0) := (K.contDiff 0).continuous
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), K 0 t ∈ φ.source := by
    apply hKc.continuousAt.preimage_mem_nhds
    rw [h0]
    exact φ.open_source.mem_nhds h0φ
  -- the tangent vector of the knot is carried into the third axis
  have hg : HasDerivAt (fun t => φ (K 0 t)) (A (s • e₁)) 0 := by
    have h : HasFDerivAt φ A (K 0 0) := by rwa [h0]
    exact h.comp_hasDerivAt 0 hT
  have hcoord : ∀ j : Fin 3, (∀ v ∈ φ.source, v ∈ K.carrier → φ v j = 0) → A e₁ j = 0 := by
    intro j hj
    have h1 : HasDerivAt (fun t => φ (K 0 t) j) (A (s • e₁) j) 0 :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hg
    have h2 : (fun t => φ (K 0 t) j) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
      hnear.mono fun t ht => hj _ ht (hcar t)
    have h3 : HasDerivAt (fun t => φ (K 0 t) j) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2
    have h4 := h1.unique h3
    rw [map_smul] at h4
    simp only [PiLp.smul_apply, smul_eq_mul] at h4
    exact (mul_eq_zero.1 h4).resolve_left hs.ne'
  have hA0 : A e₁ 0 = 0 := hcoord 0 fun v hv hvK => ((hmemK v hv).1 hvK).1
  have hA1 : A e₁ 1 = 0 := hcoord 1 fun v hv hvK => ((hmemK v hv).1 hvK).2
  obtain ⟨u₀, u₂, hu, hedge, hP⟩ := exists_halfPlane_of_linear A B hBA hAB hA0 hA1
  -- the straightening map
  set H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => B (φ v - φ 0)
    with hH
  have hHsm : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ContDiffAt ℝ ∞ H z := by
    filter_upwards [φ.open_source.mem_nhds h0φ] with z hz
    exact B.contDiff.contDiffAt.comp z
      ((hφs.contDiffAt (φ.open_source.mem_nhds hz)).sub contDiffAt_const)
  have hH0 : H 0 = 0 := by
    show B (φ 0 - φ 0) = 0
    rw [sub_self, map_zero]
  have hHd' : HasFDerivAt H (B.comp A) 0 := B.hasFDerivAt.comp 0 (hφd.sub_const (φ 0))
  have hBAid : B.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
    ext x : 1
    exact hBA x
  have hHd : fderiv ℝ H 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [hHd'.fderiv, hBAid]
  have hAH : ∀ v, A (H v) = φ v - φ 0 := fun v => hAB _
  have hAH0 : ∀ v, A (H v) 0 = φ v 0 := by
    intro v
    rw [hAH]
    simp [hc0]
  have hAH1 : ∀ v, A (H v) 1 = φ v 1 := by
    intro v
    rw [hAH]
    simp [hc1]
  -- a ball in the domain of the chart
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 φ.open_source 0 h0φ
  obtain ⟨δ₁, hδ₁, hδ₁ε, Ψ, χ, hΨ, hχ01, hχ1, hχ0, hΨz⟩ :=
    PlaneDiffeo.exists_isOrientedDiffeo_interpolation hHsm hH0 hHd (ε := r / 3) (by positivity)
  have hsrc : ∀ v, χ v ≠ 0 → v ∈ φ.source := by
    intro v hv
    apply hrsub
    rw [mem_ball]
    by_contra hcon
    exact hv (hχ0 v (by linarith [not_lt.1 hcon]))
  have hsrc1 : ∀ v, dist v 0 ≤ δ₁ → v ∈ φ.source := by
    intro v hv
    apply hsrc
    rw [hχ1 v hv]
    exact one_ne_zero
  have hΨ1 : ∀ v, dist v 0 ≤ δ₁ → Ψ v = H v := by
    intro v hv
    rw [hΨz, hχ1 v hv, one_smul, add_sub_cancel]
  have hΨ0 : Ψ 0 = 0 := by
    rw [hΨ1 0 (by simpa using hδ₁.le), hH0]
  -- a ball in the image of the ball on which the diffeomorphism is the straightening map
  obtain ⟨δ, hδ, hδsub⟩ : ∃ δ > 0, ball (0 : EuclideanSpace ℝ (Fin 3)) δ ⊆ Ψ '' ball 0 δ₁ := by
    have hopen : IsOpen (Ψ '' ball (0 : EuclideanSpace ℝ (Fin 3)) δ₁) :=
      Ψ.isOpenMap _ isOpen_ball
    have h0mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ψ '' ball (0 : EuclideanSpace ℝ (Fin 3)) δ₁ :=
      ⟨0, mem_ball_self hδ₁, hΨ0⟩
    exact Metric.isOpen_iff.1 hopen 0 h0mem
  have hpre : ∀ v, Ψ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ → dist v 0 ≤ δ₁ := by
    intro v hv
    obtain ⟨v', hv', hvv'⟩ := hδsub hv
    rw [← Ψ.injective hvv']
    exact (mem_ball.1 hv').le
  refine ⟨hΨ.toDiffeomorph, δ, u₀, u₂, hδ, hu, hΨ.det_pos, hΨ0, fun t => ?_, ?_,
    fun v hvK hv => ?_, ?_⟩
  · -- the knot stays in the half-space
    show Ψ (K 0 t) 0 ≤ 0
    rw [hΨz]
    by_cases hχ : χ (K 0 t) = 0
    · rw [hχ, zero_smul, add_zero]
      exact hx t
    · have hvs := hsrc _ hχ
      have hK := (hmemK _ hvs).1 (hcar t)
      have hH0' : H (K 0 t) 0 = 0 :=
        (hedge _ ((hAH0 _).trans hK.1) ((hAH1 _).trans hK.2)).1
      have : (K 0 t + χ (K 0 t) • (H (K 0 t) - K 0 t)) 0 = (1 - χ (K 0 t)) * K 0 t 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hH0']
        ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(hχ01 (K 0 t)).2]) (hx t)
  · -- the velocity at the parameter `0`
    have h1 : HasDerivAt (fun t => H (K 0 t)) ((B.comp A) (s • e₁)) 0 := by
      have h : HasFDerivAt H (B.comp A) (K 0 0) := by rwa [h0]
      exact h.comp_hasDerivAt 0 hT
    rw [hBAid] at h1
    have h2 : (fun t => Ψ (K 0 t)) =ᶠ[𝓝 0] fun t => H (K 0 t) := by
      have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), K 0 t ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ₁ := by
        apply hKc.continuousAt.preimage_mem_nhds
        rw [h0]
        exact isOpen_ball.mem_nhds (mem_ball_self hδ₁)
      exact h3.mono fun t ht => hΨ1 _ (mem_ball.1 ht).le
    exact h1.congr_of_eventuallyEq h2
  · -- the knot near the origin
    have hv1 := hpre v hv
    have hvs := hsrc1 v hv1
    have hK := (hmemK v hvs).1 hvK
    show Ψ v 0 = 0 ∧ Ψ v 2 = 0
    rw [hΨ1 v hv1]
    exact hedge _ ((hAH0 _).trans hK.1) ((hAH1 _).trans hK.2)
  · -- the surface near the origin
    apply Subset.antisymm
    · rintro _ ⟨⟨v, hvF, rfl⟩, hv⟩
      have hv1 := hpre v hv
      have hvs := hsrc1 v hv1
      have hFv := (hmemF v hvs).1 hvF
      refine ⟨?_, hv⟩
      show Ψ v ∈ {w : EuclideanSpace ℝ (Fin 3) | ∃ a, 0 ≤ a ∧ w 0 = a * u₀ ∧ w 2 = a * u₂}
      rw [hΨ1 v hv1]
      exact (hP _).1 ⟨(hAH0 _).trans hFv.1, by rw [hAH1]; exact hFv.2⟩
    · rintro w ⟨hw, hwb⟩
      obtain ⟨v, hv, rfl⟩ := hδsub hwb
      have hv1 : dist v 0 ≤ δ₁ := (mem_ball.1 hv).le
      have hvs := hsrc1 v hv1
      rw [mem_ofPred_eq, hΨ1 v hv1] at hw
      have hFv := (hP _).2 hw
      rw [hAH0, hAH1] at hFv
      exact ⟨⟨v, (hmemF v hvs).2 hFv, rfl⟩, hwb⟩


/-! ### Moving a surface with its knot -/

/-- If a knot `L'` of `ℝ³` is the image under `f` of the knot `L`, parameter by parameter, then
the image of `L'` is the image under `f` of the image of `L`. -/
theorem Link.carrier_eq_image_of_forall
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : ∀ t, L' 0 t = f (L 0 t)) :
    L'.carrier = f '' L.carrier := by
  ext x
  simp only [Link.mem_carrier, mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨L 0 t, ⟨0, t, rfl⟩, by rw [Subsingleton.elim i 0, h]⟩
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨0, t, by rw [Subsingleton.elim i 0, h]⟩

/-- **Supporting position of a knot, with the motion.**  A knot `K` of `ℝ³` is isotopic to a
knot `K₁` which passes through the origin at the parameter `0` with velocity a positive multiple
of the second basis vector and lies in the half-space `x ≤ 0`, and whose image is the image of
`K` under a rigid motion `f` of `ℝ³`: a point of the knot with the largest first coordinate is
moved to the origin and the tangent there is turned about the first axis. -/
theorem exists_isotopic_supporting_homeomorph (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧ 0 < s ∧ K₁.IsotopicB K ∧
      K₁.carrier = f '' K.carrier ∧ K₁ 0 0 = 0 ∧ (∀ t, K₁ 0 t 0 ≤ 0) ∧
      HasDerivAt (K₁ 0) (s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
  have hKs : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  have hpi : 0 < 2 * Real.pi := by positivity
  have hx : ContDiff ℝ ∞ fun t => K 0 t 0 := contDiff_euclidean.1 hKs 0
  obtain ⟨t₀, ht₀⟩ := Link.exists_forall_le_of_periodic (f := fun t => K 0 t 0) hx.continuous hpi
    (fun t => by simp only [K.periodic 0 t])
  set p : EuclideanSpace ℝ (Fin 3) := K 0 t₀ with hp
  set T : EuclideanSpace ℝ (Fin 3) := deriv (K 0) t₀ with hT
  have hKd : HasDerivAt (K 0) T t₀ := (hKs.differentiable (by simp) t₀).hasDerivAt
  have hT0 : T 0 = 0 := by
    have h1 : HasDerivAt (fun t => K 0 t 0) (T 0) t₀ :=
      (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀ hKd
    have h2 : IsLocalMax (fun t => K 0 t 0) t₀ := Filter.Eventually.of_forall ht₀
    rw [← h1.deriv]
    exact h2.deriv_eq_zero
  have hTne : T ≠ 0 := K.deriv_ne_zero 0 t₀
  have hpos : 0 < T 1 ^ 2 + T 2 ^ 2 := by
    by_contra hcon
    have h2 : T 1 ^ 2 + T 2 ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
    have h3 : T 1 = 0 := by nlinarith [sq_nonneg (T 1), sq_nonneg (T 2)]
    have h4 : T 2 = 0 := by nlinarith [sq_nonneg (T 1), sq_nonneg (T 2)]
    apply hTne
    ext i
    fin_cases i
    · exact hT0
    · exact h3
    · exact h4
  set s : ℝ := Real.sqrt (T 1 ^ 2 + T 2 ^ 2) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hpos
  have hssq : s ^ 2 = T 1 ^ 2 + T 2 ^ 2 := Real.sq_sqrt hpos.le
  obtain ⟨θ, hc, hsn⟩ := Twist.exists_cos_sin_eq (c := T 1 / s) (s := -T 2 / s) (by
    rw [div_pow, div_pow, ← add_div, neg_sq, ← hssq, div_self (pow_pos hspos 2).ne'])
  -- the shift of the parameter
  set Ka := K.reparam (fun _ t => t + t₀) (fun _ => contDiff_id.add contDiff_const)
      (fun _ t => by
        have hd : HasDerivAt (fun t : ℝ => t + t₀) 1 t := (hasDerivAt_id t).add_const t₀
        rw [hd.deriv]
        exact one_pos) (fun _ t => by ring) with hKa
  have hKaK : K.IsotopicB Ka := Link.isotopic_reparam K _ _ _ _
  have hKacar : Ka.carrier = K.carrier := Link.carrier_reparam K _ _ _ _
  set K₁ := (Ka.translate (-p)).mapEquiv (rotX θ) with hK₁
  have hK₁a : ∀ t, K₁ 0 t = rotX θ (K 0 (t + t₀) + -p) := fun t => rfl
  set f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (Homeomorph.addRight (-p)).trans (rotX θ).toHomeomorph with hf
  have hf1 : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ fun v => rotX θ (v + -p)
    exact (rotX θ).contDiff.comp (contDiff_id.add contDiff_const)
  have hf2 : ContDiff ℝ ∞ f.symm := by
    change ContDiff ℝ ∞ fun v => (rotX θ).symm v + - -p
    exact (rotX θ).symm.contDiff.add contDiff_const
  have hcar : K₁.carrier = f '' K.carrier := by
    rw [← hKacar]
    exact Link.carrier_eq_image_of_forall fun t => rfl
  have hrot : rotX θ T = s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i
    · simp [hT0]
    · simp only [Fin.mk_one, Fin.isValue, rotX_apply_one, hc, hsn, PiLp.smul_apply,
        PiLp.single_apply, if_true, smul_eq_mul, mul_one]
      field_simp
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, rotX_apply_two, hc, hsn, PiLp.smul_apply,
        smul_eq_mul]
      simp
      field_simp
      ring
  refine ⟨K₁, f, s, hf1, hf2, hspos, ?_, hcar, ?_, fun t => ?_, ?_⟩
  · exact ((Link.isotopic_mapEquiv_rotX (Ka.translate (-p)) θ).symm.trans
      (Link.translate_isotopic Ka (-p))).trans hKaK.symm
  · rw [hK₁a, zero_add, hp, add_neg_cancel, map_zero]
  · rw [hK₁a, rotX_apply_zero]
    have := ht₀ (t + t₀)
    simp only [PiLp.add_apply, PiLp.neg_apply, hp]
    linarith
  · have h1 : HasDerivAt (fun t : ℝ => K 0 (t + t₀) + -p) T 0 := by
      have h2 : HasDerivAt (fun t : ℝ => t + t₀) 1 0 := (hasDerivAt_id 0).add_const t₀
      have h3 : HasDerivAt (K 0) T (0 + t₀) := by rwa [zero_add]
      have h4 := (h3.scomp 0 h2).add_const (-p)
      simpa using h4
    have h5 := (rotX θ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1
    rw [← hrot]
    exact h5

/-- **Segment position of a knot with a surface, with the motion.**  Let `K` be a knot of `ℝ³`
and `F` a set which near each point of `K` is a smooth surface with boundary curve `K`.  Then
`K` is isotopic to a knot `k` in the half-space `x ≤ 0` which, for the parameters in `[-w, w]`,
runs upwards along the second coordinate axis from below `(0, -1, 0)` to above `(0, 1, 0)` and
is otherwise outside the closed unit ball, and there is a homeomorphism `f` of `ℝ³`, smooth with
smooth inverse, which carries the image of `K` to the image of `k` and `F` to a set which,
inside a ball of radius `R > 1` about the origin, is the half-plane `z = 0`, `x ≤ 0`. -/
theorem exists_isotopic_segment_flat_homeomorph
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hedge : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (w R : ℝ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧ 0 < w ∧ w < Real.pi ∧ 1 < R ∧ k.IsotopicB K ∧
      k.carrier = f '' K.carrier ∧
      (∀ t ∈ Icc (-w) w, (k 0 t) 0 = 0 ∧ (k 0 t) 2 = 0) ∧
      (∀ t ∈ Icc (-w) w, 0 < deriv (fun s => (k 0 s) 1) t) ∧
      (k 0 (-w)) 1 < -1 ∧ 1 < (k 0 w) 1 ∧
      (∀ t ∈ Ioo w (-w + 2 * Real.pi), 1 < ‖k 0 t‖) ∧ (∀ t, (k 0 t) 0 ≤ 0) ∧
      f '' F ∩ ball 0 R = {v | v 2 = 0 ∧ v 0 ≤ 0} ∩ ball 0 R := by
  obtain ⟨K₁, f₁, s, hf₁, hf₁', hs, hiso₁, hcar₁, h0, hx, hT⟩ :=
    exists_isotopic_supporting_homeomorph K
  set F₁ : Set (EuclideanSpace ℝ (Fin 3)) := f₁ '' F with hF₁
  -- the moved surface has boundary curve `K₁` near the origin
  have hedge₁ : IsSurfaceWithEdgeAt F₁ K₁.carrier 0 := by
    have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ f₁ '' K.carrier := by
      rw [← hcar₁, ← h0]
      exact mem_iUnion.2 ⟨0, mem_range_self 0⟩
    obtain ⟨p, hp, hp0⟩ := hmem
    have h := (hedge p hp).image_of_mem_groupoid
      (toOpenPartialHomeomorph_mem_contDiffGroupoid f₁ hf₁ hf₁') (mem_univ p)
    simp only [Homeomorph.toOpenPartialHomeomorph_source, univ_inter,
      Homeomorph.toOpenPartialHomeomorph_apply, hp0] at h
    rw [hcar₁]
    exact h
  obtain ⟨Φ, δ, u₀, u₂, hδ, hu, hdet, hΦ0, hΦx, hΦT, hΦK, hΦF⟩ :=
    hedge₁.exists_diffeomorph_flat h0 hx hT hs
  set K₂ := K₁.mapDiffeo Φ with hK₂
  have hK₂a : ∀ t, K₂ 0 t = Φ (K₁ 0 t) := fun t => rfl
  have hiso₂ : K₂.IsotopicB K₁ := Link.isotopic_mapDiffeo_of_det_pos K₁ Φ hdet
  obtain ⟨T, hTax, hTfar, hTnorm, hTrot⟩ :=
    Twist.exists_twist hδ (c := -u₀) (s := -u₂) (by rw [neg_sq, neg_sq]; exact hu)
  -- the twist fixes the knot
  have hTK : ∀ v ∈ K₂.carrier, T v = v := by
    intro v hv
    rw [Link.carrier_mapDiffeo] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    by_cases hb : Φ v' ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ
    · obtain ⟨h1, h2⟩ := hΦK v' hv' hb
      exact hTax _ h1 h2
    · apply hTfar
      rw [mem_ball, dist_zero_right, not_lt] at hb
      exact hb
  have hcarT : K₂.carrier = T '' K₂.carrier := by
    ext v
    constructor
    · intro hv
      exact ⟨v, hv, hTK v hv⟩
    · rintro ⟨v', hv', rfl⟩
      rw [hTK v' hv']
      exact hv'
  -- the twisted surface near the origin
  have hflat₃ : T '' (Φ '' F₁) ∩ ball 0 (δ / 2) =
      {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0 ∧ v 0 ≤ 0} ∩ ball 0 (δ / 2) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨v, hv, rfl⟩, hb⟩
      have hvn : ‖v‖ < δ / 2 := by
        rw [mem_ball, dist_zero_right, hTnorm] at hb
        exact hb
      have hvδ : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ := by
        rw [mem_ball, dist_zero_right]
        linarith
      have hvm : v ∈ Φ '' F₁ ∩ ball 0 δ := ⟨hv, hvδ⟩
      rw [hΦF] at hvm
      obtain ⟨a, ha, h1, h2⟩ := hvm.1
      refine ⟨?_, hb⟩
      rw [hTrot v hvn.le]
      constructor
      · show - -u₂ * v 0 + -u₀ * v 2 = 0
        rw [h1, h2]
        ring
      · show -u₀ * v 0 + -u₂ * v 2 ≤ 0
        have h3 : -u₀ * v 0 + -u₂ * v 2 = -a := by
          rw [h1, h2]
          linear_combination (-a) * hu
        rw [h3]
        linarith
    · rintro q ⟨⟨hq2, hq0⟩, hb⟩
      have hqn : ‖q‖ < δ / 2 := by rwa [mem_ball, dist_zero_right] at hb
      have hTv : T (T.symm q) = q := T.apply_symm_apply q
      have hvn : ‖T.symm q‖ < δ / 2 := by
        rw [← hTnorm, hTv]
        exact hqn
      have hrot := hTrot (T.symm q) hvn.le
      rw [hTv] at hrot
      have hq0' : q 0 = -u₀ * T.symm q 0 + -u₂ * T.symm q 2 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hrot
      have hq2' : q 2 = - -u₂ * T.symm q 0 + -u₀ * T.symm q 2 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hrot
      rw [hq2] at hq2'
      have hvF : T.symm q ∈ Φ '' F₁ ∩ ball 0 δ := by
        rw [hΦF]
        refine ⟨⟨-q 0, by linarith, ?_, ?_⟩, ?_⟩
        · linear_combination u₀ * hq0' - u₂ * hq2' - T.symm q 0 * hu
        · linear_combination u₂ * hq0' + u₀ * hq2' - T.symm q 2 * hu
        · rw [mem_ball, dist_zero_right]
          linarith
      exact ⟨⟨T.symm q, hvF.1, hTv⟩, hb⟩
  -- the part of the knot in the flat piece
  have hK₂s : ContDiff ℝ ∞ (K₂ 0) := K₂.contDiff 0
  have hK₂0 : K₂ 0 0 = 0 := by rw [hK₂a, h0, hΦ0]
  obtain ⟨w₁, hw₁, hw₁b⟩ : ∃ w₁ > 0, ∀ t, |t| < w₁ → ‖K₂ 0 t‖ < δ / 2 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖K₂ 0 t‖ < δ / 2 := by
      have hc : ContinuousAt (fun t => ‖K₂ 0 t‖) 0 := hK₂s.continuous.norm.continuousAt
      apply hc.eventually_lt continuousAt_const
      rw [hK₂0, norm_zero]
      positivity
    obtain ⟨w₁, hw₁, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨w₁, hw₁, fun t ht => h2 (by rwa [Real.dist_eq, sub_zero])⟩
  have hys : ContDiff ℝ ∞ fun t => K₂ 0 t 1 := contDiff_euclidean.1 hK₂s 1
  have hy0 : deriv (fun t => K₂ 0 t 1) 0 = s := by
    have h1 : HasDerivAt (fun t => K₂ 0 t 1)
        ((s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1) 0 :=
      (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hΦT
    rw [h1.deriv]
    simp
  obtain ⟨w₂, hw₂, hw₂b⟩ : ∃ w₂ > 0, ∀ t, |t| < w₂ → 0 < deriv (fun t => K₂ 0 t 1) t := by
    have hc : ContinuousAt (deriv fun t => K₂ 0 t 1) 0 :=
      (hys.continuous_deriv (by simp)).continuousAt
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv (fun t => K₂ 0 t 1) t := by
      apply continuousAt_const.eventually_lt hc
      rw [hy0]
      exact hs
    obtain ⟨w₂, hw₂, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨w₂, hw₂, fun t ht => h2 (by rwa [Real.dist_eq, sub_zero])⟩
  set w : ℝ := min (min w₁ w₂) 1 / 2 with hw
  have hm : 0 < min (min w₁ w₂) 1 := lt_min (lt_min hw₁ hw₂) one_pos
  have hwpos : 0 < w := by positivity
  have hww₁ : w < w₁ := by
    have := (min_le_left (min w₁ w₂) 1).trans (min_le_left w₁ w₂)
    rw [hw]
    linarith
  have hww₂ : w < w₂ := by
    have := (min_le_left (min w₁ w₂) 1).trans (min_le_right w₁ w₂)
    rw [hw]
    linarith
  have hwπ : w < Real.pi := by
    have := min_le_right (min w₁ w₂) 1
    have := Real.two_le_pi
    rw [hw]
    linarith
  have hflat₂ : ∀ t, |t| ≤ w → K₂ 0 t 0 = 0 ∧ K₂ 0 t 2 = 0 := by
    intro t ht
    have h1 : ‖K₂ 0 t‖ < δ / 2 := hw₁b t (lt_of_le_of_lt ht hww₁)
    apply hΦK (K₁ 0 t) (mem_iUnion.2 ⟨0, mem_range_self t⟩)
    rw [mem_ball, dist_zero_right]
    rw [hK₂a] at h1
    linarith
  obtain ⟨k, c, hc, hiso₃, hkc, hseg, hmono, -, hya, hyb, hout, hleft⟩ :=
    exists_isotopic_segment_of_flat K₂ hwpos hwπ hK₂0 hΦx hflat₂
      fun t ht => hw₂b t (lt_of_le_of_lt ht hww₂)
  -- the homothety
  set g : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    Homeomorph.smulOfNeZero c hc.ne' with hg
  have hga : ∀ v, g v = c • v := fun v => rfl
  have hg1 : ContDiff ℝ ∞ g := contDiff_const_smul c
  have hg2 : ContDiff ℝ ∞ g.symm := by
    rw [hg, Homeomorph.smulOfNeZero_symm_apply]
    exact contDiff_const_smul c⁻¹
  have hcar : k.carrier = g '' K₂.carrier := Link.carrier_eq_image_of_forall hkc
  have hR : 1 < c * (δ / 2) := by
    have h1 : ‖K₂ 0 w‖ < δ / 2 := hw₁b w (by rwa [abs_of_pos hwpos])
    have h2 : ‖k 0 w‖ = c * ‖K₂ 0 w‖ := by rw [hkc, norm_smul, Real.norm_of_nonneg hc.le]
    have h3 : 1 < ‖k 0 w‖ := by
      have h4 := StandardCap.norm_sq_eq (k 0 w)
      have h5 := norm_nonneg (k 0 w)
      nlinarith [sq_nonneg (k 0 w 0), sq_nonneg (k 0 w 2)]
    rw [h2] at h3
    nlinarith
  -- the composite motion
  set Ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    ((f₁.trans Φ.toHomeomorph).trans T.toHomeomorph).trans g with hΨ
  have hΨ1 : ContDiff ℝ ∞ Ψ := by
    change ContDiff ℝ ∞ fun v => g (T (Φ (f₁ v)))
    exact hg1.comp ((contMDiff_iff_contDiff.1 T.contMDiff).comp
      ((contMDiff_iff_contDiff.1 Φ.contMDiff).comp hf₁))
  have hΨ2 : ContDiff ℝ ∞ Ψ.symm := by
    change ContDiff ℝ ∞ fun v => f₁.symm (Φ.symm (T.symm (g.symm v)))
    exact hf₁'.comp ((contMDiff_iff_contDiff.1 Φ.symm.contMDiff).comp
      ((contMDiff_iff_contDiff.1 T.symm.contMDiff).comp hg2))
  have hΨF : Ψ '' F = g '' (T '' (Φ '' F₁)) := by
    rw [hF₁, image_image, image_image, image_image]
    rfl
  have hΨK : k.carrier = Ψ '' K.carrier := by
    rw [hcar]
    conv_lhs => rw [hcarT]
    rw [Link.carrier_mapDiffeo, hcar₁, image_image, image_image, image_image]
    rfl
  refine ⟨k, Ψ, w, c * (δ / 2), hΨ1, hΨ2, hwpos, hwπ, hR,
    hiso₃.symm.trans (hiso₂.trans hiso₁), hΨK, hseg, hmono, hya, hyb, hout, hleft, ?_⟩
  rw [hΨF]
  apply Subset.antisymm
  · rintro _ ⟨⟨v, hv, rfl⟩, hb⟩
    have hvn : ‖v‖ < δ / 2 := by
      rw [mem_ball, dist_zero_right, hga, norm_smul, Real.norm_of_nonneg hc.le] at hb
      exact lt_of_mul_lt_mul_left hb hc.le
    have hv' : v ∈ T '' (Φ '' F₁) ∩ ball 0 (δ / 2) := ⟨hv, by rwa [mem_ball, dist_zero_right]⟩
    rw [hflat₃] at hv'
    refine ⟨⟨?_, ?_⟩, hb⟩
    · show c * v 2 = 0
      rw [hv'.1.1, mul_zero]
    · show c * v 0 ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos hc.le hv'.1.2
  · rintro q ⟨⟨hq2, hq0⟩, hb⟩
    have hqn : ‖q‖ < c * (δ / 2) := by rwa [mem_ball, dist_zero_right] at hb
    have hv' : c⁻¹ • q ∈ {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0 ∧ v 0 ≤ 0} ∩
        ball 0 (δ / 2) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show c⁻¹ * q 2 = 0
        rw [hq2, mul_zero]
      · show c⁻¹ * q 0 ≤ 0
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hc.le) hq0
      · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le),
          inv_mul_lt_iff₀ hc]
        exact hqn
    rw [← hflat₃] at hv'
    refine ⟨⟨c⁻¹ • q, hv'.1, ?_⟩, hb⟩
    rw [hga, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- **Cap position of a knot with a surface, with the motion.**  Let `K` be a knot of `ℝ³` and
`F` a set which near each point of `K` is a smooth surface with boundary curve `K`.  Then `K` is
isotopic to a knot `k` in standard cap position (`k` agrees with the round unknot
`t ↦ (cos t, sin t, 0)` for `|t| < π / 2 + ε` and lies in the open half-space `x < 0` for
`π / 2 < t < 3π / 2`), and a smooth transformation `φ` of `ℝ³` whose domain contains `F`
carries the image of `K` to the image of `k` and `F` to a set whose part in the open half-space
`x > -η` is the part of the flat unit disc of the plane `z = 0` in that half-space. -/
theorem exists_isotopic_flatCap_chart
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hedge : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (ε η : ℝ), φ ∈ contDiffGroupoid ∞ (𝓡 3) ∧ F ⊆ φ.source ∧ k.carrier = φ '' K.carrier ∧
      0 < ε ∧ 0 < η ∧ k.IsotopicB K ∧
      (∀ t, |t| < Real.pi / 2 + ε → k 0 t = unknot 0 t) ∧
      (∀ t, Real.pi / 2 < t → t < 3 * Real.pi / 2 → (k 0 t) 0 < 0) ∧
      φ '' F ∩ {q | -η < q 0} = {q | q 2 = 0 ∧ ‖q‖ ≤ 1 ∧ -η < q 0} := by
  obtain ⟨k₀, f, w, R, hf, hf', hw, hwπ, hR, hiso₀, hcar₀, hseg, hmono, hya, hyb, hout, hleft,
    hflat⟩ := exists_isotopic_segment_flat_homeomorph hedge
  obtain ⟨k₁, ε, hε, hεlt, hiso₁, hcar₁, htan, hout₁, hleft₁⟩ :=
    StandardCap.exists_isotopic_tanSegment_carrier k₀ (a := -w) (b := w) (by linarith)
      (by linarith) hseg hmono hya hyb hout hleft
  obtain ⟨k₂, hiso₂, hk₂⟩ := StandardCap.exists_isotopic_capMap k₁ hleft₁
  have hsrc : f '' F ⊆ StandardCap.capChart.source :=
    StandardCap.subset_capChart_source_of_flat hR hflat
  have hcar₂ : k₂.carrier = StandardCap.capChart '' k₁.carrier :=
    Link.carrier_eq_image_of_forall hk₂
  set φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    f.toOpenPartialHomeomorph.trans StandardCap.capChart with hφ
  have hφF : φ '' F = StandardCap.capMap 1 '' (f '' F) := by
    rw [image_image]
    rfl
  refine ⟨k₂, φ, ε, (R - 1) / (R + 1),
    (contDiffGroupoid ∞ (𝓡 3)).trans (toOpenPartialHomeomorph_mem_contDiffGroupoid f hf hf')
      StandardCap.capChart_mem_contDiffGroupoid, fun x hx => ?_, ?_, hε,
    div_pos (by linarith) (by linarith), (hiso₁.trans hiso₂).symm.trans hiso₀,
    fun t ht => ?_, fun t h1 h2 => ?_, ?_⟩
  · rw [hφ, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ x, hsrc (mem_image_of_mem f hx)⟩
  · rw [hcar₂, hcar₁, hcar₀, image_image]
    rfl
  · rw [hk₂, htan t ht.le, StandardCap.capMap_one_tan (by linarith)]
    rfl
  · rw [hk₂]
    exact StandardCap.capMap_one_apply_zero_neg (hleft₁ t) (hout₁ t ⟨h1, h2⟩)
  · rw [hφF]
    exact StandardCap.image_capMap_one_inter_of_flat hR hflat

end Knot
