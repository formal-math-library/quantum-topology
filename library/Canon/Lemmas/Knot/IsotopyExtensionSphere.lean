/-
Topological isotopy extension for smooth families of links on a sphere.
-/
import Canon.Lemmas.Knot.IsotopyExtension
import Canon.Lemmas.Topology.AlexanderTrick
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Canon.Knot.Ambient
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Isotopy extension on a sphere

A smooth isotopy of links on the unit sphere of a finite-dimensional real inner product space is
induced by an isotopy of the sphere through homeomorphisms.

The proof runs in the ambient space.  The velocity field of
`IsotopyExtension.exists_velocity_field` is replaced by its part orthogonal to the radial
retraction of the point, `v x - ⟪v x, ρ x⟫ • ρ x`; this field is still bounded and Lipschitz,
agrees with the velocity of the isotopy on the moving curves (which is tangent to the sphere), and
its flow maps the unit sphere to itself, because `‖x‖ ^ 2 - 1` satisfies a linear differential
inequality along the flow.

The result is then stated for the parametrized links of `Canon.Knot.Basic` in the unit sphere `S`
of a real inner product space of dimension `n + 1` (the case `n = 3` being the 3-sphere), for
`Knot.Link.IsotopicB` and for the ambient relations of `Canon.Knot.Ambient`.  The dimension of the
ambient space enters as Mathlib's hypothesis `Fact (finrank ℝ E = n + 1)`; for the unit sphere of
`EuclideanSpace ℝ (Fin 4)` it is provided by `open scoped EuclideanSpace`.

## Main results

* `IsotopyExtension.lipschitzWith_radial`: the radial retraction onto the unit ball is
  `2`-Lipschitz.
* `LipschitzFlow.norm_flow_eq_one`: the flow of an almost tangent field preserves the unit sphere.
* `IsotopyExtension.exists_homeomorph_family_sphere`: isotopy extension on the unit sphere.
* `Knot.Link.IsotopicB.exists_homeomorph_family_sphere`: a continuous family of homeomorphisms
  `φ u` of `S`, starting at the identity, with `φ 1 ∘ L = L'`.
* `Knot.Link.IsotopicB.exists_homeomorph_sphere`: a homeomorphism `φ` of `S` with `φ ∘ L = L'`.
* `Knot.Link.IsotopicB.coarseEquivalent_carrier_sphere`,
  `Knot.Link.IsotopicB.ambientIsotopic_carrier_sphere`: the images of isotopic links in `S` are
  coarsely equivalent and ambient isotopic.
-/

section Flow

/-! ### The flow of a tangent field on the sphere -/

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace IsotopyExtension

open AlexanderTrick

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction of a normed space onto its closed unit ball is Lipschitz with
constant `2`. -/
theorem lipschitzWith_radial : LipschitzWith 2 (radial : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hmx : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmy : 0 < max 1 ‖y‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set a := (max 1 ‖x‖)⁻¹ with ha
  set b := (max 1 ‖y‖)⁻¹ with hb
  have ha0 : 0 ≤ a := (inv_pos.2 hmx).le
  have hb0 : 0 ≤ b := (inv_pos.2 hmy).le
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have hby : b * ‖y‖ ≤ 1 := by
    rw [hb, inv_mul_le_iff₀ hmy, mul_one]
    exact le_max_right _ _
  have hmax : |max 1 ‖y‖ - max 1 ‖x‖| ≤ ‖x - y‖ :=
    calc |max 1 ‖y‖ - max 1 ‖x‖| = |max ‖y‖ 1 - max ‖x‖ 1| := by
          rw [max_comm 1 ‖y‖, max_comm 1 ‖x‖]
      _ ≤ |‖y‖ - ‖x‖| := abs_max_sub_max_le_abs _ _ _
      _ ≤ ‖y - x‖ := abs_norm_sub_norm_le _ _
      _ = ‖x - y‖ := norm_sub_rev _ _
  have hab : |a - b| ≤ a * b * ‖x - y‖ := by
    have h1 : a - b = (max 1 ‖y‖ - max 1 ‖x‖) * (a * b) := by
      rw [ha, hb]
      field_simp
    rw [h1, abs_mul, abs_of_nonneg (mul_nonneg ha0 hb0), mul_comm]
    exact mul_le_mul_of_nonneg_left hmax (mul_nonneg ha0 hb0)
  have key : radial x - radial y = a • (x - y) + (a - b) • y := by
    simp only [radial, smul_sub, sub_smul, ← ha, ← hb]
    abel
  have h2 : |a - b| * ‖y‖ ≤ ‖x - y‖ :=
    calc |a - b| * ‖y‖ ≤ a * b * ‖x - y‖ * ‖y‖ :=
          mul_le_mul_of_nonneg_right hab (norm_nonneg _)
      _ = a * (b * ‖y‖) * ‖x - y‖ := by ring
      _ ≤ 1 * 1 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ha1 hby (mul_nonneg hb0 (norm_nonneg _)) zero_le_one) (norm_nonneg _)
      _ = ‖x - y‖ := by ring
  calc ‖radial x - radial y‖ = ‖a • (x - y) + (a - b) • y‖ := by rw [key]
    _ ≤ ‖a • (x - y)‖ + ‖(a - b) • y‖ := norm_add_le _ _
    _ = a * ‖x - y‖ + |a - b| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_eq_abs]
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ :=
        add_le_add (mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)) h2
    _ = (2 : ℝ≥0) * ‖x - y‖ := by
        push_cast
        ring

end Radial

section TangentPart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The part of the vector `v x` that is orthogonal to the radial retraction `ρ x` of the point
`x`: `v x - ⟪v x, ρ x⟫ • ρ x`.  At points outside the open unit ball it is the component of `v x`
tangent to the sphere through `x`. -/
noncomputable def tangentPart (v : E → E) (x : E) : E := v x - ⟪v x, radial x⟫ • radial x

/-- At a point of the unit sphere where `v` is already tangent to the sphere, the tangent part of
`v` is `v`. -/
theorem tangentPart_of_inner_eq_zero {v : E → E} {x : E} (hx : ‖x‖ = 1) (h : ⟪v x, x⟫ = 0) :
    tangentPart v x = v x := by
  rw [tangentPart, radial_of_norm_le hx.le, h, zero_smul, sub_zero]

/-- The tangent part of a field bounded by `C` is bounded by `2 C`. -/
theorem norm_tangentPart_le {v : E → E} {C : ℝ} (hbd : ∀ x, ‖v x‖ ≤ C) (x : E) :
    ‖tangentPart v x‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbd x)
  have h1 : ‖⟪v x, radial x⟫ • radial x‖ ≤ C :=
    calc ‖⟪v x, radial x⟫ • radial x‖ = |⟪v x, radial x⟫| * ‖radial x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v x‖ * ‖radial x‖ * ‖radial x‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ C * 1 * 1 :=
          mul_le_mul (mul_le_mul (hbd x) (norm_radial_le x) (norm_nonneg _) hC)
            (norm_radial_le x) (norm_nonneg _) (mul_nonneg hC zero_le_one)
      _ = C := by ring
  calc ‖tangentPart v x‖ ≤ ‖v x‖ + ‖⟪v x, radial x⟫ • radial x‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (hbd x) h1
    _ = 2 * C := by ring

/-- The tangent part of a bounded Lipschitz field is Lipschitz. -/
theorem lipschitzWith_tangentPart {v : E → E} {K C : ℝ≥0} (hlip : LipschitzWith K v)
    (hbd : ∀ x, ‖v x‖ ≤ C) : LipschitzWith (2 * K + 4 * C) (tangentPart v) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hv : ‖v x - v y‖ ≤ K * ‖x - y‖ := by
    have := hlip.dist_le_mul x y
    rwa [dist_eq_norm, dist_eq_norm] at this
  have hr : ‖radial x - radial y‖ ≤ 2 * ‖x - y‖ := by
    have := (lipschitzWith_radial (E := E)).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    exact_mod_cast this
  have hrx := norm_radial_le x
  have hry := norm_radial_le y
  have hd : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hK : (0 : ℝ) ≤ K := K.2
  have hC : (0 : ℝ) ≤ C := C.2
  have key : tangentPart v x - tangentPart v y = (v x - v y)
      - (⟪v x - v y, radial x⟫ • radial x + ⟪v y, radial x - radial y⟫ • radial x
        + ⟪v y, radial y⟫ • (radial x - radial y)) := by
    simp only [tangentPart, inner_sub_left, inner_sub_right, sub_smul, smul_sub]
    abel
  have h1 : ‖⟪v x - v y, radial x⟫ • radial x‖ ≤ K * ‖x - y‖ :=
    calc ‖⟪v x - v y, radial x⟫ • radial x‖ = |⟪v x - v y, radial x⟫| * ‖radial x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v x - v y‖ * ‖radial x‖ * ‖radial x‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ K * ‖x - y‖ * 1 * 1 :=
          mul_le_mul (mul_le_mul hv hrx (norm_nonneg _) (mul_nonneg hK hd)) hrx (norm_nonneg _)
            (mul_nonneg (mul_nonneg hK hd) zero_le_one)
      _ = K * ‖x - y‖ := by ring
  have h2 : ‖⟪v y, radial x - radial y⟫ • radial x‖ ≤ 2 * C * ‖x - y‖ :=
    calc ‖⟪v y, radial x - radial y⟫ • radial x‖
        = |⟪v y, radial x - radial y⟫| * ‖radial x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v y‖ * ‖radial x - radial y‖ * ‖radial x‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ C * (2 * ‖x - y‖) * 1 :=
          mul_le_mul (mul_le_mul (hbd y) hr (norm_nonneg _) hC) hrx (norm_nonneg _)
            (mul_nonneg hC (mul_nonneg zero_le_two hd))
      _ = 2 * C * ‖x - y‖ := by ring
  have h3 : ‖⟪v y, radial y⟫ • (radial x - radial y)‖ ≤ 2 * C * ‖x - y‖ :=
    calc ‖⟪v y, radial y⟫ • (radial x - radial y)‖
        = |⟪v y, radial y⟫| * ‖radial x - radial y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v y‖ * ‖radial y‖ * ‖radial x - radial y‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ C * 1 * (2 * ‖x - y‖) :=
          mul_le_mul (mul_le_mul (hbd y) hry (norm_nonneg _) hC) hr (norm_nonneg _)
            (mul_nonneg hC zero_le_one)
      _ = 2 * C * ‖x - y‖ := by ring
  calc ‖tangentPart v x - tangentPart v y‖
      ≤ ‖v x - v y‖ + ‖⟪v x - v y, radial x⟫ • radial x
          + ⟪v y, radial x - radial y⟫ • radial x
          + ⟪v y, radial y⟫ • (radial x - radial y)‖ := by
        rw [key]
        exact norm_sub_le _ _
    _ ≤ ‖v x - v y‖ + (‖⟪v x - v y, radial x⟫ • radial x‖
          + ‖⟪v y, radial x - radial y⟫ • radial x‖
          + ‖⟪v y, radial y⟫ • (radial x - radial y)‖) :=
        add_le_add_right (norm_add₃_le) _
    _ ≤ K * ‖x - y‖ + (K * ‖x - y‖ + 2 * C * ‖x - y‖ + 2 * C * ‖x - y‖) :=
        add_le_add hv (add_le_add (add_le_add h1 h2) h3)
    _ = ((2 * K + 4 * C : ℝ≥0) : ℝ) * ‖x - y‖ := by
        push_cast
        ring

/-- The tangent part of a field bounded by `C` is almost orthogonal to the position vector: the
inner product is controlled by the distance of `‖x‖ ^ 2` to `1`. -/
theorem abs_inner_tangentPart_le {v : E → E} {C : ℝ} (hbd : ∀ x, ‖v x‖ ≤ C) (x : E) :
    |⟪tangentPart v x, x⟫| ≤ C * |‖x‖ ^ 2 - 1| := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbd x)
  rcases le_total ‖x‖ 1 with hx | hx
  · have h1 : ⟪tangentPart v x, x⟫ = ⟪v x, x⟫ * (1 - ‖x‖ ^ 2) := by
      rw [tangentPart, radial_of_norm_le hx, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      ring
    rw [h1, abs_mul, abs_sub_comm 1]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |⟪v x, x⟫| ≤ ‖v x‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ C * 1 := mul_le_mul (hbd x) hx (norm_nonneg _) hC
      _ = C := mul_one C
  · have hx0 : ‖x‖ ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
    have h1 : ⟪tangentPart v x, x⟫ = 0 := by
      have hr : radial x = ‖x‖⁻¹ • x := by
        unfold radial
        rw [max_eq_right hx]
      rw [tangentPart, hr, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
      ring
    rw [h1, abs_zero]
    exact mul_nonneg hC (abs_nonneg _)

end TangentPart

/-- A real function whose derivative is bounded by a multiple of the function itself, and that
vanishes at one point, vanishes everywhere. -/
theorem eq_zero_of_abs_deriv_le {f f' : ℝ → ℝ} {K : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |f' t| ≤ K * |f t|) {s : ℝ} (hs : f s = 0) (t : ℝ) : f t = 0 := by
  have fwd : ∀ g g' : ℝ → ℝ, (∀ t, HasDerivAt g (g' t) t) → (∀ t, |g' t| ≤ K * |g t|) →
      ∀ a b : ℝ, a ≤ b → g a = 0 → g b = 0 := by
    intro g g' hg hgb a b hab ha
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).hasDerivWithinAt) ha
      (fun x _ => by simpa [Real.norm_eq_abs] using hgb x) b ⟨hab, le_rfl⟩
  rcases le_total s t with h | h
  · exact fwd f f' hf hb s t h hs
  · have h1 : ∀ τ, HasDerivAt (fun τ => f (-τ)) (-f' (-τ)) τ := fun τ => by
      have := (hf (-τ)).scomp τ (hasDerivAt_neg τ)
      simpa [Function.comp_def] using this
    have h2 := fwd (fun τ => f (-τ)) (fun τ => -f' (-τ)) h1
      (fun τ => by simpa using hb (-τ)) (-s) (-t) (neg_le_neg h) (by simpa using hs)
    simpa using h2

end IsotopyExtension

namespace LipschitzFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {v : ℝ → E → E} {K C : ℝ≥0}

/-- If a bounded, uniformly Lipschitz, time-continuous vector field is almost orthogonal to the
position vector, in the sense that `|⟪v t x, x⟫| ≤ D * |‖x‖ ^ 2 - 1|`, then its flow maps the unit
sphere to itself. -/
theorem norm_flow_eq_one (hlip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hbd : ∀ t x, ‖v t x‖ ≤ C) {D : ℝ}
    (htan : ∀ t x, |⟪v t x, x⟫| ≤ D * |‖x‖ ^ 2 - 1|) (s t : ℝ) {x : E} (hx : ‖x‖ = 1) :
    ‖flow hlip hcont hbd s t x‖ = 1 := by
  have hsol := isSol_flow hlip hcont hbd s x
  set γ : ℝ → E := fun τ => flow hlip hcont hbd s τ x with hγ
  have hder : ∀ τ, HasDerivAt (fun τ => ‖γ τ‖ ^ 2 - 1) (2 * ⟪γ τ, v τ (γ τ)⟫) τ := fun τ =>
    ((hsol τ).norm_sq).sub_const 1
  have hb : ∀ τ, |2 * ⟪γ τ, v τ (γ τ)⟫| ≤ 2 * D * |‖γ τ‖ ^ 2 - 1| := by
    intro τ
    rw [abs_mul, abs_two, real_inner_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (htan τ (γ τ)) zero_le_two
  have h0 : ‖γ s‖ ^ 2 - 1 = 0 := by
    simp only [hγ]
    rw [flow_self, hx]
    norm_num
  have h1 := IsotopyExtension.eq_zero_of_abs_deriv_le hder hb h0 t
  have h2 : ‖γ t‖ ^ 2 = 1 := by linarith
  have h3 : ‖γ t‖ = 1 := by
    have h4 : (‖γ t‖ - 1) * (‖γ t‖ + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · have := norm_nonneg (γ t)
      linarith
  exact h3

end LipschitzFlow

namespace IsotopyExtension

open IsotopyTrack

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Finite ι]

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- The velocity in the deformation parameter of a family of curves on the unit sphere is tangent
to the sphere. -/
theorem inner_velU_eq_zero {F : ℝ → ι → ℝ → E}
    (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2) (hS : ∀ u i t, ‖F u i t‖ = 1)
    (u : ℝ) (i : ι) (t : ℝ) : ⟪velU F u i t, F u i t⟫ = 0 := by
  have h1 := (hasDerivAt_velU hF u i t).norm_sq
  have h2 : (fun u' => ‖F u' i t‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext u'
    rw [hS]
    norm_num
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const u (1 : ℝ))
  rw [real_inner_comm]
  linarith

/-- **Isotopy extension on a sphere, topological form.** Let `F u i t` be a family of closed
curves on the unit sphere of a finite-dimensional real inner product space, twice continuously
differentiable in `(u, t)` as a map to the ambient space, of period `P` in `t`, such that for each
`u ∈ [0, 1]` the curves `F u i` are immersed, have no self-intersections and are pairwise
disjoint.  Then there are homeomorphisms `h u` of the sphere, depending continuously on `u`
together with their inverses, with `h 0` the identity and `h u (F 0 i t) = F u i t` for all
`u ∈ [0, 1]`. -/
theorem exists_homeomorph_family_sphere {P : ℝ} (hP : 0 < P)
    {F : ℝ → ι → ℝ → sphere (0 : E) 1}
    (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => (F p.1 i p.2 : E))
    (hper : ∀ u i t, F u i (t + P) = F u i t)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t → i = j ∧ ∃ k : ℤ, s - t = k * P)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, velT (fun u i t => (F u i t : E)) u i t ≠ 0) :
    ∃ h : ℝ → sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1,
      Continuous (fun q : ℝ × sphere (0 : E) 1 => h q.1 q.2) ∧
      Continuous (fun q : ℝ × sphere (0 : E) 1 => (h q.1).symm q.2) ∧ (∀ x, h 0 x = x) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, h u (F 0 i t) = F u i t := by
  set G : ℝ → ι → ℝ → E := fun u i t => (F u i t : E) with hG
  have hS : ∀ u i t, ‖G u i t‖ = 1 := fun u i t => mem_sphere_zero_iff_norm.1 (F u i t).2
  have hF' : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => G p.1 i p.2 := hF
  obtain ⟨v, K, C, hlip, hcont, hbd, hv⟩ := exists_velocity_field (F := G) hP hF'
    (fun u i t => congrArg Subtype.val (hper u i t))
    (fun u hu i j s t h => hinj u hu i j s t (Subtype.ext h)) himm
  let w : ℝ → E → E := fun u => tangentPart (v u)
  have hwlip : ∀ u, LipschitzWith (2 * K + 4 * C) (w u) := fun u =>
    lipschitzWith_tangentPart (hlip u) (hbd u)
  have hwbd : ∀ u x, ‖w u x‖ ≤ ((2 * C : ℝ≥0) : ℝ) := fun u x => by
    have := norm_tangentPart_le (hbd u) x
    push_cast
    exact this
  have hwcont : ∀ x, Continuous fun u => w u x := by
    intro x
    have h1 : Continuous fun u => v u x := hcont.comp (Continuous.prodMk_left x)
    exact h1.sub ((h1.inner continuous_const).smul continuous_const)
  have hwtan : ∀ u x, |⟪w u x, x⟫| ≤ C * |‖x‖ ^ 2 - 1| := fun u x =>
    abs_inner_tangentPart_le (hbd u) x
  have hwv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, w u (G u i t) = velU G u i t := by
    intro u hu i t
    have h1 : ⟪v u (G u i t), G u i t⟫ = 0 := by
      rw [hv u hu i t]
      exact inner_velU_eq_zero hF' hS u i t
    have h2 : w u (G u i t) = tangentPart (v u) (G u i t) := rfl
    rw [h2, tangentPart_of_inner_eq_zero (hS u i t) h1, hv u hu i t]
  have hinv : ∀ (s t : ℝ) (x : sphere (0 : E) 1),
      LipschitzFlow.flow hwlip hwcont hwbd s t x ∈ sphere (0 : E) 1 := fun s t x =>
    mem_sphere_zero_iff_norm.2 (LipschitzFlow.norm_flow_eq_one hwlip hwcont hwbd hwtan s t
      (mem_sphere_zero_iff_norm.1 x.2))
  let h : ℝ → sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 := fun u =>
    { toFun := fun x => ⟨LipschitzFlow.flow hwlip hwcont hwbd 0 u x, hinv 0 u x⟩
      invFun := fun x => ⟨LipschitzFlow.flow hwlip hwcont hwbd u 0 x, hinv u 0 x⟩
      left_inv := fun x => Subtype.ext (by
        show LipschitzFlow.flow hwlip hwcont hwbd u 0
          (LipschitzFlow.flow hwlip hwcont hwbd 0 u x) = x
        rw [LipschitzFlow.flow_flow, LipschitzFlow.flow_self])
      right_inv := fun x => Subtype.ext (by
        show LipschitzFlow.flow hwlip hwcont hwbd 0 u
          (LipschitzFlow.flow hwlip hwcont hwbd u 0 x) = x
        rw [LipschitzFlow.flow_flow, LipschitzFlow.flow_self])
      continuous_toFun :=
        ((LipschitzFlow.lipschitzWith_flow hwlip hwcont hwbd 0 u).continuous.comp
          continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((LipschitzFlow.lipschitzWith_flow hwlip hwcont hwbd u 0).continuous.comp
          continuous_subtype_val).subtype_mk _ }
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · exact ((LipschitzFlow.continuous_flow hwlip hwcont hwbd 0).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact ((LipschitzFlow.continuous_flow_symm hwlip hwcont hwbd 0).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · intro x
    exact Subtype.ext (LipschitzFlow.flow_self hwlip hwcont hwbd 0 x)
  · intro u hu i t
    apply Subtype.ext
    have key := LipschitzFlow.eq_flow_of_Icc hwlip hwcont hwbd (γ := fun u' => G u' i t)
      (a := 0) (b := 1)
      (fun u' _ => (hasDerivAt_velU hF' u' i t).continuousAt.continuousWithinAt)
      (fun u' hu' => by
        have h1 := hasDerivAt_velU hF' u' i t
        rw [← hwv u' ⟨hu'.1, hu'.2.le⟩ i t] at h1
        exact h1.hasDerivWithinAt) hu
    exact key.symm

end IsotopyExtension

end Flow

section Links

/-! ### Isotopic links in a sphere -/

open scoped Manifold ContDiff
open Set Metric Module

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {m : ℕ}

/-- **Isotopy extension on a sphere.** If two links in the unit sphere of a real inner product
space of dimension `n + 1` are isotopic, there is a family `φ u` of homeomorphisms of the sphere,
continuous in `u` jointly with the point and with continuous inverses, such that `φ 0` is the
identity and `φ 1` carries the first link to the second, parameter by parameter. -/
theorem IsotopicB.exists_homeomorph_family_sphere {L L' : Link (𝓡 n) (sphere (0 : E) 1) m}
    (h : L.IsotopicB L') :
    ∃ φ : ℝ → sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1,
      Continuous (fun q : ℝ × sphere (0 : E) 1 => φ q.1 q.2) ∧
      Continuous (fun q : ℝ × sphere (0 : E) 1 => (φ q.1).symm q.2) ∧ (∀ x, φ 0 x = x) ∧
      ∀ i t, φ 1 (L i t) = L' i t := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hF2 : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => (F p.1 i p.2 : E) := fun i =>
    (IsSmoothFamily.contDiff_coe_sphere hF i).of_le (WithTop.coe_le_coe.2 le_top)
  have hper : ∀ u i t, F u i (t + 2 * Real.pi) = F u i t := fun u i t => (F u).periodic i t
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun u _ i j s t hst => (F u).injective hst
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      IsotopyTrack.velT (fun u i t => (F u i t : E)) u i t ≠ 0 := by
    intro u _ i t
    have h1 := IsotopyTrack.hasDerivAt_velT (F := fun u i t => (F u i t : E)) hF2 u i t
    have h2 : deriv (fun t => (F u i t : E)) t =
        IsotopyTrack.velT (fun u i t => (F u i t : E)) u i t := h1.deriv
    rw [← h2]
    exact Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      (((F u).contMDiff i).mdifferentiableAt (by simp)) ((F u).mfderiv_ne_zero i t)
  obtain ⟨φ, hφ1, hφ2, hφ0, hφ⟩ := IsotopyExtension.exists_homeomorph_family_sphere
    (F := fun u i t => F u i t) Real.two_pi_pos hF2 hper hinj himm
  exact ⟨φ, hφ1, hφ2, hφ0, fun i t => hφ 1 (right_mem_Icc.2 zero_le_one) i t⟩

/-- If two links in a sphere are isotopic, some homeomorphism of the sphere carries the first to
the second, parameter by parameter. -/
theorem IsotopicB.exists_homeomorph_sphere {L L' : Link (𝓡 n) (sphere (0 : E) 1) m}
    (h : L.IsotopicB L') :
    ∃ φ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1, ∀ i t, φ (L i t) = L' i t := by
  obtain ⟨φ, -, -, -, hφ⟩ := h.exists_homeomorph_family_sphere
  exact ⟨φ 1, hφ⟩

/-- The images of isotopic links in a sphere are coarsely equivalent: some homeomorphism of the
sphere maps one onto the other. -/
theorem IsotopicB.coarseEquivalent_carrier_sphere {L L' : Link (𝓡 n) (sphere (0 : E) 1) m}
    (h : L.IsotopicB L') : CoarseEquivalent L.carrier L'.carrier := by
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_sphere
  exact ⟨φ, image_carrier_eq_of_forall hφ⟩

/-- The images of isotopic links in a sphere are ambient isotopic: the isotopy of the links
extends to an isotopy of the sphere through homeomorphisms. -/
theorem IsotopicB.ambientIsotopic_carrier_sphere {L L' : Link (𝓡 n) (sphere (0 : E) 1) m}
    (h : L.IsotopicB L') : AmbientIsotopic L.carrier L'.carrier := by
  obtain ⟨φ, hφ1, -, hφ0, hφ⟩ := h.exists_homeomorph_family_sphere
  refine ⟨fun u => φ u, ?_, ?_, ?_⟩
  · exact hφ1.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · ext x
    exact congrArg Subtype.val (hφ0 x)
  · exact image_carrier_eq_of_forall hφ

end Link

end Knot

end Links
