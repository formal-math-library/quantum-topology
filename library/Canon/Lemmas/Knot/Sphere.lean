/-
Lemmas on links in the 3-sphere that come from links in Euclidean 3-space.
-/
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.SphereRotation

/-!
# Links of `ℝ³` seen in the 3-sphere

Elementary facts on `Knot.Link.toSphere`: its components in coordinates, its image, its
compatibility with sublinks, relabellings and reversals of components, and its injectivity.  A
link of the form `L.toSphere` never passes through the pole `(0, 0, 0, 1)`; the great circle
`Knot.Link.poleCircle` does, so it is not of this form, but it is isotopic to the image
`Knot.unknot.toSphere` of the plane circle, which is the great circle `t ↦ (cos t, sin t, 0, 0)`.

The last section shows that the position of the pole does not matter: a rotation of a unit sphere
that is joined to the identity by a smooth path of linear isometries carries every link to an
isotopic link (`Knot.Link.exists_isometry_forall_isotopic_rotate`), and in the 3-sphere such a
rotation carries the pole `(0, 0, 0, 1)` to any given point
(`Knot.Link.exists_isometry_pole_forall_isotopic`).
-/

open scoped Manifold ContDiff
open Metric Module

namespace Knot

namespace Link

variable {n : ℕ}

/-- The components of `L.toSphere` in coordinates: the point `x = L i t` goes to
`(2x, ‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem coe_toSphere_apply (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * L i t 0 / (‖L i t‖ ^ 2 + 1), 2 * L i t 1 / (‖L i t‖ ^ 2 + 1),
        2 * L i t 2 / (‖L i t‖ ^ 2 + 1), (‖L i t‖ ^ 2 - 1) / (‖L i t‖ ^ 2 + 1)] :=
  stereoInv_apply (L i t)

/-- At a parameter where `L` passes through the unit sphere of `ℝ³`, the link `L.toSphere` passes
through the same point, seen on the equator `x₃ = 0` of the 3-sphere. -/
theorem coe_toSphere_apply_of_norm_eq_one (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i : Fin n} {t : ℝ} (h : ‖L i t‖ = 1) :
    (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) = !₂[L i t 0, L i t 1, L i t 2, 0] :=
  stereoInv_of_norm_eq_one h

/-- The image of `L.toSphere` is the image of `L` under the inverse stereographic projection. -/
theorem carrier_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toSphere.carrier = stereoInv '' L.carrier :=
  carrier_map L stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective

/-- A link of the 3-sphere that comes from `ℝ³` does not pass through the pole `(0, 0, 0, 1)`:
the last coordinate of its points is never `1`. -/
theorem apply_three_ne_one_of_mem_carrier_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ L.toSphere.carrier) :
    (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
  rw [carrier_toSphere] at hy
  obtain ⟨x, -, rfl⟩ := hy
  exact stereoInv_apply_three_ne_one x

/-- The sublinks of `L.toSphere` are the images of the sublinks of `L`. -/
theorem toSphere_sublink {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin m ↪ Fin n) : (L.sublink f).toSphere = L.toSphere.sublink f := rfl

/-- The components of `L.toSphere` are the images of the components of `L`. -/
theorem toSphere_component (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    (L.component i).toSphere = L.toSphere.component i := rfl

/-- Relabelling the components commutes with the passage to the 3-sphere. -/
theorem toSphere_reindex (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) : (L.reindex σ).toSphere = L.toSphere.reindex σ := rfl

/-- Reversing some components commutes with the passage to the 3-sphere. -/
theorem toSphere_reorient (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (ε : Fin n → Bool) :
    (L.reorient ε).toSphere = L.toSphere.reorient ε := rfl

/-- Reversing all components commutes with the passage to the 3-sphere. -/
theorem toSphere_reverse (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.toSphere = L.toSphere.reverse := rfl

/-- Distinct links of `ℝ³` give distinct links of the 3-sphere. -/
theorem toSphere_injective :
    Function.Injective (toSphere : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n → _) := by
  intro L L' h
  ext1 i t
  apply stereoInv_injective
  have h' := congrArg (fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n => K i t) h
  exact h'

/-- Isotopic links of `ℝ³` are isotopic in the 3-sphere. -/
theorem IsotopicB.toSphere {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L') :
    L.toSphere.IsotopicB L'.toSphere :=
  h.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective

/-! ### A great circle through the pole -/

/-- The great circle `t ↦ (0, 0, sin t, cos t)` of `ℝ⁴`, which passes through the pole
`(0, 0, 0, 1)` at `t = 0`. -/
noncomputable def poleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, Real.sin t, Real.cos t]

theorem contDiff_poleCurve : ContDiff ℝ ∞ poleCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos

theorem poleCurve_mem_sphere (t : ℝ) : poleCurve t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖poleCurve t‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_four]
    simp [poleCurve]
  nlinarith [norm_nonneg (poleCurve t)]

theorem periodic_poleCurve : Function.Periodic poleCurve (2 * Real.pi) := by
  intro t
  simp [poleCurve]

theorem hasDerivAt_poleCurve (t : ℝ) :
    HasDerivAt poleCurve (!₂[0, 0, Real.cos t, -Real.sin t] : EuclideanSpace ℝ (Fin 4)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact Real.hasDerivAt_sin t
  · exact Real.hasDerivAt_cos t

theorem deriv_poleCurve_ne_zero (t : ℝ) : deriv poleCurve t ≠ 0 := by
  rw [(hasDerivAt_poleCurve t).deriv]
  intro h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp at h2 h3
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem poleCurve_injective {s t : ℝ} (h : poleCurve s = poleCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp [poleCurve] at h2 h3
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq h3 h2

/-- The great circle `t ↦ (0, 0, sin t, cos t)` as a knot in the 3-sphere; it passes through the
pole `(0, 0, 0, 1)`. -/
noncomputable def poleCircle : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  ofSphereCurve (fun _ => poleCurve) (fun _ => contDiff_poleCurve) (fun _ => poleCurve_mem_sphere)
    (fun _ => periodic_poleCurve) (fun _ => deriv_poleCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, poleCurve_injective h⟩)

theorem coe_poleCircle_apply (i : Fin 1) (t : ℝ) :
    (poleCircle i t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.sin t, Real.cos t] := rfl

/-- The knot `poleCircle` of the 3-sphere is not the image of a knot of `ℝ³`: it passes through
the pole. -/
theorem toSphere_ne_poleCircle (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toSphere ≠ poleCircle := by
  intro h
  have h1 : (poleCircle 0 0 : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
    rw [← h]
    exact stereoInv_apply_three_ne_one (K 0 0)
  apply h1
  rw [coe_poleCircle_apply]
  simp

/-! ### The image of the plane circle -/

/-- The image in the 3-sphere of the plane circle `t ↦ (cos t, sin t, 0)` is the great circle
`t ↦ (cos t, sin t, 0, 0)`. -/
theorem coe_unknot_toSphere_apply (i : Fin 1) (t : ℝ) :
    (unknot.toSphere i t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] := by
  have h1 : ‖unknotCurve t‖ = 1 := by
    have h2 : ‖unknotCurve t‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_three]
      simp [unknotCurve]
    nlinarith [norm_nonneg (unknotCurve t)]
  have h3 : (stereoInv (unknotCurve t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[unknotCurve t 0, unknotCurve t 1, unknotCurve t 2, 0] := stereoInv_of_norm_eq_one h1
  rw [show unknot.toSphere i t = stereoInv (unknotCurve t) from rfl, h3]
  simp [unknotCurve]

/-- The family of great circles `t ↦ (sin a cos t, sin a sin t, cos a sin t, cos a cos t)` with
`a = π u / 2`, which joins the great circle through the pole (`u = 0`) to the great circle
`t ↦ (cos t, sin t, 0, 0)` (`u = 1`). -/
noncomputable def poleFamily (u t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.sin (Real.pi / 2 * u) * Real.cos t, Real.sin (Real.pi / 2 * u) * Real.sin t,
    Real.cos (Real.pi / 2 * u) * Real.sin t, Real.cos (Real.pi / 2 * u) * Real.cos t]

theorem contDiff_poleFamily : ContDiff ℝ ∞ fun p : ℝ × ℝ => poleFamily p.1 p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (Real.pi / 2 * p.1) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (Real.pi / 2 * p.1) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hs' : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  have hc' : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hs.mul hc'
  · exact hs.mul hs'
  · exact hc.mul hs'
  · exact hc.mul hc'

theorem poleFamily_mem_sphere (u t : ℝ) :
    poleFamily u t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖poleFamily u t‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_four]
    simp only [poleFamily, Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq (Real.pi / 2 * u)]
  nlinarith [norm_nonneg (poleFamily u t)]

theorem periodic_poleFamily (u : ℝ) : Function.Periodic (poleFamily u) (2 * Real.pi) := by
  intro t
  simp [poleFamily]

theorem hasDerivAt_poleFamily (u t : ℝ) :
    HasDerivAt (poleFamily u)
      (!₂[Real.sin (Real.pi / 2 * u) * -Real.sin t, Real.sin (Real.pi / 2 * u) * Real.cos t,
        Real.cos (Real.pi / 2 * u) * Real.cos t, Real.cos (Real.pi / 2 * u) * -Real.sin t] :
        EuclideanSpace ℝ (Fin 4)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos t).const_mul _
  · exact (Real.hasDerivAt_sin t).const_mul _
  · exact (Real.hasDerivAt_sin t).const_mul _
  · exact (Real.hasDerivAt_cos t).const_mul _

theorem deriv_poleFamily_ne_zero (u t : ℝ) : deriv (poleFamily u) t ≠ 0 := by
  rw [(hasDerivAt_poleFamily u t).deriv]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp only [Matrix.cons_val, PiLp.zero_apply] at h0 h1 h2 h3
  have hs : Real.sin (Real.pi / 2 * u) ^ 2 = 0 := by
    have e : Real.sin (Real.pi / 2 * u) ^ 2 = (Real.sin (Real.pi / 2 * u) * -Real.sin t) ^ 2 +
        (Real.sin (Real.pi / 2 * u) * Real.cos t) ^ 2 := by
      linear_combination (-Real.sin (Real.pi / 2 * u) ^ 2) * Real.sin_sq_add_cos_sq t
    rw [e, h0, h1]
    simp
  have hc : Real.cos (Real.pi / 2 * u) ^ 2 = 0 := by
    have e : Real.cos (Real.pi / 2 * u) ^ 2 = (Real.cos (Real.pi / 2 * u) * Real.cos t) ^ 2 +
        (Real.cos (Real.pi / 2 * u) * -Real.sin t) ^ 2 := by
      linear_combination (-Real.cos (Real.pi / 2 * u) ^ 2) * Real.sin_sq_add_cos_sq t
    rw [e, h2, h3]
    simp
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * u)]

theorem poleFamily_injective (u : ℝ) {s t : ℝ} (h : poleFamily u s = poleFamily u t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp only [poleFamily, Matrix.cons_val] at h0 h1 h2 h3
  by_cases hs : Real.sin (Real.pi / 2 * u) = 0
  · have hc : Real.cos (Real.pi / 2 * u) ≠ 0 := by
      intro hc
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * u)]
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hc h3) (mul_left_cancel₀ hc h2)
  · exact exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hs h0) (mul_left_cancel₀ hs h1)

/-- The great circle through the pole is isotopic, in the 3-sphere, to the image of the plane
circle of `ℝ³`: it is an unknot of the 3-sphere, although it is not the image of a knot
of `ℝ³`. -/
theorem poleCircle_isotopic_unknot_toSphere : poleCircle.IsotopicB unknot.toSphere := by
  refine isotopic_of_sphereCurveFamily poleCircle unknot.toSphere (fun u _ => poleFamily u)
    (fun _ => contDiff_poleFamily) (fun u _ _ t => poleFamily_mem_sphere u t)
    (fun u _ _ => periodic_poleFamily u) (fun u _ _ t => deriv_poleFamily_ne_zero u t)
    (fun u _ i j _ _ h => ⟨Subsingleton.elim i j, poleFamily_injective u h⟩) (fun i t => ?_)
    (fun i t => ?_)
  · rw [coe_poleCircle_apply]
    simp [poleFamily]
  · rw [coe_unknot_toSphere_apply]
    simp [poleFamily]

/-! ### Moving the pole -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- For two unit vectors `N` and `p` that are not antipodal there is a linear isometry `B` with
`B N = p` such that every link of the unit sphere is isotopic to its image under `B`. -/
theorem exists_isometry_forall_isotopic_rotate {N p : E} (hN : ‖N‖ = 1) (hp : ‖p‖ = 1)
    (hpN : p ≠ -N) :
    ∃ B : E ≃ₗᵢ[ℝ] E, B N = p ∧
      ∀ (m : ℕ) (K : Link (𝓡 n) (sphere (0 : E) 1) m), (K.rotate B).IsotopicB K := by
  obtain ⟨R, h0, h1, -, hR, -⟩ := InnerProductGeometry.exists_rotation_path hN hp hpN
  refine ⟨(R 1).symm, ?_, fun m K => ?_⟩
  · rw [← h1, LinearIsometryEquiv.symm_apply_apply]
  · have hF : IsSmoothFamily fun u : ℝ => K.rotate (R u).symm :=
      IsSmoothFamily.rotate (isSmoothFamily_const K) hR
    have h := isotopic_of_isSmoothFamily hF 1 0
    have h2 : K.rotate (R 0).symm = K := by
      rw [h0]
      exact rotate_refl K
    rw [h2] at h
    exact h

end General

/-- **The position of the pole does not matter.**  For every point `p` of the unit sphere of `ℝ⁴`
there is a linear isometry `B` of `ℝ⁴` that carries the pole `(0, 0, 0, 1)` to `p` and such that
every link of the 3-sphere is isotopic to its image under `B`. -/
theorem exists_isometry_pole_forall_isotopic (p : EuclideanSpace ℝ (Fin 4)) (hp : ‖p‖ = 1) :
    ∃ B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      B (EuclideanSpace.single 3 1) = p ∧
        ∀ (m : ℕ) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
          ∃ K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m,
            (∀ i t, (K' i t : EuclideanSpace ℝ (Fin 4)) = B (K i t)) ∧ K'.IsotopicB K := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hN : ‖(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  by_cases hpN : p = -EuclideanSpace.single 3 1
  · have hq : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
    have hqN : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠
        -EuclideanSpace.single 3 1 := by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      simp at h0
    have hpq : p ≠ -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) := by
      rw [hpN]
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      simp at h0
    obtain ⟨B₁, hB₁, h₁⟩ := exists_isometry_forall_isotopic_rotate (n := 3) hN hq hqN
    obtain ⟨B₂, hB₂, h₂⟩ := exists_isometry_forall_isotopic_rotate (n := 3) hq hp hpq
    refine ⟨B₁.trans B₂, ?_, fun m K => ⟨(K.rotate B₁).rotate B₂, fun i t => rfl, ?_⟩⟩
    · rw [LinearIsometryEquiv.trans_apply, hB₁, hB₂]
    · exact (h₂ m (K.rotate B₁)).trans (h₁ m K)
  · obtain ⟨B, hB, h⟩ := exists_isometry_forall_isotopic_rotate (n := 3) hN hp hpN
    exact ⟨B, hB, fun m K => ⟨K.rotate B, fun i t => rfl, h m K⟩⟩

end Link

end Knot
