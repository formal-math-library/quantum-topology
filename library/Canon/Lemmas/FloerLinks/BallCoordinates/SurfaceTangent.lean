/-
Tangent vectors of curves in parametrised surfaces of four-space.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.FloerLinks.Ball.SurfaceParam

/-!
# Tangent vectors of a parametrised surface

The velocity of a curve in a surface comes from the plane of a parametrisation; at the edge a
curve that starts there points into the half-plane, and one in the edge runs along it.  A pair of
forms on such a plane is a multiple of its determinant.

## Main results

* `FloerLinks.LinkedBall.IsSurfaceParam.exists_inverse`: a left inverse on the surface.
* `FloerLinks.LinkedBall.IsSurfaceParam.fderiv_inverse_of_curve`: velocities of curves.
* `FloerLinks.LinkedBall.wedge_map_plane`: forms on a plane.
* `FloerLinks.LinkedBall.mem_pairs_of_edge`: the side of a positive pair at the edge.
-/

open scoped ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane `ℝ²`. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- On the image of a plane the product of two forms is a multiple of the determinant. -/
theorem wedge_map_plane (ab : (G →L[ℝ] ℝ) × (G →L[ℝ] ℝ)) (T : E2 →L[ℝ] G) (a b : E2) :
    Knot.wedge ab (T a) (T b) = planeDet b a *
      Knot.wedge ab (T (EuclideanSpace.single 1 1)) (T (EuclideanSpace.single 0 1)) := by
  have h : ∀ x : E2,
      x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + x 1 • EuclideanSpace.single 1 1 :=
    fun x => PiLp.ext fun i => by fin_cases i <;> simp
  conv_lhs => rw [h a, h b]
  simp only [Knot.wedge, planeDet, map_add, map_smul, smul_eq_mul]
  ring

/-- An embedded plane carries two forms whose product is the determinant. -/
theorem exists_forms_map_plane [FiniteDimensional ℝ G] {T : E2 →L[ℝ] G} (hT : Injective T) :
    ∃ ab : (G →L[ℝ] ℝ) × (G →L[ℝ] ℝ), ∀ a b, Knot.wedge ab (T a) (T b) = planeDet b a := by
  obtain ⟨R, hR⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hT)
  refine ⟨((EuclideanSpace.proj (1 : Fin 2)).comp R.toContinuousLinearMap,
    (EuclideanSpace.proj (0 : Fin 2)).comp R.toContinuousLinearMap), fun a b => ?_⟩
  have hR' : ∀ x, R (T x) = x := fun x => LinearMap.congr_fun hR x
  simp [Knot.wedge, planeDet, hR']
  ring

/-- Along the edge, a vector that points into the half-plane gives the side of one that is known
to make a positive pair with a vector of the edge. -/
theorem planeDet_pos_of_edge {a b b' : E2} {s : ℝ} (hs : s = 1 ∨ s = -1) (ha : a 0 = 0)
    (hb : 0 ≤ b 0) (hb' : 0 ≤ s * b' 0) (hne : planeDet b' a ≠ 0)
    (h : 0 < planeDet (s • b) a) : 0 < planeDet b' a := by
  simp only [planeDet, ha, mul_zero, sub_zero, PiLp.smul_apply, smul_eq_mul] at *
  rcases hs with rfl | rfl
  · have ha1 : 0 < a 1 := by nlinarith
    exact lt_of_le_of_ne (by nlinarith) hne.symm
  · have ha1 : a 1 < 0 := by nlinarith
    exact lt_of_le_of_ne (by nlinarith) hne.symm

variable {F C : Set E4} {P : Set (E4 × E4 × E4)} {D : Set E2} {e : E2 → E4}

/-- Two images of vectors of the plane are a positive pair when their determinant is positive. -/
theorem IsSurfaceParam.mem_pairs_iff (h : IsSurfaceParam F C P D e) {q : E2} (hq : q ∈ D)
    (h0 : 0 ≤ q 0) (a b : E2) :
    (e q, fderiv ℝ e q a, fderiv ℝ e q b) ∈ P ↔ 0 < planeDet a b := by
  rw [h.mem_pairs q hq h0]
  refine ⟨?_, fun hab => ⟨a, b, hab, rfl, rfl⟩⟩
  rintro ⟨a', b', hab, ha, hb⟩
  rwa [h.injective q hq ha, h.injective q hq hb]

/-- A parametrisation has a smooth left inverse on the surface near each of its points. -/
theorem IsSurfaceParam.exists_inverse (h : IsSurfaceParam F C P D e) {q₀ : E2} (hq₀ : q₀ ∈ D)
    (h0 : 0 ≤ q₀ 0) :
    ∃ (W : Set E4) (ρ : E4 → E2), IsOpen W ∧ e q₀ ∈ W ∧ ContDiffOn ℝ ∞ ρ W ∧
      ρ (e q₀) = q₀ ∧ ∀ x ∈ F ∩ W, ρ x ∈ D ∧ 0 ≤ ρ x 0 ∧ e (ρ x) = x := by
  obtain ⟨W, ρ, D₁, hW, hρ, hD₁, hq₁, hD₁D, hρe⟩ :=
    exists_left_inverse_immersion h.isOpen hq₀ h.contDiffOn (h.injective q₀ hq₀)
  obtain ⟨U, hU, hUe⟩ := h.image D₁ hD₁D hD₁
  refine ⟨W ∩ U, ρ, hW.inter hU, ⟨(hρe q₀ hq₁).1, (hUe.le ⟨q₀, ⟨hq₁, h0⟩, rfl⟩).2⟩,
    hρ.mono inter_subset_left, (hρe q₀ hq₁).2, ?_⟩
  rintro x ⟨hxF, -, hxU⟩
  obtain ⟨q, ⟨hq, hq0⟩, rfl⟩ := hUe.ge ⟨hxF, hxU⟩
  rw [(hρe q hq).2]
  exact ⟨hD₁D hq, hq0, rfl⟩

section Curves

variable {W : Set E4} {ρ : E4 → E2} {γ : ℝ → E4} {w : E4} {A : Set ℝ} {t : ℝ}

/-- **Velocities of curves in a surface** come from the plane. -/
theorem IsSurfaceParam.fderiv_inverse_of_curve (h : IsSurfaceParam F C P D e) (hW : IsOpen W)
    (hρ : ContDiffOn ℝ ∞ ρ W) (hinv : ∀ x ∈ F ∩ W, ρ x ∈ D ∧ 0 ≤ ρ x 0 ∧ e (ρ x) = x)
    (hγ : HasDerivWithinAt γ w A t) (hA : UniqueDiffWithinAt ℝ A t) (hm : γ t ∈ F ∩ W)
    (hev : ∀ᶠ r in 𝓝[A] t, γ r ∈ F) :
    fderiv ℝ e (ρ (γ t)) (fderiv ℝ ρ (γ t) w) = w := by
  have hρd := ((hρ.contDiffAt (hW.mem_nhds hm.2)).differentiableAt (by simp)).hasFDerivAt
  have hed := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hinv _ hm).1)).differentiableAt
    (by simp)).hasFDerivAt
  refine hA.eq_deriv _ ((hed.comp _ hρd).comp_hasDerivWithinAt t hγ) ?_
  refine hγ.congr_of_eventuallyEq ?_ (hinv _ hm).2.2
  filter_upwards [hev, hγ.continuousWithinAt.preimage_mem_nhdsWithin (hW.mem_nhds hm.2)]
    with r hr hrW
  exact (hinv _ ⟨hr, hrW⟩).2.2

/-- A curve that leaves the edge points into the half-plane. -/
theorem inverse_curve_nonneg (hW : IsOpen W) (hρ : ContDiffOn ℝ ∞ ρ W)
    (hinv : ∀ x ∈ F ∩ W, ρ x ∈ D ∧ 0 ≤ ρ x 0 ∧ e (ρ x) = x)
    (hγ : HasDerivWithinAt γ w A t) (hm : γ t ∈ F ∩ W) (h0 : ρ (γ t) 0 = 0)
    (hev : ∀ᶠ r in 𝓝[A] t, γ r ∈ F) {y : ℝ} (hy : y ∈ posTangentConeAt A t) :
    0 ≤ y * fderiv ℝ ρ (γ t) w 0 := by
  have hρd := ((hρ.contDiffAt (hW.mem_nhds hm.2)).differentiableAt (by simp)).hasFDerivAt
  have hd := (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hρd.comp_hasDerivWithinAt t hγ)
  have hmin : IsLocalMinOn (fun r => ρ (γ r) 0) A t := by
    filter_upwards [hev, hγ.continuousWithinAt.preimage_mem_nhdsWithin (hW.mem_nhds hm.2)]
      with r hr hrW
    show ρ (γ t) 0 ≤ ρ (γ r) 0
    rw [h0]
    exact (hinv _ ⟨hr, hrW⟩).2.1
  have := hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hy
  simpa using this

/-- A curve in the edge runs along it. -/
theorem IsSurfaceParam.inverse_curve_eq_zero (h : IsSurfaceParam F C P D e) (hW : IsOpen W)
    (hρ : ContDiffOn ℝ ∞ ρ W) (hinv : ∀ x ∈ F ∩ W, ρ x ∈ D ∧ 0 ≤ ρ x 0 ∧ e (ρ x) = x)
    (hγ : HasDerivAt γ w t) (hm : γ t ∈ F ∩ W) (hev : ∀ᶠ r in 𝓝 t, γ r ∈ F ∩ C) :
    fderiv ℝ ρ (γ t) w 0 = 0 := by
  have hρd := ((hρ.contDiffAt (hW.mem_nhds hm.2)).differentiableAt (by simp)).hasFDerivAt
  have hd := (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (hρd.comp_hasDerivAt t hγ)
  refine (hd.congr_of_eventuallyEq ?_).unique (hasDerivAt_const t (0 : ℝ))
  filter_upwards [hev, hγ.continuousAt.preimage_mem_nhds (hW.mem_nhds hm.2)] with r hr hrW
  obtain ⟨hD, h0, he⟩ := hinv _ ⟨hr.1, hrW⟩
  exact ((h.mem_edge _ hD h0).1 (he.symm ▸ hr.2)).symm

end Curves

/-- **The side at the edge.**  Through an edge point take a curve along the edge with velocity `v`,
and two curves of the surface, one leaving it with velocity `u` and one on the side `σ` with
velocity `w`, independent of `v`.  If `(σ • u, v)` is positive then so is `(w, v)`. -/
theorem mem_pairs_of_edge
    (hpar : ∀ z ∈ F, ∃ (D : Set E2) (e : E2 → E4) (q : E2), q ∈ D ∧ 0 ≤ q 0 ∧ e q = z ∧
      IsSurfaceParam F C P D e)
    {z u v w : E4} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {γu γv γw : ℝ → E4} {A B : Set ℝ}
    {a b c : ℝ} (hu : HasDerivWithinAt γu u A a) (hA : UniqueDiffWithinAt ℝ A a)
    (hA' : (1 : ℝ) ∈ posTangentConeAt A a) (hu0 : γu a = z) (huF : ∀ᶠ r in 𝓝[A] a, γu r ∈ F)
    (hv : HasDerivAt γv v b) (hv0 : γv b = z) (hvC : ∀ᶠ r in 𝓝 b, γv r ∈ F ∩ C)
    (hw : HasDerivWithinAt γw w B c) (hB : UniqueDiffWithinAt ℝ B c)
    (hB' : σ ∈ posTangentConeAt B c) (hw0 : γw c = z) (hwF : ∀ᶠ r in 𝓝[B] c, γw r ∈ F)
    (hind : ∀ r : ℝ, w ≠ r • v) (hpos : (z, σ • u, v) ∈ P) : (z, w, v) ∈ P := by
  obtain ⟨hzF, hzC⟩ : z ∈ F ∩ C := hv0 ▸ hvC.self_of_nhds
  obtain ⟨D, e, q, hq, h0, he, h⟩ := hpar z hzF
  obtain ⟨W, ρ, hW, hWm, hρ, hρq, hinv⟩ := h.exists_inverse hq h0
  rw [he] at hWm hρq
  have hz : z ∈ F ∩ W := ⟨hzF, hWm⟩
  have hq0 : q 0 = 0 := (h.mem_edge q hq h0).1 (he.symm ▸ hzC)
  have eu := h.fderiv_inverse_of_curve hW hρ hinv hu hA (hu0.symm ▸ hz) huF
  have ev := h.fderiv_inverse_of_curve hW hρ hinv hv.hasDerivWithinAt uniqueDiffWithinAt_univ
    (hv0.symm ▸ hz) (by
      rw [nhdsWithin_univ]
      exact hvC.mono fun r hr => hr.1)
  have ew := h.fderiv_inverse_of_curve hW hρ hinv hw hB (hw0.symm ▸ hz) hwF
  have hb := inverse_curve_nonneg hW hρ hinv hu (hu0.symm ▸ hz)
    (by rw [hu0, hρq, hq0]) huF hA'
  have ha := h.inverse_curve_eq_zero hW hρ hinv hv (hv0.symm ▸ hz) hvC
  have hb' := inverse_curve_nonneg hW hρ hinv hw (hw0.symm ▸ hz)
    (by rw [hw0, hρq, hq0]) hwF hB'
  rw [hu0] at eu hb
  rw [hv0] at ev ha
  rw [hw0] at ew hb'
  rw [hρq] at eu ev ew
  rw [one_mul] at hb
  rw [← eu, ← ev, ← map_smul, ← he, h.mem_pairs_iff hq h0] at hpos
  rw [← ew, ← ev, ← he, h.mem_pairs_iff hq h0, he]
  rw [he] at hpos
  refine planeDet_pos_of_edge hσ ha hb hb' (fun hd => ?_) hpos
  set a' := fderiv ℝ ρ z v
  set b' := fderiv ℝ ρ z w
  simp only [planeDet, ha, mul_zero, sub_zero, PiLp.smul_apply, smul_eq_mul] at hd hpos
  have ha1 : a' 1 ≠ 0 := (mul_ne_zero_iff.1 hpos.ne').2
  have hb0 : b' 0 = 0 := (mul_eq_zero.1 hd).resolve_right ha1
  refine hind (b' 1 / a' 1) ?_
  rw [← ew, ← ev, ← map_smul]
  congr 1
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simp [hb0, ha]
  · simp [ha1]

end FloerLinks.LinkedBall

end
