/-
Tubes along torus knots in the thickened annulus.
-/
import Canon.Lemmas.Homfly.Satellite.CableTube
import Canon.Lemmas.Homfly.Satellite.TorusSatellite

/-!
# The tube along a torus knot

The torus of radius `1/4` around the core circle carries the knot that winds `m` times along the
core and `n` times around it.  Its tube `Homfly.torusTube m n` sends the distance from the axis
to the distance from the core circle and the height to the angle around the core circle, so it
follows the framing by the torus.  For `n` prime to `m` it embeds the thickened annulus in
itself.

## Main definitions

* `Homfly.torusTube m n`: the tube.

## Main results

* `Homfly.torusTube_cyl`, `Homfly.isEmbeddingFamily_torusTube`.
* `Homfly.pushMap_torusTube`: satellites along the tube by closed braids.
-/

noncomputable section

namespace Homfly

open Set Function Annulus AnnulusLoop
open Braid.ClosedBraid (cyl cyl_eq_cyl cyl_add_int_mul_two_pi)
open scoped ContDiff

/-- The angle around the core circle of the image of the point at height `h` and angle `φ`. -/
def torusTubeAngle (m : ℕ) (n : ℤ) (h φ : ℝ) : ℝ :=
  n * φ + Real.arctan h / m

/-- The tube along the torus knot of type `(m, n)`, framed by the torus. -/
def torusTube (m : ℕ) (n : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cyl (3 / 2 + (7 / 2 - axisDist p) / 8 *
      Real.sin (torusTubeAngle m n (p 2) (Complex.arg (shadow p))),
    (7 / 2 - axisDist p) / 8 * Real.cos (torusTubeAngle m n (p 2) (Complex.arg (shadow p))))
    (m * Complex.arg (shadow p))

variable {m : ℕ} {n : ℤ}

/-- The tube in cylindrical coordinates. -/
theorem torusTube_cyl {ρ : ℝ} (hρ : 0 < ρ) (h φ : ℝ) :
    torusTube m n (cyl (ρ, h) φ) =
      cyl (3 / 2 + (7 / 2 - ρ) / 8 * Real.sin (torusTubeAngle m n h φ),
        (7 / 2 - ρ) / 8 * Real.cos (torusTubeAngle m n h φ)) (m * φ) := by
  obtain ⟨-, k, hk⟩ := cyl_eq_cyl (p := (axisDist (cyl (ρ, h) φ), cyl (ρ, h) φ 2))
    (p' := (ρ, h)) (θ := Complex.arg (shadow (cyl (ρ, h) φ))) (θ' := φ)
    (by rw [axisDist_cyl hρ.le]; exact hρ) hρ (cyl_axisDist_arg _)
  rw [torusTube, axisDist_cyl hρ.le, eq_add_of_sub_eq hk]
  have h2 : cyl (ρ, h) φ 2 = h := by simp [cyl]
  have e : torusTubeAngle m n h (k * (2 * Real.pi) + φ) =
      torusTubeAngle m n h φ + ((n * k : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [torusTubeAngle]; push_cast; ring
  rw [h2, e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
    show (m : ℝ) * (k * (2 * Real.pi) + φ) = m * φ + ((m * k : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, cyl_add_int_mul_two_pi]

/-- The tube is smooth off the axis. -/
theorem contDiffAt_torusTube {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < axisDist p) :
    ContDiffAt ℝ ∞ (torusTube m n) p := by
  have hs : ContDiff ℝ ∞ shadow := by
    rw [show shadow = fun q : EuclideanSpace ℝ (Fin 3) => (q 0 : ℂ) + (q 1 : ℂ) * Complex.I by
      funext q; apply Complex.ext <;> simp [shadow]]
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 contDiff_id 0)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 contDiff_id 1)).mul contDiff_const)
  have hw : shadow p ≠ 0 := by
    rw [← norm_pos_iff, norm_shadow, sq, sq]
    exact hp
  have harg : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Periodic g (2 * Real.pi) →
      ContDiffAt ℝ ∞ (fun q => g (Complex.arg (shadow q))) p := fun hg hgp =>
    (contDiffAt_periodic_arg hg hgp hw).comp p hs.contDiffAt
  have hd : ContDiffAt ℝ ∞ axisDist p := ContDiffAt.sqrt (by fun_prop)
    (by rw [← axisDist_mul_self]; positivity)
  have hlin : ∀ c : ℝ, ContDiff ℝ ∞ fun θ : ℝ => c * θ := fun c => contDiff_const.mul contDiff_id
  have hCn := harg (Real.contDiff_cos.comp (hlin n)) fun t => by
    simp only [comp_apply, mul_add, Real.cos_add_int_mul_two_pi]
  have hSn := harg (Real.contDiff_sin.comp (hlin n)) fun t => by
    simp only [comp_apply, mul_add, Real.sin_add_int_mul_two_pi]
  have hC := harg (Real.contDiff_cos.comp (hlin m)) fun t => by
    simp only [comp_apply, mul_add, Real.cos_add_nat_mul_two_pi]
  have hS := harg (Real.contDiff_sin.comp (hlin m)) fun t => by
    simp only [comp_apply, mul_add, Real.sin_add_nat_mul_two_pi]
  have hh : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => Real.arctan (q 2) / m) p :=
    ((Real.contDiff_arctan.comp ((contDiff_piLp 2).1 contDiff_id 2)).div_const _).contDiffAt
  have hsin := (Real.contDiff_sin.contDiffAt).comp p hh
  have hcos := (Real.contDiff_cos.contDiffAt).comp p hh
  have hf := ((contDiffAt_const (c := (7 / 2 : ℝ))).sub hd).div_const 8
  have hR := (contDiffAt_const (c := (3 / 2 : ℝ))).add
    (hf.mul ((hSn.mul hcos).add (hCn.mul hsin)))
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [torusTube, torusTubeAngle, cyl, Real.sin_add] using hR.mul hC
  · simpa [torusTube, torusTubeAngle, cyl, Real.sin_add] using hR.mul hS
  · simpa [torusTube, torusTubeAngle, cyl, Real.cos_add] using
      hf.mul ((hCn.mul hcos).sub (hSn.mul hsin))

/-- The Jacobian determinant of the tube is positive inside the thickened annulus. -/
theorem det_fderiv_torusTube_pos (hm : 0 < m) {ρ : ℝ} (h1 : 1 < ρ) (h2 : ρ < 2) (h θ : ℝ) :
    0 < (fderiv ℝ (torusTube m n) (cyl (ρ, h) θ)).det := by
  have hρ : 0 < ρ := by linarith
  set c := cyl (ρ, h) θ with hcdef
  set S := (7 / 2 - ρ) / 8 with hS
  set ψ := torusTubeAngle m n h θ with hψ
  set R := 3 / 2 + S * Real.sin ψ with hR
  set A := fderiv ℝ (torusTube m n) c
  have hG : HasFDerivAt (torusTube m n) A c :=
    ((contDiffAt_torusTube (by rw [hcdef, axisDist_cyl hρ.le]; exact hρ)
      ).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {γ' v : EuclideanSpace ℝ (Fin 3)}
      {Q : ℝ → EuclideanSpace ℝ (Fin 3)} {s₀ : ℝ}, HasDerivAt γ γ' s₀ → γ s₀ = c →
        HasDerivAt Q v s₀ → (∀ᶠ s in nhds s₀, torusTube m n (γ s) = Q s) → A γ' = v :=
    fun hγ hγ0 hQ he => ((hγ0.symm ▸ hG).comp_hasDerivAt _ hγ).unique
      (hQ.congr_of_eventuallyEq he)
  have hr : A !₂[Real.cos θ, Real.sin θ, 0] = (-1 / 8 : ℝ) • turnField ψ (m * θ) := by
    refine key (γ := fun s => cyl (s, h) θ) (s₀ := ρ) ?_ rfl
      (Q := fun s => cyl (3 / 2 + (7 / 2 - s) / 8 * Real.sin ψ, (7 / 2 - s) / 8 * Real.cos ψ)
        (m * θ)) ?_ ?_
    · refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl]
      exacts [by simpa using (hasDerivAt_id' ρ).mul_const (Real.cos θ),
        by simpa using (hasDerivAt_id' ρ).mul_const (Real.sin θ), hasDerivAt_const _ _]
    · have hl : HasDerivAt (fun s => (7 / 2 - s) / 8) (-1 / 8 : ℝ) ρ := by
        simpa using ((hasDerivAt_id' ρ).const_sub (7 / 2)).div_const 8
      refine hasDerivAt_of_coord fun i => ?_
      fin_cases i
      · simpa [cyl, turnField, mul_assoc] using
          ((hl.mul_const (Real.sin ψ)).const_add (3 / 2)).mul_const (Real.cos (m * θ))
      · simpa [cyl, turnField, mul_assoc] using
          ((hl.mul_const (Real.sin ψ)).const_add (3 / 2)).mul_const (Real.sin (m * θ))
      · simpa [cyl, turnField] using hl.mul_const (Real.cos ψ)
    · filter_upwards [lt_mem_nhds hρ] with s hs
      exact torusTube_cyl hs h θ
  have hθ : A !₂[-(ρ * Real.sin θ), ρ * Real.cos θ, 0] =
      (S * n) • turnField (ψ + Real.pi / 2) (m * θ) +
        (R * m) • !₂[-Real.sin (m * θ), Real.cos (m * θ), 0] := by
    refine key (γ := fun s => cyl (ρ, h) s) (s₀ := θ) ?_ rfl
      (Q := fun s => cyl (3 / 2 + S * Real.sin (torusTubeAngle m n h s),
        S * Real.cos (torusTubeAngle m n h s)) (m * s)) ?_
      (.of_forall fun s => torusTube_cyl hρ h s)
    · refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl]
      exacts [by simpa using (Real.hasDerivAt_cos θ).const_mul ρ,
        (Real.hasDerivAt_sin θ).const_mul _, hasDerivAt_const _ _]
    · have hk : HasDerivAt (fun s : ℝ => (m : ℝ) * s) m θ := by
        simpa using (hasDerivAt_id' θ).const_mul (m : ℝ)
      have hA : HasDerivAt (fun s => torusTubeAngle m n h s) n θ := by
        simpa [torusTubeAngle] using
          ((hasDerivAt_id' θ).const_mul (n : ℝ)).add_const (Real.arctan h / m)
      have hX := ((hA.sin).const_mul S).const_add (3 / 2)
      refine hasDerivAt_of_coord fun i => ?_
      fin_cases i
      · refine (hX.mul hk.cos).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
        · simp [turnField, Real.sin_add_pi_div_two, R, hψ]; ring
        · exact .of_forall fun s => by simp [cyl]
      · refine (hX.mul hk.sin).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
        · simp [turnField, Real.sin_add_pi_div_two, R, hψ]; ring
        · exact .of_forall fun s => by simp [cyl]
      · refine ((hA.cos).const_mul S).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
        · simp [turnField, Real.cos_add_pi_div_two, hψ]; ring
        · exact .of_forall fun s => by simp [cyl]
  have hz : A vertical = (S * ((1 / (1 + h ^ 2)) / m)) • turnField (ψ + Real.pi / 2) (m * θ) := by
    refine key (γ := fun s => cyl (ρ, s) θ) (s₀ := h) ?_ rfl
      (Q := fun s => cyl (3 / 2 + S * Real.sin (torusTubeAngle m n s θ),
        S * Real.cos (torusTubeAngle m n s θ)) (m * θ)) ?_
      (.of_forall fun s => torusTube_cyl hρ s θ)
    · refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl, vertical]
      exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id' _]
    · exact hasDerivAt_circle
        (((Real.hasDerivAt_arctan h).div_const (m : ℝ)).const_add ((n : ℝ) * θ))
  let bs := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[Real.cos θ, Real.sin θ, 0], !₂[-(ρ * Real.sin θ), ρ * Real.cos θ, 0], vertical]
  have he : bs.det e = ρ := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [bs, e, Module.Basis.toMatrix_apply, vertical]
    linear_combination ρ * Real.sin_sq_add_cos_sq θ
  have h3 : bs.det ((A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ e) =
      1 / 8 * (R * m) * (S * ((1 / (1 + h ^ 2)) / m)) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [bs, e, Module.Basis.toMatrix_apply, hr, hθ, hz, turnField, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two]
    generalize ((1 + h ^ 2)⁻¹ / (m : ℝ)) = d
    linear_combination (1 / 8 * (R * m) * (S * d)) *
        (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) * Real.sin_sq_add_cos_sq ((m : ℝ) * θ) +
      (1 / 8 * (R * m) * (S * d)) * Real.sin_sq_add_cos_sq ψ
  rw [Module.Basis.det_comp, he] at h3
  have hpos : 0 < 1 / 8 * (R * m) * (S * ((1 / (1 + h ^ 2)) / m)) := by
    have : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have : 0 < 1 + h ^ 2 := by positivity
    have : 0 < S := by simp only [S]; linarith
    have : 0 < R := by
      have hS' : S < 1 := by simp only [S]; linarith
      simp only [R]
      nlinarith [Real.neg_one_le_sin ψ]
    positivity
  rw [← h3] at hpos
  exact (pos_iff_pos_of_mul_pos hpos).2 hρ

/-- **The tube is an embedding of the thickened annulus in itself.** -/
theorem isEmbeddingFamily_torusTube (hm : 0 < m) (hmn : IsCoprime (m : ℤ) n) :
    IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => torusTube m n := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hrad : ∀ p ∈ thickening region, ∀ ψ : ℝ,
      1 < 3 / 2 + (7 / 2 - axisDist p) / 8 * Real.sin ψ ∧
        3 / 2 + (7 / 2 - axisDist p) / 8 * Real.sin ψ < 2 := fun p hp ψ => by
    obtain ⟨h1, h2⟩ := mem_thickening_region_axisDist.1 hp
    constructor <;> nlinarith [Real.neg_one_le_sin ψ, Real.sin_le_one ψ]
  refine ⟨fun _ p hp => ?_, fun _ p hp => ?_, fun i j p hp q hq e => ?_, fun _ p hp => ?_⟩
  · exact (contDiffAt_torusTube (by
      linarith [(mem_thickening_region_axisDist.1 hp).1])).contDiffWithinAt
  · obtain ⟨h1, h2⟩ := mem_thickening_region_axisDist.1 hp
    refine preservesAt_euclidean_of_det_pos ?_
    rw [← cyl_axisDist_arg p]
    exact det_fderiv_torusTube_pos hm h1 h2 _ _
  · refine ⟨Subsingleton.elim i j, ?_⟩
    simp only [torusTube] at e
    set φ := Complex.arg (shadow p)
    set φ' := Complex.arg (shadow q)
    obtain ⟨e1, l, hl⟩ := cyl_eq_cyl (zero_lt_one.trans (hrad p hp _).1)
      (zero_lt_one.trans (hrad q hq _).1) e
    rw [Prod.mk.injEq] at e1
    obtain ⟨e1, e2⟩ := e1
    set ψ := torusTubeAngle m n (p 2) φ with hψ
    set ψ' := torusTubeAngle m n (q 2) φ' with hψ'
    have hsq : ((7 / 2 - axisDist p) / 8) ^ 2 = ((7 / 2 - axisDist q) / 8) ^ 2 := by
      linear_combination ((7 / 2 - axisDist p) / 8 * Real.sin ψ +
          (7 / 2 - axisDist q) / 8 * Real.sin ψ') * e1 +
        ((7 / 2 - axisDist p) / 8 * Real.cos ψ + (7 / 2 - axisDist q) / 8 * Real.cos ψ') * e2 -
        ((7 / 2 - axisDist p) / 8) ^ 2 * Real.sin_sq_add_cos_sq ψ +
        ((7 / 2 - axisDist q) / 8) ^ 2 * Real.sin_sq_add_cos_sq ψ'
    have hp' := mem_thickening_region_axisDist.1 hp
    have hq' := mem_thickening_region_axisDist.1 hq
    have hd := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 hsq
    have hρ : axisDist p = axisDist q := by linarith
    have hne : (7 / 2 - axisDist q) / 8 ≠ 0 := by
      have : 0 < (7 / 2 - axisDist q) / 8 := by linarith
      exact this.ne'
    rw [hρ] at e1 e2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (mul_left_cancel₀ hne e2) (mul_left_cancel₀ hne (add_left_cancel e1)))
    have hat : |Real.arctan (p 2) - Real.arctan (q 2)| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [Real.arctan_lt_pi_div_two (p 2), Real.arctan_lt_pi_div_two (q 2),
        Real.neg_pi_div_two_lt_arctan (p 2), Real.neg_pi_div_two_lt_arctan (q 2), Real.pi_pos]
    have hD : Real.arctan (p 2) - Real.arctan (q 2) =
        ((k * m - n * l : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [hψ, hψ', torusTubeAngle] at hk
      field_simp at hk
      push_cast
      linear_combination hk - (n : ℝ) * hl
    rw [hD, abs_mul, abs_of_pos Real.two_pi_pos, ← Int.cast_abs] at hat
    have hD1 : ((|k * (m : ℤ) - n * l| : ℤ) : ℝ) < 1 :=
      lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    have hD0 : k * (m : ℤ) - n * l = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hD1)
    obtain ⟨d, rfl⟩ : (m : ℤ) ∣ l := hmn.dvd_of_dvd_mul_left ⟨k, by linarith⟩
    rw [hD0, Int.cast_zero, zero_mul, sub_eq_zero] at hD
    have hh : p 2 = q 2 := Real.arctan_injective hD
    have hφ : φ = φ' + (d : ℝ) * (2 * Real.pi) := by
      push_cast at hl
      refine mul_left_cancel₀ hm'.ne' ?_
      linear_combination hl
    rw [← cyl_axisDist_arg p, ← cyl_axisDist_arg q, show Complex.arg (shadow p) = φ from rfl,
      hφ, cyl_add_int_mul_two_pi, hρ, hh]
  · exact cyl_mem_thickening mem_interior_region_of (hrad p hp _).1 (hrad p hp _).2 _

variable {R : Type*} [CommRing R]

/-- **Satellites of torus knots by closed braids.** -/
theorem pushMap_torusTube (hm : 0 < m) (hmn : IsCoprime (m : ℤ) n) (x v : Rˣ) (z : R) {l N : ℕ}
    (hN : m * l = N + 1) (β : Braid.BraidGroup l) :
    ClosedSkein.pushMap (isEmbeddingFamily_torusTube hm hmn) x v z
        (fun _ => braidClosure x v z β) =
      (((x * v⁻¹) ^ (n * l) : Rˣ) : R) • braidClosure x v z
        (Braid.dualGarside (N + 1) ^ (n * l) *
          Braid.BraidGroup.shiftHom 0 (N := N + 1)
            (by rw [zero_add, ← hN]; exact Nat.le_mul_of_pos_left l hm) β) :=
  pushMap_torusTube_braidClosure hm _ (fun _ h φ h1 _ => torusTube_cyl (by linarith) h φ)
    x v z hmn hN β

end Homfly
