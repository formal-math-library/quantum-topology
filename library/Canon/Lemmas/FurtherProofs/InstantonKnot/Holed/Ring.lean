/-
The plane without the origin as a cylinder.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Surface

/-!
# The plane without the origin as a cylinder

The exponential function identifies the cylinder over the circle of length one with the plane
without the origin.  The circle may run in both directions.

## Main definition

* `FurtherProofs.InstantonKnot.ringPoint`: the identification.

## Main results

* `FurtherProofs.InstantonKnot.injective_ringPoint`,
  `FurtherProofs.InstantonKnot.exists_ringPoint_eq`,
  `FurtherProofs.InstantonKnot.isLocalDiffeomorph_ringPoint`.
* `FurtherProofs.InstantonKnot.mfderiv_ringPoint`: its derivative.
-/

open scoped Manifold ContDiff Topology
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The point of the plane with the logarithm `s - ε 2 π i y`. -/
def ringPoint (ε : ℝ) (p : ℝ × FlatTorus 1) : ℂ :=
  Complex.exp (p.1 - ε * (2 * Real.pi * FlatTorus.lift p.2 0) * Complex.I)

variable {ε : ℝ}

theorem norm_ringPoint (p : ℝ × FlatTorus 1) : ‖ringPoint ε p‖ = Real.exp p.1 := by
  rw [ringPoint, Complex.norm_exp]
  simp

theorem ringPoint_ne_zero (p : ℝ × FlatTorus 1) : ringPoint ε p ≠ 0 := Complex.exp_ne_zero _

private theorem exists_int (hε : ε * ε = 1) (n : ℤ) : ∃ k : ℤ, (k : ℝ) = ε * n := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · exact ⟨n, by simp⟩
  · exact ⟨-n, by simp⟩

theorem ringPoint_proj (hε : ε * ε = 1) (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    ringPoint ε (s, FlatTorus.proj y) =
      Complex.exp (s - ε * (2 * Real.pi * y 0) * Complex.I) := by
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 (FlatTorus.proj_lift (FlatTorus.proj y)) 0
  obtain ⟨k, hk⟩ := exists_int hε n
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  have h : FlatTorus.lift (FlatTorus.proj y) 0 = y 0 - n := by linarith
  have hk' : (k : ℂ) = ε * n := by exact_mod_cast hk
  simp only [h, hk']
  push_cast
  ring

theorem injective_ringPoint (hε : ε * ε = 1) : Function.Injective (ringPoint ε) := by
  rintro ⟨s, q⟩ ⟨s', q'⟩ h
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective q
  obtain ⟨y', rfl⟩ := FlatTorus.proj_surjective q'
  obtain rfl : s = s' := Real.exp_injective (by
    simpa only [norm_ringPoint] using congrArg norm h)
  rw [ringPoint_proj hε, ringPoint_proj hε] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  obtain ⟨k, hk⟩ := exists_int hε n
  refine Prod.ext rfl (FlatTorus.proj_eq_proj_iff.2 fun i => ⟨k, ?_⟩)
  obtain rfl := Subsingleton.elim i 0
  have h1 := congrArg Complex.im hn
  simp at h1
  have h2 : ε * (y' 0 - y 0) = n := by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    linear_combination h1
  rw [hk, ← h2, ← mul_assoc, hε, one_mul]

/-- Every point but the origin has a place on the cylinder. -/
theorem exists_ringPoint_eq (hε : ε * ε = 1) {w : ℂ} (hw : w ≠ 0) :
    ∃ q, ringPoint ε (Real.log ‖w‖, q) = w := by
  refine ⟨FlatTorus.proj (EuclideanSpace.single 0 (-(ε * (Complex.arg w / (2 * Real.pi))))), ?_⟩
  rw [ringPoint_proj hε]
  refine Eq.trans (congrArg Complex.exp ?_) (Complex.exp_log hw)
  have h : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h1 : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
  rw [Complex.log]
  simp only [PiLp.single_apply, if_true]
  push_cast at h ⊢
  field_simp
  linear_combination (Complex.arg w * Complex.I) * h1

theorem contMDiff_ringPoint (hε : ε * ε = 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (ringPoint ε) := by
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun q : FlatTorus 1 => ringPoint ε (0, q) := by
    rw [FlatTorus.contMDiff_iff_contDiff_comp_proj]
    have h2 : (fun q : FlatTorus 1 => ringPoint ε (0, q)) ∘ FlatTorus.proj = fun y =>
        Complex.exp ((-(ε * (2 * Real.pi * y 0)) : ℝ) • Complex.I) := funext fun y =>
      (ringPoint_proj hε 0 y).trans (congrArg Complex.exp (by simp))
    rw [h2]
    fun_prop
  have h3 : ringPoint ε = fun p => Real.exp p.1 • ringPoint ε (0, p.2) := funext fun p => by
    rw [ringPoint, ringPoint, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    simp [sub_eq_add_neg]
  rw [h3]
  exact (Real.contDiff_exp.contMDiff.comp contMDiff_fst).smul (h1.comp contMDiff_snd)

/-- The derivatives in the two directions of the cylinder. -/
theorem frameDeriv_ringPoint (hε : ε * ε = 1) (p : ℝ × FlatTorus 1) :
    frameDeriv (unitTorus 1).cylinder.frame 0 (ringPoint ε) p = ringPoint ε p ∧
      frameDeriv (unitTorus 1).cylinder.frame 1 (ringPoint ε) p =
        -(ε * (2 * Real.pi) * Complex.I) * ringPoint ε p := by
  obtain ⟨s, q⟩ := p
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective q
  have h := (contMDiff_ringPoint hε).mdifferentiableAt (x := (s, FlatTorus.proj y)) (by simp)
  constructor
  · refine (frameDeriv_cylinderFrame_zero h).trans ?_
    simp only [ringPoint_proj hε]
    simpa using ((hasDerivAt_id s).ofReal_comp.sub_const
      (ε * (2 * Real.pi * y 0) * Complex.I)).cexp.deriv
  · refine (frameDeriv_cylinderFrame_succ h 0).trans ?_
    refine (FlatTorus.frameDeriv_torusFrame_proj 0 (fun q => ringPoint ε (s, q)) y).trans ?_
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 1)).smulRight
      (-(ε * (2 * Real.pi) * Complex.I))
    have h1 : (fun q => ringPoint ε (s, q)) ∘ FlatTorus.proj = fun y => Complex.exp (s + L y) :=
      funext fun y => (ringPoint_proj hε s y).trans (congrArg Complex.exp (by
        simp only [L, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Complex.real_smul]
        ring))
    rw [h1, ((L.hasFDerivAt (x := y)).const_add (s : ℂ)).cexp.fderiv, ← congrFun h1 y]
    simp [L, mul_comm]

theorem mfderiv_ringPoint (hε : ε * ε = 1) (p : ℝ × FlatTorus 1)
    (v : ℝ × EuclideanSpace ℝ (Fin 1)) :
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) (ringPoint ε) p v : ℂ) =
      (⟨v.1, -(ε * (2 * Real.pi) * v.2 0)⟩ : ℂ) * ringPoint ε p := by
  have h : v = ∑ i, ![v.1, v.2 0] i • (unitTorus 1).cylinder.frame i p := by
    refine Eq.trans ?_ (sum_smul_cylinderFrame (e := FlatTorus.torusFrame) ![v.1, v.2 0] p).symm
    refine Prod.ext rfl ?_
    show v.2 = ∑ i : Fin 1, v.2 0 • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 1))
    ext i
    obtain rfl := Subsingleton.elim i 0
    simp
  obtain ⟨h0, h1⟩ := frameDeriv_ringPoint hε p
  refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) (ringPoint ε) p) h).trans ?_
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul]
  refine (congrArg₂ (fun a b : ℂ => v.1 • a + v.2 0 • b) h0 h1).trans ?_
  rw [Complex.mk_eq_add_mul_I, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- **The cylinder is the plane without the origin.** -/
theorem isLocalDiffeomorph_ringPoint (hε : ε * ε = 1) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (ringPoint ε) := fun p => by
  have h0 : ε * (2 * Real.pi) ≠ 0 := mul_ne_zero (fun h => by simp [h] at hε) Real.two_pi_pos.ne'
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun y => contMDiff_ringPoint hε y) ⟨fun v w h => ?_, fun z => ?_⟩
  · have h1 := Complex.ext_iff.1 (mul_right_cancel₀ (ringPoint_ne_zero p)
      ((mfderiv_ringPoint hε p v).symm.trans (h.trans (mfderiv_ringPoint hε p w))))
    refine Prod.ext h1.1 (PiLp.ext fun i => ?_)
    obtain rfl := Subsingleton.elim i 0
    exact mul_left_cancel₀ h0 (neg_injective h1.2)
  · have h1 (z : ℂ) : ∃ u, u * ringPoint ε p = z := ⟨_, div_mul_cancel₀ z (ringPoint_ne_zero p)⟩
    obtain ⟨u, hu⟩ := h1 z
    refine ⟨((u.re, EuclideanSpace.single 0 (-(u.im / (ε * (2 * Real.pi))))) :
      ℝ × EuclideanSpace ℝ (Fin 1)), (mfderiv_ringPoint hε p _).trans (Eq.trans ?_ hu)⟩
    refine congrArg (· * ringPoint ε p) (Complex.ext rfl ?_)
    simp [mul_div_cancel₀ _ h0]

/-- The same with another time. -/
theorem isLocalDiffeomorphAt_ringPoint_comp (hε : ε * ε = 1) {g : ℝ → ℝ} {t : ℝ}
    (hg : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ g s) (hd : deriv g t ≠ 0) (q : FlatTorus 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun p => ringPoint ε (g p.1, p.2))
      (t, q) := by
  have h1 := hg.self_of_nhds.differentiableAt (by simp)
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g t :=
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective hg h1.hasDerivAt.hasFDerivAt
      ⟨fun a b h => mul_right_cancel₀ hd h, fun b => ⟨b / deriv g t, div_mul_cancel₀ b hd⟩⟩
  exact (h2.prodMap ((Diffeomorph.refl (𝓡 1) (FlatTorus 1) ∞).isLocalDiffeomorph q)).comp _ _
    (isLocalDiffeomorph_ringPoint hε _)

theorem frameDeriv_ringPoint_comp (hε : ε * ε = 1) {g : ℝ → ℝ} {p : ℝ × FlatTorus 1}
    (hg : DifferentiableAt ℝ g p.1) (hw : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ)
      (fun p : ℝ × FlatTorus 1 => ringPoint ε (g p.1, p.2)) p) :
    frameDeriv (unitTorus 1).cylinder.frame 0 (fun p => ringPoint ε (g p.1, p.2)) p =
        deriv g p.1 * ringPoint ε (g p.1, p.2) ∧
      frameDeriv (unitTorus 1).cylinder.frame 1 (fun p => ringPoint ε (g p.1, p.2)) p =
        -(ε * (2 * Real.pi) * Complex.I) * ringPoint ε (g p.1, p.2) := by
  obtain ⟨h0, h1⟩ := frameDeriv_ringPoint hε (g p.1, p.2)
  have h := (contMDiff_ringPoint hε).mdifferentiableAt (x := (g p.1, p.2)) (by simp)
  constructor
  · refine (frameDeriv_cylinderFrame_zero hw).trans ?_
    exact (hg.hasDerivAt.ofReal_comp.sub_const
      (ε * (2 * Real.pi * FlatTorus.lift p.2 0) * Complex.I)).cexp.deriv.trans (mul_comm _ _)
  · exact (frameDeriv_cylinderFrame_succ hw 0).trans
      ((frameDeriv_cylinderFrame_succ h 0).symm.trans h1)

end FurtherProofs.InstantonKnot
