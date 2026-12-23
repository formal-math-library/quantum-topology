/-
Neighbourhoods of tori in the product of the plane and a surface.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Banded
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TubeTime
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameSign
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree

/-!
# Neighbourhoods of tori in a neck around a surface

A band in a surface is the neighbourhood of a circle.  Its product with an annulus is a
neighbourhood of a torus.  It has two coordinates along the torus, the height in the band and a
time.

## Main definitions

* `FurtherProofs.PropertyP.tubePoint e l a`: the coordinates of the neighbourhood.
* `FurtherProofs.PropertyP.SurfaceNeck.Tube`: these coordinates with the frame and square roots.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_tube`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)

/-! ### Angles in a band -/

section Angle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {e : ℝ × ℝ → S} {f : S → ℂ} {n : ℤ}

/-- A map to the circle has an angle in a band. -/
theorem exists_bandAngle (he : IsAnnularBand (𝓡 2) e) (hf : Continuous f) (hf1 : ∀ s, ‖f s‖ = 1)
    (hn : HasDegree f (fun t => e (t, 0)) n) : ∃ θ : ℝ × ℝ → ℝ, Continuous θ ∧
      (∀ q, f (e q) = Complex.exp (2 * Real.pi * θ q * Complex.I)) ∧
      ∀ t (m : ℤ) h, θ (t + m, h) = θ (t, h) + n * m := by
  let F : C(ℝ × ℝ, Circle) := ⟨fun q => ⟨f (e q), mem_sphere_zero_iff_norm.2 (hf1 _)⟩,
    (hf.comp he.contMDiff.continuous).subtype_mk _⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (F 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 a ha
  have hLf : ∀ q, f (e q) = Complex.exp (2 * Real.pi * ((2 * Real.pi)⁻¹ * L q : ℝ) * Complex.I) :=
    fun q => by
      have h : ((Circle.exp (L q) : Circle) : ℂ) = f (e q) :=
        congrArg ((↑) : Circle → ℂ) (congrFun hL q)
      rw [← h, Circle.coe_exp]
      push_cast
      field_simp
  have hLc : Continuous fun q => (2 * Real.pi)⁻¹ * L q := by fun_prop
  obtain ⟨k, hk⟩ := exists_int_eq_add (α := fun q : ℝ × ℝ => (2 * Real.pi)⁻¹ * L (q.1 + 1, q.2))
    (by fun_prop) hLc fun q => by rw [← hLf, ← hLf, he.periodic]
  obtain rfl : k = n := HasDegree.unique ⟨fun t => (2 * Real.pi)⁻¹ * L (t, 0), by fun_prop,
    fun t => hk (t, 0), fun t => hLf (t, 0)⟩ hn
  refine ⟨_, hLc, hLf, fun t m h => ?_⟩
  have h1 : Periodic (fun t => (2 * Real.pi)⁻¹ * L (t, h) - k * t) 1 := fun t => by
    have := hk (t, h)
    simp only at this ⊢
    linarith
  have h2 := h1.int_mul m t
  simp only [mul_one] at h2
  linarith

end Angle

/-! ### The coordinates -/

section Coordinates

variable {S : Type*} (e : ℝ × ℝ → S) (l : ℤˣ) (a : ℤ)

/-- The logarithm of the radius at a given time. -/
def logRadius (t : ℝ) : ℝ := Real.log (1 + tubeTime t / 8) / 2

/-- Coordinates near a torus in the product of the plane and a surface with the band `e`. -/
def tubePoint (p : (Fin 2 → ℝ) × ℂ) : ℂ × S :=
  (Complex.exp ⟨logRadius p.2.im, 2 * Real.pi * ((l : ℤ) * p.1 0 + a * p.1 1)⟩, e (p.1 1, p.2.re))

theorem one_add_tubeTime_pos (t : ℝ) : 0 < 1 + tubeTime t / 8 := by
  linarith [(abs_lt.1 (abs_tubeTime_lt t)).1]

theorem hasDerivAt_logRadius (t : ℝ) :
    HasDerivAt logRadius (deriv tubeTime t / 8 / (1 + tubeTime t / 8) / 2) t :=
  (((((contDiff_tubeTime.differentiable (by simp) t).hasDerivAt.div_const 8).const_add 1).log
    (one_add_tubeTime_pos t).ne').div_const 2)

theorem contDiff_logRadius : ContDiff ℝ ∞ logRadius :=
  ((contDiff_const.add (contDiff_tubeTime.div_const 8)).log fun t =>
    (one_add_tubeTime_pos t).ne').div_const 2

variable {e l a}

theorem planeTime_tubePoint (p : (Fin 2 → ℝ) × ℂ) :
    planeTime (tubePoint e l a p).1 = tubeTime p.2.im := by
  rw [planeTime, tubePoint, Complex.norm_exp, ← Real.exp_nat_mul, logRadius, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, Real.exp_log (one_add_tubeTime_pos _)]
  ring

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  (he : IsAnnularBand (𝓡 2) e)
include he

/-- The coordinates of the torus are defined up to integers. -/
theorem tubePoint_eq_iff {p p' : (Fin 2 → ℝ) × ℂ} : tubePoint e l a p = tubePoint e l a p' ↔
    p.2 = p'.2 ∧ ∀ i, ∃ m : ℤ, p.1 i = p'.1 i + m := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨h1, m, hm⟩ := he.injective_mod _ _ (congrArg Prod.snd h).symm
    have h2 : p.2 = p'.2 := Complex.ext h1.symm (strictMono_tubeTime.injective (by
      rw [← planeTime_tubePoint (e := e) (l := l) (a := a) p, h, planeTime_tubePoint]))
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst h)
    have h3 : 2 * Real.pi * ((l : ℤ) * p.1 0 + a * p.1 1) =
        2 * Real.pi * ((l : ℤ) * p'.1 0 + a * p'.1 1 + k) := by
      have := congrArg Complex.im hk
      simp at this
      linarith
    have h4 := mul_left_cancel₀ Real.two_pi_pos.ne' h3
    have hm' : p.1 1 = p'.1 1 + m := hm
    refine ⟨h2, Fin.forall_fin_two.2 ⟨?_, m, hm⟩⟩
    rw [hm'] at h4
    rcases Int.units_eq_one_or l with rfl | rfl
    · exact ⟨k - a * m, by push_cast at h4 ⊢; linarith⟩
    · exact ⟨a * m - k, by push_cast at h4 ⊢; linarith⟩
  · choose m hm using h'
    refine Prod.ext (Complex.exp_eq_exp_iff_exists_int.2 ⟨l * m 0 + a * m 1, ?_⟩) ?_
    · refine Complex.ext ?_ ?_
      · simp [h]
      · simp [hm]
        ring
    · rw [tubePoint, tubePoint, h, hm 1, he.apply_add_int]

theorem isLocalDiffeomorph_tubePoint : IsLocalDiffeomorph 𝓘(ℝ, (Fin 2 → ℝ) × ℂ)
    (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (tubePoint e l a) := fun p => by
  let A : (Fin 2 → ℝ) × ℂ → ℂ × ℝ × ℝ := fun p =>
    (⟨logRadius p.2.im, 2 * Real.pi * ((l : ℤ) * p.1 0 + a * p.1 1)⟩, p.1 1, p.2.re)
  have hA : IsLocalDiffeomorphAt 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) 𝓘(ℝ, ℂ × ℝ × ℝ) ∞ A p := by
    have h1 : ContDiff ℝ ∞ A := by
      refine (Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk (contDiff_logRadius.comp
        (Complex.imCLM.contDiff.comp contDiff_snd)) ?_)).prodMk (ContDiff.prodMk ?_
          (Complex.reCLM.contDiff.comp contDiff_snd))
      · fun_prop
      · fun_prop
    let T (i : Fin 2) : (Fin 2 → ℝ) × ℂ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℂ
    have h2 := (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp p
      (((hasDerivAt_logRadius p.2.im).comp_hasFDerivAt p (Complex.imCLM ∘L ContinuousLinearMap.snd ℝ
        (Fin 2 → ℝ) ℂ).hasFDerivAt).prodMk ((2 * Real.pi) • (((l : ℤ) : ℝ) • T 0 + (a : ℝ) • T 1)
          ).hasFDerivAt)).prodMk ((T 1).hasFDerivAt.prodMk (Complex.reCLM ∘L ContinuousLinearMap.snd
            ℝ (Fin 2 → ℝ) ℂ).hasFDerivAt)
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => h1.contDiffAt) h2 ?_
    have h3 : finrank ℝ ((Fin 2 → ℝ) × ℂ) = finrank ℝ (ℂ × ℝ × ℝ) := by simp
    refine (and_iff_left_of_imp (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3).1).2
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have h4 : v.1 1 = 0 := congrArg (fun w => w.2.1) hv
    have h5 : v.2.re = 0 := congrArg (fun w => w.2.2) hv
    have h6 : deriv tubeTime p.2.im / 8 / (1 + tubeTime p.2.im / 8) / 2 * v.2.im = 0 :=
      congrArg (fun w => w.1.re) hv
    have h7 : 2 * Real.pi * ((l : ℤ) * v.1 0 + a * v.1 1) = 0 := congrArg (fun w => w.1.im) hv
    have h8 : v.2.im = 0 := (mul_eq_zero.1 h6).resolve_left
      (by have := deriv_tubeTime_pos p.2.im; have := one_add_tubeTime_pos p.2.im; positivity)
    have h9 : v.1 0 = 0 := by
      rw [h4, mul_zero, add_zero] at h7
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left Real.two_pi_pos.ne')).resolve_left
        (Int.cast_ne_zero.2 l.ne_zero)
    exact Prod.ext (funext (Fin.forall_fin_two.2 ⟨h9, h4⟩)) (Complex.ext h5 h8)
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp (A p).1 :=
    isLocalDiffeomorphAt_of_analyticAt analyticAt_cexp (by simp)
  have h2 := h1.prodMap (he.isLocalDiffeomorph (A p).2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact hA.comp _ (ℂ × S) h2

end Coordinates

/-- The basis as a frame. -/
theorem isLocalFrameOn_torusBasis : IsLocalFrameOn (M := (Fin 2 → ℝ) × ℂ)
    (V := TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × ℂ)) 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) ((Fin 2 → ℝ) × ℂ) ∞
      (fun i _ => torusBasis i) univ := by
  refine ⟨fun {p} _ => Fintype.linearIndependent_iff.2 fun c hc i => ?_, fun {p} _ v _ => ?_,
    fun i => ?_⟩
  · have h := (sum_smul_torusBasis c).symm.trans hc
    have h1 := congrArg (fun w => w.1) h
    have h2 := congrArg (fun w => w.2) h
    fin_cases i
    exacts [congrArg Complex.re h2, congrArg Complex.im h2, congrFun h1 0, congrFun h1 1]
  · let w : (Fin 2 → ℝ) × ℂ := v
    refine Submodule.mem_span_range_iff_exists_fun ℝ |>.2 ⟨![w.2.re, w.2.im, w.1 0, w.1 1], ?_⟩
    refine (sum_smul_torusBasis _).trans (Prod.ext (funext fun i => ?_) rfl)
    fin_cases i <;> rfl
  · exact (contMDiff_vectorSpace_iff_contDiff (V := fun _ => torusBasis i).2
      contDiff_const).contMDiffOn

/-- Signs of square roots. -/
theorem exp_pi_mul_add_int (x : ℝ) (m : ℤ) :
    Complex.exp (Real.pi * (x + m) * Complex.I) =
      (-1) ^ m * Complex.exp (Real.pi * x * Complex.I) := by
  rw [show (Real.pi * (x + m) * Complex.I : ℂ) = m * (Real.pi * Complex.I) +
    Real.pi * x * Complex.I by ring, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

namespace SurfaceNeck

/-- Coordinates near a torus in a neck: two coordinates along the torus, the height in a band of the
surface and a time. -/
structure Tube (K : SurfaceNeck) where
  /-- The band. -/
  band : ℝ × ℝ → K
  isAnnularBand : IsAnnularBand (𝓡 2) band
  /-- The direction of the first coordinate. -/
  sign : ℤˣ
  /-- The number of turns of the annulus along the second coordinate. -/
  slope : ℤ
  /-- The basis of the coordinates in the frame of the neck. -/
  matrix : (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ
  contDiff_matrix (i j : Fin 4) : ContDiff ℝ ∞ fun p => matrix p i j
  det_matrix_pos (p : (Fin 2 → ℝ) × ℂ) : 0 < (matrix p).det
  mfderiv_tubePoint (p : (Fin 2 → ℝ) × ℂ) (i : Fin 4) :
    mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓘(ℝ, ℂ).prod (𝓡 2)) (tubePoint band sign slope) p
      (torusBasis i) = ∑ j, matrix p i j • stableFrame planeFrame K.normal K.tangent j
        (tubePoint band sign slope p)
  /-- The square roots on the covering. -/
  root : Fin 2 → (Fin 2 → ℝ) × ℂ → ℂ
  continuous_root (i : Fin 2) : Continuous (root i)
  root_sq (i : Fin 2) (p : (Fin 2 → ℝ) × ℂ) :
    root i p ^ 2 = K.label i (tubePoint band sign slope p)
  root_add_int (i : Fin 2) (s s' : Fin 2 → ℝ) (z : ℂ) (m : Fin 2 → ℤ) :
    (∀ i, s' i = s i + m i) → root i (s', z) = (-1) ^ m i * root i (s, z)

variable (K : SurfaceNeck) {e : ℝ × ℝ → K} (he : IsAnnularBand (𝓡 2) e) {a m : ℤ}
include he

/-- The sign is chosen such that the coordinates have the right orientation. -/
theorem exists_tubeMatrix (a : ℤ) :
    ∃ (l : ℤˣ) (N : (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i j, ContDiff ℝ ∞ fun p => N p i j) ∧ (∀ p, 0 < (N p).det) ∧
      ∀ p i, mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓘(ℝ, ℂ).prod (𝓡 2)) (tubePoint e l a) p (torusBasis i) =
        ∑ j, N p i j • stableFrame planeFrame K.normal K.tangent j (tubePoint e l a p) := by
  obtain ⟨N, hN, hN0, hN1⟩ := exists_frameMatrix (isLocalDiffeomorph_tubePoint (l := 1) (a := a) he)
    isLocalFrameOn_torusBasis K.isLocalFrameOn
  rcases forall_det_pos_or_neg hN hN0 with h | h
  · exact ⟨1, N, fun i j => (hN i j).contDiff, h, hN1⟩
  · let R : (Fin 2 → ℝ) × ℂ →L[ℝ] (Fin 2 → ℝ) × ℂ := (ContinuousLinearMap.pi
      ![-ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]).prodMap (.id ℝ ℂ)
    let d : Fin 4 → ℝ := ![1, 1, -1, 1]
    have hR (i) : R (torusBasis i) = d i • torusBasis i := by
      refine Prod.ext (funext fun j => ?_) ?_ <;> fin_cases i <;> try fin_cases j
      all_goals simp [R, d, torusBasis]
    have hRp : tubePoint e (-1) a = tubePoint e 1 a ∘ R := funext fun p => by
      simp [tubePoint, R]
    refine ⟨-1, fun p => .diagonal d * N (R p), fun i j => ?_, fun p => ?_, fun p i => ?_⟩
    · simp only [Matrix.diagonal_mul]
      exact contDiff_const.mul ((hN i j).contDiff.comp R.contDiff)
    · have h1 : ∏ i, d i = -1 := by simp [d, Fin.prod_univ_four]
      rw [Matrix.det_mul, Matrix.det_diagonal, h1, neg_one_mul]
      exact neg_pos.2 (h _)
    · rw [hRp]
      refine (mfderiv_comp_apply p ((isLocalDiffeomorph_tubePoint he
        (R p)).contMDiffAt.mdifferentiableAt (by simp)) R.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
          _).trans ?_
      rw [R.hasFDerivAt.hasMFDerivAt.mfderiv]
      refine (congrArg _ (hR i)).trans ((map_smul (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ)
        (𝓘(ℝ, ℂ).prod (𝓡 2)) (tubePoint e 1 a) (R p)) _ _).trans ?_)
      refine (congrArg (d i • ·) (hN1 (R p) i)).trans (Finset.smul_sum.trans ?_)
      exact Finset.sum_congr rfl fun j _ => (smul_smul _ _ _).trans (congrArg (fun r : ℝ => r •
        stableFrame planeFrame K.normal K.tangent j (tubePoint e 1 a (R p)))
          (Matrix.diagonal_mul d (N (R p)) i j).symm)

/-- The square roots, if the second map of the neck has an odd degree on the torus. -/
theorem exists_tubeRoot {l : ℤˣ} (ha : HasDegree K.left (fun t => e (t, 0)) (-a))
    (hm : Odd m) (hr : HasDegree K.right (fun t => e (t, 0)) m) :
    ∃ ρ : Fin 2 → (Fin 2 → ℝ) × ℂ → ℂ, (∀ i, Continuous (ρ i)) ∧
      (∀ i p, ρ i p ^ 2 = K.label i (tubePoint e l a p)) ∧
      ∀ i (s s' : Fin 2 → ℝ) z (m : Fin 2 → ℤ), (∀ i, s' i = s i + m i) →
        ρ i (s', z) = (-1) ^ m i * ρ i (s, z) := by
  obtain ⟨θ, hθ, hθ1, hθ2⟩ := exists_bandAngle he K.contMDiff_left.continuous K.norm_left ha
  obtain ⟨μ, hμ, hμ1, hμ2⟩ := exists_bandAngle he K.contMDiff_right.continuous K.norm_right hr
  let x : (Fin 2 → ℝ) × ℂ → ℝ := fun p => (l : ℤ) * p.1 0 + a * p.1 1 + θ (p.1 1, p.2.re)
  have hx : Continuous x := by fun_prop
  refine ⟨![fun p => Real.exp (logRadius p.2.im / 2) * Complex.exp (Real.pi * x p * Complex.I),
    fun p => Complex.exp (Real.pi * μ (p.1 1, p.2.re) * Complex.I)], Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨fun p => ?_, fun p => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun s s' z k h => ?_, fun s s' z k h => ?_⟩⟩
  · have := contDiff_logRadius.continuous
    simp only [Matrix.cons_val]
    fun_prop
  · simp only [Matrix.cons_val]
    fun_prop
  · show (Real.exp (logRadius p.2.im / 2) * Complex.exp (Real.pi * x p * Complex.I)) ^ 2 =
      K.left (e (p.1 1, p.2.re)) *
        Complex.exp ⟨logRadius p.2.im, 2 * Real.pi * ((l : ℤ) * p.1 0 + a * p.1 1)⟩
    rw [hθ1, Complex.mk_eq_add_mul_I, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_nat_mul]
    congr 1
    simp only [x]
    push_cast
    ring
  · show Complex.exp (Real.pi * μ (p.1 1, p.2.re) * Complex.I) ^ 2 = K.right (e (p.1 1, p.2.re))
    rw [hμ1, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · have h1 : x (s', z) = x (s, z) + (l * k 0 : ℤ) := by
      simp only [x, h, hθ2]
      push_cast
      ring
    have h2 : Odd (l : ℤ) := by
      rcases Int.units_eq_one_or l with rfl | rfl <;> decide
    show Real.exp (logRadius z.im / 2) * Complex.exp (Real.pi * x (s', z) * Complex.I) =
      (-1) ^ k 0 * (Real.exp (logRadius z.im / 2) * Complex.exp (Real.pi * x (s, z) * Complex.I))
    rw [h1, Complex.ofReal_add, Complex.ofReal_intCast, exp_pi_mul_add_int, zpow_mul,
      h2.neg_one_zpow]
    ring
  · show Complex.exp (Real.pi * μ (s' 1, z.re) * Complex.I) =
      (-1) ^ k 1 * Complex.exp (Real.pi * μ (s 1, z.re) * Complex.I)
    have h1 : μ (s' 1, z.re) = μ (s 1, z.re) + (m * k 1 : ℤ) := by
      rw [h, hμ2]
      push_cast
      rfl
    rw [h1, Complex.ofReal_add, Complex.ofReal_intCast, exp_pi_mul_add_int, zpow_mul,
      hm.neg_one_zpow]

/-- **Coordinates near a torus** in a neck. -/
theorem exists_tube (ha : HasDegree K.left (fun t => e (t, 0)) (-a)) (hm : Odd m)
    (hr : HasDegree K.right (fun t => e (t, 0)) m) : ∃ T : K.Tube, T.band = e ∧ T.slope = a := by
  obtain ⟨l, N, hN, hN0, hN1⟩ := K.exists_tubeMatrix he a
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := K.exists_tubeRoot he (l := l) ha hm hr
  exact ⟨⟨e, he, l, a, N, hN, hN0, hN1, ρ, hρ, hρ1, hρ2⟩, rfl, rfl⟩

omit he

namespace Tube

variable {K} (T : K.Tube)

/-- The point with given coordinates. -/
def point (p : (Fin 2 → ℝ) × ℂ) : ℂ × K := tubePoint T.band T.sign T.slope p

theorem planeTime_point (p : (Fin 2 → ℝ) × ℂ) : planeTime (T.point p).1 = tubeTime p.2.im :=
  planeTime_tubePoint p

theorem point_eq_iff {p p' : (Fin 2 → ℝ) × ℂ} : T.point p = T.point p' ↔
    p.2 = p'.2 ∧ ∀ i, ∃ m : ℤ, p.1 i = p'.1 i + m := tubePoint_eq_iff T.isAnnularBand

theorem point_mem (p : (Fin 2 → ℝ) × ℂ) : T.point p ∈ K.region := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_tubeTime_lt p.2.im)
  have h3 : ‖(T.point p).1‖ = Real.exp (logRadius p.2.im) := Complex.norm_exp _
  have h4 := Real.add_one_le_exp 2
  show Real.exp (-1) < _ ∧ _ < Real.exp 1
  rw [h3, Real.exp_lt_exp, Real.exp_lt_exp, logRadius, lt_div_iff₀ two_pos, div_lt_iff₀ two_pos,
    Real.lt_log_iff_exp_lt (one_add_tubeTime_pos _),
    Real.log_lt_iff_lt_exp (one_add_tubeTime_pos _), neg_one_mul, one_mul, Real.exp_neg]
  refine ⟨(inv_anti₀ (by norm_num) h4).trans_lt ?_, lt_of_lt_of_le ?_ h4⟩
  · norm_num
    linarith
  · linarith

theorem isLocalDiffeomorph_point : IsLocalDiffeomorph 𝓘(ℝ, (Fin 2 → ℝ) × ℂ)
    (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ T.point := isLocalDiffeomorph_tubePoint T.isAnnularBand

theorem mfderiv_point (p : (Fin 2 → ℝ) × ℂ) (i : Fin 4) :
    mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓘(ℝ, ℂ).prod (𝓡 2)) T.point p (torusBasis i) =
      ∑ j, T.matrix p i j • stableFrame planeFrame K.normal K.tangent j (T.point p) :=
  T.mfderiv_tubePoint p i

theorem periodic_matrix (i : Fin 2) : Periodic T.matrix (Pi.single i 1, 0) := fun p => by
  let v : (Fin 2 → ℝ) × ℂ := (Pi.single i 1, 0)
  have h1 (p) : T.point (p + v) = T.point p := by
    refine T.point_eq_iff.2 ⟨by simp [v], fun j => ⟨(Pi.single i 1 : Fin 2 → ℤ) j, ?_⟩⟩
    by_cases h : j = i
    · subst h
      simp [v]
    · simp [v, h]
  refine matrix_eq_of_sum_smul_eq (w := T.point p) K.isLocalFrameOn fun j => ?_
  refine Eq.trans (congrArg (fun w => ∑ l, T.matrix (p + v) j l • (stableFrame planeFrame K.normal
    K.tangent l w : ℂ × EuclideanSpace ℝ (Fin 2))) (h1 p).symm) ?_
  refine (T.mfderiv_point (p + v) j).symm.trans (Eq.trans ?_ (T.mfderiv_point p j))
  have h2 : HasMFDerivAt 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (· + v) p
      (ContinuousLinearMap.id ℝ ((Fin 2 → ℝ) × ℂ)) :=
    ((hasFDerivAt_id p).add_const v).hasMFDerivAt
  have h3 := mfderiv_comp_apply p ((T.isLocalDiffeomorph_point
    (p + v)).contMDiffAt.mdifferentiableAt (by simp)) h2.mdifferentiableAt (torusBasis j)
  rw [show T.point ∘ (· + v) = T.point from funext h1, h2.mfderiv] at h3
  exact h3.symm

end Tube

end SurfaceNeck

end FurtherProofs.PropertyP
