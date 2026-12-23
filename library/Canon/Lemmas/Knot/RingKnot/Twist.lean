/-
The twist of a frame along a closed curve and its change along a family.
-/
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.Knot.RingKnot.Tube
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The twist of a frame along a closed curve

A field along a closed curve of `ℝ³` that is nowhere tangent turns about the unit tangent `T` at
the rate `⟪ν', T × ν⟫`, `ν` being its unit normal part; the twist is the integral of this rate in
turns.  Along a family the twist changes by the area that the unit tangents sweep on the sphere,
as `∂ᵤ⟪∂ₛν, T × ν⟫ - ∂ₛ⟪∂ᵤν, T × ν⟫ = det (T, ∂ₛT, ∂ᵤT)`.

## Main definitions and results

* `Knot.frameTwist`: the twist.
* `Knot.hasDerivAt_frameTwist`: its derivative along a family.
* `Knot.frameTwist_eq_zero_of_factor`: it vanishes if tangent and field are functions of one
  periodic real function.
-/

open scoped ContDiff InnerProductSpace
open Set MeasureTheory

noncomputable section

namespace Knot

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit tangent of a curve. -/
def unitTangent (c : ℝ → E3) (s : ℝ) : E3 :=
  ‖deriv c s‖⁻¹ • deriv c s

/-- The unit normal part of a field along a curve. -/
def unitNormalField (c e : ℝ → E3) (s : ℝ) : E3 :=
  ‖normalPart (deriv c s) (e s)‖⁻¹ • normalPart (deriv c s) (e s)

/-- The rate at which a field turns about a unit tangent. -/
def turnRate (T ν : ℝ → E3) (s : ℝ) : ℝ :=
  ⟪deriv ν s, cross (T s) (ν s)⟫_ℝ

/-- The twist of a field along a closed curve, in turns. -/
def frameTwist (c e : ℝ → E3) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi, turnRate (unitTangent c) (unitNormalField c e) s

/-! ### Algebra of an orthonormal pair -/

/-- The cross product has derivatives by the product rule. -/
theorem hasDerivAt_cross {f g : ℝ → E3} {f' g' : E3} {x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun r => cross (f r) (g r)) (cross f' (g x) + cross (f x) g') x := by
  have hc : ∀ {h : ℝ → E3} {h' : E3}, HasDerivAt h h' x → ∀ i : Fin 3,
      HasDerivAt (fun r => h r i) (h' i) x := fun {h h'} hh i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt x hh
  have hP : ∀ i : Fin 3, HasDerivAt (fun r => WithLp.ofLp (cross (f r) (g r)) i)
      (WithLp.ofLp (cross f' (g x) + cross (f x) g') i) x := by
    intro i
    fin_cases i
    · simp [cross]
      exact (((hc hf 1).mul (hc hg 2)).sub ((hc hf 2).mul (hc hg 1))).congr_deriv (by ring)
    · simp [cross]
      exact (((hc hf 2).mul (hc hg 0)).sub ((hc hf 0).mul (hc hg 2))).congr_deriv (by ring)
    · simp [cross]
      exact (((hc hf 0).mul (hc hg 1)).sub ((hc hf 1).mul (hc hg 0))).congr_deriv (by ring)
  have h := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    x (hasDerivAt_pi.2 hP)
  exact h

/-- The triple product of three combinations of three vectors. -/
private theorem inner_cross_comb (T N W : E3) (a b c : Fin 3 → ℝ) :
    ⟪a 0 • T + a 1 • N + a 2 • W,
      cross (b 0 • T + b 1 • N + b 2 • W) (c 0 • T + c 1 • N + c 2 • W)⟫_ℝ =
      (a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0)) * ⟪T, cross N W⟫_ℝ := by
  simp [inner_eq_three, cross]
  ring

/-- The expansion of a vector in an orthonormal pair and its cross product. -/
private theorem eq_comb {T N : E3} (hT : ⟪T, T⟫_ℝ = 1) (hN : ⟪N, N⟫_ℝ = 1) (hTN : ⟪T, N⟫_ℝ = 0)
    (v : E3) : v = ⟪v, T⟫_ℝ • T + ⟪v, N⟫_ℝ • N + ⟪v, cross T N⟫_ℝ • cross T N := by
  have hW : ⟪cross T N, cross T N⟫_ℝ = 1 := by rw [inner_cross_cross, hT, hN, hTN]; ring
  set r := v - (⟪v, T⟫_ℝ • T + ⟪v, N⟫_ℝ • N + ⟪v, cross T N⟫_ℝ • cross T N) with hr
  have hwT : ⟪cross T N, T⟫_ℝ = 0 := inner_cross_left T N
  have hwN : ⟪cross T N, N⟫_ℝ = 0 := inner_cross_right T N
  have h1 : ⟪r, T⟫_ℝ = 0 := by
    simp only [hr, inner_sub_left, inner_add_left, real_inner_smul_left, hT, hwT,
      real_inner_comm T N, hTN]
    ring
  have h2 : ⟪r, N⟫_ℝ = 0 := by
    simp only [hr, inner_sub_left, inner_add_left, real_inner_smul_left, hN, hwN, hTN]
    ring
  have h3 : ⟪r, cross T N⟫_ℝ = 0 := by
    simp only [hr, inner_sub_left, inner_add_left, real_inner_smul_left, hW,
      real_inner_comm (cross T N) T, real_inner_comm (cross T N) N, hwT, hwN]
    ring
  have h4 := inner_cross_sq T N r
  rw [h3, hT, hN, hTN, real_inner_comm r N, h2, h1] at h4
  have h5 : ⟪r, r⟫_ℝ = 0 := by linarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h5)

/-- The curvature of the rate of turning of an orthonormal pair `T`, `N` moved in two directions,
with velocities `a`, `b` of `T` and `p`, `q` of `N`. -/
private theorem turn_curvature {T N a b p q : E3} (hT : ⟪T, T⟫_ℝ = 1) (hN : ⟪N, N⟫_ℝ = 1)
    (hTN : ⟪T, N⟫_ℝ = 0) (ha : ⟪a, T⟫_ℝ = 0) (hb : ⟪b, T⟫_ℝ = 0) (hp : ⟪p, N⟫_ℝ = 0)
    (hq : ⟪q, N⟫_ℝ = 0) (hap : ⟪a, N⟫_ℝ + ⟪p, T⟫_ℝ = 0) (hbq : ⟪b, N⟫_ℝ + ⟪q, T⟫_ℝ = 0) :
    ⟪p, cross b N + cross T q⟫_ℝ - ⟪q, cross a N + cross T p⟫_ℝ = ⟪T, cross a b⟫_ℝ := by
  set W := cross T N with hW
  have hdet : ⟪T, cross N W⟫_ℝ = 1 := by
    rw [inner_cross_cycle, inner_cross_cycle, hW, inner_cross_cross, hT, hN, hTN]
    ring
  have e : ∀ x, x = ![⟪x, T⟫_ℝ, ⟪x, N⟫_ℝ, ⟪x, W⟫_ℝ] 0 • T +
      ![⟪x, T⟫_ℝ, ⟪x, N⟫_ℝ, ⟪x, W⟫_ℝ] 1 • N + ![⟪x, T⟫_ℝ, ⟪x, N⟫_ℝ, ⟪x, W⟫_ℝ] 2 • W :=
    fun x => by simpa using eq_comb hT hN hTN x
  have k : ∀ x y z, ⟪x, cross y z⟫_ℝ = _ := fun x y z => by
    conv_lhs => rw [e x, e y, e z, inner_cross_comb, hdet, mul_one]
  have hwT : ⟪T, W⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_cross_left T N
  have hwN : ⟪N, W⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_cross_right T N
  simp only [inner_add_right, k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hT, hN,
    hTN, real_inner_comm T N, hwT, hwN, ha, hb, hp, hq, eq_neg_of_add_eq_zero_right hap,
    eq_neg_of_add_eq_zero_right hbq]
  ring

/-! ### Partial derivatives -/

section Partial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}

/-- The derivative along the second variable. -/
private theorem hasDerivAt_snd (hf : ContDiff ℝ ∞ f) (u s : ℝ) :
    HasDerivAt (fun r => f (u, r)) (fderiv ℝ f (u, s) (0, 1)) s :=
  (hf.differentiable (by simp) (u, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))

/-- The derivative along the first variable. -/
private theorem hasDerivAt_fst (hf : ContDiff ℝ ∞ f) (u s : ℝ) :
    HasDerivAt (fun r => f (r, s)) (fderiv ℝ f (u, s) (1, 0)) u :=
  (hf.differentiable (by simp) (u, s)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u s))

/-- A partial derivative is smooth. -/
private theorem contDiff_partial (hf : ContDiff ℝ ∞ f) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ fun p => fderiv ℝ f p v :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The two mixed partial derivatives agree. -/
private theorem partial_comm (hf : ContDiff ℝ ∞ f) (p v w : ℝ × ℝ) :
    fderiv ℝ (fun x => fderiv ℝ f x v) p w = fderiv ℝ (fun x => fderiv ℝ f x w) p v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp) p
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const w)]
  simpa using (ContDiffAt.isSymmSndFDerivAt (hf.contDiffAt (x := p))
    (by simp; exact WithTop.coe_le_coe.2 le_top)).eq w v

end Partial

/-- **The derivative of the total turning** of an orthonormal pair that depends smoothly on a
parameter and periodically on the point. -/
theorem hasDerivAt_integral_turnRate {T ν : ℝ → ℝ → E3}
    (hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => T p.1 p.2) (hν : ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.1 p.2)
    (hTp : ∀ u, Function.Periodic (T u) (2 * Real.pi))
    (hνp : ∀ u, Function.Periodic (ν u) (2 * Real.pi)) (hT1 : ∀ u s, ⟪T u s, T u s⟫_ℝ = 1)
    (hν1 : ∀ u s, ⟪ν u s, ν u s⟫_ℝ = 1) (hTν : ∀ u s, ⟪T u s, ν u s⟫_ℝ = 0) (u₀ : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..2 * Real.pi, turnRate (T u) (ν u) s)
      (∫ s in (0 : ℝ)..2 * Real.pi,
        ⟪T u₀ s, cross (deriv (T u₀) s) (deriv (fun u => T u s) u₀)⟫_ℝ) u₀ := by
  set T' : ℝ × ℝ → E3 := fun p => T p.1 p.2 with hT'
  set N' : ℝ × ℝ → E3 := fun p => ν p.1 p.2 with hN'
  set Ns : ℝ × ℝ → E3 := fun p => fderiv ℝ N' p (0, 1) with hNs
  set Nu : ℝ × ℝ → E3 := fun p => fderiv ℝ N' p (1, 0) with hNu
  set A : ℝ × ℝ → ℝ := fun p => ⟪Ns p, cross (T' p) (N' p)⟫_ℝ with hA
  set B : ℝ × ℝ → ℝ := fun p => ⟪Nu p, cross (T' p) (N' p)⟫_ℝ with hB
  have hNs' : ContDiff ℝ ∞ Ns := contDiff_partial hν _
  have hNu' : ContDiff ℝ ∞ Nu := contDiff_partial hν _
  have hW : ContDiff ℝ ∞ fun p => cross (T' p) (N' p) := contDiff_cross hT hν
  have hA' : ContDiff ℝ ∞ A := hNs'.inner ℝ hW
  have hB' : ContDiff ℝ ∞ B := hNu'.inner ℝ hW
  have hAeq : ∀ u s, turnRate (T u) (ν u) s = A (u, s) := fun u s => by
    simp only [turnRate, hA, hNs, hT', hN']
    rw [(hasDerivAt_snd hν u s).deriv]
  -- the curvature
  have hcurv : ∀ u s, fderiv ℝ A (u, s) (1, 0) =
      fderiv ℝ B (u, s) (0, 1) +
        ⟪T u s, cross (fderiv ℝ T' (u, s) (0, 1)) (fderiv ℝ T' (u, s) (1, 0))⟫_ℝ := by
    intro u s
    have d1 : HasDerivAt (fun r => A (r, s)) _ u :=
      (hasDerivAt_fst hNs' u s).inner ℝ
        (hasDerivAt_cross (hasDerivAt_fst hT u s) (hasDerivAt_fst hν u s))
    have d2 : HasDerivAt (fun r => B (u, r)) _ s :=
      (hasDerivAt_snd hNu' u s).inner ℝ
        (hasDerivAt_cross (hasDerivAt_snd hT u s) (hasDerivAt_snd hν u s))
    rw [(hasDerivAt_fst hA' u s).unique d1, (hasDerivAt_snd hB' u s).unique d2]
    have hcomm : fderiv ℝ Ns (u, s) (1, 0) = fderiv ℝ Nu (u, s) (0, 1) :=
      partial_comm hν (u, s) (0, 1) (1, 0)
    have perp : ∀ {f g : ℝ → E3} {f' g' : E3} {x c : ℝ}, HasDerivAt f f' x → HasDerivAt g g' x →
        (∀ r, ⟪f r, g r⟫_ℝ = c) → ⟪f', g x⟫_ℝ + ⟪g', f x⟫_ℝ = 0 := by
      intro f g f' g' x c hf hg hc
      have h := hf.inner ℝ hg
      rw [funext hc] at h
      have h' := h.unique (hasDerivAt_const x c)
      rw [real_inner_comm g' (f x)] at h'
      linarith
    have ts := perp (hasDerivAt_snd hT u s) (hasDerivAt_snd hT u s) (hT1 u)
    have tu := perp (hasDerivAt_fst hT u s) (hasDerivAt_fst hT u s) (fun r => hT1 r s)
    have ns := perp (hasDerivAt_snd hν u s) (hasDerivAt_snd hν u s) (hν1 u)
    have nu := perp (hasDerivAt_fst hν u s) (hasDerivAt_fst hν u s) (fun r => hν1 r s)
    have ms := perp (hasDerivAt_snd hT u s) (hasDerivAt_snd hν u s) (hTν u)
    have mu := perp (hasDerivAt_fst hT u s) (hasDerivAt_fst hν u s) (fun r => hTν r s)
    have key := turn_curvature (hT1 u s) (hν1 u s) (hTν u s) (a := fderiv ℝ T' (u, s) (0, 1))
      (b := fderiv ℝ T' (u, s) (1, 0)) (p := Ns (u, s)) (q := Nu (u, s))
      (by linarith [ts]) (by linarith [tu]) (by linarith [ns]) (by linarith [nu]) ms mu
    simp only [hT', hN', hNs, hNu] at hcomm key ⊢
    rw [hcomm]
    linarith
  -- differentiate under the integral
  have hD : HasDerivAt (fun u => ∫ s in (0 : ℝ)..2 * Real.pi, A (u, s))
      (∫ s in (0 : ℝ)..2 * Real.pi, fderiv ℝ A (u₀, s) (1, 0)) u₀ :=
    SmoothDivision.hasDerivAt_intervalIntegral_of_continuous (F := fun u s => A (u, s))
      (F' := fun u s => fderiv ℝ A (u, s) (1, 0)) (fun u s => hasDerivAt_fst hA' u s)
      (fun u => hA'.continuous.comp (Continuous.prodMk_right u))
      (contDiff_partial hA' _).continuous _ _ _
  have hBp : B (u₀, 2 * Real.pi) = B (u₀, 0) := by
    have h1 : ∀ u, N' (u, 2 * Real.pi) = N' (u, 0) := fun u => by
      simpa [hN'] using hνp u 0
    have h2 : Nu (u₀, 2 * Real.pi) = Nu (u₀, 0) := by
      have e := hasDerivAt_fst hν u₀ (2 * Real.pi)
      simp only [hN'] at h1
      rw [funext h1] at e
      exact e.unique (hasDerivAt_fst hν u₀ 0)
    have h3 : T' (u₀, 2 * Real.pi) = T' (u₀, 0) := by simpa [hT'] using hTp u₀ 0
    simp only [hB, h1, h2, h3]
  have hg : Continuous fun s => ⟪T u₀ s,
      cross (fderiv ℝ T' (u₀, s) (0, 1)) (fderiv ℝ T' (u₀, s) (1, 0))⟫_ℝ := by
    have h := (hT.inner ℝ (contDiff_cross (contDiff_partial hT (0, 1))
      (contDiff_partial hT (1, 0)))).continuous
    exact Continuous.comp (g := fun p : ℝ × ℝ => ⟪T' p,
      cross (fderiv ℝ T' p (0, 1)) (fderiv ℝ T' p (1, 0))⟫_ℝ) h (Continuous.prodMk_right u₀)
  have hBc : Continuous fun s => fderiv ℝ B (u₀, s) (0, 1) :=
    Continuous.comp (g := fun p => fderiv ℝ B p (0, 1)) (contDiff_partial hB' _).continuous
      (Continuous.prodMk_right u₀)
  simp only [hAeq]
  refine hD.congr_deriv ?_
  simp only [hcurv]
  rw [intervalIntegral.integral_add (hBc.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => B (u₀, s))
      (fun s _ => hasDerivAt_snd hB' u₀ s) (hBc.intervalIntegrable _ _), hBp, sub_self, zero_add]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [(hasDerivAt_snd hT u₀ s).deriv, (hasDerivAt_fst hT u₀ s).deriv]

/-- The unit tangent has length one. -/
theorem inner_unitTangent_self {c : ℝ → E3} {s : ℝ} (h : deriv c s ≠ 0) :
    ⟪unitTangent c s, unitTangent c s⟫_ℝ = 1 := by
  rw [unitTangent, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have := norm_ne_zero_iff.2 h
  field_simp

/-- A field with a triple product different from zero is nowhere tangent. -/
theorem normalPart_ne_zero_of_inner_cross {x e f : E3} (h : ⟪x, cross e f⟫_ℝ ≠ 0) :
    normalPart x e ≠ 0 :=
  normalPart_ne_zero fun r he => by
    obtain ⟨-, h1, -⟩ := eq_zero_of_inner_cross_ne_zero h (p := -r) (q := 1) (r := 0)
      (by rw [he]; simp)
    exact one_ne_zero h1

/-- **The derivative of the twist along a family.** -/
theorem hasDerivAt_frameTwist {C E : ℝ → ℝ → E3} (hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 p.2)
    (hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2)
    (hCp : ∀ u, Function.Periodic (C u) (2 * Real.pi))
    (hEp : ∀ u, Function.Periodic (E u) (2 * Real.pi)) (hC0 : ∀ u s, deriv (C u) s ≠ 0)
    (hE0 : ∀ u s, normalPart (deriv (C u) s) (E u s) ≠ 0) (u₀ : ℝ) :
    HasDerivAt (fun u => frameTwist (C u) (E u))
      ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi,
        ⟪unitTangent (C u₀) s,
          cross (deriv (unitTangent (C u₀)) s) (deriv (fun u => unitTangent (C u) s) u₀)⟫_ℝ)
      u₀ := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (C p.1) p.2 := by
    have e : (fun p : ℝ × ℝ => deriv (C p.1) p.2) =
        fun p => fderiv ℝ (fun q : ℝ × ℝ => C q.1 q.2) p (0, 1) :=
      funext fun p => (hasDerivAt_snd hC p.1 p.2).deriv
    rw [e]
    exact contDiff_partial hC _
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => normalPart (deriv (C p.1) p.2) (E p.1 p.2) :=
    contDiff_normalPart hd hE fun p => hC0 p.1 p.2
  have hdp : ∀ u, Function.Periodic (deriv (C u)) (2 * Real.pi) := fun u =>
    NormalBand.periodic_deriv (hCp u)
  refine HasDerivAt.const_mul _ (hasDerivAt_integral_turnRate (T := fun u => unitTangent (C u))
    (ν := fun u => unitNormalField (C u) (E u))
    (((hd.norm ℝ fun p => hC0 p.1 p.2).inv fun p => norm_ne_zero_iff.2 (hC0 p.1 p.2)).smul hd)
    (((hn.norm ℝ fun p => hE0 p.1 p.2).inv fun p => norm_ne_zero_iff.2 (hE0 p.1 p.2)).smul hn)
    (fun u s => by simp [unitTangent, hdp u s])
    (fun u s => by simp [unitNormalField, hdp u s, hEp u s])
    (fun u s => inner_unitTangent_self (hC0 u s)) (fun u s => ?_) (fun u s => ?_) u₀)
  · rw [unitNormalField, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := norm_ne_zero_iff.2 (hE0 u s)
    field_simp
  · simp only [unitTangent, unitNormalField, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm, inner_normalPart (hC0 u s), mul_zero, mul_zero]

/-- **No twist when tangent and field factor through a periodic real function.** -/
theorem frameTwist_eq_zero_of_factor {c e : ℝ → E3} {φ : ℝ → ℝ} {V N : ℝ → E3}
    (hφ : ContDiff ℝ ∞ φ) (hφp : Function.Periodic φ (2 * Real.pi)) (hV : ContDiff ℝ ∞ V)
    (hN : ContDiff ℝ ∞ N) (hT : unitTangent c = fun s => V (φ s))
    (hn : unitNormalField c e = fun s => N (φ s)) : frameTwist c e = 0 := by
  set a : ℝ → ℝ := fun x => ⟪deriv N x, cross (V x) (N x)⟫_ℝ with ha
  have hac : Continuous a :=
    ((contDiff_infty_iff_deriv.1 hN).2.inner ℝ (contDiff_cross hV hN)).continuous
  set G : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, a y with hG
  have hrate : ∀ s, turnRate (unitTangent c) (unitNormalField c e) s = a (φ s) * deriv φ s := by
    intro s
    have h : HasDerivAt (fun r => N (φ r)) (deriv φ s • deriv N (φ s)) s :=
      (hN.differentiable (by simp) (φ s)).hasDerivAt.scomp s
        (hφ.differentiable (by simp) s).hasDerivAt
    rw [turnRate, hT, hn, h.deriv, real_inner_smul_left, mul_comm]
  have hc : Continuous fun s => a (φ s) * deriv φ s :=
    (hac.comp hφ.continuous).mul (hφ.continuous_deriv (by simp))
  rw [frameTwist]
  simp only [hrate]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => G (φ s))
    (fun s _ => ((hac.integral_hasStrictDerivAt 0 (φ s)).hasDerivAt).comp s
      (hφ.differentiable (by simp) s).hasDerivAt) (hc.intervalIntegrable _ _)]
  have : φ (2 * Real.pi) = φ 0 := by simpa using hφp 0
  rw [this, sub_self, mul_zero]

end Knot

end
