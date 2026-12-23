/-
The holonomy of the flat bundle over the three-torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.FlatBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Axis
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# A flat bundle over the three-torus

The changes under the three periods of the torus are the conjugations by `i`, `k` and `1`.  In the
first direction the conjugation by `i` takes place at one half.  In the second direction the
quaternions are turned about `k` all the way.

## Main definition

* `FurtherProofs.SkeinTriangle.torusHolonomy x`: the automorphisms.

## Main results

* `FurtherProofs.SkeinTriangle.isHolonomy_torusHolonomy`: they give a flat bundle.
* `FurtherProofs.SkeinTriangle.isOddTorus_torusHolonomy`: it is odd over the first two directions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot Orbifold

/-- The turns about `k` by the second coordinate. -/
private def turnAbout (x : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (axisTurn (Circle.exp (Real.pi * x 1))).trans (lineTurn (Circle.exp (Real.pi / 2)))

private theorem turnAbout_apply (x : EuclideanSpace ℝ (Fin 3)) (p : ℍ[ℝ]) : turnAbout x p =
    ofPair ⟨p.re, Real.cos (Real.pi * x 1) * p.imI + Real.sin (Real.pi * x 1) * p.imK⟩
      ⟨Real.sin (Real.pi * x 1) * p.imI - Real.cos (Real.pi * x 1) * p.imK, p.imJ⟩ := by
  show lineTurn _ (axisTurn _ p) = _
  rw [lineTurn_apply, axisTurn_apply, Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ext <;> simp

private theorem contDiff_turnAbout (p : ℍ[ℝ]) : ContDiff ℝ ∞ fun x => turnAbout x p := by
  simp only [turnAbout_apply]
  have h (i : Fin 3) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h0 := (contDiff_const (c := Real.pi)).mul (h 1)
  have hc := Real.contDiff_cos.comp h0
  have hs := Real.contDiff_sin.comp h0
  have h1 {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  exact contDiff_ofPair.comp ((h1 contDiff_const ((hc.mul contDiff_const).add
    (hs.mul contDiff_const))).prodMk (h1 ((hs.mul contDiff_const).sub (hc.mul contDiff_const))
      contDiff_const))

/-- The automorphisms of the quaternions over Euclidean space whose changes under the periods of the
torus are conjugations by `i`, `k` and `1`. -/
def torusHolonomy (x : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (turnAbout x).trans (signTurn (Int.negOnePow ⌊x 0 + 1 / 2⌋) 1)

/-- **The changes under the periods.** -/
theorem torusHolonomy_add (x : EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℤ) (p : ℍ[ℝ]) :
    torusHolonomy (x + WithLp.toLp 2 fun i => (m i : ℝ)) p =
      signTurn (Int.negOnePow (m 0 + m 1)) (Int.negOnePow (m 1)) (torusHolonomy x p) := by
  have h1 : ⌊(x + WithLp.toLp 2 fun i => (m i : ℝ)) 0 + 1 / 2⌋ = ⌊x 0 + 1 / 2⌋ + m 0 := by
    rw [← Int.floor_add_intCast]
    congr 1
    simp
    ring
  have h2 : Real.pi * (x + WithLp.toLp 2 fun i => (m i : ℝ)) 1 = Real.pi * x 1 + m 1 * Real.pi := by
    simp
    ring
  show signTurn _ 1 (turnAbout _ p) = signTurn _ _ (signTurn _ 1 (turnAbout x p))
  rw [turnAbout_apply, turnAbout_apply, h1, h2, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
    signTurn_signTurn, Int.negOnePow_add, Int.negOnePow_add]
  rcases Int.even_or_odd (m 1) with h | h
  · rw [Int.negOnePow_even _ h, h.neg_one_zpow]
    ext <;> simp [signTurn_apply, -mul_eq_mul_right_iff] <;> ring
  · rw [Int.negOnePow_odd _ h, h.neg_one_zpow]
    ext <;> simp [signTurn_apply, -mul_eq_mul_right_iff] <;> ring

/-- The half turn of the torus acts by conjugation with `i`. -/
theorem torusHolonomy_turn (x : EuclideanSpace ℝ (Fin 3)) (p : ℍ[ℝ]) :
    torusHolonomy !₂[x 0, -x 1, -x 2] (signTurn (-1) 1 p) =
      signTurn (-1) 1 (torusHolonomy x p) := by
  show signTurn _ 1 (turnAbout _ _) = signTurn _ _ (signTurn _ 1 (turnAbout x p))
  rw [turnAbout_apply, turnAbout_apply, signTurn_signTurn]
  ext <;> simp [signTurn_apply]
  ring

/-- The automorphisms are smooth but for the jumps. -/
theorem contDiffAt_torusHolonomy {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ n : ℤ, x 0 + 1 / 2 ≠ n)
    (p : ℍ[ℝ]) : ContDiffAt ℝ ∞ (fun y => torusHolonomy y p) x := by
  have h1 : ∀ᶠ y in 𝓝 x, y 0 + 1 / 2 ∈ Ioo (⌊x 0 + 1 / 2⌋ : ℝ) (⌊x 0 + 1 / 2⌋ + 1) := by
    have h2 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0 + 1 / 2 := by fun_prop
    exact h2.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds
      ⟨lt_of_le_of_ne (Int.floor_le _) (hx _).symm, Int.lt_floor_add_one _⟩)
  refine ((signTurn (Int.negOnePow ⌊x 0 + 1 / 2⌋) 1).toContinuousLinearEquiv.contDiff.comp
    (contDiff_turnAbout p)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h1] with y hy
  rw [torusHolonomy, Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩]
  rfl

private theorem measurable_torusHolonomy (p : ℍ[ℝ]) :
    @Measurable _ _ _ (borel ℍ[ℝ]) fun x => torusHolonomy x p := by
  borelize ℍ[ℝ]
  have h1 (n : ℤ) : Measurable fun x => signTurn n.negOnePow 1 (turnAbout x p) :=
    ((signTurn n.negOnePow 1).continuous.comp (contDiff_turnAbout p).continuous).measurable
  have h2 : Measurable fun x : EuclideanSpace ℝ (Fin 3) => ⌊x 0 + 1 / 2⌋ :=
    Measurable.floor (by fun_prop)
  have h3 : Measurable fun q : ℤ × EuclideanSpace ℝ (Fin 3) =>
      signTurn q.1.negOnePow 1 (turnAbout q.2 p) := measurable_from_prod_countable_right h1
  have h4 := h3.comp (h2.prodMk measurable_id)
  rwa [Function.comp_def] at h4

theorem isHolonomy_torusHolonomy : IsHolonomy torusHolonomy where
  measurable := measurable_torusHolonomy
  map_mul x p q := by
    simp [torusHolonomy, turnAbout, axisTurn_mul, lineTurn_mul, signTurn_map_mul]
  exists_eq {n} hn := by
    rw [← FlatTorus.proj_zero, eq_comm, FlatTorus.proj_eq_proj_iff] at hn
    choose m hm using hn
    refine ⟨signTurn (Int.negOnePow (m 0 + m 1)) (Int.negOnePow (m 1)), fun x =>
      LinearIsometryEquiv.ext fun p => ?_⟩
    rw [show n = WithLp.toLp 2 fun i => (m i : ℝ) by ext i; simp [← hm]]
    exact torusHolonomy_add x m p

/-- Conjugations with quaternions as actions of signs. -/
private theorem mul_signTurn (p : ℍ[ℝ]) :
    ofPair Complex.I 0 * signTurn (-1) 1 p = p * ofPair Complex.I 0 ∧
      ofPair 0 Complex.I * signTurn (-1) (-1) p = p * ofPair 0 Complex.I := by
  have h1 (a b : ℤˣ) : signTurn a b p = ofPair ⟨p.re, (b : ℤ) * p.imI⟩
    ⟨(a : ℤ) * p.imJ, (a : ℤ) * (b : ℤ) * p.imK⟩ := signTurn_apply a b p
  rw [h1, h1]
  constructor <;> ext <;> simp

/-- **The bundle is odd** over the first two directions. -/
theorem isOddTorus_torusHolonomy (x : EuclideanSpace ℝ (Fin 3)) :
    isHolonomy_torusHolonomy.bundle.IsOddTorus fun z => FlatTorus.proj
      (z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1 + x) := by
  have h1 (i : Fin 3) : FlatTorus.proj (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    rw [← FlatTorus.proj_zero, eq_comm, FlatTorus.proj_eq_proj_iff]
    exact fun j => ⟨if j = i then 1 else 0, by simp⟩
  have h2 (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (u : ℍ[ℝ]) :
      torusHolonomy (x + EuclideanSpace.single i 1) u = signTurn
        (Int.negOnePow ((if 0 = i then 1 else 0) + if 1 = i then 1 else 0))
          (Int.negOnePow (if 1 = i then 1 else 0)) (torusHolonomy x u) := by
    rw [← torusHolonomy_add x fun j => if j = i then 1 else 0]
    congr 2
    ext j
    simp
  have h3 : ofPair Complex.I 0 ≠ 0 := fun h => by simpa using congrArg QuaternionAlgebra.imI h
  have h4 : ofPair 0 Complex.I ≠ 0 := fun h => by simpa using congrArg QuaternionAlgebra.imK h
  refine isHolonomy_torusHolonomy.isOddTorus (p := ofPair Complex.I 0) (q := ofPair 0 Complex.I)
    (h1 0) (h1 1) ?_ (fun x u => ?_) ?_ (fun x u => ?_) ?_ x
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def']
  · rw [eq_mul_inv_iff_mul_eq₀ h3, h2]
    exact (mul_signTurn _).1.symm
  · rw [norm_ofPair_zero, Complex.norm_I]
  · rw [eq_mul_inv_iff_mul_eq₀ h4, h2]
    exact (mul_signTurn _).2.symm
  · ext <;> simp

end FurtherProofs.SkeinTriangle
