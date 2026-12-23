/-
The loops of cylinder data: connection forms pulled back to time and disc, and their transports.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.Lemmas.InstantonFloer.ClosedConnection
import Canon.Lemmas.InstantonFloer.ClosedConnection.Basic
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.InstantonFloer.Closed.HolonomyShifted

/-!
# Transport along the loops of cylinder data

For a smooth map `q (τ, y)` to the manifold, `loopPullback e q A (τ, y)` is the value of `A` on the
velocity of the loop through `y` at the time `τ`: a smooth family of imaginary quaternions, affine
in `A`.  The transport from the time `0` of this family is the holonomy at the time `2π`; along
periodic loops it multiplies, and along loops which coincide near the time `0` it coincides there.

## Main results

* `InstantonFloer.Closed.contDiff_loopPullback`, `InstantonFloer.Closed.alongCurve_eq_loopPullback`.
* `LinearTransport.transport_add_period`, `LinearTransport.transport_congr`.
* `InstantonFloer.Closed.holonomy_eq_transport`.
-/

open Set
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace LinearTransport

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : ℝ)

/-- The transport from the time `0` to the time `x.1`. -/
def transport (a : ℝ × Y → ℍ[ℝ]) (x : ℝ × Y) : ℍ[ℝ] :=
  fromBase L a x * star (fromBase L a (0, x.2))

variable [FiniteDimensional ℝ Y] {a a' : ℝ × Y → ℍ[ℝ]}

/-- The transport is smooth. -/
theorem contDiff_transport (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (transport L a) :=
  (contDiff_fromBase L ha).mul
    (contDiff_quaternion_star.comp ((contDiff_fromBase L ha).comp (by fun_prop)))

/-- The transport of an imaginary family consists of unit quaternions. -/
theorem norm_transport (ha : ContDiff ℝ ∞ a) (hre : ∀ x, (a x).re = 0) (x : ℝ × Y) :
    ‖transport L a x‖ = 1 := by
  rw [transport, norm_mul, norm_star, norm_fromBase L ha hre, norm_fromBase L ha hre, mul_one]

/-- The transport to the time `0` is `1`. -/
theorem transport_zero (ha : ContDiff ℝ ∞ a) (hre : ∀ x, (a x).re = 0) (y : Y) :
    transport L a (0, y) = 1 :=
  (star_mul_self_of_norm_eq_one (norm_fromBase L ha hre (0, y))).2

/-- The transport solves `u' = -a u`. -/
theorem hasDerivAt_transport (ha : ContDiff ℝ ∞ a) (τ : ℝ) (y : Y) :
    HasDerivAt (fun r => transport L a (r, y)) (-a (τ, y) * transport L a (τ, y)) τ :=
  ((hasDerivAt_fromBase L ha τ y).mul_const (star (fromBase L a (0, y)))).congr_deriv
    (mul_assoc _ _ _)

/-- Every solution of `u' = -a u` on a convex set of times that contains `0` is the transport
times its value at `0`. -/
theorem eq_transport_mul (ha : ContDiff ℝ ∞ a) (hre : ∀ x, (a x).re = 0) (y : Y) {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) {u : ℝ → ℍ[ℝ]}
    (hu : ∀ τ ∈ s, HasDerivWithinAt u (-a (τ, y) * u τ) s τ) {τ : ℝ} (hτ : τ ∈ s) :
    u τ = transport L a (τ, y) * u 0 := by
  set f : ℝ → ℍ[ℝ] := fun r => star (transport L a (r, y)) * u r with hf
  have hd : ∀ r ∈ s, HasDerivWithinAt f 0 s r := fun r hr => by
    set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
      ({ toFun := star, map_add' := star_add, map_smul' := fun c q => by simp } :
        ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) with hS
    have h1 : HasDerivAt (fun r => star (transport L a (r, y)))
        (star (-a (r, y) * transport L a (r, y))) r :=
      (S.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_transport L ha r y) : _)
    refine (h1.hasDerivWithinAt.mul (hu r hr)).congr_deriv ?_
    rw [StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (hre _)]
    simp [mul_assoc]
  have hc : f τ = f 0 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun r _ => by simp)
      hs h0 hτ
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using h))
  have h : transport L a (τ, y) * f τ = u τ := by
    rw [hf, ← mul_assoc, (star_mul_self_of_norm_eq_one (norm_transport L ha hre _)).2, one_mul]
  rw [← h, hc]
  simp [hf, transport_zero L ha hre]

/-- Along a periodic family the transport over a further period multiplies. -/
theorem transport_add_period (ha : ContDiff ℝ ∞ a) (hre : ∀ x, (a x).re = 0) {p : ℝ} (y : Y)
    (hp : ∀ τ, a (τ + p, y) = a (τ, y)) (τ : ℝ) :
    transport L a (τ + p, y) = transport L a (τ, y) * transport L a (p, y) := by
  have h := eq_transport_mul L ha hre y convex_univ (mem_univ 0)
    (u := fun r => transport L a (r + p, y)) (fun r _ => by
      have h1 := (hasDerivAt_transport L ha (r + p) y).comp_add_const r p
      rw [hp] at h1
      exact h1.hasDerivWithinAt) (mem_univ τ)
  simpa using h

/-- Families which agree on a convex set of times that contains `0` have the same transport
there. -/
theorem transport_congr (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a') (hre : ∀ x, (a x).re = 0)
    (hre' : ∀ x, (a' x).re = 0) (y : Y) {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (heq : ∀ τ ∈ s, a' (τ, y) = a (τ, y)) {τ : ℝ} (hτ : τ ∈ s) :
    transport L a' (τ, y) = transport L a (τ, y) := by
  have h := eq_transport_mul L ha hre y hs h0 (u := fun r => transport L a' (r, y))
    (fun r hr => by
      have h1 := hasDerivAt_transport L ha' r y
      rw [heq r hr] at h1
      exact h1.hasDerivWithinAt) hτ
  simpa [transport_zero L ha' hre'] using h

end LinearTransport

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {q q' : ℝ × EuclideanSpace ℝ (Fin 2) → M}

/-- The coefficient in the frame of the velocity of the loop through `t.2` at the time `t.1`. -/
def loopSpeed (q : ℝ × EuclideanSpace ℝ (Fin 2) → M) (c : Fin 3)
    (t : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  e.isFrame.coeff c (q t) (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q t (1, 0))

/-- The value of a 1-form on the velocities of the loops. -/
def loopPullback (q : ℝ × EuclideanSpace ℝ (Fin 2) → M) (A : Form M)
    (t : ℝ × EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] :=
  ∑ c, loopSpeed e q c t • A c (q t)

/-- The coefficients of the velocities are smooth. -/
theorem contDiff_loopSpeed (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    (c : Fin 3) : ContDiff ℝ ∞ (loopSpeed e q c) :=
  Manifold.contDiff_coeff_mfderiv e.isFrame hq c _

/-- The pull-back of a connection is smooth. -/
theorem contDiff_loopPullback (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    {A : Form M} (hA : IsConnection A) : ContDiff ℝ ∞ (loopPullback e q A) :=
  ContDiff.sum fun c _ =>
    (contDiff_loopSpeed e hq c).smul (contMDiff_iff_contDiff.1 ((hA c).1.comp hq))

/-- The pull-back of a connection is imaginary. -/
theorem re_loopPullback {A : Form M} (hA : IsConnection A)
    (t : ℝ × EuclideanSpace ℝ (Fin 2)) : (loopPullback e q A t).re = 0 := by
  simp [loopPullback, Fin.sum_univ_three, (hA _).2]

/-- The pull-back is affine in the form. -/
theorem loopPullback_add_smul (A b : Form M) (s : ℝ) :
    loopPullback e q (A + s • b) = loopPullback e q A + s • loopPullback e q b := by
  funext t
  simp [loopPullback, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm s]

/-- The pull-back is the value on the velocity of the loop. -/
theorem alongCurve_eq_loopPullback (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    (A : Form M) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    alongCurve e A (fun r => q (r, y)) τ = loopPullback e q A (τ, y) := by
  have hl : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) τ :=
    HasDerivAt.prodMk (hasDerivAt_id τ) (hasDerivAt_const τ y)
  have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => q (r, y)) τ (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q (τ, y) (1, 0) := by
    have h1 := mfderiv_comp τ (g := q) (f := fun r : ℝ => (r, y))
      ((hq (τ, y)).mdifferentiableAt (by simp)) hl.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv] at h1
    refine (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q (τ, y)) (one_smul ℝ _)
  simp only [alongCurve, loopPullback, loopSpeed, h]

/-- The value on the velocity of a curve depends only on the germ of the curve. -/
theorem alongCurve_congr (A : Form M) {c c' : ℝ → M} {τ : ℝ} (h : c' =ᶠ[𝓝 τ] c) :
    alongCurve e A c' τ = alongCurve e A c τ := by
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c' τ (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ (1 : ℝ) := by
    rw [h.mfderiv_eq]
    rfl
  simp only [alongCurve]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcongr : ∀ {x y : M} (_ : x = y) (w : EuclideanSpace ℝ (Fin 3)),
      e.isFrame.coeff a x w • A a x = e.isFrame.coeff a y w • A a y := by
    intro x y hxy w
    subst hxy
    rfl
  rw [hv]
  exact hcongr h.self_of_nhds _

/-- The pull-back along periodic loops is periodic. -/
theorem loopPullback_periodic (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    {y : EuclideanSpace ℝ (Fin 2)} {p : ℝ} (hp : ∀ r, q (r + p, y) = q (r, y)) (A : Form M)
    (τ : ℝ) : loopPullback e q A (τ + p, y) = loopPullback e q A (τ, y) := by
  set c : ℝ → M := fun r => q (r, y) with hc
  rw [← alongCurve_eq_loopPullback e hq, ← alongCurve_eq_loopPullback e hq]
  have hp' : (fun r => c (r + p)) = c := funext hp
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (τ + p) (1 : ℝ) := by
    have hl : HasDerivAt (fun r : ℝ => r + p) 1 τ := (hasDerivAt_id τ).add_const p
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c (τ + p) := by
      have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ fun r : ℝ => (r, y) :=
        (contDiff_id.prodMk contDiff_const).contMDiff
      exact ((hq.comp hs) (τ + p)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp τ (g := c) (f := fun r => r + p) hcd
      hl.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv] at h1
    conv_lhs => rw [← hp']
    refine (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (τ + p)) (one_smul ℝ _)
  simp only [alongCurve]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcongr : ∀ {x z : M} (_ : x = z) (w : EuclideanSpace ℝ (Fin 3)),
      e.isFrame.coeff a x w • A a x = e.isFrame.coeff a z w • A a z := by
    intro x z hxz w
    subst hxz
    rfl
  change e.isFrame.coeff a (c (τ + p)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (τ + p) (1 : ℝ)) • A a _ =
    e.isFrame.coeff a (c τ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ (1 : ℝ)) • A a _
  rw [hd]
  exact hcongr (hp τ) _

/-- Loops which coincide near a time have the same pull-back there. -/
theorem loopPullback_congr (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    (hq' : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q') {τ : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (h : ∀ᶠ r in 𝓝 τ, q' (r, y) = q (r, y)) (A : Form M) :
    loopPullback e q' A (τ, y) = loopPullback e q A (τ, y) := by
  rw [← alongCurve_eq_loopPullback e hq, ← alongCurve_eq_loopPullback e hq']
  exact alongCurve_congr e A h

/-- **The holonomy is the transport at the time `2π`.** -/
theorem holonomy_eq_transport (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    {A : Form M} (hA : IsConnection A) (L : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    holonomy e A (fun r => q (r, y)) =
      LinearTransport.transport L (loopPullback e q A) (2 * Real.pi, y) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ fun r : ℝ => (r, y) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine holonomy_eq_of_isTransport e (fun a => (hA a).1.continuous) ((hq.comp hs).of_le (by simp))
    (u := fun r => LinearTransport.transport L (loopPullback e q A) (r, y)) ⟨LinearTransport.transport_zero L (contDiff_loopPullback e hq hA) (re_loopPullback e hA) y,
      fun τ _ => ?_⟩
  rw [show (q ∘ fun r : ℝ => (r, y)) = fun r => q (r, y) from rfl,
    alongCurve_eq_loopPullback e hq]
  exact (LinearTransport.hasDerivAt_transport L (contDiff_loopPullback e hq hA) τ y).hasDerivWithinAt

end InstantonFloer.Closed
