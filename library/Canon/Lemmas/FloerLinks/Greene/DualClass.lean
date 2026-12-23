/-
The class of the dual knot of a lens space surgery.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Knot.Framing
import Canon.Manifold3.LensSpace
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.Manifold3.LensSpace.LiftExponentPath
import Canon.Lemmas.Manifold3.SurgeryCoreTube
import Mathlib.Topology.Homotopy.Lifting

/-!
# The class of the dual knot

A loop in a cyclic quotient of the sphere of `ℂ²` has an exponent: the power of the generator
`(z, w) ↦ (ζ z, ζ ^ q w)` that carries the start of a lift to its end, which is its class in the
first homology `ℤ/p`.  The core of the new solid torus of a surgery is the dual knot, and its
exponent in the lens space is the parameter `k` of the Berge list.

## Main definitions

* `FloerLinks.Greene.HasExponent`: the exponent of a loop of length `2π`.
* `FloerLinks.Greene.IsSurgeryCore`: a knot of the surgered manifold is the dual knot.
* `FloerLinks.Greene.IsLensRealised p k`: a doubly primitive knot has a `p`-surgery which is a
  lens space with dual class `k`.

## Main results

* `FloerLinks.Greene.exists_hasExponent`, `FloerLinks.Greene.HasExponent.modEq`: every loop
  has one exponent modulo `p`.
* `FloerLinks.Greene.HasExponent.modEq_of_homotopy`: it depends only on the free homotopy class.
* `FloerLinks.Greene.exists_isSurgeryCore`: every surgery has a dual knot.
-/

open Metric Set Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene

open Manifold3 Manifold3.ComplexSphere

/-- The loop `γ` of length `2π` lifts through `f` to a path that ends at the image of its start
under the `a`-th power of `(z, w) ↦ (ζ z, ζ ^ q w)`, `ζ = exp (2πi/p)`. -/
def HasExponent {X : Type*} (f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X) (p : ℕ) (q : ℤ)
    (γ : ℝ → X) (a : ℤ) : Prop :=
  ∃ Γ : C(ℝ, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1), (∀ t ∈ Icc 0 (2 * π), f (Γ t) = γ t) ∧
    Γ (2 * π) = rot (Circle.exp (2 * π / p) ^ a) (Circle.exp (2 * π / p) ^ (q * a)) (Γ 0)

/-- The exponent is only an integer modulo `p`. -/
theorem HasExponent.congr {X : Type*} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X} {p : ℕ}
    {q : ℤ} {γ : ℝ → X} {a b : ℤ} (h : HasExponent f p q γ a) (hab : a ≡ b [ZMOD p]) :
    HasExponent f p q γ b := by
  obtain ⟨Γ, hΓ, he⟩ := h
  refine ⟨Γ, hΓ, he.trans ?_⟩
  rw [zpow_eq_zpow_of_modEq (Circle.exp_two_pi_div_pow_self p) hab,
    zpow_eq_zpow_of_modEq (Circle.exp_two_pi_div_pow_self p) (hab.mul_left q)]

/-- The knot `C` of the oriented manifold `(M, oM)` is the core of the solid torus of the
`n`-surgery along the tube `T`: a positively oriented tube of `C` is glued to the punctured tube
of `T` by the rule of the surgery. -/
def IsSurgeryCore {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) (n : ℤ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) (C : Knot.Link (𝓡 3) M 1) : Prop :=
  ∃ (U : Knot.Tube C) (r s : ℤ) (Φ : K.complement ≃ₜ (C.carrierᶜ : Set M)),
    U.PreservesOrientation oM ∧ s * n - r = 1 ∧
    ∀ (y : K.complement) (t u θ : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((n : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      (Φ y : M) = U 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))

/-- Some doubly primitive knot has a zero-framed tube whose `p`-surgery is a lens space in which
the dual knot has the class `k`. -/
def IsLensRealised (p : ℕ) (k : ℤ) : Prop :=
  ∃ (B : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube B)
    (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M) (C : Knot.Link (𝓡 3) M 1)
    (a : ℤ) (e : M ≃ₜ LensSpace p a),
    Knot.IsDoublyPrimitive B ∧ T.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM ∧
      IsSurgeryCore T p oM C ∧ IsCoprime (p : ℤ) a ∧
      HasExponent (LensSpace.mk p a) p a (fun t => e (C 0 t)) k

/-- Every surgery has a dual knot. -/
theorem exists_isSurgeryCore {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} {n : ℤ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM) :
    ∃ C : Knot.Link (𝓡 3) M 1, IsSurgeryCore T n oM C := by
  have : T2Space M := hM.1
  obtain ⟨C, U, r, s, Φ, hdet, hU, hglue, -⟩ := hM.exists_coreTube
  refine ⟨C, U, r 0, s 0, Φ, hU, by simpa using hdet 0, fun y t u θ hy => hglue 0 y t u θ ?_⟩
  simpa using hy

variable {X : Type*} [TopologicalSpace X] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {p : ℕ} {q : ℤ}

/-- Every loop has an exponent. -/
theorem exists_hasExponent (hf : IsQuotientMap f) (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * π / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / p) ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    {γ : ℝ → X} (hγ : Continuous γ) (hper : γ (2 * π) = γ 0) :
    ∃ a : ℤ, HasExponent f p q γ a := by
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  have cov := isCoveringMap_of_cyclic hf hζ hp hq hfib
  obtain ⟨x₀, hx₀⟩ := hf.surjective (γ 0)
  let δ : C(unitInterval, X) := ⟨fun u => γ (2 * π * (u : ℝ)), hγ.comp (by fun_prop)⟩
  have h0 : δ 0 = f x₀ := by simp [δ, hx₀]
  let Γ : C(ℝ, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    (cov.liftPath δ x₀ h0).comp
      ⟨fun t => projIcc 0 1 zero_le_one (t / (2 * π)), continuous_projIcc.comp (by fun_prop)⟩
  have hlift : ∀ t ∈ Icc 0 (2 * π), f (Γ t) = γ t := fun t ht => by
    have hmem : t / (2 * π) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).2 ht.2⟩
    refine (congrFun (cov.liftPath_lifts δ x₀ h0) _).trans ?_
    simp only [δ, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one hmem]
    congr 1
    field_simp
  obtain ⟨a, ha⟩ := (hfib (Γ 0) (Γ (2 * π))).1 (by
    rw [hlift 0 (left_mem_Icc.2 Real.two_pi_pos.le), hlift _ (right_mem_Icc.2 Real.two_pi_pos.le),
        hper])
  exact ⟨a, Γ, hlift, (rot_eq_iff.2 ha).symm⟩

/-- Freely homotopic loops have one exponent modulo `p`. -/
theorem HasExponent.modEq_of_homotopy (hf : IsQuotientMap f) (hp : 0 < p)
    (hq : IsCoprime (p : ℤ) q)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * π / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / p) ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (F : unitInterval × ℝ → X) (hF : Continuous F) (hper : ∀ s, F (s, 2 * π) = F (s, 0))
    {a b : ℤ} (ha : HasExponent f p q (fun t => F (0, t)) a)
    (hb : HasExponent f p q (fun t => F (1, t)) b) : a ≡ b [ZMOD p] := by
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  have cov := isCoveringMap_of_cyclic hf hζ hp hq hfib
  set ζ := Circle.exp (2 * π / p)
  set R : ℤ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun j => rot (ζ ^ j) (ζ ^ (q * j))
  have hR : ∀ j x, f (R j x) = f x := fun j x => ((hfib x _).2 ⟨j, rfl, rfl⟩).symm
  have hRc : ∀ j, Continuous (R j) := fun j => (rot (ζ ^ j) (ζ ^ (q * j))).continuous
  have hRR : ∀ i j x, R i (R j x) = R (i + j) x := fun i j x => by
    simp only [R, ← rot_mul, ← zpow_add, ← mul_add]
  obtain ⟨A, hA, hAe⟩ := ha
  obtain ⟨B, hB, hBe⟩ := hb
  have hu : ∀ u : unitInterval, 2 * π * (u : ℝ) ∈ Icc 0 (2 * π) := fun u =>
    ⟨mul_nonneg Real.two_pi_pos.le u.2.1, mul_le_of_le_one_right Real.two_pi_pos.le u.2.2⟩
  let H : C(unitInterval × unitInterval, X) :=
    ⟨fun x => F (x.1, 2 * π * (x.2 : ℝ)), hF.comp (by fun_prop)⟩
  let A₀ : C(unitInterval, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    A.comp ⟨fun u => 2 * π * (u : ℝ), by fun_prop⟩
  have H0 : ∀ u, H (0, u) = f (A₀ u) := fun u => (hA _ (hu u)).symm
  set L := cov.liftHomotopy H A₀ H0
  have hL : ∀ x, f (L x) = H x := congrFun (cov.liftHomotopy_lifts H A₀ H0)
  have hL0 : ∀ u, L (0, u) = A₀ u := cov.liftHomotopy_zero H A₀ H0
  have hends : (fun s => L (s, 1)) = fun s => R a (L (s, 0)) := by
    refine cov.eq_of_comp_eq (L.continuous.comp (by fun_prop))
      ((hRc a).comp (L.continuous.comp (by fun_prop))) (funext fun s => ?_) 0 ?_
    · simp only [Function.comp_apply, hR, hL]
      simp [H, hper]
    · rw [hL0, hL0]
      simpa [A₀, R] using hAe
  obtain ⟨j, hj⟩ : ∃ j, R j (L (1, 0)) = B (2 * π * ((0 : unitInterval) : ℝ)) := by
    obtain ⟨j, hj⟩ := (hfib _ _).1 (show f (L (1, 0)) = f (B (2 * π * ((0 : unitInterval) : ℝ)))
      from (hL _).trans (hB _ (hu 0)).symm)
    exact ⟨j, rot_eq_iff.2 hj⟩
  have hB' : (fun u : unitInterval => R j (L (1, u))) =
      fun u : unitInterval => B (2 * π * (u : ℝ)) := by
    refine cov.eq_of_comp_eq ((hRc j).comp (L.continuous.comp (by fun_prop)))
      (B.continuous.comp (by fun_prop)) (funext fun u => ?_) 0 hj
    simp only [Function.comp_apply, hR, hL, hB _ (hu u)]
    rfl
  have h1 : B (2 * π) = R (j + a) (L (1, 0)) := by
    have h := congrFun hB' 1
    rw [Icc.coe_one, mul_one, congrFun hends 1] at h
    rw [← h, hRR]
  have h2 : B (2 * π) = R (b + j) (L (1, 0)) := by
    rw [hBe, ← hRR]
    simp only [R] at hj ⊢
    rw [hj]
    simp [ζ]
  refine Int.modEq_iff_dvd.2 (dvd_of_rot_zpow_eq hζ hq (x := R (j + a) (L (1, 0))) ?_)
  show R (b - a) _ = _
  rw [hRR, show b - a + (j + a) = b + j by ring, ← h2, h1]

/-- The exponent of a loop is determined modulo `p`. -/
theorem HasExponent.modEq (hf : IsQuotientMap f) (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * π / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / p) ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    {γ : ℝ → X} (hγ : Continuous γ) (hper : γ (2 * π) = γ 0) {a b : ℤ}
    (ha : HasExponent f p q γ a) (hb : HasExponent f p q γ b) : a ≡ b [ZMOD p] :=
  ha.modEq_of_homotopy hf hp hq hfib (fun x => γ x.2) (hγ.comp continuous_snd) (fun _ => hper) hb

end FloerLinks.Greene

end
