/-
The class of a loop of a lens space in the first homology.
-/
import Canon.Lemmas.Links2.DualKnot.LensClass
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.FurtherTheorems.BergeKnots.Loops
import Canon.FurtherTheorems.BergeKnots

/-!
# The class of a loop of a lens space in the first homology

A loop of `L(p, q)` is freely homotopic to `k` times the core exactly when it is homologous to `k`
times the core.

## Main results

* `FurtherTheorems.BergeKnots.hasCoreClass_iff_of_line`: the class, read from a line of the sphere.
* `FurtherTheorems.BergeKnots.exists_core`: the core as a closed curve.
* `FurtherTheorems.BergeKnots.hasCoreClass_iff_curveClass`: the class is the one in first homology.
-/

open Metric Manifold3 Manifold3.ComplexSphere StandardForms.Blanchfield
open Published2.Links.DualKnot (curveClass_eq_zsmul_iff)
open scoped Manifold ContDiff Real

namespace FurtherTheorems.BergeKnots

variable {p : ℕ} {q : ℤ}

/-- A loop whose line is moved by the `a`-th deck transformation has the class `q a`. -/
theorem hasCoreClass_iff_of_line (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    {Γ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hΓ : Continuous Γ) {a : ℤ}
    (h : ∀ t, Γ (t + 2 * π) = turn p q a (Γ t)) (k : ℤ) :
    HasCoreClass (fun t => LensSpace.mk p q (Γ t)) k ↔ q * a ≡ k [ZMOD p] := by
  obtain ⟨u, v, huv⟩ := id hq
  have hb : q * (v * k) ≡ k [ZMOD p] := Int.modEq_iff_dvd.2 ⟨u * k, by linear_combination -k * huv⟩
  have hc : Continuous fun t : ℝ => corePoint (k * t / p) :=
    continuous_rightPoint.comp (by fun_prop)
  refine ⟨fun ⟨F, h0, h1, hF⟩ => ?_, fun hk => exists_homotopy hp hq hΓ hc h (rightPoint_add hk)⟩
  exact ((modEq_of_homotopy hp hq hΓ hc h (rightPoint_add hb) F h0 h1 hF).mul_left q).trans hb

/-- The class of a loop matters modulo `p` only. -/
theorem hasCoreClass_of_modEq (hp : 0 < p) (hq : IsCoprime (p : ℤ) q) {γ : ℝ → LensSpace p q}
    {k l : ℤ} (h : HasCoreClass γ k) (hk : k ≡ l [ZMOD p]) : HasCoreClass γ l := by
  have ⟨F, h0, _, hF⟩ := h
  obtain ⟨Γ, a, hΓ, e, ha⟩ := exists_line hp hq (γ := γ) ((F.continuous.comp
    (by fun_prop : Continuous fun t : ℝ => ((0 : unitInterval), t))).congr h0) fun t => by
      rw [← h0, hF, h0]
  obtain rfl : (fun t => LensSpace.mk p q (Γ t)) = γ := funext e
  exact (hasCoreClass_iff_of_line hp hq hΓ ha l).2
    (((hasCoreClass_iff_of_line hp hq hΓ ha k).1 h).trans hk)

/-- The core `z = 0` is a closed curve. -/
theorem exists_core (hq : IsCoprime (p : ℤ) q) : ∃ b : C(Circle, LensSpace p q),
    ∀ t : ℝ, b (Circle.exp t) = LensSpace.mk p q (corePoint (t / p)) := by
  refine exists_circleMap (continuous_quotient_mk'.comp (continuous_rightPoint.comp (by fun_prop)))
    fun t => ?_
  obtain ⟨u, v, huv⟩ := hq
  have h := rightPoint_add (p := p) (q := q) (b := v) (k := 1)
    (Int.modEq_iff_dvd.2 ⟨u, by linear_combination -huv⟩) t
  rw [Int.cast_one, one_mul, one_mul] at h
  exact (congrArg _ h).trans (mk_turn v _)

/-- **The class of a closed curve is its class in the first homology**, counted in multiples of the
class of the core `b`. -/
theorem hasCoreClass_iff_curveClass (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    {b : C(Circle, LensSpace p q)}
    (hb : ∀ t : ℝ, b (Circle.exp t) = LensSpace.mk p q (corePoint (t / p)))
    (c : C(Circle, LensSpace p q)) (k : ℤ) :
    HasCoreClass (fun t => c (Circle.exp t)) k ↔ curveClass c = k • curveClass b := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp q hq
  obtain ⟨Γ, a, hΓ, h, ha⟩ := exists_line hp hq (γ := fun t => c (Circle.exp t)) (by fun_prop)
    fun t => congrArg c (Circle.exp_add_two_pi t)
  rw [← show (fun t => LensSpace.mk p q (Γ t)) = _ from funext h,
    hasCoreClass_iff_of_line hp hq hΓ ha]
  refine (curveClass_eq_zsmul_iff (I := 𝓡 3) ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩ hp
    (fun t => (hb t).trans (congrArg _ ?_)) ⟨fun s => Γ (2 * π * s), by fun_prop⟩ (fun s => h _)
    ?_).symm
  · exact Subtype.ext (by simp [corePoint, Published2.Links.DualKnot.corePoint, ComplexSphere.mk])
  · simpa using ha 0

end FurtherTheorems.BergeKnots
