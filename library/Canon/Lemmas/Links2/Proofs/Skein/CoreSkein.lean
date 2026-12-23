/-
Polynomials in the core of the solid torus, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Lemmas.Links2.Proofs.Skein.GluingEpimorphism
import Canon.Lemmas.Skein.LensSpace.ShellKernel
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.TwoCores
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.ThreeTubes
import Canon.Skein.SolidTorusPolynomial

/-!
# Polynomials in the core of the solid torus

`Canon.Skein.coreSkeinOf` sends a polynomial to a skein of the open solid torus: the `k`-th power
of the variable goes to `k` parallel copies of the core.  The official identification of the skein
module of the solid torus with the polynomials, `Skein.solidTorusPolynomialEquiv`, is its inverse.

## Main results

* `Published2.Links.Skein.torusSkeinEquiv_threaded`: the curves of the torus.
* `Published2.Links.Skein.solidTorusPolynomialEquiv_coreSkeinOf`
* `Published2.Links.Skein.coreSkeinOf_eq_symm`
-/

open Polynomial Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein _root_.Skein.OtherBridge GluingEpimorphism

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The identity of the torus does not change the class of a curve. -/
private theorem mapAlgEquiv_refl_curveClass
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Canon.Torus}
    (ho : o = Surface.torusOrientation) (C : Set Canon.Torus)
    (hp : o.Preserves Surface.torusOrientation
      (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞)) :
    SkeinAlgebra.mapAlgEquiv (R := R) (A := A) (Diffeomorph.refl _ _ _) hp (curveClass o R A C) =
      curveClass Surface.torusOrientation R A C := by
  subst ho
  exact (LinearMap.congr_fun (congrArg (SkeinModule.map _ _ R A) Prod.map_id) _).trans
    (LinearMap.congr_fun SkeinModule.map_id _)

/-- The comparison of the skein algebras of the torus preserves the curves of a primitive slope. -/
theorem torusSkeinEquiv_threaded {p q : ℤ} (h : IsCoprime p q) :
    torusSkeinEquiv R A (Canon.Skein.Torus.threaded A p q) = torusThreaded R A (p, q) := by
  rw [Canon.Skein.Torus.threaded_of_isCoprime A p q h, torusThreaded_of_isCoprime R A h]
  have hr : (Canon.Skein.Torus.curve 1 p q h).range = torusCurve p q := by
    rw [← range_slopeParam_eq_torusCurve]
    exact congrArg range (funext fun t => by
      simp [Canon.Skein.Torus.curve, Canon.Skein.Torus.line, Torus.slopeParam])
  rw [← hr, ← mapAlgEquiv_refl_curveClass R A ofOther_torusOrientation _ preserves_torus_refl]
  exact congrArg (SkeinAlgebra.mapAlgEquiv (Diffeomorph.refl _ _ _) preserves_torus_refl)
    (algEquivOfThickens_skein (Manifold.Orientation.ofOther Canon.Skein.Torus.orientation) _
      (skeinModuleEquiv_mk _ finrank_thickTorus R A) (Canon.Skein.Torus.curve 1 p q h))

/-- Polynomials in the core come from polynomials in the longitude of the torus around it. -/
theorem coreSkeinOf_eq_leftShellMap (g : R[X]) :
    Canon.Skein.coreSkeinOf R A g = Canon.LensSpace.leftShellMap ⟨1, 0, 0, -1, by norm_num⟩ R A
      (aeval (Canon.Skein.Torus.threaded A 1 0) g) := by
  have h := Canon.LensSpace.leftShellMap_aeval (G := ⟨1, 0, 0, -1, by norm_num⟩) (A := A) g
  rw [Canon.SolidTorus.threadEach_coreLink] at h
  exact h.symm

/-- Officially the powers of the core are the powers of the variable. -/
theorem solidTorusPolynomialEquiv_core_pow {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    solidTorusPolynomialEquiv R A hε
      (curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) ^ k) = X ^ k := by
  rw [← mk_eq_annulus_core_pow_of_coe_eq R A (contDiff_heightScale ε) (deriv_heightScale_pos hε) k
    (S := solidTorusCoreCopies hε k) rfl]
  exact (existsUnique_linearEquiv_mk_solidTorus_copies R A hε fun _ => rfl).exists.choose_spec k

/-- The skein of a polynomial in the core is officially identified with that polynomial. -/
theorem solidTorusPolynomialEquiv_coreSkeinOf {ε : ℝ} (hε : 0 < ε) (g : R[X]) :
    solidTorusPolynomialEquiv R A hε (solidTorusSkeinEquiv R A (Canon.Skein.coreSkeinOf R A g)) =
      g := by
  rw [coreSkeinOf_eq_leftShellMap, leftShellMap_standard, ← aeval_algHom_apply,
    torusSkeinEquiv_threaded R A isCoprime_one_left]
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | monomial k c =>
    rw [aeval_monomial, ← Algebra.smul_def, map_smul, map_smul, gluingEpimorphism,
      Lens.map_shell_torusThreaded_one_zero_pow, solidTorusPolynomialEquiv_core_pow,
      smul_X_eq_monomial]

/-- **The skein `Canon.Skein.coreSkeinOf R A g` of a polynomial `g` in the core of the solid torus
is the one that the official identification `Skein.solidTorusPolynomialEquiv` of the skein module
with the polynomials sends to `g`**, over every ring, for every unit and width of the core. -/
theorem coreSkeinOf_eq_symm {ε : ℝ} (hε : 0 < ε) :
    Canon.Skein.coreSkeinOf R A =
      ((solidTorusSkeinEquiv R A).trans (solidTorusPolynomialEquiv R A hε)).symm.toLinearMap :=
  LinearMap.ext fun g => (LinearEquiv.eq_symm_apply _).2
    (solidTorusPolynomialEquiv_coreSkeinOf R A hε g)

end Published2.Links.Skein
