/-
A full turn of the solid torus acting on its coloured core.
-/
import Canon.Lemmas.Skein.CoreTwistChebyshev
import Canon.Lemmas.Skein.LensSpace.ShellKernel
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Surface.TorusOrientation
import Canon.WRT.Bracket

/-!
# A full turn of the solid torus

The full turn of the open solid torus `(S¹ × ℝ) × ℝ` turns the disc over the point `l` of the circle
by `l`.  In the Kauffman bracket skein module it multiplies the Chebyshev polynomial `S_n` of the
core by `μ_n = (-1)ⁿ A^(n(n+2))`.

## Main results

* `FurtherTheory.TwistEigenvalue.solidTurn`: the full turn, a diffeomorphism.
* `FurtherTheory.TwistEigenvalue.map_solidTurn_aeval_S`: its eigenvalues on the coloured cores.
-/

open Set Function Polynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- The map of the open solid torus `(S¹ × ℝ) × ℝ` which turns the disc over `l` by `l ^ k`. -/
def solidTurnMap (k : ℤ) (x : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((x.1.1, (((x.1.1 ^ k : Circle) : ℂ) * ⟨x.1.2, x.2⟩).re),
    (((x.1.1 ^ k : Circle) : ℂ) * ⟨x.1.2, x.2⟩).im)

/-- The turns compose as the integers add up. -/
theorem solidTurnMap_solidTurnMap (k m : ℤ) (x : (Circle × ℝ) × ℝ) :
    solidTurnMap k (solidTurnMap m x) = solidTurnMap (k + m) x := by
  simp only [solidTurnMap, Complex.eta, ← mul_assoc, ← Circle.coe_mul, ← zpow_add]

/-- The turns are smooth. -/
theorem contMDiff_solidTurnMap (k : ℤ) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (solidTurnMap k) := by
  have h1 : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
      fun x : (Circle × ℝ) × ℝ => x.1.1 := contMDiff_fst.comp contMDiff_fst
  have h2 : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun x : (Circle × ℝ) × ℝ => (⟨x.1.2, x.2⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff (n := ∞)).comp
      ((contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd)
  have h3 : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun x : (Circle × ℝ) × ℝ => ((x.1.1 ^ k : Circle) : ℂ) * ⟨x.1.2, x.2⟩ :=
    (contDiff_mul.contMDiff (n := ∞)).comp (((PlanarDomain.contMDiff_coe_circle.comp
      (Torus.contMDiff_circle_zpow k)).comp h1).prodMk_space h2)
  exact (h1.prodMk ((Complex.reCLM.contDiff.contMDiff (n := ∞)).comp h3)).prodMk
    ((Complex.imCLM.contDiff.contMDiff (n := ∞)).comp h3)

/-- The full turn of the open solid torus `(S¹ × ℝ) × ℝ`: the disc over the point `l` of the
circle is turned by `l`. -/
def solidTurn : ((Circle × ℝ) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ),
    ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ ((Circle × ℝ) × ℝ) where
  toFun := solidTurnMap 1
  invFun := solidTurnMap (-1)
  left_inv x := by
    rw [solidTurnMap_solidTurnMap]
    simp [solidTurnMap]
  right_inv x := by
    rw [solidTurnMap_solidTurnMap]
    simp [solidTurnMap]
  contMDiff_toFun := contMDiff_solidTurnMap 1
  contMDiff_invFun := contMDiff_solidTurnMap (-1)

/-- Around the core the full turn is a shear of the torus. -/
theorem solidTurn_comp_shell :
    solidTurn ∘ Lens.shell = Lens.shell ∘ Prod.map (Torus.linMap 1 0 (-1) 1) id := by
  funext x
  obtain ⟨⟨l, m⟩, t⟩ := x
  generalize hr : Real.exp t = r
  have h : ((l : Circle) : ℂ) * ⟨r * (m : ℂ).re, -(r * (m : ℂ).im)⟩ =
      ⟨r * ((l⁻¹ * m : Circle) : ℂ).re, -(r * ((l⁻¹ * m : Circle) : ℂ).im)⟩ := by
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp <;> ring
  show solidTurnMap 1 _ = _
  simp only [solidTurnMap, Lens.shell, Torus.linMap, Function.comp_apply, Prod.map_apply, zpow_one,
    zpow_zero, mul_one, zpow_neg, id, hr, h]

/-- The full turn preserves the orientation of the solid torus. -/
theorem preserves_solidTurn :
    (thickenedOrientation annulusOrientation).Preserves (thickenedOrientation annulusOrientation)
      solidTurn := by
  have : PreconnectedSpace ((Circle × ℝ) × ℝ) := by
    have := Circle.connectedSpace
    infer_instance
  have hσ := preserves_prodMap_id_of_contMDiff (Torus.contMDiff_linMap 1 0 (-1) 1)
    (Surface.preserves_torusOrientation_linMap (a := 1) (b := 0) (c := -1) (d := 1) (by norm_num))
  have hs : MDifferentiable _ _ Lens.shell := Lens.contMDiff_shell.mdifferentiable (by simp)
  have h0 : (thickenedOrientation annulusOrientation).PreservesAt
      (thickenedOrientation annulusOrientation) solidTurn (Lens.shell ((1, 1), 0)) := by
    refine Manifold.Orientation.PreservesAt.of_comp_right (Lens.preserves_shell _) ?_
      (solidTurn.contMDiff.mdifferentiableAt (by simp)) (hs _)
    rw [solidTurn_comp_shell]
    exact (Lens.preserves_shell _).comp (hσ _) (hs _)
      ((contMDiff_prodMap_id (Torus.contMDiff_linMap 1 0 (-1) 1)).mdifferentiableAt (by simp))
  exact fun x => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun y _ => solidTurn.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)

/-- The core of the open solid torus. -/
def core : Set (Circle × ℝ) := range fun a : Circle => (a, (0 : ℝ))

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The polynomials in the longitude go to the polynomials in the core. -/
theorem map_shell_aeval (P : R[X]) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation annulusOrientation) R A Lens.shell
        (aeval (torusThreaded R A (1, 0)) P) =
      aeval (curveClass annulusOrientation R A core) P := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Lens.map_shell_torusThreaded_one_zero_pow]
  rfl

/-- **The eigenvalues of the full turn.**  It multiplies the core coloured by the Chebyshev
polynomial `S_n` by `μ_n = (-1)ⁿ A^(n(n+2))`. -/
theorem map_solidTurn_aeval_S (n : ℕ) :
    SkeinModule.map (thickenedOrientation annulusOrientation)
        (thickenedOrientation annulusOrientation) R A solidTurn
        (aeval (curveClass annulusOrientation R A core) (Chebyshev.S R n)) =
      ((WRT.twistFactor A n : Rˣ) : R) •
        aeval (curveClass annulusOrientation R A core) (Chebyshev.S R n) := by
  have hσ := Torus.contMDiff_linMap 1 0 (-1) 1
  have hσo := Surface.preserves_torusOrientation_linMap (a := 1) (b := 0) (c := -1) (d := 1)
    (by norm_num)
  have hσi : Injective (Torus.linMap 1 0 (-1) 1) :=
    LeftInverse.injective (Torus.linMap_inverse_left (by norm_num))
  obtain ⟨⟨Υ, ⟨-, hΥ⟩, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  obtain ⟨Φ, hΦ⟩ := Lens.exists_linearEquiv_solidTorusSkein R A Υ hΥ
  have hm : ∀ m : ℤ, SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation annulusOrientation) R A Lens.shell
      (aeval (torusThreaded R A (1, m)) (Chebyshev.S R n)) =
      Φ (solidTorusClass R A (aeval (QuantumTorus.threaded A detForm (1, m))
        (Chebyshev.S R n))) := fun m => by
    rw [← hΦ, ← Polynomial.aeval_algHom_apply Υ, hΥ]
    rfl
  have hmap : SkeinAlgebra.mapAlgHom (R := R) (A := A) hσ hσi hσo (torusThreaded R A (1, 0)) =
      torusThreaded R A (1, -1) := by
    rw [torusThreaded_of_isCoprime R A isCoprime_one_left,
      torusThreaded_of_isCoprime R A isCoprime_one_left,
      SkeinAlgebra.mapAlgHom_curveClass hσ hσi hσo
        (coe_ofSet_torusCurve_prod_Icc isCoprime_one_left (by norm_num))]
    congr 1
    exact Torus.linMap_image_range_slopeMap 1 0 (-1) 1 1 0
  rw [← map_shell_aeval, ← LinearMap.comp_apply,
    ← SkeinModule.map_comp solidTurn.contMDiff solidTurn.injective preserves_solidTurn
      Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell, solidTurn_comp_shell,
    SkeinModule.map_comp Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell
      (contMDiff_prodMap_id hσ) (hσi.prodMap injective_id)
      (preserves_prodMap_id_of_contMDiff hσ hσo), LinearMap.comp_apply]
  have h := Polynomial.aeval_algHom_apply (SkeinAlgebra.mapAlgHom (R := R) (A := A) hσ hσi hσo)
    (torusThreaded R A (1, 0)) (Chebyshev.S R n)
  rw [hmap] at h
  refine (congrArg _ h.symm).trans ?_
  rw [hm, hm, solidTorusClass_aeval_threaded_one_chebyshevS, map_smul, neg_neg, zpow_one]
  rfl

end FurtherTheory.TwistEigenvalue
