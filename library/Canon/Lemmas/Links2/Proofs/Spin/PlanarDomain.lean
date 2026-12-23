/-
The spin structures of the plane and of its domains in the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Spin.SpinStructure
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.PlanarDomainSpin
import Canon.Published2.PlanarSpin

/-!
# The spin structures of the plane and of planar domains

The proofs give a spin structure to the plane and to each of its connected open subsets: a loop of
nonzero tangent vectors gets the parity of the loop of directions, read off from the double cover
`z ↦ z ^ 2` of the circle.  The official spin structure of an immersion in the complex plane takes
the parity of the winding number.

* Both parities agree: `Published2.Links.Spin.parity_eq_windingNumber`.
* The spin structure of a planar domain is that of its inclusion in the complex plane:
  `Published2.Links.Spin.spinStructureEquiv_domainSpin`.
* The spin structure of the plane is that of the identification `(a, b) ↦ a + b i`:
  `Published2.Links.Spin.spinStructureEquiv_spin`.
-/

open scoped Manifold ContDiff unitInterval Real
open Canon.Skein.PlaneSpin Manifold

noncomputable section

namespace Published2.Links.Spin

/-! ### The parity of a loop of the circle -/

/-- A homomorphism from the fundamental group of the circle to `{1, -1}` that takes the value `-1`
is the parity of the winding number. -/
theorem eq_windingNumber_of_eq_neg_one {x : Circle} (φ : FundamentalGroup Circle x →* ℤˣ)
    {g : FundamentalGroup Circle x} (hg : φ g = -1) :
    φ = (zpowersHom ℤˣ (-1)).comp (Circle.windingNumber x) := by
  let e := Circle.fundamentalGroupEquiv x
  have h1 : Circle.windingNumber x = e.toMonoidHom :=
    MonoidHom.ext fun γ => Circle.ofAdd_round_monodromy_exp x γ
  have h2 : φ.comp e.symm.toMonoidHom = zpowersHom ℤˣ (-1) := by
    refine MonoidHom.ext_mint ?_
    refine ((Int.units_eq_one_or _).resolve_left fun h => ?_).trans (by simp)
    have h3 : φ.comp e.symm.toMonoidHom = 1 := MonoidHom.ext_mint h
    have h4 : (φ.comp e.symm.toMonoidHom) (e g) = 1 := by rw [h3, MonoidHom.one_apply]
    rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulEquiv.symm_apply_apply, hg] at h4
    exact absurd h4 (by decide)
  rw [h1, ← h2]
  exact MonoidHom.ext fun γ => congrArg φ (e.symm_apply_apply γ).symm

/-- The parity of a loop of the circle, read off from the double cover `z ↦ z ^ 2`, is the parity of
its winding number. -/
theorem parity_eq_windingNumber (x : Circle) :
    Circle.parity x = (zpowersHom ℤˣ (-1)).comp (Circle.windingNumber x) :=
  eq_windingNumber_of_eq_neg_one _ (Circle.parity_conj_of_antipodal
    (PathConnectedSpace.somePath x (Circle.exp 0)) (Circle.loop 0 1) fun s t h => by
      show Circle.exp _ = -Circle.exp _
      rw [h, show (0 + ((1 : ℤ) : ℝ) * ((s : ℝ) + 1 / 2) * (2 * π) : ℝ) =
        (0 + ((1 : ℤ) : ℝ) * (s : ℝ) * (2 * π)) + π by ring, Circle.exp_add]
      refine Circle.ext ?_
      simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-! ### Planar domains -/

section Domains

local instance : Fact (Module.finrank ℝ (ℝ × ℝ) = 2) := ⟨by simp⟩

variable (U : TopologicalSpace.Opens (ℝ × ℝ))

/-- The inclusion `(a, b) ↦ a + b i` of an open subset of the plane in the complex plane. -/
def complexInclusion (p : U) : ℂ := Complex.equivRealProdCLM.symm p

/-- The inclusion of an open subset of the plane in the complex plane is smooth. -/
theorem contMDiff_complexInclusion :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 (complexInclusion U) :=
  Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_subtype_val

/-- The differential of the inclusion in the complex plane is that of the inclusion in the plane. -/
theorem mfderiv_complexInclusion (p : U) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (complexInclusion U) p =
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) p) :=
  ((Complex.equivRealProdCLM.symm.hasMFDerivAt (x := (p : ℝ × ℝ))).comp p
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

/-- The inclusion of an open subset of the plane in the complex plane is an immersion. -/
theorem injective_mfderiv_complexInclusion (p : U) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (complexInclusion U) p) := by
  rw [mfderiv_complexInclusion]
  exact Complex.equivRealProdCLM.symm.injective.comp
    ((Canon.ManifoldOrientation.isOrientationPreserving_restrict
      Canon.Skein.Torus.planeManifoldOrientation U).injective_mfderiv p)

variable {U}

/-- The direction of a tangent vector of a planar domain is that of its image in the complex
plane. -/
theorem direction_comp_pushTangent :
    direction.comp (pushTangent (U := U)) = PuncturedTangentBundle.planeDirection
      (complexInclusion U) (contMDiff_complexInclusion U)
      (injective_mfderiv_complexInclusion U) := by
  refine ContinuousMap.ext fun v => Circle.ext ?_
  rw [PuncturedTangentBundle.coe_planeDirection]
  have h : PuncturedTangentBundle.planeVector (complexInclusion U) v =
      Complex.equivRealProdCLM.symm (pushTangent v).1.2 :=
    congrArg (fun L => L v.1.2) (mfderiv_complexInclusion U v.1.1)
  rw [h]
  rfl

/-- **The spin structure of a planar domain** in the proofs is the official spin structure of its
inclusion in the complex plane. -/
theorem spinStructureEquiv_domainSpin [PathConnectedSpace U]
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) U) :
    spinStructureEquiv v₀ (domainSpin v₀) = PlanarSpin.spinStructure (complexInclusion U)
      (contMDiff_complexInclusion U) (injective_mfderiv_complexInclusion U) v₀ := by
  refine Surface.SpinStructureB.ext ?_
  show (Circle.parity ((direction.comp pushTangent) v₀)).comp
    (FundamentalGroup.map (direction.comp pushTangent) v₀) = _
  rw [direction_comp_pushTangent, parity_eq_windingNumber]
  rfl

/-! ### The plane -/

/-- The identification `(a, b) ↦ a + b i` of the plane with the complex plane is smooth. -/
theorem contMDiff_complexPlane :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 Complex.equivRealProdCLM.symm :=
  Complex.equivRealProdCLM.symm.contDiff.contMDiff

/-- The identification `(a, b) ↦ a + b i` of the plane with the complex plane is its own
differential. -/
theorem mfderiv_complexPlane (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Complex.equivRealProdCLM.symm p =
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :=
  (Complex.equivRealProdCLM.symm.hasMFDerivAt (x := p)).mfderiv

/-- The identification of the plane with the complex plane is an immersion. -/
theorem injective_mfderiv_complexPlane (p : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Complex.equivRealProdCLM.symm p) := by
  rw [mfderiv_complexPlane]
  exact Complex.equivRealProdCLM.symm.injective

/-- The direction of a tangent vector of the plane is that of its image in the complex plane. -/
theorem direction_eq_planeDirection :
    direction = PuncturedTangentBundle.planeDirection Complex.equivRealProdCLM.symm
      contMDiff_complexPlane injective_mfderiv_complexPlane := by
  refine ContinuousMap.ext fun v => Circle.ext ?_
  rw [PuncturedTangentBundle.coe_planeDirection]
  have h : PuncturedTangentBundle.planeVector Complex.equivRealProdCLM.symm v =
      Complex.equivRealProdCLM.symm v.1.2 :=
    congrArg (fun L => L v.1.2) (mfderiv_complexPlane v.1.1)
  rw [h]
  rfl

/-- **The spin structure of the plane** in the proofs is the official spin structure of the
identification with the complex plane. -/
theorem spinStructureEquiv_spin :
    spinStructureEquiv base spin = PlanarSpin.spinStructure Complex.equivRealProdCLM.symm
      contMDiff_complexPlane injective_mfderiv_complexPlane base := by
  refine Surface.SpinStructureB.ext ?_
  show (Circle.parity (direction base)).comp (FundamentalGroup.map direction base) = _
  rw [direction_eq_planeDirection, parity_eq_windingNumber]
  rfl

end Domains

end Published2.Links.Spin

end
