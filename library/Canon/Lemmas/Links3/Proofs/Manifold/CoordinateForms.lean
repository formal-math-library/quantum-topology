import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Atlas
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FormBasic

/-!
# Forms in real coordinates and alternating forms

The proof of the Hodge-Riemann relations works with forms on `ℂ^d` given by their coefficients at
the sets of real coordinates.  These coefficients are those of families of alternating forms, one
in each degree, and the exterior derivative of the proof is the official one in every degree and
every chart.

## Main definitions

* `Published3.Links.CoordinateForms.alternating`: the alternating form in one degree.

## Main results

* `Published3.Links.CoordinateForms.exists_alternating_equiv`: coefficients are families of
  alternating forms.
* `Published3.Links.CoordinateForms.alternating_extD`: the exterior derivatives agree.
-/

open scoped Manifold ContDiff

open HodgeRiemann HodgeRiemann.Form

noncomputable section

namespace Published3.Links.CoordinateForms

variable {d : ℕ}

/-- The real basis of `ℂ^d` whose coordinates are the real and imaginary parts. -/
def coordBasis (d : ℕ) : Module.Basis (Coord d) ℝ (Fin d → ℂ) :=
  .ofEquivFun (coordEquiv d)

/-- The covector of `ℂ^d` with the given coefficients at the real coordinates. -/
def covector (d : ℕ) : (Coord d → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin d → ℂ) :=
  (coordBasis d).dualBasis.equivFun.symm

/-- The coordinate covectors are the real and imaginary parts. -/
theorem covector_single (a : Coord d) (v : Fin d → ℂ) :
    covector d (Pi.single a 1) v = coordFun a v := by
  have h : covector d (Pi.single a 1) = (coordBasis d).coord a := by
    rw [covector, Module.Basis.equivFun_symm_apply]
    simp [Pi.single_apply]
  rw [h, Module.Basis.coord_apply, ← Module.Basis.equivFun_apply, coordBasis,
    Module.Basis.equivFun_ofEquivFun]
  rfl

/-- The alternating form of degree `q` given by the coefficients of a form at the sets of `q` real
coordinates. -/
def alternating (q : ℕ) : Form d →ₗ[ℝ] (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ :=
  LinearMap.proj q ∘ₗ ExteriorAlgebra.toForms (covector d) ∘ₗ
    (exteriorAlgEquiv d).symm.toLinearMap

/-- Coefficients of forms are families of alternating forms, one in each degree. -/
theorem exists_alternating_equiv (d : ℕ) :
    ∃ e : Form d ≃ₗ[ℝ] ((q : ℕ) → (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ), ∀ f q, e f q = alternating q f :=
  ⟨(exteriorAlgEquiv d).symm.toLinearEquiv.trans
    (ExteriorAlgebra.formsEquiv (covector d) (coordBasis d)), fun _ _ => rfl⟩

/-- The coefficient of a form at a set of coordinates is the value of its alternating form on the
vectors of these coordinates in increasing order. -/
theorem alternating_apply_coordVec {q : ℕ} (f : Form d) (t : Set.powersetCard (Coord d) q) :
    alternating q f (coordVec ∘ Set.powersetCard.ofFinEmbEquiv.symm t) = f t := by
  have hb : ExteriorAlgebra.dualWBasis (covector d) (coordBasis d) = Pi.basisFun ℝ (Coord d) := by
    refine Module.Basis.eq_of_apply_eq fun a => (covector d).injective ?_
    simp [ExteriorAlgebra.dualWBasis, covector]
  have hv : (coordVec : Coord d → Fin d → ℂ) = coordBasis d := funext fun a => by
    rw [coordBasis, Module.Basis.coe_ofEquivFun]
    simp [coordEquiv]
  have hf : (exteriorAlgEquiv d).symm f =
      ∑ s, f s • (Pi.basisFun ℝ (Coord d)).ExteriorAlgebra s :=
    (Pi.basisFun ℝ (Coord d)).ExteriorAlgebra.equivFun_symm_apply f
  change ExteriorAlgebra.toForms (covector d) ((exteriorAlgEquiv d).symm f) q _ = _
  rw [hf, hv, ← hb, map_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_eq_single (t : Finset (Coord d)) (fun s _ hs => ?_)
    fun h => absurd (Finset.mem_univ _) h]
  · simp [ExteriorAlgebra.toForms_basis_apply]
  · simp [ExteriorAlgebra.toForms_basis_apply, hs]

/-- The product with a coordinate covector is the wedge product. -/
theorem alternating_coordForm_mul (q : ℕ) (a : Coord d) (f : Form d) (v : Fin (q + 1) → Fin d → ℂ) :
    alternating (q + 1) (coordForm a * f) v =
      ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * coordFun a (v i) *
        alternating q f (i.removeNth v) := by
  have h : (exteriorAlgEquiv d).symm (coordForm a * f) =
      ExteriorAlgebra.ι ℝ (Pi.single a 1) * (exteriorAlgEquiv d).symm f := by
    rw [map_mul, coordForm_eq, AlgEquiv.symm_apply_apply]
  refine (congrArg (fun w => ExteriorAlgebra.toForms (covector d) w (q + 1) v) h).trans ?_
  rw [ExteriorAlgebra.toForms_ι_mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [covector_single]; rfl

/-- **The exterior derivatives agree**: in every chart, the alternating forms of the exterior
derivative of a family of fields of forms are the official exterior derivatives of the alternating
forms of the family. -/
theorem alternating_extD {ι : Type} [Fintype ι] (f : ι → (Fin d → ℂ) → Form d) (σ : ι)
    (z : Fin d → ℂ) (hf : DifferentiableAt ℝ (f σ) z) (q : ℕ) :
    alternating (q + 1) (ChartAtlas.extD f σ z) =
      Manifold.extDeriv 𝓘(ℝ, Fin d → ℂ) (fun z => alternating q (f σ z)) z := by
  let L : Form d →L[ℝ] (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ := (alternating q).toContinuousLinearMap
  have hL : DifferentiableAt ℝ (fun z => alternating q (f σ z)) z :=
    L.differentiableAt.comp z hf
  rw [Manifold.extDeriv_self]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [extDeriv_apply hL]
  have hd : ∀ (w : Fin q → Fin d → ℂ) (u : Fin d → ℂ),
      fderiv ℝ (fun z => alternating q (f σ z) w) z u = alternating q (fderiv ℝ (f σ) z u) w := by
    intro w u
    let Lw : Form d →L[ℝ] ℝ :=
      ({ toFun := fun g => alternating q g w
         map_add' := fun g g' => by simp
         map_smul' := fun c g => by simp } : Form d →ₗ[ℝ] ℝ).toContinuousLinearMap
    exact congrArg (· u) (Lw.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => by rw [hd]).symm
  have h0 : ChartAtlas.extD f σ z = ∑ a, coordForm a * fderiv ℝ (f σ) z (coordVec a) := rfl
  rw [h0, map_sum, ContinuousAlternatingMap.sum_apply]
  simp only [alternating_coordForm_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : fderiv ℝ (f σ) z (v i) = ∑ a, coordFun a (v i) • fderiv ℝ (f σ) z (coordVec a) := by
    conv_lhs => rw [← sum_coordFun (v i)]
    simp only [map_sum, map_smul]
  rw [hs, map_sum, ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul, mul_assoc]
  simp

end Published3.Links.CoordinateForms
