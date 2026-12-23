/-
The operator on differentials dual to the gluing map.
-/
import Canon.Lemmas.Kleinian.Gluing.Differentials
import Canon.Lemmas.Kleinian.Gluing.GluingMap
import Canon.Lemmas.Kleinian.Gluing.SetupTiling
import Canon.Lemmas.Kleinian.QuadraticDifferential.MassNorm

/-!
# The differentials at a point and the operator of the gluing map

At a point of the product of the spaces the differentials are the families of invariant
differentials of the deformed domains, with the sum of the masses as norm, paired with the
coefficients by integration over fundamental sets.  The Poincaré series carry those at the image
of a point to those at the point, transpose to the gluing map in the parameters.

## Main definitions

* `Kleinian.Gluing.Setup.fundamentalSet`: a fundamental set of a deformed domain.
* `Kleinian.Gluing.Setup.Differentials`: the differentials at a point.
* `Kleinian.Gluing.Setup.pairing`: their pairing with coefficients.
* `Kleinian.Gluing.Setup.gluingOperator`: the operator.

## Main results

* `Kleinian.Gluing.Setup.norm_gluingOperator_le`: it does not increase norms.
* `Kleinian.Gluing.Setup.pairing_gluingCoefficient`: it is the transpose.
* `Kleinian.Gluing.Setup.eventually_dist_param_le_pairing`: the pairing gives the distance.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning Kleinian.PoincareSeries
  Kleinian.QuadraticDifferential

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J} (hS : S.IsValid)
  (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
  (hdisc : ∀ i, DiscreteTopology (S.frame i).group)

/-- A fundamental set of a deformed domain. -/
def fundamentalSet {i : I} (x : Deformation (S.frame i)) : Set ℂ :=
  (exists_isTiling hS hQ hdisc x).choose

/-- It is one. -/
theorem isTiling_fundamentalSet {i : I} (x : Deformation (S.frame i)) :
    IsTiling (fun b : x.deformedGroup => planeMap b) x.domain (fundamentalSet hS hQ hdisc x) :=
  (exists_isTiling hS hQ hdisc x).choose_spec

attribute [local instance] Deformation.countable_deformedGroup

variable [∀ i, Countable (S.frame i).group]

/-- The differentials at a point of the product of the spaces. -/
abbrev Differentials (w : ∀ i, Space (S.frame i)) : Type _ :=
  PiLp 1 fun i => MassSpace (isTiling_fundamentalSet hS hQ hdisc (w i).rep)

variable {hS hQ hdisc}

omit [∀ i, Countable (S.frame i).group] in
/-- A differential of the family is invariant. -/
theorem Differentials.mem {w : ∀ i, Space (S.frame i)} (φ : Differentials hS hQ hdisc w) (i : I) :
    (φ i).val ∈ invariantDifferentials (fun b : (w i).rep.deformedGroup => planeMap b)
      (w i).rep.domain (fundamentalSet hS hQ hdisc (w i).rep) :=
  (φ i).property

variable [Fintype I]

/-- The pairing of coefficients with differentials. -/
def pairing {w : ∀ i, Space (S.frame i)} (v : ∀ i, coefficientSpace (w i).rep)
    (φ : Differentials hS hQ hdisc w) : ℂ :=
  ∑ i, ∫ z in fundamentalSet hS hQ hdisc (w i).rep,
    (v i : Lp ℂ ⊤ (volume : Measure ℂ)) z * (φ i).val z

omit [Fintype I] [∀ i, Countable (S.frame i).group] in
variable [Finite J] in
/-- The glued differentials at a point from those at its image. -/
theorem glued_mem {w : ∀ i, Space (S.frame i)}
    (φ : Differentials hS hQ hdisc (gluingMap hS w)) (i : I) :
    (φ i).val ∈ invariantDifferentials (fun b : (gluedRep hS w i).deformedGroup => planeMap b)
      (gluedRep hS w i).domain (fundamentalSet hS hQ hdisc (gluingMap hS w i).rep) :=
  Deformation.mem_invariantDifferentials_congr
    (Space.mk_eq_mk.1 (Space.mk_rep (gluingMap hS w i))) (φ.mem i)

omit [Fintype I] [∀ i, Countable (S.frame i).group] in
variable [Finite J] in
/-- The fundamental set at the image is one for the glued representative. -/
theorem isTiling_gluedRep (w : ∀ i, Space (S.frame i)) (i : I) :
    IsTiling (fun b : (gluedRep hS w i).deformedGroup => planeMap b) (gluedRep hS w i).domain
      (fundamentalSet hS hQ hdisc (gluingMap hS w i).rep) :=
  Deformation.isTiling_congr (Space.mk_eq_mk.1 (Space.mk_rep (gluingMap hS w i)))
    (isTiling_fundamentalSet hS hQ hdisc _)

variable [Fintype J]

omit [Fintype I] in
/-- The image on one domain. -/
private def imageOn (w : ∀ i, Space (S.frame i))
    (φ : Differentials hS hQ hdisc (gluingMap hS w)) (k : I) :
    MassSpace (isTiling_fundamentalSet hS hQ hdisc (w k).rep) :=
  ⟨(isGlued_gluedRep hS w).glueSeries hS (fun i => (φ i).val) k,
    IsGlued.glueSeries_mem hS (isGlued_gluedRep hS w)
      (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep) (isTiling_gluedRep w)
      (glued_mem φ) k⟩

omit [Fintype I] in
private theorem imageOn_add (w : ∀ i, Space (S.frame i))
    (φ ψ : Differentials hS hQ hdisc (gluingMap hS w)) (k : I) :
    imageOn w (φ + ψ) k = imageOn w φ k + imageOn w ψ k := by
  refine Subtype.ext ?_
  have h : (fun i => ((φ + ψ) i).val) = (fun i => (φ i).val) + fun i => (ψ i).val := by
    funext i
    rw [PiLp.add_apply, MassSpace.val_add]
    rfl
  show (isGlued_gluedRep hS w).glueSeries hS (fun i => ((φ + ψ) i).val) k = _
  rw [h]
  exact IsGlued.glueSeries_add hS (isGlued_gluedRep hS w)
    (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep) (isTiling_gluedRep w)
    (glued_mem φ) (glued_mem ψ) k

omit [Fintype I] in
private theorem imageOn_smul (w : ∀ i, Space (S.frame i)) (c : ℂ)
    (φ : Differentials hS hQ hdisc (gluingMap hS w)) (k : I) :
    imageOn w (c • φ) k = c • imageOn w φ k := by
  refine Subtype.ext ?_
  have h : (fun i => ((c • φ) i).val) = c • fun i => (φ i).val := by
    funext i
    rw [PiLp.smul_apply, MassSpace.val_smul]
    rfl
  show (isGlued_gluedRep hS w).glueSeries hS (fun i => ((c • φ) i).val) k = _
  rw [h]
  exact IsGlued.glueSeries_smul hS (isGlued_gluedRep hS w) c k

/-- **The operator of Poincaré series** from the image of a point to the point. -/
def gluingOperator (w : ∀ i, Space (S.frame i)) :
    Differentials hS hQ hdisc (gluingMap hS w) →ₗ[ℂ] Differentials hS hQ hdisc w where
  toFun φ := WithLp.toLp 1 (imageOn w φ)
  map_add' φ ψ := PiLp.ext fun k => imageOn_add w φ ψ k
  map_smul' c φ := PiLp.ext fun k => imageOn_smul w c φ k

omit [Fintype I] in
/-- Its value. -/
theorem gluingOperator_apply_val (w : ∀ i, Space (S.frame i))
    (φ : Differentials hS hQ hdisc (gluingMap hS w)) (k : I) :
    (gluingOperator w φ k).val =
      (isGlued_gluedRep hS w).glueSeries hS (fun i => (φ i).val) k :=
  rfl

omit [Fintype J] in
/-- The norm is the sum of the masses. -/
theorem norm_differentials {w : ∀ i, Space (S.frame i)} (φ : Differentials hS hQ hdisc w) :
    ‖φ‖ = ∑ i, mass (φ i).val (fundamentalSet hS hQ hdisc (w i).rep) :=
  PiLp.norm_eq_of_L1 φ

/-- **It does not increase norms.** -/
theorem norm_gluingOperator_le {w : ∀ i, Space (S.frame i)}
    (φ : Differentials hS hQ hdisc (gluingMap hS w)) : ‖gluingOperator w φ‖ ≤ ‖φ‖ := by
  rw [norm_differentials, norm_differentials]
  exact IsGlued.sum_mass_glueSeries_le hS (isGlued_gluedRep hS w)
    (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep) (isTiling_gluedRep w) (glued_mem φ)

omit [Fintype J] in
/-- The pairing is bounded. -/
theorem norm_pairing_le {w : ∀ i, Space (S.frame i)} (v : ∀ i, coefficientSpace (w i).rep)
    (φ : Differentials hS hQ hdisc w) : ‖pairing v φ‖ ≤ ‖v‖ * ‖φ‖ := by
  rw [norm_differentials, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mass, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((φ.mem i).2.1.norm).const_mul _) ?_
  filter_upwards [ae_restrict_of_ae (ae_norm_coeFn_le (v i : Lp ℂ ⊤ (volume : Measure ℂ)))]
    with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hz.trans (norm_le_pi_norm v i)) (norm_nonneg _)

/-- **The transpose.** -/
theorem pairing_gluingCoefficient {w : ∀ i, Space (S.frame i)}
    (v : ∀ i, coefficientSpace (w i).rep) (φ : Differentials hS hQ hdisc (gluingMap hS w)) :
    pairing (gluingCoefficient hS w v) φ = pairing v (gluingOperator w φ) :=
  IsGlued.sum_setIntegral_glueSeries hS (isGlued_gluedRep hS w)
    (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep) (isTiling_gluedRep w) (glued_mem φ)
    (isCarried_gluingCoefficient hS w v)

omit [Fintype J] in
/-- **The pairing gives the infinitesimal distance.** -/
theorem eventually_dist_param_le_pairing [Countable J] (w : ∀ i, Space (S.frame i)) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ μ in 𝓝 (0 : ∀ i, coefficientSpace (w i).rep), ∀ b ≥ (0 : ℝ),
      (∀ φ : Differentials hS hQ hdisc w, ‖pairing μ φ‖ ≤ b * ‖φ‖) →
      dist (fun i => param (w i).rep (μ i)) w ≤ b + η * ‖μ‖ := by
  classical
  filter_upwards [eventually_dist_param_pi_le hS hQ w
    (F := fun i => fundamentalSet hS hQ hdisc (w i).rep)
    (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep) hη] with μ hμ b hb hpair
  refine hμ b hb fun i φ hφ => ?_
  let ψ : MassSpace (isTiling_fundamentalSet hS hQ hdisc (w i).rep) := ⟨φ, hφ⟩
  have h := hpair (PiLp.single 1 i ψ)
  rw [PiLp.norm_single, norm_eq_mass] at h
  rwa [pairing, Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
    (fun hi => absurd (Finset.mem_univ i) hi), PiLp.single_eq_same] at h

end Kleinian.Gluing.Setup
