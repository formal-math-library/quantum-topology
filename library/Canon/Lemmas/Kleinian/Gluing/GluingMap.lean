/-
The gluing map on the product of the spaces of deformations.
-/
import Canon.Lemmas.Kleinian.Gluing.GluedCoefficient
import Canon.Lemmas.Kleinian.Gluing.GluedUnique
import Canon.Lemmas.Kleinian.Teichmueller.Product

/-!
# The gluing map

A point of the product of the spaces goes to the classes of the deformations glued from its
representatives; the result depends only on the point.  The map does not increase distances and
reads in the parameters as carrying coefficients by gluing.

## Main definitions

* `Kleinian.Gluing.Setup.gluingMap`: the gluing map.
* `Kleinian.Gluing.Setup.gluingCoefficient`: the map of the parameters.

## Main results

* `Kleinian.Gluing.Setup.gluingMap_mk`: the value on classes.
* `Kleinian.Gluing.Setup.lipschitzWith_gluingMap`: it does not increase distances.
* `Kleinian.Gluing.Setup.gluingMap_param`: it in the parameters.
* `Kleinian.Gluing.Setup.exists_isGlued_of_isFixedPt`: what a fixed point gives.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller

namespace Kleinian.Gluing.Setup

variable {I J : Type*} [Fintype I] [Finite J] {S : Setup I J} (hS : S.IsValid)

/-- The deformations glued from the representatives of a point. -/
def gluedRep (w : ∀ i, Space (S.frame i)) : ∀ i, Deformation (S.frame i) :=
  (exists_isGlued hS fun i => (w i).rep).choose

omit [Fintype I] in
/-- They are glued from the representatives. -/
theorem isGlued_gluedRep (w : ∀ i, Space (S.frame i)) :
    S.IsGlued (fun i => (w i).rep) (gluedRep hS w) :=
  (exists_isGlued hS fun i => (w i).rep).choose_spec

/-- The gluing map. -/
def gluingMap (w : ∀ i, Space (S.frame i)) : ∀ i, Space (S.frame i) :=
  fun i => Space.mk (gluedRep hS w i)

omit [Fintype I] in
/-- **The value on classes.** -/
theorem gluingMap_mk {x z : ∀ i, Deformation (S.frame i)} (h : S.IsGlued x z) :
    gluingMap hS (fun i => Space.mk (x i)) = fun i => Space.mk (z i) :=
  funext fun i => Space.mk_eq_mk.2 <| IsGlued.equiv hS
    (fun i => Space.mk_eq_mk.1 (Space.mk_rep (Space.mk (x i)))) (isGlued_gluedRep hS _) h i

omit [Fintype I] in
/-- A fixed point is a family glued from an equivalent one. -/
theorem exists_isGlued_of_isFixedPt {w : ∀ i, Space (S.frame i)}
    (hw : IsFixedPt (gluingMap hS) w) :
    ∃ x z : ∀ i, Deformation (S.frame i), (∀ i, x i ≈ z i) ∧ S.IsGlued x z ∧
      ∀ i, Space.mk (x i) = w i :=
  ⟨fun i => (w i).rep, gluedRep hS w, fun i => Space.mk_eq_mk.1 ((Space.mk_rep (w i)).trans
    (congrFun hw i).symm), isGlued_gluedRep hS w, fun i => Space.mk_rep (w i)⟩

/-- Coefficients at a point carried by gluing, with the class they give. -/
theorem exists_carried_param {w : ∀ i, Space (S.frame i)}
    {v : ∀ i, coefficientSpace (w i).rep} (hv : ‖v‖ < 1) :
    ∃ u : ∀ i, coefficientSpace (gluedRep hS w i),
      IsCarried hS (fun i => (w i).rep) (gluedRep hS w) v u ∧ ‖u‖ ≤ ‖v‖ ∧
        gluingMap hS (fun i => param (w i).rep (v i)) = fun i => param (gluedRep hS w i) (u i) := by
  choose x' hx' hp using fun i => exists_param_eq_mk (v i) ((norm_le_pi_norm v i).trans_lt hv)
  obtain ⟨z', hz'⟩ := exists_isGlued hS x'
  obtain ⟨u, hu, hle, hparam⟩ := IsGlued.exists_isCarried hS (isGlued_gluedRep hS w) hz' hv hp
  refine ⟨u, hu, hle, ?_⟩
  simp only [hx', hparam]
  exact gluingMap_mk hS hz'

/-- **Gluing does not increase distances.** -/
theorem lipschitzWith_gluingMap : LipschitzWith 1 (gluingMap hS) := by
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [NNReal.coe_one, one_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set d := dist w w' + ε
  have hd : 0 ≤ d := by positivity
  choose y hy hq using fun i => Space.exists_mk_of_dist_lt (x := (w i).rep) (v := w' i) (d := d)
    (by rw [Space.mk_rep]; exact (dist_le_pi_dist w w' i).trans_lt (lt_add_of_pos_right _ hε))
  choose μ p hμ hb hp using fun i => (hq i).exists_coefficient
  have hmem : ∀ i, MemLp (μ i) ⊤ volume := fun i => memLp_top_of_bound (hμ i) _ (hb i)
  set v : ∀ i, coefficientSpace (w i).rep := fun i => ⟨(hmem i).toLp (μ i), fun a ha g hg => by
    filter_upwards [(hmem i).coeFn_toLp, beltramiPullback_congr_ae g (hmem i).coeFn_toLp,
      isInvariant_between (w i).rep (y i) hd (hμ i) (hb i) (hp i) a ha g hg] with z h1 h2 h3
    rw [h1, h2, h3]⟩ with hvdef
  have hv : ‖v‖ ≤ Real.tanh d := (pi_norm_le_iff_of_nonneg (tanh_nonneg hd)).2 fun i => by
    change ‖(hmem i).toLp (μ i)‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (hb i))).trans_eq (ENNReal.toReal_ofReal (tanh_nonneg hd))
  obtain ⟨u, -, hle, heq⟩ := exists_carried_param hS (hv.trans_lt (Real.tanh_lt_one d))
  have hwy : (fun i => param (w i).rep (v i)) = w' := funext fun i => by
    rw [← hy i]
    exact param_eq (v i) ((norm_le_pi_norm v i).trans_lt (hv.trans_lt (Real.tanh_lt_one d)))
      ⟨p i, (hp i).congr (ae_eq_refl _) ((hmem i).coeFn_toLp.mono fun z hz => by simp only [hvdef, hz])⟩
  rw [hwy] at heq
  rw [heq, dist_comm]
  refine (dist_pi_le_iff hd).2 fun i => ?_
  have hu : ‖u i‖ ≤ Real.tanh d := (norm_le_pi_norm u i).trans (hle.trans hv)
  refine (dist_param_le (u i) (hu.trans_lt (Real.tanh_lt_one d))).trans ?_
  exact (Real.artanh_le_artanh (by linarith [norm_nonneg (u i)]) (Real.tanh_lt_one d) hu).trans_eq
    (Real.artanh_tanh d)

omit [Fintype I] in
/-- The glued representative has the invariant coefficients of the image. -/
theorem coefficientSpace_gluedRep (w : ∀ i, Space (S.frame i)) (i : I) :
    coefficientSpace (gluedRep hS w i) = coefficientSpace (gluingMap hS w i).rep :=
  coefficientSpace_congr (Setoid.symm (Space.mk_eq_mk.1 (Space.mk_rep (gluingMap hS w i))))

/-- Every coefficient at a point is carried by gluing. -/
theorem exists_carried (w : ∀ i, Space (S.frame i)) (v : ∀ i, coefficientSpace (w i).rep) :
    ∃ u : ∀ i, coefficientSpace (gluedRep hS w i),
      IsCarried hS (fun i => (w i).rep) (gluedRep hS w) v u ∧ ‖u‖ ≤ ‖v‖ := by
  set t : ℝ := (‖v‖ + 1)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have hnorm : ‖(t : ℂ) • v‖ < 1 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg ht0.le, ht, inv_mul_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨u, hu, -, -⟩ := exists_carried_param hS hnorm
  refine ⟨(t : ℂ)⁻¹ • u, ?_, ?_⟩
  · intro j xj zj hxj hzj
    filter_upwards [hu j xj zj hxj hzj,
      Lp.coeFn_smul (t : ℂ)⁻¹
        (coefficientTransport (hS.carries j) hzj (u _) : Lp ℂ ⊤ (volume : Measure ℂ)),
      ae_comp_of_injOn (φ := S.gluedMap j xj zj) (zj.map.isOpenMap _ (hS.isOpen j))
        (isGlued_gluedRep hS w j xj zj hxj hzj) (S.gluedMap j xj zj).injective.injOn (Lp.coeFn_smul (t : ℂ)
        (coefficientTransport (hS.carries (S.τ j)) hxj (v _) : Lp ℂ ⊤ (volume : Measure ℂ)))]
      with q h1 h2 h3 hq
    rw [Pi.smul_apply, map_smul, Submodule.coe_smul, h2, Pi.smul_apply, h1 hq]
    simp only [Pi.smul_apply, map_smul, Submodule.coe_smul]
    rw [h3 hq]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast ht0.ne'), one_mul]
  · refine (norm_smul_le _ _).trans ?_
    rw [norm_inv, norm_real, Real.norm_of_nonneg ht0.le]
    refine (mul_le_mul_of_nonneg_left (IsCarried.norm_le (isGlued_gluedRep hS w) hu)
      (by positivity)).trans_eq ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg ht0.le, inv_mul_cancel_left₀ ht0.ne']

/-- The map of the parameters: carrying by gluing. -/
def gluingCoefficient (w : ∀ i, Space (S.frame i)) (v : ∀ i, coefficientSpace (w i).rep) :
    ∀ i, coefficientSpace (gluingMap hS w i).rep :=
  fun i => ⟨(exists_carried hS w v).choose i,
    coefficientSpace_gluedRep hS w i ▸ ((exists_carried hS w v).choose i).2⟩

/-- The map of the parameters carries by gluing, at the glued representatives. -/
theorem isCarried_gluingCoefficient (w : ∀ i, Space (S.frame i))
    (v : ∀ i, coefficientSpace (w i).rep) :
    IsCarried hS (fun i => (w i).rep) (gluedRep hS w) v fun i =>
      ⟨gluingCoefficient hS w v i,
        (coefficientSpace_gluedRep hS w i).symm ▸ (gluingCoefficient hS w v i).2⟩ :=
  (exists_carried hS w v).choose_spec.1

/-- Carrying does not increase norms. -/
theorem norm_gluingCoefficient_le (w : ∀ i, Space (S.frame i))
    (v : ∀ i, coefficientSpace (w i).rep) : ‖gluingCoefficient hS w v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i =>
    (show ‖gluingCoefficient hS w v i‖ = ‖(exists_carried hS w v).choose i‖ from rfl).trans_le
      ((norm_le_pi_norm _ i).trans (exists_carried hS w v).choose_spec.2)

/-- **Gluing in the parameters.** -/
theorem gluingMap_param (w : ∀ i, Space (S.frame i)) (v : ∀ i, coefficientSpace (w i).rep)
    (hv : ‖v‖ < 1) :
    gluingMap hS (fun i => param (w i).rep (v i)) =
      fun i => param (gluingMap hS w i).rep (gluingCoefficient hS w v i) := by
  obtain ⟨u, hu, hle, heq⟩ := exists_carried_param hS hv
  have he : u = (exists_carried hS w v).choose :=
    hu.unique (exists_carried hS w v).choose_spec.1
  rw [heq]
  funext i
  refine param_congr (Setoid.symm (Space.mk_eq_mk.1 (Space.mk_rep (gluingMap hS w i)))) _ _ ?_
    ((norm_le_pi_norm u i).trans_lt (hle.trans_lt hv))
  rw [he]
  rfl

end Kleinian.Gluing.Setup
