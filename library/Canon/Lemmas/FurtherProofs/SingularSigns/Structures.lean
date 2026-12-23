/-
The complex structure and gauge transformations of the official sections, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StaticAction
import Canon.Lemmas.FurtherProofs.SingularForms.ComplexStructure
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSpaces

/-!
# Structures of the official sections over an orbifold

The trajectories of singular connections are oriented with sections over `ℝ × S³` away from a link
and an arc.  Over the orbifold of the link their complex structure is the product with a self-dual
two-form, and gauge transformations act by conjugation.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.valueAt_ofClass_eq`: sections with given values.
* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.exists_complexStructure`: the complex structure.
* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.exists_gaugeConj`: gauge transformations.
-/

open scoped Manifold Quaternion
open Set SingularInstanton MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.WeightedSpaces.IsReadBy

open InstantonKnot (ImaginaryForm consForm fieldForm imaginaryPair imaginaryProduct readPair
  toForm_conjugate)

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G}

/-- Almost all points of the cylinder lie over the complement. -/
private theorem ae_mem (h : IsSphere V G A₀ R N.bundle r) :
    ∀ᵐ p ∂N.frame.cylinder.volume, r p.2 ∈ V := by
  have h1 := ae_restrict_mem (μ := N.frame.volume) h.isOpen_preimage.measurableSet
  rw [h.restrict_volume] at h1
  rw [N.frame.volume_cylinder]
  exact Measure.quasiMeasurePreserving_snd.ae h1

/-- Official sections vanish outside the complement. -/
private theorem valueAt_ofClass_eq_zero {ε : ℝ} (y : 𝒮.values ε) :
    ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ V → valueAt (ofClass y) p = 0 := by
  have h1 : (y : SectionClass) ∈ (cylinderData V G).values ε := by
    rw [← 𝒮.coe_values]
    exact y.2
  filter_upwards [h1.1] with p hp hpV
  exact (valueAt_ofClass _ p).trans (hp.2.2 hpV)

/-- Paths of pairs which agree over the orbifold agree over the complement. -/
private theorem valueAt_eq (h : IsSphere V G A₀ R N.bundle r) {u u' : PairPath} {t : ℝ}
    {x : N.Slice} (hx : r x ∈ V) (hu : readPair R r (u t) x = readPair R r (u' t) x) :
    valueAt u (t, Quaternion.linearIsometryEquivTuple (r x)) =
      valueAt u' (t, Quaternion.linearIsometryEquivTuple (r x)) := by
  have h1 := congrArg WithLp.fst hu
  have h2 (i : Fin 3) := congrArg
    (fun z : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) => z.snd i) hu
  have h3 := Matrix.nonsing_inv_mul _ (h.isReading.det_pos hx).ne'.isUnit
  refine Prod.ext h1 (funext fun a => ?_)
  exact (sum_smul_sum_smul h3 (fun a => (u t).2 a (r x)) a).symm.trans ((Finset.sum_congr rfl
    fun i _ => congrArg _ (h2 i)).trans (sum_smul_sum_smul h3 (fun a => (u' t).2 a (r x)) a))

/-- **An official section with given values** over the orbifold has these values over the
complement. -/
theorem valueAt_ofClass_eq (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r) {ε : ℝ}
    (y : 𝒮.values ε) {u : PairPath} (hu : ∀ᵐ p ∂N.frame.cylinder.volume, r p.2 ∈ V →
      ((𝒮.realisation ε).tgt y p).1 = Real.exp (ε * p.1) • readPair R r (u p.1) p.2) :
    ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V → valueAt (ofClass y) p = valueAt u p := by
  refine h.ae_of_ae (P := fun p => valueAt (ofClass y) p = valueAt u p) ?_
  filter_upwards [h𝒮 ε y, hu, ae_mem h] with p h1 h2 h3
  exact valueAt_eq h h3 (smul_right_injective _ (Real.exp_pos _).ne' (h1.symm.trans (h2 h3)))

/-- A path of pairs which is square integrable over the orbifold is an official section. -/
private theorem exists_tgt_eq (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r) {ε : ℝ}
    {u : PairPath} (hu : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ V → valueAt u p = 0)
    {y : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    (hy : ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (u p.1) p.2) :
    ∃ z : 𝒮.values ε, (z : SectionClass) = toClass u ∧
      (𝒮.realisation ε).tgt z = toPairs N.frame y := by
  obtain ⟨A, hA⟩ := h.exists_squareSpace ε
  have h1 := (h𝒮.is_iff hA).1 (A.is_symm y)
  refine ⟨⟨_, h1.fst⟩, ?_, h1.snd⟩
  have h2 := h𝒮.valueAt_ofClass_eq h ⟨_, h1.fst⟩ (u := u) (by
    rw [h1.snd]
    filter_upwards [coeFn_toPairs y, hy] with p h2 h3 _
    rw [h2, h3])
  refine (toClass_ofClass _).symm.trans (toClass_congr ?_)
  filter_upwards [h2, hu, valueAt_ofClass_eq_zero ⟨_, h1.fst⟩] with p h3 h4 h5
  by_cases hp : toQuaternion p.2 ∈ V
  · exact h3 hp
  · exact (h5 hp).trans (h4 hp).symm

/-- An official section over the orbifold. -/
private theorem imaginaryPair_symm_tgt (h𝒮 : 𝒮.IsReadBy R r) {ε : ℝ} (y : 𝒮.values ε) :
    ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair ((toPairs N.frame).symm ((𝒮.realisation ε).tgt y) p)).1 =
        Real.exp (ε * p.1) • readPair R r (ofClass y p.1) p.2 := by
  have h1 := coeFn_toPairs ((toPairs N.frame).symm ((𝒮.realisation ε).tgt y))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  filter_upwards [h1, h𝒮 ε y] with p h2 h3
  rw [← h2, h3]

/-- The product with the self-dual two-form of the opposite one-form. -/
private theorem neg_imaginaryProduct (z : PiLp 2 fun _ : Fin 3 => ℝ) (a : ImaginaryForm 4) :
    -imaginaryProduct (fieldForm (-z)) a = imaginaryProduct (fieldForm z) a := by
  have h : fieldForm (-z) = -fieldForm z :=
    PiLp.ext fun i => Fin.cases (neg_zero (G := ℝ)).symm (fun _ => rfl) i
  rw [h, map_neg, LinearMap.neg_apply, neg_neg]

/-- **The complex structure** of the official sections. -/
theorem exists_complexStructure (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x) {ε : ℝ} (y : 𝒮.values ε) :
    ∃ z : 𝒮.values ε, (z : SectionClass) = mapClass (fun u t => complexStructure G w (u t)) y ∧
      (𝒮.realisation ε).tgt z = toPairs N.frame (v.lpStructure
        ((toPairs N.frame).symm ((𝒮.realisation ε).tgt y))) := by
  refine h𝒮.exists_tgt_eq h ?_ ?_
  · filter_upwards [valueAt_ofClass_eq_zero y] with p hp hpV
    have h1 : (ofClass y p.1).1 (toQuaternion p.2) = 0 := congrArg Prod.fst (hp hpV)
    have h2 (a) : (ofClass y p.1).2 a (toQuaternion p.2) = 0 :=
      congrFun (congrArg Prod.snd (hp hpV)) a
    simp [valueAt, complexStructure, starTwo, h1, h2, Pi.zero_def]
  · filter_upwards [v.coeFn_valueTerm ((toPairs N.frame).symm ((𝒮.realisation ε).tgt y)),
      h𝒮.imaginaryPair_symm_tgt y, ae_mem h] with p h1 h2 h3
    have h4 := h.imaginaryPair_imaginaryProduct (w := w) (u := ofClass y p.1) h3
      (a := (Real.exp (ε * p.1))⁻¹ • (toPairs N.frame).symm ((𝒮.realisation ε).tgt y) p) (by
        rw [map_smul, Submodule.coe_smul, h2, inv_smul_smul₀ (Real.exp_pos _).ne'])
    rw [map_smul, map_smul, Submodule.coe_smul, inv_smul_eq_iff₀ (Real.exp_pos _).ne'] at h4
    refine Eq.trans (congrArg (fun a => (imaginaryPair a).1) (h1.trans ?_)) h4
    exact (congrArg (fun z => -imaginaryProduct (fieldForm z) _) (hv _ h3)).trans
      (neg_imaginaryProduct _ _)

/-- The conjugate of a pair over the orbifold. -/
private theorem conj_consForm_readPair (g : ℍ[ℝ] → ℍ[ℝ]) (c : ℝ) (u : PairPath) (p : ℝ × N.Slice)
    (i : Fin 4) : (g (r p.2))⁻¹ * consForm 3 ℍ[ℝ] (c • readPair R r (u p.1) p.2) i * g (r p.2) =
      consForm 3 ℍ[ℝ] (c • readPair R r (gaugeConj g u p.1) p.2) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · change (g (r p.2))⁻¹ * (c • (u p.1).1 (r p.2)) * g (r p.2) =
      c • ((g (r p.2))⁻¹ * (u p.1).1 (r p.2) * g (r p.2))
    rw [mul_smul_comm, smul_mul_assoc]
  · change (g (r p.2))⁻¹ * (c • ∑ a, R (r p.2) i a • (u p.1).2 a (r p.2)) * g (r p.2) =
      c • ∑ a, R (r p.2) i a • ((g (r p.2))⁻¹ * (u p.1).2 a (r p.2) * g (r p.2))
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **Gauge transformations** act on the official sections. -/
theorem exists_gaugeConj (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    {u : N.bundle.gaugeGroup} {g : ℍ[ℝ] → ℍ[ℝ]} (hu : ∀ x, r x ∈ V → u.1 x = g (r x)) {ε : ℝ}
    (y : 𝒮.values ε) : ∃ z : 𝒮.values ε, (z : SectionClass) = mapClass (gaugeConj g) y ∧
      (𝒮.realisation ε).tgt z = toPairs N.frame (N.conjugateLp u⁻¹
        ((toPairs N.frame).symm ((𝒮.realisation ε).tgt y))) := by
  refine h𝒮.exists_tgt_eq h ?_ ?_
  · filter_upwards [valueAt_ofClass_eq_zero y] with p hp hpV
    have h1 : (ofClass y p.1).1 (toQuaternion p.2) = 0 := congrArg Prod.fst (hp hpV)
    have h2 (a) : (ofClass y p.1).2 a (toQuaternion p.2) = 0 :=
      congrFun (congrArg Prod.snd (hp hpV)) a
    simp [valueAt, gaugeConj, h1, h2, Pi.zero_def]
  · filter_upwards [SliceDatum.coeFn_conjugateLp u⁻¹
      ((toPairs N.frame).symm ((𝒮.realisation ε).tgt y)),
      h𝒮.imaginaryPair_symm_tgt y, ae_mem h] with p h1 h2 h3
    have h4 : (u⁻¹).1 p.2 = (g (r p.2))⁻¹ := congrArg Inv.inv (hu _ h3)
    have h5 (a : ImaginaryForm 4) : consForm 3 ℍ[ℝ] (imaginaryPair a).1 = InstantonKnot.toForm a :=
      (consForm 3 ℍ[ℝ]).apply_symm_apply _
    refine (consForm 3 ℍ[ℝ]).injective ?_
    rw [h1, h5, toForm_conjugate, ← h5, h2]
    refine PiLp.ext fun i => ?_
    rw [PropertyP.twistForm_apply, h4, inv_inv]
    exact conj_consForm_readPair _ _ _ _ _

end FurtherProofs.Orbifold.WeightedSpaces.IsReadBy
