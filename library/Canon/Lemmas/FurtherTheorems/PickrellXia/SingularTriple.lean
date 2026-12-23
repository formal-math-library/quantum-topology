/-
An open set of singular representations.
-/
import Canon.Lemmas.Gauge.SeifertRigid.Pairs
import Canon.Lemmas.Goldman.Representation.CommutingPairs
import Canon.Lemmas.Goldman.Representation.TwistedPair
import Canon.Lemmas.FurtherTheorems.PickrellXia.Coordinates

/-!
# An open set of singular representations

In the group `Triple` with generators `a`, `s`, `t` the element `a` commutes with `s a s⁻¹` and
`t a t⁻¹`.  Where the values of `s` and `t` in `ℍˣ` have non-zero real parts and do not commute,
this forces the value of `a` to be real.  Such representations form a manifold with nine
coordinates, open in the space of all representations, but every velocity of `a` solves the
linearised relations, so none of them is nonsingular.

## Main definitions

* `FurtherTheorems.PickrellXia.SingularTriple.Triple`: the group.
* `FurtherTheorems.PickrellXia.SingularTriple.locus`: the open set.
* `FurtherTheorems.PickrellXia.SingularTriple.param`: its nine coordinates.

## Main results

* `FurtherTheorems.PickrellXia.SingularTriple.isLocalParametrization_param`
* `FurtherTheorems.PickrellXia.SingularTriple.not_isSmoothPoint`
-/

open Set Filter TopologicalSpace Goldman
open Goldman.QuaternionSwitch (genI genJ)
open Goldman.TwistedPair (dualA commute_of_twisted)
open scoped Manifold ContDiff Topology Quaternion commutatorElement

noncomputable section

namespace FurtherTheorems.PickrellXia.SingularTriple

/-- The relations: the first generator commutes with its conjugates by the two others. -/
def rels : Set (FreeGroup (Fin 3)) := range fun i : Fin 2 =>
  ⁅(FreeGroup.of 0 : FreeGroup (Fin 3)),
    FreeGroup.of i.succ * FreeGroup.of 0 * (FreeGroup.of i.succ)⁻¹⁆

/-- The group with generators `a`, `s`, `t` in which `a` commutes with `s a s⁻¹` and `t a t⁻¹`. -/
abbrev Triple : Type := PresentedGroup rels

/-- The value at a generator, as a quaternion. -/
abbrev val (φ : Triple →* ℍ[ℝ]ˣ) (i : Fin 3) : ℍ[ℝ] := ((φ (PresentedGroup.of i) : ℍ[ℝ]ˣ) : ℍ[ℝ])

/-- The representations with values at `s` and `t` that have non-zero real parts and do not
commute. -/
def locus : Set (Triple →* ℍ[ℝ]ˣ) :=
  {φ | ∀ i : Fin 2, (val φ i.succ).re ≠ 0} ∩ {φ | val φ 1 * val φ 2 ≠ val φ 2 * val φ 1}

/-- In this locus the value at `a` is real. -/
theorem val_zero_eq_re {φ : Triple →* ℍ[ℝ]ˣ} (h : φ ∈ locus) : val φ 0 = ((val φ 0).re : ℍ[ℝ]) := by
  have key : ∀ i : Fin 2, Commute (val φ 0) (val φ i.succ) := fun i => by
    refine commute_of_twisted (h.1 i) ?_
    have h1 : Commute (PresentedGroup.of 0 : Triple)
        (PresentedGroup.of i.succ * PresentedGroup.of 0 * (PresentedGroup.of i.succ)⁻¹) :=
      commutatorElement_eq_one_iff_mul_comm.1 <| by
        have h := PresentedGroup.one_of_mem (rels := rels) ⟨i, rfl⟩
        rwa [map_commutatorElement, map_mul, map_mul, map_inv] at h
    simpa only [Units.coeHom_apply, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      using (h1.map φ).map (Units.coeHom ℍ[ℝ])
  exact Quaternion.eq_coe_re_of_commute h.2 (key 0) (key 1)

/-- The value at a generator is continuous. -/
theorem continuous_val (i : Fin 3) :
    Continuous[homTopology Triple ℍ[ℝ]ˣ, inferInstance] fun φ => val φ i :=
  letI := homTopology Triple ℍ[ℝ]ˣ
  Units.continuous_val.comp ((continuous_apply _).comp continuous_induced_dom)

/-- The locus is open. -/
theorem isOpen_locus : IsOpen[homTopology Triple ℍ[ℝ]ˣ] locus := by
  let _ := homTopology Triple ℍ[ℝ]ˣ
  refine IsOpen.inter ?_ (isOpen_ne_fun ((continuous_val 1).mul (continuous_val 2))
    ((continuous_val 2).mul (continuous_val 1)))
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (Quaternion.continuous_re.comp (continuous_val _)) continuous_const

/-- The quaternion with the given four coordinates. -/
def quat (f : Fin 4 → Fin 9) (y : EuclideanSpace ℝ (Fin 9)) : ℍ[ℝ] :=
  ⟨y (f 0), y (f 1), y (f 2), y (f 3)⟩

/-- It depends smoothly on the coordinates. -/
theorem contDiff_quat (f : Fin 4 → Fin 9) : ContDiff ℝ ∞ (quat f) :=
  Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp
    (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => (EuclideanSpace.proj (𝕜 := ℝ) (f i)).contDiff))

/-- The values at `a`, `s` and `t` with the given coordinates. -/
def values (y : EuclideanSpace ℝ (Fin 9)) : Fin 3 → ℍ[ℝ] :=
  ![y 0 • (1 : ℍ[ℝ]), quat ![1, 2, 3, 4] y, quat ![5, 6, 7, 8] y]

/-- They depend smoothly on the coordinates. -/
theorem contDiff_values (i : Fin 3) : ContDiff ℝ ∞ fun y => values y i := by
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 9)).contDiff.smul contDiff_const
  · exact contDiff_quat _
  · exact contDiff_quat _

/-- The domain of the coordinates. -/
def domain : Opens (EuclideanSpace ℝ (Fin 9)) where
  carrier := {y | ∀ i, (values y i).re ≠ 0} ∩
    {y | values y 1 * values y 2 ≠ values y 2 * values y 1}
  is_open' := by
    refine IsOpen.inter ?_ (isOpen_ne_fun
      ((contDiff_values 1).continuous.mul (contDiff_values 2).continuous)
      ((contDiff_values 2).continuous.mul (contDiff_values 1).continuous))
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun
      (Quaternion.continuous_re.comp (contDiff_values i).continuous) continuous_const

/-- In the domain the values are units. -/
theorem values_ne_zero (y : domain) (i : Fin 3) : values y i ≠ 0 := fun h => y.2.1 i (by simp [h])

/-- The representation with the given coordinates. -/
def param (y : domain) : Triple →* ℍ[ℝ]ˣ :=
  PresentedGroup.toGroup (f := fun i => Units.mk0 _ (values_ne_zero y i)) <| by
    rintro _ ⟨i, rfl⟩
    have h : ∀ z : ℍ[ℝ]ˣ, Commute (Units.mk0 _ (values_ne_zero y 0)) z := fun z =>
      Commute.units_of_val ((Commute.one_left (z : ℍ[ℝ])).smul_left (y.1 0))
    simp only [map_commutatorElement, map_mul, map_inv, FreeGroup.lift_apply_of]
    exact commutatorElement_eq_one_iff_mul_comm.2 (h _)

/-- The values at the generators. -/
theorem val_param (y : domain) (i : Fin 3) : val (param y) i = values y i := by
  simp [val, param]

/-- The coordinates describe the whole locus. -/
theorem range_param : range param = locus := by
  ext φ
  constructor
  · rintro ⟨y, rfl⟩
    simp only [locus, mem_inter_iff, mem_ofPred_eq, val_param]
    exact ⟨fun i => y.2.1 _, y.2.2⟩
  · intro h
    let y : EuclideanSpace ℝ (Fin 9) := WithLp.toLp 2 ![(val φ 0).re,
      (val φ 1).re, (val φ 1).imI, (val φ 1).imJ, (val φ 1).imK,
      (val φ 2).re, (val φ 2).imI, (val φ 2).imJ, (val φ 2).imK]
    have hy : ∀ i, values y i = val φ i := fun i => by
      fin_cases i
      · refine Eq.trans ?_ (val_zero_eq_re h).symm
        ext <;> simp [values, y]
      · rfl
      · rfl
    refine ⟨⟨y, fun i => ?_, ?_⟩, PresentedGroup.ext fun i => Units.ext ?_⟩
    · rw [hy]
      refine Fin.cases ?_ h.1 i
      intro h0
      have h1 := val_zero_eq_re h
      rw [h0] at h1
      exact (φ (PresentedGroup.of 0)).ne_zero h1
    · show values y 1 * values y 2 ≠ values y 2 * values y 1
      rw [hy, hy]
      exact h.2
    · exact (val_param _ i).trans (hy i)

/-- The domain is not empty: it contains the coordinates of `a ↦ 1`, `s ↦ 1 + i`, `t ↦ 1 + j`. -/
theorem nonempty_domain : (domain : Set (EuclideanSpace ℝ (Fin 9))).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1, 1, 1, 0, 0, 1, 0, 1, 0], fun i => ?_, fun h => ?_⟩
  · fin_cases i <;> simp [values, quat]
  · have h1 := congrArg (fun q : ℍ[ℝ] => q.imK) h
    simp only [Quaternion.imK_mul] at h1
    change (1 : ℝ) * 0 + 1 * 1 - 0 * 0 + 0 * 1 = 1 * 0 + 0 * 0 - 1 * 1 + 0 * 1 at h1
    norm_num at h1

/-- The values of the parametrisation are smooth. -/
theorem contMDiff_param (γ : Triple) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 9)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun y : domain => param y γ := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels γ
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contMDiff_const
  | of i =>
    exact ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      (((contDiff_values i).contMDiff.comp contMDiff_subtype_val).congr fun y => val_param y i)
  | inv_of i hi => simp only [map_inv]; exact hi.inv
  | mul v w hv hw => simp only [map_mul]; exact hv.mul hw

/-- **The locus is a manifold** of dimension nine: the nine coordinates form a parametrisation. -/
theorem isLocalParametrization_param : IsLocalParametrization 𝓘(ℝ, ℍ[ℝ]) param := by
  refine isLocalParametrization_of_coordinates contMDiff_param (range_param ▸ isOpen_locus)
    (fun j => PresentedGroup.of (![0, 1, 1, 1, 1, 2, 2, 2, 2] j))
    (fun j u => Quaternion.linearIsometryEquivTuple (u : ℍ[ℝ]) (![0, 0, 1, 2, 3, 0, 1, 2, 3] j))
    (fun y j => ?_) fun y j => ?_
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) _).contDiff.comp
      Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff).contMDiff.comp
        Units.contMDiff_val).mdifferentiableAt (n := 1) one_ne_zero
  · rw [show ((param y (PresentedGroup.of _) : ℍ[ℝ]ˣ) : ℍ[ℝ]) = _ from val_param y _]
    fin_cases j
    · simp [values]
    all_goals rfl

/-- A quaternion as a constant dual number. -/
def constant : ℍ[ℝ]ˣ →* (DualNumber ℍ[ℝ])ˣ :=
  Units.map (TrivSqZeroExt.inlHom ℍ[ℝ] ℍ[ℝ] : ℍ[ℝ] →* DualNumber ℍ[ℝ])

/-- A real quaternion is central in the dual numbers. -/
theorem commute_constant {x : ℍ[ℝ]ˣ} (hx : (x : ℍ[ℝ]) = ((x : ℍ[ℝ]).re : ℍ[ℝ]))
    (z : (DualNumber ℍ[ℝ])ˣ) : Commute (constant x) z := by
  refine Commute.units_of_val ?_
  show TrivSqZeroExt.inl (x : ℍ[ℝ]) * (z : DualNumber ℍ[ℝ]) =
    (z : DualNumber ℍ[ℝ]) * TrivSqZeroExt.inl (x : ℍ[ℝ])
  rw [hx]
  ext : 1 <;> simp [Quaternion.coe_commutes]

/-- The dual number `1 + ε i` commutes with its conjugates by quaternions. -/
theorem commute_dualA (y : ℍ[ℝ]ˣ) : Commute dualA (constant y * dualA * (constant y)⁻¹) := by
  have hy : ((constant y * dualA * (constant y)⁻¹ : (DualNumber ℍ[ℝ])ˣ) : DualNumber ℍ[ℝ]) =
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y * genI * (y : ℍ[ℝ])⁻¹) := by
    rw [constant, ← map_inv, Units.val_mul, Units.val_mul, Units.coe_map, Units.coe_map]
    ext : 1 <;> simp [dualA]
  have hA : (dualA : DualNumber ℍ[ℝ]) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr genI := rfl
  refine Commute.units_of_val ?_
  rw [hy, hA, Commute, SemiconjBy]
  ext : 1 <;> simp [add_comm]

/-- The deformation to first order that multiplies the value at `a` by `1 + ε i`. -/
def dualRep (φ : locus) : Triple →* (DualNumber ℍ[ℝ])ˣ :=
  PresentedGroup.toGroup (f := Fin.cons (α := fun _ => (DualNumber ℍ[ℝ])ˣ)
    (constant (φ.1 (PresentedGroup.of 0)) * dualA)
    fun i => constant (φ.1 (PresentedGroup.of i.succ))) <| by
  rintro _ ⟨i, rfl⟩
  have h0 := commute_constant (val_zero_eq_re φ.2)
  simp only [map_commutatorElement, map_mul, map_inv, FreeGroup.lift_apply_of, Fin.cons_zero,
    Fin.cons_succ]
  refine commutatorElement_eq_one_iff_mul_comm.2 (Commute.eq ?_)
  rw [← mul_assoc, ← (h0 _).eq, mul_assoc, mul_assoc, ← mul_assoc (constant _) dualA]
  exact (h0 _).mul_left ((h0 _).symm.mul_right (commute_dualA _))

/-- The deformation starts from the representation. -/
theorem fst_dualRep (φ : locus) (γ : Triple) :
    TrivSqZeroExt.fst ((dualRep φ γ : (DualNumber ℍ[ℝ])ˣ) : DualNumber ℍ[ℝ]) =
      ((φ.1 γ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := by
  have h : (Units.map (TrivSqZeroExt.fstHom ℝ ℍ[ℝ] ℍ[ℝ]).toMonoidHom).comp (dualRep φ) = φ.1 :=
    PresentedGroup.ext fun i => Units.ext <| by
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [dualRep, constant, dualA]
  exact congrArg Units.val (DFunLike.congr_fun h γ)

/-- The cocycle of the deformation: `i` at `a`, and `0` at `s` and `t`. -/
def cocycle (φ : locus) (γ : Triple) : ℍ[ℝ] :=
  TrivSqZeroExt.snd ((dualRep φ γ : (DualNumber ℍ[ℝ])ˣ) : DualNumber ℍ[ℝ]) *
    ((φ.1 γ : ℍ[ℝ]ˣ) : ℍ[ℝ])⁻¹

/-- The cocycle rule. -/
theorem cocycle_mul (φ : locus) (x y : Triple) : cocycle φ (x * y) = cocycle φ x +
    ((φ.1 x : ℍ[ℝ]ˣ) : ℍ[ℝ]) * cocycle φ y * ((φ.1 x : ℍ[ℝ]ˣ) : ℍ[ℝ])⁻¹ := by
  simp only [cocycle, map_mul, Units.val_mul, DualNumber.snd_mul, fst_dualRep, mul_inv_rev]
  rw [add_mul, add_comm]
  congr 1
  · simp only [mul_assoc, mul_inv_cancel_left₀ (Units.ne_zero (φ.1 y))]
  · simp only [mul_assoc]

/-- The value of the cocycle at `a`. -/
theorem cocycle_zero (φ : locus) : cocycle φ (PresentedGroup.of 0) = genI := by
  have h : val φ.1 0 * genI = genI * val φ.1 0 := by
    rw [val_zero_eq_re φ.2, Quaternion.coe_commutes]
  simpa [cocycle, dualRep, dualA, constant] using (mul_inv_eq_iff_eq_mul₀ (Units.ne_zero _)).2 h

/-- The first imaginary part. -/
def imaginary : ℍ[ℝ] →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp
  (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv :
    ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 4))

/-- **The locus consists of singular representations**: near each of them the value at `a` stays
real, so the cocycle is not tangent. -/
theorem not_isSmoothPoint {φ : Triple →* ℍ[ℝ]ˣ} (h : φ ∈ locus) :
    ¬ IsSmoothPoint 𝓘(ℝ, ℍ[ℝ]) φ := by
  rintro ⟨n, V, ψ, hψ, x, rfl, htan⟩
  obtain ⟨v, hv⟩ := htan (cocycle ⟨ψ x, h⟩) fun a b => (cocycle_mul _ a b).trans
    (congrArg (cocycle ⟨ψ x, h⟩ a + ·) (by
      refine Eq.trans ?_ (Units.mfderiv_conj_apply (ψ x a) (cocycle ⟨ψ x, h⟩ b)).symm
      rw [Units.val_inv_eq_inv_val]))
  let _ := homTopology Triple ℍ[ℝ]ˣ
  let f : V → ℍ[ℝ]ˣ := fun y => ψ y (PresentedGroup.of 0) * (ψ x (PresentedGroup.of 0))⁻¹
  have hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℍ[ℝ]) f x :=
    ((hψ.contMDiff _).mul contMDiff_const).mdifferentiable (n := ∞) (by simp) x
  have hval : MDifferentiableAt 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (Units.val : ℍ[ℝ]ˣ → ℍ[ℝ]) (f x) :=
    Units.contMDiff_val.mdifferentiable one_ne_zero _
  have h1 := mfderiv_comp_apply x hval hf v
  have h2 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) x (g := imaginary) imaginary.mdifferentiableAt
    (hval.comp x hf) v
  have hev : imaginary ∘ Units.val ∘ f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hψ.isEmbedding.continuous.continuousAt.preimage_mem_nhds
      (isOpen_locus.mem_nhds h)] with y hy
    show imaginary (val (ψ y) 0 * (((ψ x (PresentedGroup.of 0))⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) = 0
    rw [Units.val_inv_eq_inv_val, show ((ψ x (PresentedGroup.of 0) : ℍ[ℝ]ˣ) : ℍ[ℝ]) = _ from
      val_zero_eq_re h, val_zero_eq_re hy, ← Quaternion.coe_inv, ← Quaternion.coe_mul]
    rfl
  rw [hev.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, imaginary.fderiv, h1] at h2
  have h3 : imaginary genI = 0 := by
    rw [← cocycle_zero ⟨ψ x, h⟩]
    exact (congrArg imaginary ((hv _).trans (CommutingPairs.mfderiv_val_apply (f x) _).symm)).trans
      h2.symm
  exact one_ne_zero h3

end FurtherTheorems.PickrellXia.SingularTriple
