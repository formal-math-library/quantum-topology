/-
Powers of the lines of sequences.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CharacterProduct

/-!
# The Euler class of a power

For every integer `n` there is a map `ν` of the non-zero sequences with `ν (t v) = t ^ n ν v` for
all scalars `t`.  The class of the lines of sequences pulls back along the map of the lines to `n`
times this class.

## Main definitions

* `GromovWitten.seqLineMap`: the map of the lines.
* `GromovWitten.seqInv`: the map for the exponent `-1`.

## Main results

* `GromovWitten.exists_seqPow`: the powers.
-/

open Set Topology AlgebraicTopology StableMappingClass StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {n n' : ℤ} {ν ν' : C(NonzeroSeq, NonzeroSeq)}

/-- A map of the sequences on which the scalars act by a power, on the lines of sequences. -/
def seqLineMap (hν : ∀ (t : ℂˣ) v, ν (t • v) = t ^ n • ν v) : C(SeqLine, SeqLine) :=
  ⟨Quotient.lift (fun a : Still Unit × (Unit → NonzeroSeq) => toSeqLine (ν (a.2 ())))
    fun a b hab => by
      obtain ⟨t, rfl⟩ := hab
      exact (congrArg toSeqLine (hν (t.1 ()) (b.2 ()))).trans (toSeqLine_smul _ _),
    Continuous.quotient_lift (by fun_prop) _⟩

/-- The pull-back of the class of the lines along a product is the sum. -/
theorem map_seqLineMap_mul (hν : ∀ (t : ℂˣ) v, ν (t • v) = t ^ n • ν v)
    (hν' : ∀ (t : ℂˣ) v, ν' (t • v) = t ^ n' • ν' v)
    (h : ∀ (t : ℂˣ) v, seqMul.comp (ν.prodMk ν') (t • v) =
      t ^ (n + n') • seqMul.comp (ν.prodMk ν') v) :
    singularCohomologyB.map ℂ ℂ 2 (seqLineMap h) seqClass =
      singularCohomologyB.map ℂ ℂ 2 (seqLineMap hν) seqClass +
        singularCohomologyB.map ℂ ℂ 2 (seqLineMap hν') seqClass := by
  let j : C(SeqLine, HomotopyQuotient Unit (Still SeqLine)) :=
    CharacterFrame.orbitSpaceLift (zpowGroupHom n')
      (⟨fun x => (toSeqLine (ν (x.2 ())), fun _ => ν' (x.2 ())), by fun_prop⟩ :
        C(Still Unit × (Unit → NonzeroSeq), Still SeqLine × (Unit → NonzeroSeq)))
      fun t x => Prod.ext ((congrArg toSeqLine (hν (t.1 ()) (x.2 ()))).trans (toSeqLine_smul _ _))
        (funext fun _ => hν' (t.1 ()) (x.2 ()))
  let r : C(HomotopyQuotient Unit (Still SeqLine), SeqLine) :=
    homotopyQuotientMap (P := Still SeqLine) (P' := Still Unit) id (ContinuousMap.const _ ())
      fun _ _ => rfl
  have h1 : seqLineMap h = seqLineMul.comp j := ContinuousMap.ext fun u => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    rfl
  have h2 : toBase.comp j = seqLineMap hν := ContinuousMap.ext fun u => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    rfl
  have h3 : r.comp j = seqLineMap hν' := ContinuousMap.ext fun u => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    rfl
  rw [h1, ← singularCohomologyB.map_map, map_seqLineMul, map_add, singularCohomologyB.map_map, h2,
    ← h3, ← singularCohomologyB.map_map]
  exact congrArg _ (congrArg _ (map_coordinateClass ℂ id _ _ ()).symm)

/-- The inverse of a line of sequences, on the sequences. -/
def seqInv : C(NonzeroSeq, NonzeroSeq) where
  toFun v := ⟨((‖v.1‖ : ℂ) ^ 2)⁻¹ • star v.1, smul_ne_zero (inv_ne_zero (pow_ne_zero 2
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 v.2)))) (star_ne_zero.2 v.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ((Complex.continuous_ofReal.comp
      (continuous_norm.comp continuous_subtype_val)).pow 2) fun v => ?_)
      (continuous_star.comp continuous_subtype_val)) _
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 v.2))

/-- The scalars act on the inverse by the inverse. -/
theorem seqInv_smul (t : ℂˣ) (v : NonzeroSeq) : seqInv (t • v) = t ^ (-1 : ℤ) • seqInv v := by
  refine Subtype.ext ?_
  change ((‖(t : ℂ) • v.1‖ : ℂ) ^ 2)⁻¹ • star ((t : ℂ) • v.1) =
    ((t ^ (-1 : ℤ) : ℂˣ) : ℂ) • ((‖v.1‖ : ℂ) ^ 2)⁻¹ • star v.1
  rw [star_smul, smul_smul, smul_smul, norm_smul, zpow_neg_one, Units.val_inv_eq_inv_val,
    Complex.inv_def (t : ℂ), Complex.normSq_eq_norm_sq]
  congr 1
  push_cast
  rw [mul_pow, mul_inv]
  exact (mul_comm _ _).trans (by rw [mul_assoc]; rfl)

/-- **Powers of the lines of sequences**: for every integer `n` there is a map of the sequences on
which the scalars act by the `n`-th power, and the class of the lines pulls back to its multiple. -/
theorem exists_seqPow (n : ℤ) : ∃ (ν : C(NonzeroSeq, NonzeroSeq))
    (hν : ∀ (t : ℂˣ) v, ν (t • v) = t ^ n • ν v),
    singularCohomologyB.map ℂ ℂ 2 (seqLineMap hν) seqClass = (n : ℂ) • seqClass := by
  have hmul : ∀ {a b : ℤ} {ν ν' : C(NonzeroSeq, NonzeroSeq)},
      (∀ (t : ℂˣ) v, ν (t • v) = t ^ a • ν v) → (∀ (t : ℂˣ) v, ν' (t • v) = t ^ b • ν' v) →
      ∀ (t : ℂˣ) v, seqMul.comp (ν.prodMk ν') (t • v) =
        t ^ (a + b) • seqMul.comp (ν.prodMk ν') v := fun {a b ν ν'} h h' t v => by
    rw [zpow_add]
    exact (congrArg seqMul (Prod.ext (h t v) (h' t v))).trans (seqMul_smul _ _ _ _)
  have h1 : ∀ (t : ℂˣ) v, ContinuousMap.id NonzeroSeq (t • v) =
      t ^ (1 : ℤ) • ContinuousMap.id NonzeroSeq v := fun t v => by rw [zpow_one]; rfl
  have h1' : singularCohomologyB.map ℂ ℂ 2 (seqLineMap h1) seqClass = seqClass := by
    rw [show seqLineMap h1 = ContinuousMap.id _ from ContinuousMap.ext fun u => by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
      rfl]
    exact LinearMap.congr_fun (singularCohomologyB.map_id ℂ ℂ 2) seqClass
  have h2 : singularCohomologyB.map ℂ ℂ 2 (seqLineMap seqInv_smul) seqClass = -seqClass := by
    let g : C(SeqLine, NonzeroSeq) :=
      ⟨Quotient.lift (fun a : Still Unit × (Unit → NonzeroSeq) => seqMul (seqInv (a.2 ()), a.2 ()))
        fun a b hab => by
          obtain ⟨t, rfl⟩ := hab
          refine (hmul seqInv_smul h1 (t.1 ()) (b.2 ())).trans ?_
          rw [neg_add_cancel, zpow_zero, one_smul]
          rfl,
        Continuous.quotient_lift (by fun_prop) _⟩
    have h := map_seqLineMap_mul seqInv_smul h1 (hmul seqInv_smul h1)
    let j : C(NonzeroSeq, Still Unit × (Unit → NonzeroSeq)) :=
      ⟨fun e => ((), fun _ => e), by fun_prop⟩
    rw [h1', show seqLineMap (hmul seqInv_smul h1) = toHomotopyQuotient.comp (j.comp g) from
      ContinuousMap.ext fun u => by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
        rfl, ← singularCohomologyB.map_map, map_toHomotopyQuotient_coordinateClass, map_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  induction n using Int.induction_on with
  | zero =>
    refine ⟨ContinuousMap.const _ NonzeroSeq.basic, fun t v => by rw [zpow_zero, one_smul]; rfl, ?_⟩
    rw [show seqLineMap _ = ContinuousMap.const SeqLine (toSeqLine NonzeroSeq.basic) from
      ContinuousMap.ext fun u => by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
        rfl, singularCohomologyB.map_const ℂ ℂ two_ne_zero, LinearMap.zero_apply, Int.cast_zero,
      zero_smul]
  | succ n ih =>
    obtain ⟨ν, hν, h⟩ := ih
    exact ⟨_, hmul hν h1, by
      rw [map_seqLineMap_mul hν h1, h, h1', Int.cast_add, Int.cast_one, add_smul, one_smul]⟩
  | pred n ih =>
    obtain ⟨ν, hν, h⟩ := ih
    exact ⟨_, hmul hν seqInv_smul, by
      rw [map_seqLineMap_mul hν seqInv_smul, h, h2, Int.cast_sub, Int.cast_one, sub_smul, one_smul,
        sub_eq_add_neg]⟩

end GromovWitten
