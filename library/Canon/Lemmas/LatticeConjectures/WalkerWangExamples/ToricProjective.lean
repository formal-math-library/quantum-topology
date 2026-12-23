/-
The toric code charges on a cellulation of a projective space.
-/
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Column
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Assembly
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.SignTheories

/-!
# The toric code charges on a projective space

The charges of the toric code braid trivially, so the theory is not modular, and its Walker–Wang
ground space counts the classes of cycles modulo boundaries. On the cellulation
`LatticeConjectures.DumbbellCurves.projective` of a projective space there are two of them: the
ground space has dimension two.

* `LatticeConjectures.SignModel.toricLift`: the charges as lifted data without phases.
* `LatticeConjectures.SignModel.finrank_groundSpace_toric_projective`: the dimension.
-/

namespace LatticeConjectures.SignModel

open CombinatorialMapB CombinatorialMapB.Dumbbell DumbbellCurves FusionTheory

/-- The charges of the toric code lift to themselves, with trivial cochain and bicharacter. -/
noncomputable def toricLift : PointedLift (signBraiding false) (Additive ℤˣ) where
  proj := Additive.toMul
  μ _ _ := 1
  c _ _ := 1
  proj_surjective := Additive.toMul.surjective
  proj_zero := rfl
  proj_neg _ := rfl
  nonempty_V _ _ := ⟨⟨rfl⟩⟩
  eq_proj_add := fun _ _ _ ⟨h⟩ => h.down.symm
  subsingleton_V _ _ _ := ⟨fun i j => Subsingleton.elim (α := PLift _) i j⟩
  qdim_eq_one := qdim_signTheory false
  c_add_left _ _ _ := (one_mul 1).symm
  c_add_right _ _ _ := (one_mul 1).symm
  F_eq _ _ _ _ _ _ := by
    rw [div_self' ((1 : Circle) * 1), Circle.coe_one]
    rfl
  R_eq _ _ _ _ _ := by
    rw [one_mul, div_one, Circle.coe_one]
    rfl

/-- The classes of the lifted charges are the two labels. -/
theorem natCard_toricLift : Nat.card (Additive ℤˣ ⧸ toricLift.kernel) = 2 := by
  rw [Nat.card_eq_of_bijective _ toricLift.labelOf_bijective, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- Twice a class is zero. -/
theorem add_self_toricLift (x : Additive ℤˣ ⧸ toricLift.kernel) : x + x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    rw [← QuotientAddGroup.mk_add, show a + a = 0 from Int.units_mul_self a.toMul,
      QuotientAddGroup.mk_zero]

/-- A string of the charges moves configurations without a phase. -/
theorem plaquettePhase_toricLift (b : Fin 3 → Fin 6) (r : Fin 2 → Fin 6)
    (σ : Fin 2 → Additive ℤˣ) (z : Fin 3 → Additive ℤˣ) :
    toricLift.plaquettePhase projective b r σ z = 0 := by
  have hb : toricLift.bichar = 0 := AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => rfl
  have hw : ∀ lam, toricLift.gaugeWeight dumbbell b r lam = 1 := fun lam =>
    Finset.prod_eq_one fun v _ => by simp [PointedLift.vertexWeight, toricLift]
  simp [PointedLift.plaquettePhase, PhaseForm.phase, hb, hw]

/-- The chain of the two curves on the darts: the first curve runs once round the first loop, the
second once round it and twice round the second loop, and twice along the bridge in opposite
directions. -/
theorem chainOf_flux_projective (d : Fin 6) :
    chainOf dumbbell (projective.flux 0) d = ![-1, 1, 0, 0, 0, 0] d ∧
      chainOf dumbbell (projective.flux 1) d = ![-1, 1, 0, 0, -2, 2] d := by
  have h : ∀ p, chainOf dumbbell (projective.flux p) d =
      ((projective.loop p).map fun x =>
        (if (projective.chord x).2.1 = false ∧ (projective.chord x).1 = d then (1 : ℤ) else 0) -
          if x.2.1 = false ∧ x.1 = d then 1 else 0).sum := fun p => by
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (projective.sum_flux_smul p
      fun x => if x.2.1 = false ∧ x.1 = d then (1 : ℤ) else 0)
    rw [smul_ite, smul_zero, smul_eq_mul, mul_one]
  have h1 : Function.IsFixedPt projective.next (projective.start 0) := by
    unfold Function.IsFixedPt
    decide +kernel
  have h7 : Function.IsPeriodicPt projective.next 7 (projective.start 1) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    decide +kernel
  have h7' : ¬ Function.IsFixedPt projective.next (projective.start 1) := by
    unfold Function.IsFixedPt
    decide +kernel
  have hp0 : Function.minimalPeriod projective.next (projective.start 0) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 h1
  have hp1 : Function.minimalPeriod projective.next (projective.start 1) = 7 :=
    Function.minimalPeriod_eq_prime (hp := ⟨by norm_num⟩) h7 h7'
  rw [h, h, PlaquetteCurves.loop, PlaquetteCurves.loop, hp0, hp1]
  clear h
  revert d
  decide +kernel

/-- The dumbbell is connected. -/
theorem natCard_component_dumbbell : Nat.card (Flows.Component dumbbell) = 1 := by
  have h : ∀ a : Flows.Component dumbbell, a = Quot.mk _ 0 := fun a => by
    induction a using Quot.ind with
    | mk v =>
      fin_cases v
      · rfl
      · exact Quot.sound ⟨3, by decide, by decide⟩
  have : Subsingleton (Flows.Component dumbbell) := ⟨fun a c => (h a).trans (h c).symm⟩
  have : Nonempty (Flows.Component dumbbell) := ⟨Quot.mk _ 0⟩
  exact Nat.card_unique

/-- **The toric code is no modular input**: on a cellulation of a projective space by one ball the
ground space of its charges has dimension two. -/
theorem finrank_groundSpace_toric_projective
    (b : {dir : Fin 3 → Fin 6 // dumbbell.IsBranching dir}) :
    Module.finrank ℂ (projective.groundSpace (signTheory false) (signBraiding false) b) = 2 := by
  classical
  have := toricLift.finite_labelGroup
  let := Fintype.ofFinite (Additive ℤˣ ⧸ toricLift.kernel)
  choose r hr hroot using fun v =>
    (CombinatorialMapB.IsBranching.existsUnique_isRoot b.2 projective.trivalent v).exists
  have hdim := toricLift.card_pow_mul_finrank_groundSpace b projective
    (projective.chainBoundary b.1) (fun _ _ => 1) (fun _ _ _ => (one_mul 1).symm)
    (fun p s c lam hc => by
      have h := toricLift.loopOp_column projective b hr hroot p s c lam hc
      rwa [plaquettePhase_toricLift, toMul_zero] at h)
    (toricLift.classBoundary projective b)
    (fun σ e => by
      change edgeFlow dumbbell b.1 _ (b.1 e) = _
      simp only [edgeFlow_apply, PointedLift.flow, b.2.1 e, if_true]
      exact (projective.map_chainBoundary b.1
        (QuotientAddGroup.mk' toricLift.kernel) σ e).symm)
    (fun _ => 0) (fun _ _ _ _ _ _ => by simp)
    fun k _ _ => ⟨fun p => Quotient.out (k p), funext fun p => Quotient.out_eq _, rfl⟩
  -- the chains without boundary take one value on both plaquettes
  have hzero : ∀ k, toricLift.classBoundary projective b k = 0 ↔ k 0 = k 1 := by
    intro k
    rw [Subtype.ext_iff, funext_iff]
    have hd : ∀ d, edgeFlow dumbbell b.1 (projective.chainBoundary b.1 k) d =
        ![-1, 1, 0, 0, 0, 0] d • k 0 + ![-1, 1, 0, 0, -2, 2] d • k 1 := fun d => by
      rw [projective.edgeFlow_chainBoundary_eq_sum b.1 b.2, Fin.sum_univ_two,
        (chainOf_flux_projective d).1, (chainOf_flux_projective d).2]
    change (∀ d, edgeFlow dumbbell b.1 (projective.chainBoundary b.1 k) d = 0) ↔ _
    simp only [hd]
    refine ⟨fun h => ?_, fun h d => ?_⟩
    · have h1 : k 0 + k 1 = 0 := by simpa using h 1
      rw [eq_neg_of_add_eq_zero_left h1, ← eq_neg_of_add_eq_zero_left (add_self_toricLift (k 1))]
    · rw [h, ← add_smul]
      fin_cases d <;> simp [add_self_toricLift, two_zsmul]
  have hI : Nat.card {k // toricLift.classBoundary projective b k = 0 ∧
      (0 : AddChar (Flows.flows dumbbell (Additive ℤˣ ⧸ toricLift.kernel)) ℂ) = 0} = 2 :=
    (Nat.card_congr
      ({ toFun := fun k => k.1 0
         invFun := fun x => ⟨fun _ => x, (hzero _).2 rfl, rfl⟩
         left_inv := fun k => Subtype.ext (funext fun p => by
           fin_cases p
           · rfl
           · exact (hzero _).1 k.2.1)
         right_inv := fun _ => rfl } :
        {k // toricLift.classBoundary projective b k = 0 ∧
          (0 : AddChar (Flows.flows dumbbell (Additive ℤˣ ⧸ toricLift.kernel)) ℂ) = 0} ≃
            Additive ℤˣ ⧸ toricLift.kernel)).trans natCard_toricLift
  have hA := Flows.card_flows_mul dumbbell (G := Additive ℤˣ ⧸ toricLift.kernel) b.2.1
  rw [natCard_toricLift, natCard_component_dumbbell, Fintype.card_fin, Fintype.card_fin] at hA
  have hF : Nat.card (Flows.flows dumbbell (Additive ℤˣ ⧸ toricLift.kernel)) = 4 := by omega
  rw [hI, natCard_toricLift, Fintype.card_fin, hF] at hdim
  refine Nat.cast_injective (R := ℂ) ?_
  push_cast at hdim ⊢
  linear_combination hdim / 4

end LatticeConjectures.SignModel
