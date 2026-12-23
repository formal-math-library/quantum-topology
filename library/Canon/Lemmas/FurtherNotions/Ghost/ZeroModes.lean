/-
The energy-momentum operators of the ghosts at the zero modes.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Evaluation

/-!
# The energy-momentum operators at the zero modes

The value of a ghost vacuum at the energy-momentum operator applied to the vector of the zero modes
is a sum of residues of the expansions of the one-forms with one pole, of the holomorphic one-forms
and of their dual polar parts.

## Main results

* `FurtherNotions.Ghost.IsCurveData.apply_energyMomentum_zeroModes`: the value.
-/

noncomputable section

open FarTopology.ConformalBlocks.Connection (monomialAt residueSum differential)
open CFT.InsertionData (powerTuples)

namespace FurtherNotions.Ghost

/-- An operator which exchanges with others up to a derivation passes a product of these. -/
theorem apply_ofFn_prod {α V : Type*} [AddCommGroup V] [Module ℂ V] {A : α → Module.End ℂ V}
    {X : Module.End ℂ V} {D : α → α} (h : ∀ a v, X (A a v) = A a (X v) + A (D a) v) {n : ℕ}
    (f : Fin n → α) (u : V) :
    X ((List.ofFn fun i => A (f i)).prod u) = (List.ofFn fun i => A (f i)).prod (X u) +
      ∑ a, (List.ofFn fun i => A (Function.update f a (D (f a)) i)).prod u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : ∀ a : Fin n,
        (List.ofFn fun i => A (Function.update f a.succ (D (f a.succ)) i)).prod u =
          A (f 0) ((List.ofFn fun i : Fin n => A (Function.update (fun i => f i.succ) a
            (D (f a.succ)) i)).prod u) := fun a => by
      rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply,
        Function.update_of_ne (Fin.succ_ne_zero a).symm]
      congr 4
      funext i
      rcases eq_or_ne i a with rfl | hi
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne fun h => hi (Fin.succ_injective _ h)]
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons, Module.End.mul_apply, h, ih, map_add,
      map_sum, List.ofFn_succ, List.prod_cons, Module.End.mul_apply, Function.update_self,
      Module.End.mul_apply]
    simp only [h0, Function.update_of_ne (Fin.succ_ne_zero _)]
    abel

variable {ι : Type*} [Fintype ι]

/-- Integration by parts for the sum of residues. -/
theorem residueSum_differential (f g : ι → LaurentSeries ℂ) :
    residueSum f (differential g) = -residueSum (differential f) g := by
  rw [eq_neg_iff_add_eq_zero, FarTopology.ConformalBlocks.Connection.residueSum_apply,
    FarTopology.ConformalBlocks.Connection.residueSum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : f i * differential g i + differential f i * g i = differential (f * g) i := by
    change f i * (HahnSeries.single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (g i)) +
      HahnSeries.single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (f i) * g i =
        HahnSeries.single (-1 : ℤ) (1 : ℂ) * LaurentSeries.eulerDerivation ℂ (f i * g i)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [← HahnSeries.coeff_add, h, coeff_differential]
  simp

variable {E : Submodule ℂ (ι → LaurentSeries ℂ)} {g h : ℕ}
  {p ω : Fin g → ι → LaurentSeries ℂ} {χ : Fin h → ι → LaurentSeries ℂ} {q : Fin h → ι}

/-- The vector of the zero modes with the actions of functions and one-forms. -/
theorem zeroModes_eq_ofFn [DecidableEq ι] (f : Fin g → ι → LaurentSeries ℂ) (q : Fin h → ι) :
    zeroModes f q = (List.ofFn fun i => functionMode (f i)).prod
      ((List.ofFn fun k => formMode (monomialAt (q k) (-1))).prod (vacuum ι)) := by
  rw [zeroModes]
  congr 4
  funext k
  rw [formMode_monomialAt, neg_add_cancel]

namespace IsCurveData

/-- The value when one dual polar part is exchanged. -/
theorem apply_zeroModes_update (H : IsCurveData E p ω χ q) {e : Module.Dual ℂ (Fock ι)}
    (he : ∀ f ∈ E, ∀ v, e (functionMode f v) = 0) (a : Fin g) (y : ι → LaurentSeries ℂ) :
    e (zeroModes (Function.update p a y) q) = residueSum y (ω a) * e (zeroModes p q) := by
  rw [H.apply_zeroModes he]
  congr 1
  have h1 : (fun i j => residueSum (Function.update p a y i) (ω j) : Matrix (Fin g) (Fin g) ℂ) =
      (1 : Matrix (Fin g) (Fin g) ℂ).updateRow a fun j => residueSum y (ω j) := by
    funext i j
    rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self, Matrix.updateRow_self]
    · rw [Function.update_of_ne hi, Matrix.updateRow_ne hi, H.dual, Matrix.one_apply]
  rw [h1, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
  rfl

/-- The value when one zero mode of the one-forms is exchanged for a form without residues. -/
theorem apply_prod_update_eq_zero [DecidableEq ι] (H : IsCurveData E p ω χ q)
    {e : Module.Dual ℂ (Fock ι)} (he : ∀ f ∈ E, ∀ v, e (functionMode f v) = 0) (k : Fin h)
    {w : ι → LaurentSeries ℂ} (hw : residueSum (χ k) w = 0) (f : Fin g → ι → LaurentSeries ℂ) :
    e ((List.ofFn fun i => functionMode (f i)).prod ((List.ofFn fun j => formMode
      (Function.update (fun j => monomialAt (q j) (-1)) k w j)).prod (vacuum ι))) = 0 := by
  refine LinearMap.mem_ker.1 (mem_of_functionMode_eq_zero (L := LinearMap.ker e)
    H.coeff_constant (fun k v => he _ (H.constant_mem k).1 v) (k := k) ?_)
  have h1 : (List.ofFn fun i => functionMode (f i)) = (List.ofFn f).map functionMode := by
    rw [List.map_ofFn]
    rfl
  have h2 : ∀ z : Fin h → ι → LaurentSeries ℂ,
      (List.ofFn fun j => formMode (z j)) = (List.ofFn z).map formMode := fun z => by
    rw [List.map_ofFn]
    rfl
  rw [h1, h2, apply_map_prod fun y _ v => functionMode_functionMode _ _ v,
    apply_map_prod fun c hc v => ?_, functionMode_vacuum (H.constant_mem k).2, map_zero, smul_zero,
    map_zero, smul_zero]
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hc
  rw [functionMode_formMode]
  rcases eq_or_ne j k with rfl | hj
  · rw [Function.update_self, hw, zero_smul, zero_sub]
  · rw [Function.update_of_ne hj, residueSum_comm,
      FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, sub_self, H.coeff_constant,
      if_neg hj.symm, zero_smul, zero_sub]

/-- The value at a pair of modes on the vacuum. -/
theorem apply_pair [DecidableEq ι] (H : IsCurveData E p ω χ q) {e : Module.Dual ℂ (Fock ι)}
    (he : ∀ f ∈ E, ∀ v, e (functionMode f v) = 0) {y η : ι → LaurentSeries ℂ}
    (hη : ∀ v, e (formMode η v) = 0)
    (hy : ∀ k, residueSum y (monomialAt (q k) (-1)) = 0) :
    e ((List.ofFn fun i => functionMode (p i)).prod
      ((List.ofFn fun k => formMode (monomialAt (q k) (-1))).prod
        (functionMode y (formMode η (vacuum ι))))) =
      (residueSum y η - ∑ a, residueSum (p a) η * residueSum y (ω a)) * e (zeroModes p q) := by
  set C := (List.ofFn fun k => formMode (monomialAt (q k) (-1))).prod (vacuum ι) with hC
  have h1 : (List.ofFn fun k => formMode (monomialAt (q k) (-1))).prod
      (functionMode y (formMode η (vacuum ι))) = (functionMode y * formMode η) C := by
    have hcomm : Commute (functionMode y * formMode η)
        (List.ofFn fun k => formMode (monomialAt (q k) (-1))).prod :=
      Commute.list_prod_right _ _ fun X hX => by
        obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hX
        refine LinearMap.ext fun v => ?_
        change functionMode y (formMode η (formMode (monomialAt (q k) (-1)) v)) =
          formMode (monomialAt (q k) (-1)) (functionMode y (formMode η v))
        rw [formMode_formMode, map_neg, functionMode_formMode, hy, zero_smul, zero_sub, neg_neg]
    exact (LinearMap.congr_fun hcomm.eq (vacuum ι)).symm
  have h2 := apply_ofFn_prod (A := functionMode) (X := functionMode y * formMode η)
    (D := fun f => residueSum f η • y) (fun f v => by
      have h3 : formMode η (functionMode f v) =
          residueSum f η • v - functionMode f (formMode η v) := by
        rw [functionMode_formMode, sub_sub_cancel]
      rw [Module.End.mul_apply, h3, map_sub, map_smul, functionMode_functionMode, sub_neg_eq_add,
        add_comm, Module.End.mul_apply, ← functionModes_apply (residueSum f η • y), map_smul]
      rfl) p C
  have h3 : ∀ f : Fin g → ι → LaurentSeries ℂ,
      (List.ofFn fun i => functionMode (f i)).prod C = zeroModes f q := fun f =>
    (zeroModes_eq_ofFn f q).symm
  have h4 := congrArg e h2
  rw [h3, map_add, map_sum, Module.End.mul_apply, functionMode_formMode, map_sub, hη, sub_zero,
    map_smul, smul_eq_mul] at h4
  simp only [h3, H.apply_zeroModes_update he, map_smul, LinearMap.smul_apply, smul_eq_mul] at h4
  rw [h1, sub_mul, Finset.sum_mul, h4, add_sub_cancel_right]

/-- **The value at the energy-momentum operator applied to the zero modes**, for forms `η` with one
pole. -/
theorem apply_energyMomentum_zeroModes [DecidableEq ι] (H : IsCurveData E p ω χ q)
    {e : Module.Dual ℂ (Fock ι)} (he : ∀ f ∈ E, ∀ v, e (functionMode f v) = 0)
    (hχ : ∀ k, differential (χ k) = 0) {ℓ : ι → LaurentSeries ℂ} {M : ℕ}
    (hM : ∀ i, ∀ k < -(M : ℤ), (ℓ i).coeff k = 0) {η : ι → ℕ → ι → LaurentSeries ℂ}
    (hη : ∀ i r v, e (formMode (η i r) v) = 0)
    (hpol : ∀ i r j, ∀ k : ℤ, k < 0 →
      (η i r j).coeff k = if j = i ∧ k = -((r : ℤ) + 2) then 1 else 0) :
    e (energyMomentum ℓ (zeroModes p q)) =
      -(∑ a, residueSum (ℓ * differential (p a)) (ω a) +
        ∑ i, ∑ r ∈ Finset.range M, ∑ k ∈ Finset.range M,
          ((r : ℂ) + 1) * (ℓ i).coeff (-((k : ℤ) + r + 1)) *
            ((η i r i).coeff k - ∑ a, residueSum (p a) (η i r) * (ω a i).coeff k)) *
        e (zeroModes p q) := by
  set C := (List.ofFn fun k => formMode (monomialAt (q k) (-1))).prod (vacuum ι) with hC
  have h1 := apply_ofFn_prod (A := functionMode) (X := energyMomentum ℓ)
    (D := fun f => -(ℓ * differential f)) (fun f v => by
      rw [energyMomentum_functionMode, ← functionModes_apply (-(ℓ * differential f)), map_neg,
        sub_eq_add_neg]
      rfl) p C
  have h2 := apply_ofFn_prod (A := formMode) (X := energyMomentum ℓ)
    (D := fun w => -differential (ℓ * w)) (fun w v => by
      rw [energyMomentum_formMode, ← formModes_apply (-differential (ℓ * w)), map_neg,
        sub_eq_add_neg]
      rfl) (fun k => monomialAt (q k) (-1)) (vacuum ι)
  have h3 : ∀ f : Fin g → ι → LaurentSeries ℂ,
      (List.ofFn fun i => functionMode (f i)).prod C = zeroModes f q := fun f =>
    (zeroModes_eq_ofFn f q).symm
  have hvac : ∀ i (r : ℕ),
      cMode i (-r - 1) (vacuum ι) = formMode (η i r) (vacuum ι) := fun i r => by
    have h0 : η i r - monomialAt i (-(r : ℤ) - 2) ∈ powerTuples ι := fun j k hk => by
      rw [Pi.sub_apply, HahnSeries.coeff_sub, hpol i r j k hk, monomialAt]
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same, HahnSeries.coeff_single]
        by_cases hk' : k = -((r : ℤ) + 2)
        · rw [if_pos ⟨rfl, hk'⟩, if_pos (by omega), sub_self]
        · rw [if_neg fun h => hk' h.2, if_neg (by omega), sub_self]
      · rw [if_neg fun h => hj h.1, Pi.single_eq_of_ne hj, HahnSeries.coeff_zero, sub_self]
    have h := formMode_vacuum h0
    rw [← formModes_apply, map_sub, LinearMap.sub_apply, sub_eq_zero] at h
    rw [← formModes_apply, h, formModes_apply, formMode_monomialAt]
    congr 2
    ring
  have hpair : ∀ i (r k : ℕ), e ((List.ofFn fun i => functionMode (p i)).prod
      ((List.ofFn fun k => formMode (monomialAt (q k) (-1))).prod
        (bMode i (-k - 1) (cMode i (-r - 1) (vacuum ι))))) =
      ((η i r i).coeff k - ∑ a, residueSum (p a) (η i r) * (ω a i).coeff k) *
        e (zeroModes p q) := fun i r k => by
    rw [hvac, ← functionMode_monomialAt, H.apply_pair he (hη i r) fun j => ?_]
    · simp only [FarTopology.ConformalBlocks.Connection.residueSum_monomialAt,
        show (-1 : ℤ) - (-(k : ℤ) - 1) = k by ring]
    · rw [FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, monomialAt]
      rcases eq_or_ne i (q j) with rfl | hi
      · rw [Pi.single_eq_same, HahnSeries.coeff_single_of_ne (by omega)]
      · rw [Pi.single_eq_of_ne hi, HahnSeries.coeff_zero]
  have h4 := congrArg e h1
  rw [h3, h2, map_add, map_add, map_add, map_sum, map_sum, map_sum,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun k => e _) fun k _ => ?_, add_zero,
    energyMomentum_vacuum hM] at h4
  · simp only [h3, H.apply_zeroModes_update he, map_neg, map_sum, map_smul, hpair,
      LinearMap.neg_apply, smul_eq_mul] at h4
    rw [h4, neg_add, add_mul, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, mul_assoc]
    exact add_comm _ _
  · refine H.apply_prod_update_eq_zero he k ?_ p
    rw [map_neg, residueSum_differential, hχ, map_zero, LinearMap.zero_apply, neg_zero, neg_zero]

end IsCurveData

end FurtherNotions.Ghost
