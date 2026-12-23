/-
Finite volumes embedded into the signed translations by pairs of Pauli operators.
-/
import Canon.Lemmas.FurtherTheory.WalkerWangExchange.SignedShift
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Mathlib.Data.Fintype.Sigma

/-!
# Volumes of qubits among the signed translations

A family of pairs of signed translations, one pair for each qubit, with the commutation relations
of the two Pauli operators, gives the matrix units of every finite set of qubits. When every local
dimension is a power of two the finite volumes are embedded by them, and the closed union of
their images is a quasi-local algebra.

## Main definitions

* `FurtherTheory.WalkerWangExchange.PauliFamily`: the pairs of signed translations.
* `FurtherTheory.WalkerWangExchange.PauliFamily.embed`: the embedding of a volume.

## Main results

* `FurtherTheory.WalkerWangExchange.PauliFamily.isQuasiLocalAlgebra_embed`
-/

open Quantum Quantum.Lattice

namespace FurtherTheory.WalkerWangExchange

variable {K : Type*}

/-- A pair of signed translations for each qubit with the relations of the Pauli operators. -/
structure PauliFamily (K : Type*) [DecidableEq K] where
  /-- The first operator of a qubit. -/
  z : K → Pauli K
  /-- The second operator of a qubit. -/
  x : K → Pauli K
  z_z : ∀ q q', (z q).2 (z q').1 = 0
  x_x : ∀ q q', (x q).2 (x q').1 = 0
  z_x : ∀ q q', pairing (z q) (x q') = if q = q' then 1 else 0

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The sum of the members of a finite family with parities as coefficients. -/
noncomputable def famSum (g : I → Pauli K) (w : I → ZMod 2) : Pauli K := ∑ i, w i • g i

/-- The sum is additive. -/
theorem famSum_add (g : I → Pauli K) (w w' : I → ZMod 2) :
    famSum g (w + w') = famSum g w + famSum g w' := by
  simp only [famSum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- A family with vanishing phases on its own translations has such sums. -/
theorem famSum_isotropic {g : I → Pauli K} (hg : ∀ i j, (g i).2 (g j).1 = 0)
    (w w' : I → ZMod 2) : (famSum g w).2 (famSum g w').1 = 0 := by
  simp [famSum, Prod.fst_sum, Prod.snd_sum, LinearMap.sum_apply, hg]

/-- The pairing of two sums. -/
theorem pairing_famSum {g h : I → Pauli K} [DecidableEq I]
    (hgh : ∀ i j, pairing (g i) (h j) = if i = j then 1 else 0) (w a : I → ZMod 2) :
    pairing (famSum g w) (famSum h a) = w ⬝ᵥ a := by
  simp only [famSum, pairing, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
    dotProduct]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · have := hgh i i
    rw [if_pos rfl, pairing] at this
    linear_combination (w i * a i) * this
  · intro j _ hj
    have := hgh i j
    rw [if_neg (Ne.symm hj), pairing] at this
    linear_combination (w i * a j) * this
  · exact fun h' => absurd (Finset.mem_univ i) h'

/-- The characters of bit vectors are orthogonal. -/
theorem sum_signOf_dotProduct [DecidableEq I] (t : I → ZMod 2) :
    ∑ u : I → ZMod 2, signOf (u ⬝ᵥ t) = if t = 0 then (2 : ℂ) ^ Fintype.card I else 0 := by
  split_ifs with ht
  · simp [ht, Finset.card_univ]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    have h1 : t i = 1 := (eq_zero_or_one _).resolve_left hi
    have e := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2)))
      (fun u : I → ZMod 2 => signOf (u ⬝ᵥ t))
    simp only [Equiv.coe_addRight, add_dotProduct, single_dotProduct, signOf_add, h1,
      signOf_one, mul_neg, mul_one, Finset.sum_neg_distrib] at e
    exact self_eq_neg.1 e.symm

namespace PauliFamily

variable [DecidableEq K] (F : PauliFamily K)

/-- The product of first operators on the qubits `f`. -/
noncomputable def zOp (f : I → K) (w : I → ZMod 2) : BitSpace K →L[ℂ] BitSpace K :=
  shift (famSum (F.z ∘ f) w)

/-- The product of second operators on the qubits `f`. -/
noncomputable def xOp (f : I → K) (a : I → ZMod 2) : BitSpace K →L[ℂ] BitSpace K :=
  shift (famSum (F.x ∘ f) a)

/-- The matrix unit from `v` to `u` of the qubits `f`. -/
noncomputable def unit [DecidableEq I] (f : I → K) (u v : I → ZMod 2) :
    BitSpace K →L[ℂ] BitSpace K :=
  ((2 : ℂ) ^ Fintype.card I)⁻¹ • ∑ w, signOf (u ⬝ᵥ w) • (F.zOp f w * F.xOp f (u + v))

/-- First operators multiply as their exponents add. -/
theorem zOp_mul (f : I → K) (w w' : I → ZMod 2) :
    F.zOp f w * F.zOp f w' = F.zOp f (w + w') := by
  rw [zOp, zOp, zOp, shift_mul, famSum_isotropic (g := F.z ∘ f) (fun i j => F.z_z _ _),
      signOf_zero, one_smul,
    famSum_add]

/-- Second operators multiply as their exponents add. -/
theorem xOp_mul (f : I → K) (a a' : I → ZMod 2) :
    F.xOp f a * F.xOp f a' = F.xOp f (a + a') := by
  rw [xOp, xOp, xOp, shift_mul, famSum_isotropic (g := F.x ∘ f) (fun i j => F.x_x _ _),
      signOf_zero, one_smul,
    famSum_add]

/-- The relation between the two kinds. -/
theorem xOp_mul_zOp [DecidableEq I] {f : I → K} (hf : Function.Injective f)
    (a w : I → ZMod 2) : F.xOp f a * F.zOp f w = signOf (w ⬝ᵥ a) • (F.zOp f w * F.xOp f a) := by
  rw [zOp, xOp, shift_mul_comm, pairing_comm,
    pairing_famSum fun i j => by simp [F.z_x, hf.eq_iff]]

/-- The empty exponent gives the identity. -/
theorem zOp_zero (f : I → K) : F.zOp f 0 = 1 := by simp [zOp, famSum, shift_zero]

/-- The empty exponent gives the identity. -/
theorem xOp_zero (f : I → K) : F.xOp f 0 = 1 := by simp [xOp, famSum, shift_zero]

/-- They are self-adjoint. -/
theorem star_ops (f : I → K) (w : I → ZMod 2) :
    star (F.zOp f w) = F.zOp f w ∧ star (F.xOp f w) = F.xOp f w :=
  ⟨star_shift_eq (famSum_isotropic (fun _ _ => F.z_z _ _) w w),
    star_shift_eq (famSum_isotropic (fun _ _ => F.x_x _ _) w w)⟩

variable [DecidableEq I] {f : I → K}

/-- The units multiply as matrix units do. -/
theorem unit_mul (hf : Function.Injective f) (u v u' v' : I → ZMod 2) :
    F.unit f u v * F.unit f u' v' = if v = u' then F.unit f u v' else 0 := by
  set c : ℂ := ((2 : ℂ) ^ Fintype.card I)⁻¹ with hc
  set a := u + v with ha
  set a' := u' + v' with ha'
  have h1 : ∀ w w', signOf (u ⬝ᵥ w) • (F.zOp f w * F.xOp f a) *
      (signOf (u' ⬝ᵥ w') • (F.zOp f w' * F.xOp f a')) =
      (signOf (u ⬝ᵥ (w + w')) * signOf (w' ⬝ᵥ (v + u'))) •
        (F.zOp f (w + w') * F.xOp f (a + a')) := by
    intro w w'
    rw [smul_mul_smul_comm, mul_assoc, ← mul_assoc (F.xOp f a), F.xOp_mul_zOp hf, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc (F.zOp f w') (F.xOp f a), ← mul_assoc (F.zOp f w),
      F.zOp_mul, F.xOp_mul, ← signOf_add, ← signOf_add, ← signOf_add]
    congr 2
    rw [ha, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_comm w' u,
      dotProduct_comm w' v, dotProduct_comm w' u']
    abel
  calc F.unit f u v * F.unit f u' v'
      = (c * c) • ∑ w', signOf (w' ⬝ᵥ (v + u')) •
          ∑ t, signOf (u ⬝ᵥ t) • (F.zOp f t * F.xOp f (a + a')) := by
        rw [unit, unit, ← hc, ← ha, ← ha', smul_mul_smul_comm, Finset.sum_mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [h1, Finset.smul_sum, smul_smul, mul_comm (signOf (w' ⬝ᵥ (v + u')))]
        exact Equiv.sum_comp (Equiv.addRight w') fun t =>
          (signOf (u ⬝ᵥ t) * signOf (w' ⬝ᵥ (v + u'))) • (F.zOp f t * F.xOp f (a + a'))
    _ = _ := by
        rw [← Finset.sum_smul, sum_signOf_dotProduct, smul_smul]
        by_cases hvu : v = u'
        · subst hvu
          have haa : a + a' = u + v' := by
            rw [ha, ha', add_assoc, ← add_assoc v, ZModModule.add_self v, zero_add]
          rw [if_pos (ZModModule.add_self v), if_pos rfl, haa, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one, unit, ← hc]
        · rw [if_neg fun h0 => hvu ?_, if_neg hvu, mul_zero, zero_smul]
          have := congrArg (· + u') h0
          simpa [add_assoc, ZModModule.add_self] using this

/-- The adjoint of a unit. -/
theorem star_unit (hf : Function.Injective f) (u v : I → ZMod 2) :
    star (F.unit f u v) = F.unit f v u := by
  simp only [unit, star_smul, star_sum, star_mul, star_signOf, (F.star_ops f _).1,
    (F.star_ops f _).2, F.xOp_mul_zOp hf, smul_smul, ← signOf_add]
  rw [star_inv₀, star_pow, show star (2 : ℂ) = 2 by simp]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [add_comm u v, dotProduct_comm w, add_dotProduct, add_comm (v ⬝ᵥ w), ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

/-- The diagonal units sum to the identity. -/
theorem sum_unit (f : I → K) : ∑ u, F.unit f u u = 1 := by
  simp only [unit, ZModModule.add_self, F.xOp_zero, mul_one, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_signOf_dotProduct, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, F.zOp_zero, smul_smul]
  rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

/-- Renaming the qubits renames the units. -/
theorem unit_comp [DecidableEq J] (f : I → K) (e : J ≃ I) (u v : I → ZMod 2) :
    F.unit f u v = F.unit (f ∘ e) (u ∘ e) (v ∘ e) := by
  rw [unit, unit, Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)).symm _ _ fun w => ?_
  have hfam : ∀ (g : K → Pauli K) (a : I → ZMod 2),
      famSum (g ∘ f) a = famSum (g ∘ (f ∘ e)) (a ∘ e) := fun g a =>
    (Equiv.sum_comp e fun i => a i • g (f i)).symm
  congr 2
  · exact (comp_equiv_dotProduct_comp_equiv u w e).symm
  · exact congrArg shift (hfam F.z w)
  · exact congrArg shift (hfam F.x (u + v))

/-- Summing over the values on further qubits forgets them. -/
theorem sum_unit_elim [DecidableEq J] (f : I ⊕ J → K) (u v : I → ZMod 2) :
    ∑ r : J → ZMod 2, F.unit f (Sum.elim u r) (Sum.elim v r) =
      F.unit (f ∘ Sum.inl) u v := by
  have hx : ∀ r : J → ZMod 2, Sum.elim u r + Sum.elim v r = Sum.elim (u + v) 0 := fun r => by
    funext i
    cases i <;> simp [CharTwo.add_self_eq_zero]
  have hfam : ∀ (g : K → Pauli K) (a : I → ZMod 2),
      famSum (g ∘ f) (Sum.elim a 0) = famSum (g ∘ (f ∘ Sum.inl)) a := fun g a => by
    simp [famSum, Fintype.sum_sum_type]
  simp only [unit, hx, ← Finset.smul_sum]
  rw [Finset.sum_comm, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I J (ZMod 2)).symm,
    Fintype.sum_prod_type]
  have hd : ∀ (r : J → ZMod 2) (s : I → ZMod 2) (t : J → ZMod 2),
      signOf (Sum.elim u r ⬝ᵥ (Equiv.sumArrowEquivProdArrow I J (ZMod 2)).symm (s, t)) =
        signOf (u ⬝ᵥ s) * signOf (r ⬝ᵥ t) := fun r s t => by
    rw [← signOf_add]
    exact congrArg signOf (sumElim_dotProduct_sumElim u s r t)
  simp only [← Finset.sum_smul, hd, ← Finset.mul_sum, sum_signOf_dotProduct, mul_ite, mul_zero,
    ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.card_sum, pow_add, mul_inv, mul_comm, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show (Equiv.sumArrowEquivProdArrow I J (ZMod 2)).symm (s, (0 : J → ZMod 2)) =
    Sum.elim s 0 from rfl, zOp, hfam, xOp, hfam, smul_smul, smul_smul]
  congr 1
  field_simp

section Volumes

variable {V : Type} [DecidableEq V] {d k : V → ℕ}

/-- The qubits of a volume. -/
abbrev VolumeQubit (k : V → ℕ) (X : Finset V) : Type := Σ x : X, Fin (k x)

/-- The qubit of the whole system. -/
def qubitIncl (X : Finset V) (q : VolumeQubit k X) : Σ x, Fin (k x) := ⟨q.1.1, q.2⟩

omit [DecidableEq V] in
/-- A volume's qubits are told apart by the whole system. -/
theorem qubitIncl_injective (X : Finset V) : Function.Injective (qubitIncl (k := k) X) := by
  rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨y, hy⟩, j⟩ h
  simp only [qubitIncl, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h]

/-- The values of a site with `2 ^ k` levels as bits. -/
noncomputable def siteBits (hk : ∀ x, d x = 2 ^ k x) (x : V) :
    Fin (d x) ≃ (Fin (k x) → ZMod 2) :=
  Fintype.equivOfCardEq (by simp [hk x])

/-- The configurations of a volume as bit vectors. -/
noncomputable def configBits (hk : ∀ x, d x = 2 ^ k x) (X : Finset V) :
    (∀ x : X, Fin (d x)) ≃ (VolumeQubit k X → ZMod 2) :=
  (Equiv.piCongrRight fun x : X => siteBits hk x).trans
    (Equiv.piCurry fun (_ : X) _ => ZMod 2).symm

variable (F : PauliFamily (Σ x, Fin (k x))) (hk : ∀ x, d x = 2 ^ k x)

/-- The unit of two configurations. -/
noncomputable def configUnit (X : Finset V) (u v : ∀ x : X, Fin (d x)) :
    BitSpace (Σ x, Fin (k x)) →L[ℂ] BitSpace (Σ x, Fin (k x)) :=
  F.unit (qubitIncl X) (configBits hk X u) (configBits hk X v)

/-- The representation of a volume. -/
noncomputable def rep (X : Finset V) :
    VolumeOp d X →⋆ₐ[ℂ] (BitSpace (Σ x, Fin (k x)) →L[ℂ] BitSpace (Σ x, Fin (k x))) where
  toFun a := ∑ u, ∑ v, opMatrix a u v • F.configUnit hk X u v
  map_one' := by
    rw [show opMatrix (1 : VolumeOp d X) = 1 from map_one _]
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_)
      ((Equiv.sum_comp (configBits hk X) fun u => F.unit (qubitIncl X) u u).trans (F.sum_unit _))
    rw [Fintype.sum_eq_single u fun v hv => by rw [Matrix.one_apply_ne' hv, zero_smul],
      Matrix.one_apply_eq, one_smul]
    rfl
  map_mul' a b := by
    rw [show opMatrix (a * b) = opMatrix a * opMatrix b from map_mul _ _ _]
    have hmul : ∀ u v u' v', F.configUnit hk X u v * F.configUnit hk X u' v' =
        if v = u' then F.configUnit hk X u v' else 0 := fun u v u' v' => by
      rw [configUnit, configUnit, F.unit_mul (qubitIncl_injective X)]
      exact if_congr (configBits hk X).injective.eq_iff rfl rfl
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Eq.symm ((Fintype.sum_eq_single v fun u' hu' => ?_).trans ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun v' _ => by
        rw [smul_mul_smul_comm, hmul, if_neg (Ne.symm hu'), smul_zero]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v' _ => by rw [smul_mul_smul_comm, hmul, if_pos rfl]
  map_zero' := by simp [show opMatrix (0 : VolumeOp d X) = 0 from map_zero _]
  map_add' a b := by
    rw [show opMatrix (a + b) = opMatrix a + opMatrix b from map_add _ _ _]
    simp [add_smul, Finset.sum_add_distrib]
  commutes' r := by
    have hop : opMatrix (algebraMap ℂ (VolumeOp d X) r) = algebraMap ℂ _ r :=
      AlgHomClass.commutes (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm r
    rw [hop, Algebra.algebraMap_eq_smul_one (A := BitSpace _ →L[ℂ] BitSpace _), ← F.sum_unit
      (qubitIncl X), Finset.smul_sum, ← Equiv.sum_comp (configBits hk X)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_eq_single u fun v hv => by
      rw [Matrix.algebraMap_matrix_apply, if_neg (Ne.symm hv), zero_smul],
      Matrix.algebraMap_matrix_apply, if_pos rfl]
    rfl
  map_star' a := by
    rw [show opMatrix (star a) = star (opMatrix a) from
      (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm.map_star' a]
    simp only [star_sum, star_smul, configUnit, F.star_unit (qubitIncl_injective X),
      Matrix.star_apply]
    exact Finset.sum_comm

/-- The image of a single-entry operator is the unit. -/
theorem rep_matrixUnit (X : Finset V) (u v : ∀ x : X, Fin (d x)) :
    F.rep hk X (matrixUnit X u v) = F.configUnit hk X u v := by
  change ∑ u', ∑ v', opMatrix (matrixUnit X u v) u' v' • F.configUnit hk X u' v' = _
  simp [opMatrix_matrixUnit, Matrix.single_apply, ite_smul, ite_and, Finset.sum_ite_irrel]

/-- Configurations of the larger volume split into those of the smaller and of the rest. -/
def splitConfig {X Λ : Finset V} (h : X ⊆ Λ) :
    ((∀ x : X, Fin (d x)) × ∀ x : ↥(Λ \ X), Fin (d x)) ≃ ∀ x : Λ, Fin (d x) where
  toFun p x := if hx : x.1 ∈ X then p.1 ⟨x.1, hx⟩
    else p.2 ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  invFun U := (fun x => U ⟨x.1, h x.2⟩, fun x => U ⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩)
  left_inv p := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · simp
    · simp [(Finset.mem_sdiff.1 x.2).2]
  right_inv U := funext fun x => by
    by_cases hx : x.1 ∈ X <;> simp [hx]

/-- The qubits of the larger volume split in the same way. -/
def splitQubit {X Λ : Finset V} (h : X ⊆ Λ) :
    (VolumeQubit k X ⊕ VolumeQubit k (Λ \ X)) ≃ VolumeQubit k Λ where
  toFun := Sum.elim (fun q => ⟨⟨q.1.1, h q.1.2⟩, q.2⟩)
    fun q => ⟨⟨q.1.1, (Finset.mem_sdiff.1 q.1.2).1⟩, q.2⟩
  invFun q := if hx : q.1.1 ∈ X then Sum.inl ⟨⟨q.1.1, hx⟩, q.2⟩
    else Sum.inr ⟨⟨q.1.1, Finset.mem_sdiff.2 ⟨q.1.2, hx⟩⟩, q.2⟩
  left_inv q := by
    rcases q with ⟨⟨x, hx⟩, i⟩ | ⟨⟨x, hx⟩, i⟩
    · simp [hx]
    · simp [(Finset.mem_sdiff.1 hx).2]
  right_inv q := by
    by_cases hx : q.1.1 ∈ X <;> simp [hx]

/-- The representations are compatible with the inclusions. -/
theorem rep_includeOp {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X) :
    F.rep hk Λ (includeOp h a) = F.rep hk X a := by
  classical
  have hentry : ∀ u v r r', opMatrix (includeOp h a) (splitConfig h (u, r))
      (splitConfig h (v, r')) =
      if r = r' then opMatrix a u v else 0 := by
    intro u v r r'
    rw [opMatrix, includeOp, localOpOn, StarAlgEquiv.symm_apply_apply]
    simp only [Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr : r = r'
    · rw [if_pos hr, if_pos fun i hi => by simp [splitConfig, hi, hr]]
      exact congrArg₂ (opMatrix a) (funext fun x => by simp [splitConfig])
        (funext fun x => by simp [splitConfig])
    · rw [if_neg hr, if_neg fun hall => hr (funext fun x => ?_)]
      simpa [splitConfig, (Finset.mem_sdiff.1 x.2).2] using
        hall ⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩ (Finset.mem_sdiff.1 x.2).2
  have hbits : ∀ p, configBits hk Λ (splitConfig h p) ∘ splitQubit h =
      Sum.elim (configBits hk X p.1) (configBits hk (Λ \ X) p.2) := by
    intro p
    funext q
    rcases q with ⟨⟨x, hx⟩, i⟩ | ⟨⟨x, hx⟩, i⟩
    · simp [configBits, splitConfig, splitQubit, Equiv.piCongrRight, Sigma.uncurry, hx]
    · simp [configBits, splitConfig, splitQubit, Equiv.piCongrRight, Sigma.uncurry,
        (Finset.mem_sdiff.1 hx).2]
  change ∑ U, ∑ W, opMatrix (includeOp h a) U W • F.configUnit hk Λ U W =
    ∑ u, ∑ v, opMatrix a u v • F.configUnit hk X u v
  rw [← Equiv.sum_comp (splitConfig h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [← Equiv.sum_comp (splitConfig h) fun W =>
    opMatrix (includeOp h a) (splitConfig h (u, _)) W • F.configUnit hk Λ _ W,
    Fintype.sum_prod_type, hentry, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  simp only [configUnit, F.unit_comp (qubitIncl Λ) (splitQubit h), hbits]
  rw [Equiv.sum_comp (configBits hk (Λ \ X)) fun r => F.unit (qubitIncl Λ ∘ splitQubit h)
    (Sum.elim (configBits hk X u) r) (Sum.elim (configBits hk X v) r), F.sum_unit_elim]
  rfl

/-- The closed algebra generated by the images of all volumes. -/
noncomputable def algebra :
    StarSubalgebra ℂ (BitSpace (Σ x, Fin (k x)) →L[ℂ] BitSpace (Σ x, Fin (k x))) :=
  (⨆ X : Finset V, (F.rep hk X).range).topologicalClosure

instance instIsClosedAlgebra : IsClosed (F.algebra hk :
    Set (BitSpace (Σ x, Fin (k x)) →L[ℂ] BitSpace (Σ x, Fin (k x)))) :=
  StarSubalgebra.isClosed_topologicalClosure _

noncomputable instance instCStarAlgebraAlgebra : CStarAlgebra (F.algebra hk) :=
  StarSubalgebra.cstarAlgebra _

/-- The embedding of a volume. -/
noncomputable def embed (X : Finset V) : VolumeOp d X →⋆ₐ[ℂ] F.algebra hk :=
  (F.rep hk X).codRestrict _ fun a => StarSubalgebra.le_topologicalClosure _
    (le_iSup (fun Y : Finset V => (F.rep hk Y).range) X ⟨a, rfl⟩)

/-- **The embedded volumes make a quasi-local algebra.** -/
theorem isQuasiLocalAlgebra_embed : IsQuasiLocalAlgebra d (F.embed hk) where
  injective X := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => by_contra fun hne => ?_
    have hb' : F.rep hk X b = 0 := congrArg Subtype.val hb
    obtain ⟨u, v, huv⟩ := exists_opMatrix_ne_zero hne
    have h1 : F.rep hk X (opMatrix b u v • 1) = 0 := by
      simp [← sum_matrixUnit_mul_mul b u v, hb']
    rw [map_smul, map_one] at h1
    refine huv ((smul_eq_zero.1 h1).resolve_right fun h0 => ?_)
    classical
    have := congrArg (fun T : BitSpace (Σ x, Fin (k x)) →L[ℂ] BitSpace (Σ x, Fin (k x)) =>
      T (lp.single 2 0 1) 0) h0
    simp at this
  apply_includeOp h a := Subtype.ext (F.rep_includeOp hk h a)
  dense := by
    have hdir : Directed (· ≤ ·) fun X : Finset V => (F.rep hk X).range := fun X Y =>
      ⟨X ∪ Y, by rintro _ ⟨a, rfl⟩; exact ⟨_, F.rep_includeOp hk Finset.subset_union_left a⟩,
        by rintro _ ⟨a, rfl⟩; exact ⟨_, F.rep_includeOp hk Finset.subset_union_right a⟩⟩
    refine Subtype.dense_iff.2 fun y hy => ?_
    have hy' : y ∈ closure ((⨆ X : Finset V, (F.rep hk X).range : StarSubalgebra ℂ _) :
        Set (BitSpace (Σ x, Fin (k x)) →L[ℂ] BitSpace (Σ x, Fin (k x)))) := hy
    refine closure_mono (fun b hb => ?_) hy'
    rw [StarSubalgebra.coe_iSup_of_directed hdir] at hb
    obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hb
    exact ⟨F.embed hk X a, Set.mem_iUnion.2 ⟨X, a, rfl⟩, rfl⟩

end Volumes

end PauliFamily

end FurtherTheory.WalkerWangExchange
