import Canon.Lemmas.Links.Proofs.Quantum.BinarySpace
import Canon.Lemmas.Quantum.Stabilizer.CodeDimension
import Canon.Lemmas.Quantum.Stabilizer.Correctable
import Canon.Published.Stabilizer.Correctable

/-!
# Correctable sets of qubits and the binary space of a stabilizer group

A set of qubits is correctable for a stabilizer code when the logical Pauli operators that act on it
only are scalars on the code space. In terms of binary vectors this says that the binary space of
the stabilizer group contains all vectors that are orthogonal to it and vanish outside the set.

## Main results

* `Published.Links.Correctable.isCorrectable_iff`: the two conditions agree for all stabilizer
  groups.
* `Published.Links.Correctable.exists_isStabilizerGroup`: every subspace contained in its orthogonal
  is the binary space of a stabilizer group.
-/

namespace Published.Links.Correctable

open Quantum SymplecticCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}

/-- The code space of a stabilizer group is not zero. -/
theorem stabilizerCodeSpace_ne_bot (hS : IsStabilizerGroup S) : stabilizerCodeSpace S ≠ ⊥ := by
  intro h
  have h1 := hS.finrank_codeSpace
  rw [h, finrank_bot, zero_mul] at h1
  exact (pow_pos two_pos _).ne h1

/-- A Pauli operator that commutes with the group maps the code space to itself. -/
theorem apply_mem_stabilizerCodeSpace {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hP : ∀ s ∈ S, Commute P s) {ψ : QubitSpace ι} (hψ : ψ ∈ stabilizerCodeSpace S) :
    (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ ∈ stabilizerCodeSpace S := by
  refine (mem_stabilizerCodeSpace_iff _).2 fun s hs => ?_
  have h := congrArg (fun O : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) =>
    (O : QubitSpace ι →L[ℂ] QubitSpace ι) ψ) (hP s hs)
  simp only [Submonoid.coe_mul, mul_apply_eq_comp, (mem_stabilizerCodeSpace_iff ψ).1 hψ s hs] at h
  exact h.symm

/-- **Correctable sets of qubits.**  For every stabilizer group `S`, a set of qubits is correctable
in the sense of `Published.Stabilizer.IsCorrectable` if and only if it is in the sense of
`Quantum.SymplecticCode.Correctable` for the binary space of `S`. -/
theorem isCorrectable_iff (hS : IsStabilizerGroup S) (M : Set ι) :
    Stabilizer.IsCorrectable S M ↔ Correctable (Stabilizer.binarySpace S) M := by
  rw [← BinarySpace.bitsSubmodule_eq S hS.le_pauliGroup]
  have hne := stabilizerCodeSpace_ne_bot hS
  constructor
  · intro h v hv hvM
    by_contra hvW
    obtain ⟨u, hu, huv⟩ : ∃ u ∈ (pairing ι).orthogonal (bitsSubmodule S hS.le_pauliGroup),
        pairing ι u v ≠ 0 := by
      by_contra! h'
      refine hvW ?_
      rw [← LinearMap.BilinForm.orthogonal_orthogonal pairing_nondegenerate pairing_isRefl
        (bitsSubmodule S hS.le_pauliGroup)]
      exact h'
    have hcomm : ∀ w ∈ (pairing ι).orthogonal (bitsSubmodule S hS.le_pauliGroup), ∀ s ∈ S,
        Commute (pauliOfBits w) s := fun w hw s hs => by
      refine ((commute_iff_pauliBits (hS.le_pauliGroup hs) (pauliOfBits_mem w)).2 ?_).symm
      rw [pauliBits_pauliOfBits]
      exact hw _ ⟨s, hs, rfl⟩
    obtain ⟨c, hc⟩ := h (pauliOfBits v) (pauliOfBits_mem v) (by
      rw [support_eq_pauliBits (pauliOfBits_mem v), pauliBits_pauliOfBits]
      exact fun i hi => by_contra fun hiM => hi (hvM i hiM))
      fun ψ hψ => apply_mem_stabilizerCodeSpace (hcomm v hv) hψ
    obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h1 := congrArg (fun A : QubitSpace ι →L[ℂ] QubitSpace ι => A ψ)
      (mul_eq_neg_one_smul_mul_of_not_commute (pauliOfBits_mem u) (pauliOfBits_mem v) fun h' =>
        huv (by simpa only [pauliBits_pauliOfBits] using
          (commute_iff_pauliBits (pauliOfBits_mem u) (pauliOfBits_mem v)).1 h'))
    simp only [mul_apply_eq_comp, smul_apply, hc ψ hψ, map_smul,
      hc _ (apply_mem_stabilizerCodeSpace (hcomm u hu) hψ)] at h1
    have hinj (P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
        (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ ≠ 0 := fun h' => hψ0 (norm_eq_zero.1 (by
      rw [← ContinuousLinearMap.norm_map_of_mem_unitary P.2 ψ, h', norm_zero]))
    refine (smul_eq_zero.1 (by linear_combination (norm := module) h1 : ((2 : ℂ) * c) •
      (pauliOfBits u : QubitSpace ι →L[ℂ] QubitSpace ι) ψ = 0)).elim (fun h2 => ?_) (hinj _)
    refine hinj (pauliOfBits v) ?_
    rw [hc ψ hψ, (mul_eq_zero.1 h2).resolve_left two_ne_zero, zero_smul]
  · intro h P hP hPM hPS
    have hc := commute_of_mapsTo hS.le_pauliGroup hne hP hPS
    obtain ⟨s, hs, hsP⟩ := h (pauliBits P.1) (by
      rintro w ⟨s, hs, rfl⟩
      exact (commute_iff_pauliBits (hS.le_pauliGroup hs) hP).1 (hc s hs).symm) fun i hi => by
        rw [support_eq_pauliBits hP] at hPM
        exact by_contra fun h' => hi (hPM h')
    obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_of_pauliBits_eq hP (hS.le_pauliGroup hs) hsP.symm
    exact ⟨Complex.I ^ a, fun ψ hψ => by
      rw [ha, smul_apply, (mem_stabilizerCodeSpace_iff ψ).1 hψ s hs]⟩

/-- In a group of involutions, an element `z ≠ 1` has a complement: a subgroup that contains exactly
one of `P` and `z P` for every `P`. -/
theorem exists_subgroup_complement {G : Type*} [Group G] (E : Subgroup G)
    (hE : ∀ P ∈ E, P * P = 1) {z : G} (hz : z ∈ E) (hz1 : z ≠ 1) :
    ∃ S ≤ E, z ∉ S ∧ ∀ P ∈ E, P ∈ S ∨ z * P ∈ S := by
  let _ : CommGroup E := { (inferInstance : Group E) with
    mul_comm := fun P Q => by
      have h (R : E) : R⁻¹ = R := inv_eq_of_mul_eq_one_left (Subtype.ext (hE R R.2))
      rw [← h (P * Q), mul_inv_rev, h, h] }
  let _ : Module (ZMod 2) (Additive E) := AddCommGroup.zmodModule fun P => by
    rw [two_nsmul]
    exact Subtype.ext (hE _ P.toMul.2)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod 2) (Additive E), f (.ofMul ⟨z, hz⟩) ≠ 0 := by
    by_contra! h
    exact hz1 (congrArg (fun P : Additive E => P.toMul.1)
      ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 h))
  let χ : E →* Multiplicative (ZMod 2) := AddMonoidHom.toMultiplicativeRight f.toAddMonoidHom
  have hχ (a : ZMod 2) (ha : a ≠ 0) : a = 1 := (bit_eq_zero_or_one a).resolve_left ha
  refine ⟨χ.ker.map E.subtype, Subgroup.map_subtype_le _, ?_, fun P hP => ?_⟩
  · rintro ⟨P, hP, rfl⟩
    exact hf hP
  · by_cases h : f (.ofMul ⟨P, hP⟩) = 0
    · exact .inl ⟨⟨P, hP⟩, h, rfl⟩
    · refine .inr ⟨⟨z, hz⟩ * ⟨P, hP⟩, ?_, rfl⟩
      have h1 := map_add f (.ofMul ⟨z, hz⟩) (.ofMul ⟨P, hP⟩)
      rw [hχ _ h, hχ _ hf] at h1
      exact h1

/-- The operator `-1` is a phase. -/
theorem coe_neg_one : ((-1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    QubitSpace ι →L[ℂ] QubitSpace ι) = Complex.I ^ 2 • pauliString 0 0 := by
  rw [pauliString_zero, Complex.I_sq]
  exact (neg_one_smul ℂ (1 : QubitSpace ι →L[ℂ] QubitSpace ι)).symm

/-- The operator `-1` is not the identity. -/
theorem neg_one_ne_one : (-1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) ≠ 1 := by
  intro h
  have h1 : Complex.I ^ 2 • pauliString (0 : ι → ZMod 2) 0 = (1 : ℂ) • pauliString 0 0 := by
    rw [← coe_neg_one, h, one_smul, pauliString_zero, Submonoid.coe_one]
  have h2 := (smul_pauliString_inj (pow_ne_zero 2 Complex.I_ne_zero) h1).2.2
  norm_num at h2

/-- The operator `-1` is an involution. -/
theorem neg_one_mul_self :
    (-1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) * (-1) = 1 := by
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, coe_neg_one, smul_mul_smul_comm, pauliString_zero, Complex.I_sq]
  norm_num

/-- Every pattern of bits is that of an involution in the Pauli group. -/
theorem exists_involution (w : ι → ZMod 2 × ZMod 2) :
    ∃ P ∈ pauliGroup ι, P * P = 1 ∧ pauliBits P.1 = w := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, Complex.I ^ a * Complex.I ^ a *
      bitSign ((fun i => (w i).2) ⬝ᵥ fun i => (w i).1) = 1 := by
    rcases bit_eq_zero_or_one ((fun i => (w i).2) ⬝ᵥ fun i => (w i).1) with h | h <;> rw [h]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [bitSign_one]⟩
  have hI : Complex.I ∈ unitary ℂ := by simp [Unitary.mem_iff]
  refine ⟨⟨_, Unitary.smul_mem_of_mem (pow_mem hI a)
    (pauliXString_mul_pauliZString_mem_unitary (fun i => (w i).1) fun i => (w i).2)⟩,
    ⟨a, _, _, rfl⟩, Subtype.ext ?_, pauliBits_smul (pow_ne_zero a Complex.I_ne_zero) _ _⟩
  change (Complex.I ^ a • pauliString _ _) * (Complex.I ^ a • pauliString _ _) = 1
  have h0 (v : ι → ZMod 2) : v + v = 0 := funext fun i => ZModModule.add_self _
  rw [smul_mul_smul_comm, pauliString_mul, smul_smul, ha, one_smul, h0, h0, pauliString_zero]

/-- Every subspace that is contained in its orthogonal for the commutation form is the binary space
of a stabilizer group. So `Published.Links.Correctable.isCorrectable_iff` applies to all of them. -/
theorem exists_isStabilizerGroup {W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)}
    (hW : W ≤ (pairing ι).orthogonal W) :
    ∃ S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)),
      IsStabilizerGroup S ∧ Stabilizer.binarySpace S = W := by
  have hcomm {P Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP : P ∈ pauliGroup ι)
      (hPW : pauliBits P.1 ∈ W) (hQ : Q ∈ pauliGroup ι) (hQW : pauliBits Q.1 ∈ W) :
      P * Q = Q * P :=
    (commute_iff_pauliBits hP hQ).2 (hW hQW _ hPW)
  -- the involutions with bits in `W`
  let E : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :=
    { carrier := {P | P ∈ pauliGroup ι ∧ pauliBits P.1 ∈ W ∧ P * P = 1}
      one_mem' := ⟨one_mem _, by rw [Submonoid.coe_one, pauliBits_one]; exact zero_mem W, one_mul 1⟩
      mul_mem' := by
        rintro P Q ⟨hP, hPW, hP2⟩ ⟨hQ, hQW, hQ2⟩
        refine ⟨mul_mem hP hQ, by rw [pauliBits_mul hP hQ]; exact add_mem hPW hQW, ?_⟩
        rw [mul_assoc, ← mul_assoc Q P, hcomm hQ hQW hP hPW, mul_assoc P Q, hQ2, mul_one, hP2]
      inv_mem' := by
        rintro P ⟨hP, hPW, hP2⟩
        rw [← eq_inv_of_mul_eq_one_left hP2]
        exact ⟨hP, hPW, hP2⟩ }
  have hneg0 : pauliBits (-1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)).1 = 0 := by
    rw [coe_neg_one, pauliBits_smul (pow_ne_zero 2 Complex.I_ne_zero)]
    rfl
  have hneg : (-1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) ∈ E :=
    ⟨⟨2, 0, 0, coe_neg_one⟩, hneg0 ▸ zero_mem W, neg_one_mul_self⟩
  obtain ⟨S, hSE, hS, hSE'⟩ :=
    exists_subgroup_complement E (fun P hP => hP.2.2) hneg neg_one_ne_one
  have hS : IsStabilizerGroup S := ⟨fun P hP => (hSE hP).1,
    fun P hP Q hQ => hcomm (hSE hP).1 (hSE hP).2.1 (hSE hQ).1 (hSE hQ).2.1, hS⟩
  refine ⟨S, hS, ?_⟩
  rw [← BinarySpace.bitsSubmodule_eq S hS.le_pauliGroup]
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨P, hP, rfl⟩
    exact (hSE hP).2.1
  obtain ⟨P, hP, hP2, rfl⟩ := exists_involution w
  rcases hSE' P ⟨hP, hw, hP2⟩ with h | h
  · exact ⟨P, h, rfl⟩
  · refine ⟨-1 * P, h, (pauliBits_mul hneg.1 hP).trans ?_⟩
    rw [hneg0, zero_add]

end Published.Links.Correctable
