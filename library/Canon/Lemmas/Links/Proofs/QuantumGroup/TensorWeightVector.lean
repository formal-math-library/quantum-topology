import Canon.Lemmas.QuantumSchurWeyl.WeightSpaces
import Canon.QuantumGroup.WeightModule

/-!
# Weight vectors of the quantum tensor space

The tensor power `V^{⊗n}` of the vector representation of `U_q(gl_N)` is a module over the quantum
group through `Hopf.tensorPowerRep`.  A word of length `n` in `N` letters has a weight, the sum of
the weights of its letters.  The weight vectors `QuantumSchurWeyl.IsWeightVector` of a word are
defined by the generators `K_a`; they are the nonzero vectors of the weight space
`QuantumGroup.weightSpace` of the weight of the word.
-/

open scoped TensorProduct

noncomputable section

namespace Published.Links.TensorWeight

open QuantumGroup QuantumSchurWeyl

variable {N n : ℕ}

/-- The weight of a word: `K_μ` multiplies the word by `q` to the power of the sum of the entries
of `μ` at the letters of the word. -/
def wordWeight (f : Fin n → Fin N) : (Fin N → ℤ) →+ ℤ :=
  ∑ m, Pi.evalAddMonoidHom (fun _ : Fin N => ℤ) (f m)

/-- The weight of a word in terms of the numbers of its letters. -/
theorem wordWeight_apply (f : Fin n → Fin N) (μ : Fin N → ℤ) :
    wordWeight f μ = ∑ a, μ a * letterCount f a := by
  classical
  have h : wordWeight f μ = ∑ m, μ (f m) := by simp [wordWeight]
  rw [h, ← Finset.sum_fiberwise (g := f)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2], Finset.sum_const,
    nsmul_eq_mul, mul_comm, letterCount]

variable (q : ℂˣ)

/-- The weight space `QuantumGroup.weightSpace` of the tensor power of the vector representation,
on which `U_q(gl_N)` acts by `Hopf.tensorPowerRep`. -/
def tensorWeightSpace (hq : q ^ 2 ≠ 1) (n : ℕ) (wt : (Fin N → ℤ) →+ ℤ) :
    Submodule ℂ (⨂[ℂ]^n (Fin N → ℂ)) :=
  letI : Module (Uq ℂ q (glLattice N)) (⨂[ℂ]^n (Fin N → ℂ)) :=
    Module.compHom _ (Hopf.tensorPowerRep (glVectorRep q N hq) n).toRingHom
  haveI : IsScalarTower ℂ (Uq ℂ q (glLattice N)) (⨂[ℂ]^n (Fin N → ℂ)) :=
    ⟨fun c x v => LinearMap.congr_fun (map_smul (Hopf.tensorPowerRep (glVectorRep q N hq) n) c x) v⟩
  weightSpace q (glLattice N) (⨂[ℂ]^n (Fin N → ℂ)) wt

/-- A vector of the tensor power lies in a weight space when the generators `K_a` act on it as they
should. -/
theorem mem_tensorWeightSpace_iff (hq : q ^ 2 ≠ 1) (wt : (Fin N → ℤ) →+ ℤ)
    (l : ⨂[ℂ]^n (Fin N → ℂ)) :
    l ∈ tensorWeightSpace q hq n wt ↔ ∀ a, Hopf.tensorPowerRep (glVectorRep q N hq) n
      (Uq.K ℂ q (glLattice N) (Pi.single a 1)) l = ((q ^ wt (Pi.single a 1) : ℂˣ) : ℂ) • l := by
  refine ⟨fun h a => h (Pi.single a 1), fun h => ?_⟩
  let π := Hopf.tensorPowerRep (glVectorRep q N hq) n
  let S : AddSubgroup (Fin N → ℤ) :=
    { carrier := {μ | π (Uq.K ℂ q (glLattice N) μ) l = ((q ^ wt μ : ℂˣ) : ℂ) • l}
      zero_mem' := by
        change π _ l = _
        simp [Uq.K_zero]
      add_mem' := fun {μ ν} hμ hν => by
        change π _ l = _ at hμ hν ⊢
        rw [← Uq.K_mul_K, map_mul, Module.End.mul_apply, hν, map_smul, hμ, smul_smul, map_add,
          zpow_add, mul_comm, Units.val_mul]
      neg_mem' := fun {μ} hμ => by
        change π _ l = _ at hμ ⊢
        have e : π (Uq.K ℂ q (glLattice N) (-μ)) (π (Uq.K ℂ q (glLattice N) μ) l) = l := by
          rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, map_one,
            Module.End.one_apply]
        rw [hμ, map_smul] at e
        rw [map_neg, zpow_neg, Units.val_inv_eq_inv_val, eq_inv_smul_iff₀ (Units.ne_zero _), e] }
  intro μ
  change μ ∈ S
  rw [← Finset.univ_sum_single μ]
  refine sum_mem fun a _ => ?_
  rw [← mul_one (μ a), ← smul_eq_mul, Pi.single_smul]
  exact S.zsmul_mem (h a) (μ a)

/-- The value of the weight of a word at the generator `K_a` is the number of letters `a`. -/
theorem wordWeight_single (f : Fin n → Fin N) (a : Fin N) :
    wordWeight f (Pi.single a 1) = letterCount f a := by
  simp [wordWeight_apply, Pi.single_apply]

variable {q} (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (W : Submodule ℂ (⨂[ℂ]^n (Fin N → ℂ)))

/-- The weight vectors `QuantumSchurWeyl.IsWeightVector` of a word in a subspace of the tensor power
are the nonzero vectors of this subspace in the weight space `QuantumGroup.weightSpace` of the
weight of the word. -/
theorem isWeightVector_iff (f : Fin n → Fin N) (l : ⨂[ℂ]^n (Fin N → ℂ)) :
    IsWeightVector q hq W f l ↔
      l ∈ W ∧ l ≠ 0 ∧ l ∈ tensorWeightSpace q (hq 2 two_pos) n (wordWeight f) := by
  rw [mem_tensorWeightSpace_iff]
  simp only [wordWeight_single, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- Every nonzero vector of a weight space `QuantumGroup.weightSpace` of the tensor power is a
weight vector `QuantumSchurWeyl.IsWeightVector` of some word: no other weights occur. -/
theorem exists_isWeightVector {wt : (Fin N → ℤ) →+ ℤ} {l : ⨂[ℂ]^n (Fin N → ℂ)} (hl : l ∈ W)
    (h0 : l ≠ 0) (h : l ∈ tensorWeightSpace q (hq 2 two_pos) n wt) :
    ∃ f, wordWeight f = wt ∧ IsWeightVector q hq W f l := by
  obtain ⟨f, hf⟩ := exists_word_of_eigenvector q hq h0 (fun a => wt (Pi.single a 1))
    fun a => by
      rw [← Units.val_zpow_eq_zpow_val]
      exact (mem_tensorWeightSpace_iff q (hq 2 two_pos) wt l).1 h a
  have e : wordWeight f = wt := by
    refine AddMonoidHom.functions_ext' _ _ _ fun a => ?_
    ext
    simp [wordWeight_single, hf]
  exact ⟨f, e, (isWeightVector_iff hq W f l).2 ⟨hl, h0, e ▸ h⟩⟩

end Published.Links.TensorWeight
