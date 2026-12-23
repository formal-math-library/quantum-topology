import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelPairing
import Canon.Published.QuantumGroup.SMatrixNumerator

/-!
# The numerator of the S-matrix of `SU(m + 1)`

`Canon.levelPairing r u v` is the alternating sum of the numbers `exp (-2πi ⟨u, v ∘ σ⟩ / r)` over
the permutations `σ` of `m + 1` coordinates, where `⟨u, v⟩` is the form on the vectors modulo
constants. `Published.QuantumGroup.sMatrixNumerator` is an alternating sum over the Weyl group of
any Cartan datum. For type `A_m` the Weyl group is the group of permutations of the coordinates, and
the first sum is the second one for the parameter `q = exp (-πi / r)`. Every weight of type `A_m`
comes from a vector of `m + 1` integers, by `QuantumGroup.CartanDatum.exists_typeAWeight_eq`.

## Main results

* `Published.Links.LevelPairing.sMatrixNumerator_typeA`: for type `A_m` the sum over the Weyl group
  is a sum over permutations.
* `Published.Links.LevelPairing.levelPairing_eq`: the two sums agree.
-/

open Finset QuantumGroup QuantumGroup.CartanDatum

namespace Published.Links.LevelPairing

variable {m : ℕ}

/-- Every permutation of the coordinates is an element of the Weyl group of type `A_m`, and its sign
is the determinant of that element. -/
theorem exists_weylGroup (σ : Equiv.Perm (Fin (m + 1))) : ∃ w : (typeA m).weylGroup,
    (∀ f, w.1 (typeAWeight m f) = typeAWeight m (f ∘ σ)) ∧
      LinearEquiv.det w.1 = Equiv.Perm.sign σ := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) :=
    Equiv.Perm.mclosure_swap_castSucc_succ m ▸ Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction with
  | one => exact ⟨1, fun _ => rfl, (map_one _).trans (map_one _).symm⟩
  | mem σ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨⟨_, (typeA m).simpleReflectionEquiv_mem i⟩,
      fun f => (simpleReflectionEquiv_apply _ i _).trans (simpleReflection_typeAWeight i f),
      (det_simpleReflectionEquiv _ i).trans (Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne).symm⟩
  | mul σ τ _ _ h h' =>
    obtain ⟨w, hw, hd⟩ := h
    obtain ⟨w', hw', hd'⟩ := h'
    refine ⟨w' * w, fun f => ?_, ?_⟩
    · exact (congrArg w'.1 (hw f)).trans (hw' _)
    · rw [Subgroup.coe_mul, map_mul, map_mul, hd, hd', mul_comm]

/-- A permutation is determined by its action on the weights. -/
theorem eq_of_typeAWeight_comp {σ τ : Equiv.Perm (Fin (m + 1))}
    (h : ∀ f, typeAWeight m (f ∘ σ) = typeAWeight m (f ∘ τ)) : σ = τ := by
  have hd (i : Fin (m + 1)) : (σ i : ℤ) - τ i = σ 0 - τ 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have := congrFun (h fun k => (k : ℕ)) i
      simp only [typeAWeight_apply, Function.comp_apply] at this
      omega
  have h0 : ∑ i, ((σ i : ℤ) - τ i) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp σ fun k => ((k : ℕ) : ℤ),
      Equiv.sum_comp τ fun k => ((k : ℕ) : ℤ), sub_self]
  rw [sum_congr rfl fun i _ => hd i, sum_const, smul_eq_zero] at h0
  refine Equiv.ext fun i => Fin.ext ?_
  have := hd i
  have := h0.resolve_left (by simp)
  omega

/-- **Type `A_m`.** The sum `Published.QuantumGroup.sMatrixNumerator` over the Weyl group is a sum
over the permutations of the `m + 1` coordinates of a weight. -/
theorem sMatrixNumerator_typeA {K : Type*} [CommRing K] (s : Kˣ) (u v : Fin (m + 1) → ℤ) :
    QuantumGroup.sMatrixNumerator (typeA m) s (typeAWeight m u) (typeAWeight m v) =
      ∑ σ : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        ((s ^ (2 * (((m : ℤ) + 1) * ∑ i, u i * v (σ i) - (∑ i, u i) * ∑ i, v i)) : Kˣ) : K) := by
  choose w hw hd using exists_weylGroup (m := m)
  have hbij : Function.Bijective w := by
    refine ⟨fun σ τ h => eq_of_typeAWeight_comp fun f => ?_, fun x => ?_⟩
    · rw [← hw, ← hw, h]
    · obtain ⟨σ, hσ⟩ := (typeA m).weylGroup_induction
        (p := fun x => ∃ σ : Equiv.Perm (Fin (m + 1)),
          ∀ f, x (typeAWeight m f) = typeAWeight m (f ∘ σ)) ⟨1, fun _ => rfl⟩
        (fun i x _ ⟨σ, hσ⟩ => ⟨σ * Equiv.swap i.castSucc i.succ, fun f => by
          rw [LinearEquiv.mul_apply, simpleReflectionEquiv_apply, hσ, simpleReflection_typeAWeight]
          rfl⟩) x.2
      refine ⟨σ, Subtype.ext (LinearEquiv.ext fun y => ?_)⟩
      obtain ⟨f, rfl, -⟩ := exists_typeAWeight_eq y
      rw [hw, hσ]
  rw [QuantumGroup.sMatrixNumerator, ← finsum_eq_sum_of_fintype]
  refine (finsum_eq_of_bijective w hbij fun σ => ?_).symm
  rw [hd, hw, scaledWeightForm_typeAWeight]
  simp only [Function.comp_apply, Equiv.sum_comp σ v]

/-- The root `exp (-πi / (r (m + 1)))` of the parameter `q = exp (-πi / r)`, of degree the
determinant `m + 1` of the Cartan matrix of type `A_m`. -/
noncomputable def levelRoot (m r : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (-(Real.pi * Complex.I / (r * (m + 1))))) (Complex.exp_ne_zero _)

/-- **The numerator of the S-matrix of `SU(m + 1)`.** The alternating sum `Canon.levelPairing r` of
two integer vectors is the value of `Published.QuantumGroup.sMatrixNumerator` for type `A_m` and
`q = exp (-πi / r)` at the weights of the two vectors. -/
theorem levelPairing_eq (r : ℕ) (u v : Fin (m + 1) → ℤ) :
    Canon.levelPairing r u v = QuantumGroup.sMatrixNumerator (typeA m) (levelRoot m r)
      (typeAWeight m u) (typeAWeight m v) := by
  rw [sMatrixNumerator_typeA, Canon.levelPairing]
  refine sum_congr rfl fun σ _ => congrArg _ ?_
  rw [Canon.expPiI_apply, levelRoot, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    ← Complex.exp_int_mul]
  congr 1
  have h : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  simp only [Canon.tracelessForm, Function.comp_apply, Equiv.sum_comp σ v]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

end Published.Links.LevelPairing
