import Canon.Topology.Knot.Khovanov.Basic

/-!
# The split map does not depend on the chosen section

When one circle splits in two, `Khovanov.comulAlong R f σ` multiplies by `ε` put at either
successor.  As `ε ^ 2 = 0`, it does not matter to which of the two successors the old label is
carried.
-/

namespace Khovanov

open scoped TensorProduct

open Function (LeftInverse)

set_option maxSynthPendingDepth 3

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq κ]

/-- The generator `ε` of the factor at `k`. -/
private noncomputable def epsAt (k : κ) : ⨂[R] _ : κ, DualNumber R :=
  PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) k DualNumber.eps

private theorem epsAt_mul_self (k : κ) : epsAt (R := R) k * epsAt k = 0 := by
  rw [epsAt, ← map_mul, DualNumber.eps_mul_eps, map_zero]

private theorem single_eq_add_smul_epsAt (k : κ) (x : DualNumber R) :
    PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) k x =
      algebraMap R _ x.fst + x.snd • epsAt k := by
  have hx : x = algebraMap R (DualNumber R) x.fst + x.snd • DualNumber.eps := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  conv_lhs => rw [hx]
  rw [map_add, AlgHom.commutes, map_smul]
  rfl

variable [Fintype ι] [Fintype κ]

/-- With one index `b` off the image of the section, the split multiplies by `ε` at `b` plus `ε`
at the other successor of its circle. -/
private theorem comulAlong_tprod_eq (f : κ → ι) (σ : ι → κ) (b : κ)
    (hs : ∀ k, σ (f k) ≠ k ↔ k = b) (w : ι → DualNumber R) :
    comulAlong R f σ (⨂ₜ[R] i, w i) =
      (epsAt (σ (f b)) + epsAt b) * ∏ i,
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) (σ i) (w i) := by
  have hf : (Finset.univ.filter fun k => σ (f k) ≠ k) = {b} := by
    ext k
    simp [hs k]
  have hm : mulAlong R σ (⨂ₜ[R] i, w i) = ∏ i,
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) (σ i) (w i) := by
    rw [mulAlong, PiTensorProduct.lift.tprod]
    rfl
  have hc : comul R 1 =
      (1 : DualNumber R) ⊗ₜ[R] DualNumber.eps + DualNumber.eps ⊗ₜ[R] (1 : DualNumber R) := by
    simp [comul]
  rw [comulAlong, LinearMap.comp_apply, hf, Finset.sum_singleton, hm, hc, map_add,
    TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply]
  show (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) (σ (f b)) 1 *
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) b DualNumber.eps +
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) (σ (f b))
          DualNumber.eps *
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) b 1) * _ = _
  rw [map_one, map_one, one_mul, mul_one, add_comm]
  rfl

/-- **Independence of the section.**  If `f` joins exactly two indices, the split maps of any two
sections of it agree: either successor of the circle that splits may carry its label. -/
theorem comulAlong_eq_of_leftInverse (f : κ → ι) {σ σ' : ι → κ} (hσ : LeftInverse f σ)
    (hσ' : LeftInverse f σ') (hcard : Fintype.card κ = Fintype.card ι + 1) :
    comulAlong R f σ = comulAlong R f σ' := by
  classical
  rcases eq_or_ne σ σ' with rfl | hne
  · rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have key : ∀ {τ : ι → κ}, LeftInverse f τ → ∀ {c : κ}, τ (f c) ≠ c →
      ∀ k, τ (f k) ≠ k ↔ k = c := by
    intro τ hτ c hc k
    refine ⟨fun hk => ?_, fun h => h ▸ hc⟩
    by_contra hkc
    have hd : ∀ z ∈ ({k, c} : Finset κ), z ∉ Finset.univ.image τ := by
      intro z hz hz'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz'
      rcases Finset.mem_insert.1 hz with h | h
      · exact hk (by rw [← h, hτ j])
      · rw [Finset.mem_singleton] at h
        exact hc (by rw [← h, hτ j])
    have := Finset.card_le_univ (({k, c} : Finset κ) ∪ Finset.univ.image τ)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 hd),
      Finset.card_image_of_injective _ hτ.injective, Finset.card_pair hkc, Finset.card_univ] at this
    omega
  have hb : σ (f (σ' i)) ≠ σ' i := by rw [hσ' i]; exact hi
  have ha : σ' (f (σ i)) ≠ σ i := by rw [hσ i]; exact Ne.symm hi
  have hj : ∀ j ∈ Finset.univ.erase i, σ j = σ' j := by
    intro j hj
    by_contra h
    have h' : σ (f (σ' j)) ≠ σ' j := by rw [hσ' j]; exact h
    have := congrArg f ((key hσ hb _).1 h')
    rw [hσ' j, hσ' i] at this
    exact (Finset.mem_erase.1 hj).1 this
  ext w
  simp only [LinearMap.compMultilinearMap_apply]
  rw [comulAlong_tprod_eq f σ _ (key hσ hb), comulAlong_tprod_eq f σ' _ (key hσ' ha), hσ' i, hσ i,
    add_comm (epsAt (σ' i)), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc,
    Finset.prod_congr rfl fun j hjm => by rw [hj j hjm]]
  congr 1
  rw [single_eq_add_smul_epsAt, single_eq_add_smul_epsAt, mul_add, mul_add, mul_smul_comm,
    mul_smul_comm, add_mul, add_mul, add_mul, epsAt_mul_self, epsAt_mul_self, zero_add, add_zero,
    mul_comm (epsAt (R := R) (σ' i)) (epsAt (σ i))]

end Khovanov
