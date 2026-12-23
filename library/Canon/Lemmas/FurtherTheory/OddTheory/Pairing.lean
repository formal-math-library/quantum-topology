/-
Direct sums, parity and the pairing for the maps of correspondences on polyvectors.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.Correspondence
import Canon.Lemmas.FurtherTheory.OddTheory.PolyvectorTensor

/-!
# Direct sums, parity and the pairing

The polyvectors of a direct sum of groups are the tensor product of those of the summands, the maps
of correspondences respect the parity, and the correspondence `E × E → E ← 0` of the addition is a
perfect pairing.

## Main definitions

* `FurtherTheory.OddTheory.sumTensor e`: the isomorphism for a direct sum.

## Main results

* `FurtherTheory.OddTheory.involute_corr`: the maps of correspondences are even.
* `FurtherTheory.OddTheory.eq_zero_of_corr_add`: the pairing is perfect.
-/

open Module TensorProduct

noncomputable section

namespace FurtherTheory.OddTheory

variable {E F G A B T : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup T]

/-- The homomorphisms from a direct sum. -/
def homProdEquiv (e : A × B ≃+ T) : ((A →+ ℂ) × (B →+ ℂ)) ≃ₗ[ℂ] (T →+ ℂ) where
  toFun φ := (φ.1.coprod φ.2).comp e.symm.toAddMonoidHom
  map_add' φ ψ := AddMonoidHom.ext fun x => by simp [add_add_add_comm]
  map_smul' c φ := AddMonoidHom.ext fun x => by simp [mul_add]
  invFun φ := (φ.comp (e.toAddMonoidHom.comp (.inl A B)), φ.comp (e.toAddMonoidHom.comp (.inr A B)))
  left_inv φ := by ext <;> simp
  right_inv φ := by
    ext x
    simp [← map_add]

/-- The polyvectors for a direct sum of groups are the tensor product of those for the summands. -/
def sumTensor (e : A × B ≃+ T) :
    Polyvector (A →+ ℂ) ⊗[ℂ] Polyvector (B →+ ℂ) ≃ₗ[ℂ] Polyvector (T →+ ℂ) :=
  tensorEquiv (homProdEquiv e)

theorem sumTensor_tmul (e : A × B ≃+ T) (x : Polyvector (A →+ ℂ)) (y : Polyvector (B →+ ℂ)) :
    sumTensor e (x ⊗ₜ y) = pull ((AddMonoidHom.fst A B).comp e.symm.toAddMonoidHom) x *
      pull ((AddMonoidHom.snd A B).comp e.symm.toAddMonoidHom) y := by
  rw [sumTensor, tensorEquiv_tmul]
  have h₁ : (homProdEquiv e).toLinearMap ∘ₗ LinearMap.inl ℂ (A →+ ℂ) (B →+ ℂ) =
      restrict ((AddMonoidHom.fst A B).comp e.symm.toAddMonoidHom) := by
    ext φ x
    simp [homProdEquiv, restrict]
  have h₂ : (homProdEquiv e).toLinearMap ∘ₗ LinearMap.inr ℂ (A →+ ℂ) (B →+ ℂ) =
      restrict ((AddMonoidHom.snd A B).comp e.symm.toAddMonoidHom) := by
    ext φ x
    simp [homProdEquiv, restrict]
  rw [h₁, h₂, pull, pull]

section Parity

open CliffordAlgebra (involute)

variable [Module.Free ℤ E] [Module.Finite ℤ E] [Module.Finite ℤ G]

/-- The maps of correspondences are even. -/
theorem involute_corr (i : E →+ G) (j : F →+ G) (x : Polyvector (E →+ ℂ)) :
    corr i j (involute x) = involute (corr i j x) := by
  obtain ⟨n, b, hb⟩ := exists_rationalBasis G
  have h : involute (pull (.fst G E) (volume G)) = pull (.fst G E) (volume G) := by
    rw [pull, push_volume hb, map_smul, involute_boxes]
  have h₁ : pull (.snd G E) (involute x) = involute (pull (.snd G E) x) := (involute_push _ _).symm
  rw [corr_apply, h₁, ← h, ← map_mul, cut, contract_involute]
  exact (involute_push _ _).symm

end Parity

section Pairing

variable [Module.Free ℤ E] [Module.Finite ℤ E]

/-- A polyvector whose products with all others have no top part is zero. -/
theorem eq_zero_of_cut_mul {x : Polyvector (E →+ ℂ)}
    (h : ∀ y, pull (0 : E →+ E) (cut (.id E) (x * y)) = 0) : x = 0 := by
  have key : ∀ K : Polyvector (E × E →+ ℂ),
      pull (.inl E E) (cut (.inr E E) (pull (.snd E E) x * K)) = 0 := by
    intro K
    obtain ⟨t, rfl⟩ := (sumTensor (AddEquiv.prodComm : E × E ≃+ E × E)).surjective K
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, mul_add, map_add, map_add, ha, hb, add_zero]
    | tmul y z =>
      have e₁ : (AddMonoidHom.fst E E).comp
          (AddEquiv.prodComm : E × E ≃+ E × E).symm.toAddMonoidHom = .snd E E := rfl
      have e₂ : (AddMonoidHom.snd E E).comp
          (AddEquiv.prodComm : E × E ≃+ E × E).symm.toAddMonoidHom = .fst E E := rfl
      have e₃ : (AddMonoidHom.snd E E).comp (.inr E E) = .id E := rfl
      have e₄ : (AddMonoidHom.snd E E).comp (.inl E E) = 0 := rfl
      rw [sumTensor_tmul, e₁, e₂, ← mul_assoc, ← map_mul, cut_mul_pull fun _ => rfl, cut_pull, e₃,
        map_mul (pull _), pull_pull, e₄, h, zero_mul]
  have e : corr (.id E) (.id E) x = x :=
    (corr_of_bijective (i := .id E) (r := .id E) Function.bijective_id rfl x).trans (pull_id x)
  let t : E × E →+ E × E := (AddMonoidHom.fst E E + .snd E E).prod (.snd E E)
  have h₁ : pull (.fst E E) (volume E) * pull (.snd E E) x =
      pull t (pull (.snd E E) x * pull (.fst E E - .snd E E) (volume E)) := by
    have e₁ : (AddMonoidHom.snd E E).comp t = .snd E E := rfl
    have e₂ : (AddMonoidHom.fst E E - .snd E E).comp t = .fst E E := by
      ext
      simp [t]
    rw [map_mul, pull_pull, pull_pull, e₁, e₂, pull_volume_mul_comm]
  have h₂ : t.comp ((-AddMonoidHom.id E).prod (.id E)) = .inr E E := by
    ext <;> simp [t]
  have h₃ : t.comp ((AddMonoidHom.inl E E).comp (.id E)) = .inl E E := by
    ext <;> simp [t]
  rw [← e, corr_apply, h₁, cut_pull, h₂, pull_pull, h₃, key]

/-- The map of the correspondence `E × E → E ← 0` of the addition. -/
theorem corr_add (x y : Polyvector (E →+ ℂ)) :
    corr (.fst E E + .snd E E) (0 : F →+ E) (pull (.fst E E) x * pull (.snd E E) y) =
      pull 0 (cut (.id E) (x * pull (-.id E) y)) := by
  let e₁ : E × E × E →+ E := (AddMonoidHom.fst E E).comp (.snd E (E × E))
  let e₂ : E × E × E →+ E := (AddMonoidHom.snd E E).comp (.snd E (E × E))
  let b : E × E × E →+ E := e₂ + .fst E (E × E)
  let k : E × E →+ E × E × E := (-(AddMonoidHom.fst E E + .snd E E)).prod (.id (E × E))
  let l : E →+ E × E × E := k.comp (.inl E E)
  let r : E →+ E × E × E := k.comp (.inr E E)
  have h₁ : pull (.fst E (E × E)) (volume E) * pull (.snd E (E × E))
      (pull (.fst E E) x * pull (.snd E E) y) =
        pull e₁ x * (pull (.fst E (E × E)) (volume E) * pull b y) := by
    have h : pull (.fst E (E × E)) (volume E) * pull e₂ y =
        pull (.fst E (E × E)) (volume E) * pull b y := by
      refine push_volume_mul_push _ (fun φ => ⟨-φ, ?_⟩) y
      ext
      simp [restrict, b]
    rw [← h, map_mul, pull_pull, pull_pull, ← mul_assoc, pull_volume_mul_comm, mul_assoc]
  have h₂ : cut r (pull (.fst E (E × E)) (volume E)) = 1 := by
    have e : (AddMonoidHom.fst E (E × E)).comp r = -.id E := by
      ext
      simp [r, k]
    have hb : Function.Bijective (-AddMonoidHom.id E) := (Equiv.neg E).bijective
    rw [cut_pull, e, cut_volume_of_bijective hb, map_one]
  have h₃ (z) : pull (0 : F →+ E × E × E) (cut l z) = pull 0 (cut (.id E) (pull l z)) := by
    rw [cut_pull, pull_pull, AddMonoidHom.comp_zero, AddMonoidHom.comp_id]
  have h₄ : cut r (pull e₁ x * (pull (.fst E (E × E)) (volume E) * pull b y)) =
      pull e₁ x * pull b y := by
    rw [cut_pull_mul fun _ => rfl, cut_mul_pull fun _ => by simp [b, e₂, r, k], h₂, one_mul]
  have h₅ : e₁.comp l = .id E := rfl
  have h₆ : b.comp l = -.id E := by
    ext
    simp [b, e₂, l, k]
  rw [corr_apply, AddMonoidHom.comp_zero, h₁, cut_prod, h₄, h₃, map_mul (pull l), pull_pull,
    pull_pull, h₅, h₆, pull_id]

/-- The pairing given by the correspondence `E × E → E ← 0` of the addition is not degenerate. -/
theorem eq_zero_of_corr_add {x : Polyvector (E →+ ℂ)}
    (h : ∀ y, corr (.fst E E + .snd E E) (0 : F →+ E) (pull (.fst E E) x * pull (.snd E E) y) = 0) :
    x = 0 := by
  refine eq_zero_of_cut_mul fun y => ?_
  have e : (-AddMonoidHom.id E).comp (-.id E) = .id E := by
    ext
    simp
  have e' : (0 : E →+ E) = (0 : F →+ E).comp (0 : E →+ F) := rfl
  have hy := h (pull (-.id E) y)
  rw [corr_add, pull_pull, e, pull_id] at hy
  rw [e', ← pull_pull, hy, map_zero]

end Pairing

end FurtherTheory.OddTheory

end
