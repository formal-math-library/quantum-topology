import Canon.Lemmas.BraidRep.Potts
import Canon.Published.Quantum.WeylOperator
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Weyl operators on the functions on `(ℤ/Q)ⁿ`

A linear map of the functions on a finite set `A` is the same as an operator on the Hilbert space
`EuclideanSpace ℂ A`.  Under this identification we compare the Weyl operators of the Potts model,
which are given by two vectors of `(ℤ/Q)ⁿ` and a character `χ` of `ℤ/Q`, with the Weyl operators
given by an element and a character of the group `(ℤ/Q)ⁿ`.

## Main results

* `Published.Links.WeylOperator.operatorEquiv_weyl`: the Weyl operators agree, and by
  `Published.Links.WeylOperator.bijective_dotChar` all of them arise when `χ` is primitive.
* `Published.Links.WeylOperator.map_weylGroup_eq_iff`: the groups of the Weyl operators with phases
  of order twelve agree exactly when `χ` is primitive or `n` is zero.
* `Published.Links.WeylOperator.operatorEquiv_pottsShift_iff`: the generators of the Potts model
  agree exactly when `χ` is the standard character.
-/

open Matrix

noncomputable section

namespace Published.Links.WeylOperator

open Quantum BraidRep

section Operators

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The linear maps of the functions on a finite set are the operators on the Hilbert space of these
functions. -/
def operatorEquiv : Module.End ℂ (A → ℂ) ≃ₐ[ℂ] (EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) :=
  LinearMap.toMatrixAlgEquiv'.trans (Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ)).toAlgEquiv

/-- The operator `operatorEquiv T` acts on functions as `T` does. -/
theorem operatorEquiv_apply (T : Module.End ℂ (A → ℂ)) (f : EuclideanSpace ℂ A) (x : A) :
    operatorEquiv T f x = T f.ofLp x := by
  change (LinearMap.toMatrix' T *ᵥ f.ofLp) x = _
  rw [LinearMap.toMatrix'_mulVec]

variable [AddCommGroup A]

/-- The values of a function transformed by a Weyl operator. -/
theorem weylOperator_apply (a : A) (ψ : AddChar A ℂ) (f : EuclideanSpace ℂ A) (x : A) :
    weylOperator a ψ f x = ψ x * f (x - a) := by
  change ((Matrix.of fun x y => if x = y + a then ψ x else 0) *ᵥ f.ofLp) x = _
  simp [Matrix.mulVec, dotProduct, ← sub_eq_iff_eq_add]

/-- A multiple of a Weyl operator by a number of absolute value one is unitary. -/
theorem smul_weylOperator_mem_unitary (a : A) (ψ : AddChar A ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ξ • weylOperator a ψ ∈ unitary (EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) := by
  have key : ξ • (Matrix.of fun x y => if x = y + a then ψ x else 0 : Matrix A A ℂ) ∈
      unitary (Matrix A A ℂ) := by
    refine Matrix.mem_unitaryGroup_iff'.2 (Matrix.ext fun y z => ?_)
    have h (x : A) : star (ξ * ψ x) * (ξ * ψ x) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_mul,
        hξ, AddChar.norm_apply]
      simp
    rw [Matrix.mul_apply, Finset.sum_eq_single (y + a)]
    · by_cases hyz : y = z
      · subst hyz
        simpa using h (y + a)
      · simp [hyz]
    · intro x _ hx
      simp [hx]
    · simp
  have h := Unitary.map_mem (Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ)) key
  rwa [map_smul] at h

end Operators

variable {Q n : ℕ} [NeZero Q]

/-- The character `v ↦ χ (b · v)` of `(ℤ/Q)ⁿ`. -/
def dotChar (χ : AddChar (ZMod Q) ℂ) (b : Fin n → ZMod Q) : AddChar (Fin n → ZMod Q) ℂ :=
  χ.compAddMonoidHom (AddMonoidHom.mk' (fun v => b ⬝ᵥ v) (dotProduct_add b))

/-- If `χ` is primitive, every character of `(ℤ/Q)ⁿ` is `v ↦ χ (b · v)` for exactly one `b`. -/
theorem bijective_dotChar {χ : AddChar (ZMod Q) ℂ} (hχ : χ.IsPrimitive) :
    Function.Bijective (dotChar χ : (Fin n → ZMod Q) → _) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun b b' h => funext fun i => ?_,
    AddChar.card_eq.symm⟩
  refine AddChar.to_mulShift_inj_of_isPrimitive hχ (DFunLike.ext _ _ fun x => ?_)
  simpa [dotChar] using DFunLike.congr_fun h (Pi.single i x)

/-- The Weyl operator `BraidRep.weyl χ a b` is the Weyl operator `Published.Quantum.weylOperator` of
the element `a` and of the character `v ↦ χ (b · v)` of `(ℤ/Q)ⁿ`. -/
theorem operatorEquiv_weyl (χ : AddChar (ZMod Q) ℂ) (a b : Fin n → ZMod Q) :
    operatorEquiv (weyl χ a b) = weylOperator a (dotChar χ b) := by
  ext f x
  rw [operatorEquiv_apply, weylOperator_apply]
  rfl

/-- The invertible operator `BraidRep.weylUnit χ a b` is the Weyl operator
`Published.Quantum.weylOperator` of `a` and of `v ↦ χ (b · v)`. -/
theorem operatorEquiv_weylUnit (χ : AddChar (ZMod Q) ℂ) (a b : Fin n → ZMod Q) :
    operatorEquiv (weylUnit χ a b).val = weylOperator a (dotChar χ b) :=
  operatorEquiv_weyl χ a b

/-- The group `BraidRep.weylGroup` of the Weyl operators with phases of order twelve is the group
`Published.Quantum.heisenbergWeylGroup` of `(ℤ/Q)ⁿ` with these phases exactly when the character `χ`
is primitive or `n` is zero. -/
theorem map_weylGroup_eq_iff (hQ : Q ∣ 12) (χ : AddChar (ZMod Q) ℂ) :
    (weylGroup hQ χ n).map (Units.mapEquiv operatorEquiv.toMulEquiv).toMonoidHom =
      (heisenbergWeylGroup (Fin n → ZMod Q) 12).map Unitary.toUnits ↔ n = 0 ∨ χ.IsPrimitive := by
  constructor
  · -- compare the two groups on the Weyl operator of a coordinate
    refine fun h => or_iff_not_imp_left.2 fun hn => ?_
    have : NeZero n := ⟨hn⟩
    let ψ : AddChar (Fin n → ZMod Q) ℂ := dotChar ZMod.stdAddChar (Pi.single 0 1)
    have hmem : Unitary.toUnits ⟨_, smul_weylOperator_mem_unitary 0 ψ (norm_one (α := ℂ))⟩ ∈
        (heisenbergWeylGroup (Fin n → ZMod Q) 12).map Unitary.toUnits :=
      ⟨_, Subgroup.subset_closure ⟨1, 0, ψ, one_pow _, rfl⟩, rfl⟩
    rw [← h] at hmem
    obtain ⟨g, ⟨ξ, a, b, -, hg⟩, hgU⟩ := hmem
    have h1 : operatorEquiv g.val = (1 : ℂ) • weylOperator 0 ψ := congrArg Units.val hgU
    have h2 (v : Fin n → ZMod Q) : ξ * χ (b ⬝ᵥ v) = ψ v := by
      have := congrArg (fun T => T (WithLp.toLp 2 1) v) h1
      simpa [hg, operatorEquiv_apply, weyl_apply, weylOperator_apply] using this
    have hξ : ξ = 1 := by simpa using h2 0
    intro x hx hχ
    refine ZMod.isPrimitive_stdAddChar Q hx (DFunLike.ext _ _ fun y => ?_)
    have h3 : χ (b 0 * (x * y)) = ZMod.stdAddChar (x * y) := by
      simpa [hξ, ψ, dotChar] using h2 (Pi.single 0 (x * y))
    have h4 : χ (x * (b 0 * y)) = 1 := DFunLike.congr_fun hχ (b 0 * y)
    rw [AddChar.mulShift_apply, ← h3, mul_left_comm, h4, AddChar.one_apply]
  · intro hχ
    have hsurj : Function.Surjective (dotChar χ : (Fin n → ZMod Q) → _) := by
      rcases hχ with rfl | hχ
      · refine fun ψ => ⟨0, DFunLike.ext _ _ fun v => ?_⟩
        rw [Subsingleton.elim v 0, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
      · exact (bijective_dotChar hχ).2
    refine le_antisymm ?_ (Subgroup.map_le_iff_le_comap.2 ((Subgroup.closure_le _).2 ?_))
    · rintro _ ⟨g, ⟨ξ, a, b, hξ, hg⟩, rfl⟩
      refine ⟨⟨ξ • weylOperator a (dotChar χ b), smul_weylOperator_mem_unitary a _
        (Complex.norm_eq_one_of_pow_eq_one hξ (by norm_num))⟩,
        Subgroup.subset_closure ⟨ξ, a, dotChar χ b, hξ, rfl⟩, Units.ext ?_⟩
      change _ = operatorEquiv g.val
      rw [hg, map_smul, operatorEquiv_weyl]
      rfl
    · rintro U ⟨ξ, a, ψ, hξ, hU⟩
      obtain ⟨b, rfl⟩ := hsurj ψ
      have hg : ((Units.mapEquiv operatorEquiv.toMulEquiv).symm (Unitary.toUnits U)).val =
          ξ • weyl χ a b := by
        refine (operatorEquiv.symm_apply_eq).2 ?_
        rw [map_smul, operatorEquiv_weyl, ← hU]
        rfl
      exact Subgroup.mem_map.2 ⟨_, ⟨ξ, a, b, hξ, hg⟩, (Units.mapEquiv _).apply_symm_apply _⟩

/-- The generator `BraidRep.pottsShift χ i` of the Potts model is `Published.Quantum.shiftClock`
exactly when `χ` is the standard character `x ↦ exp (2 π I x / Q)`. -/
theorem operatorEquiv_pottsShift_iff (χ : AddChar (ZMod Q) ℂ) {m : ℕ} (i : Fin m) :
    operatorEquiv (pottsShift χ i) = shiftClock Q i ↔ χ = ZMod.stdAddChar := by
  constructor
  · intro h
    refine DFunLike.ext _ _ fun x => ?_
    have h1 := congrArg (fun T => T (WithLp.toLp 2 1) (Pi.single i.succ x)) h
    simpa [operatorEquiv_apply, pottsShift, weyl_apply, shiftClock, weylOperator_apply] using h1
  · rintro rfl
    refine (operatorEquiv_weyl _ _ _).trans (congrArg _ (DFunLike.ext _ _ fun v => ?_))
    simp [dotChar]

end Published.Links.WeylOperator
