/-
Complexes over the Laurent polynomials with one line, at the value one of the variable.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Complexes with one line at the value one

Let the homology of a complex over the Laurent polynomials in one variable be the integers, on which
the variable acts by a sign. We put the variable equal to one. Then the complex is not exact, and if
the sign is minus one, two kills its homology.

## Main results

* `FloerTheory.TwistedInfinity.HasOneLine.not_isExact_map`
* `FloerTheory.TwistedInfinity.HasOneLine.exists_map_eq_two_smul`
-/

open Function Matrix FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- The monomials in one variable have the value one at one. -/
theorem map_single_eq_one {B : Type*} [Semiring B] {φ : Laurent 1 →+* B}
    (hφ : φ (laurentUnit 0 : (Laurent 1)ˣ) = 1) (g : Fin 1 → ℤ) :
    φ (AddMonoidAlgebra.single g 1) = 1 := by
  let F := (Units.map (φ : Laurent 1 →* B)).comp (AddMonoidAlgebra.of ℤ (Fin 1 → ℤ)).toHomUnits
  have h1 : F (.ofAdd (Pi.single 0 1)) = 1 := Units.ext hφ
  have h2 : F (.ofAdd g) = 1 := by
    rw [show g = g 0 • Pi.single 0 1 by ext i; simp [Subsingleton.elim i 0], ofAdd_zsmul, map_zpow,
      h1, one_zpow]
  exact congrArg Units.val h2

/-- If the variables are one, so are their inverses. -/
theorem map_laurentTurns {B : Type*} [Semiring B] {s : ℕ} {φ : Laurent s →+* B}
    (hφ : ∀ i, φ (laurentUnit i : (Laurent s)ˣ) = 1) (j : Fin (s + s)) :
    φ (laurentTurns s j) = 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> rw [laurentTurns]
  · rw [Fin.append_left]
    have h := map_mul φ ↑(laurentUnit i : (Laurent s)ˣ)⁻¹ ↑(laurentUnit i : (Laurent s)ˣ)
    rwa [Units.inv_mul, map_one, hφ, mul_one, eq_comm] at h
  · rw [Fin.append_right, hφ]

variable {θ χ : Laurent 1 →+* ℤ}

/-- A Laurent polynomial that vanishes at one is a multiple of the variable minus one. -/
theorem sub_one_dvd_of_map_eq_zero (hθ : θ (laurentUnit 0 : (Laurent 1)ˣ) = 1) {f : Laurent 1}
    (hf : θ f = 0) : ((laurentUnit 0 : (Laurent 1)ˣ) : Laurent 1) - 1 ∣ f := by
  let q := Ideal.Quotient.mk (Ideal.span {((laurentUnit 0 : (Laurent 1)ˣ) : Laurent 1) - 1})
  have h1 : q (laurentUnit 0 : (Laurent 1)ˣ) = 1 := by
    rw [← map_one q, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have h3 : q = (Int.castRingHom _).comp θ := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun g => ?_
    · have h4 : (AddMonoidAlgebra.single 0 r : Laurent 1) = (r : Laurent 1) :=
        (AddMonoidAlgebra.intCast_def r).symm
      rw [h4, map_intCast, map_intCast]
    · rw [map_single_eq_one h1, RingHom.comp_apply, map_single_eq_one hθ, map_one]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change q f = 0
  rw [h3, RingHom.comp_apply, hf, map_zero]

variable {G : Type*} [Fintype G] {M : Matrix G G (Laurent 1)}

/-- A cycle that vanishes at one is a multiple of a cycle. -/
theorem exists_smul_eq_of_comp_eq_zero (hθ : θ (laurentUnit 0 : (Laurent 1)ˣ) = 1)
    {x : G → Laurent 1} (hx : M *ᵥ x = 0) (h : θ ∘ x = 0) :
    ∃ u, M *ᵥ u = 0 ∧ (((laurentUnit 0 : (Laurent 1)ˣ) : Laurent 1) - 1) • u = x := by
  choose u hu using fun i => sub_one_dvd_of_map_eq_zero hθ (congrFun h i)
  have h1 : (((laurentUnit 0 : (Laurent 1)ˣ) : Laurent 1) - 1) • u = x := (funext hu).symm
  refine ⟨u, (smul_eq_zero.1 ((mulVec_smul M _ u).symm.trans (h1 ▸ hx))).resolve_left fun h0 => ?_,
    h1⟩
  simpa using (AddMonoidAlgebra.single_left_inj one_ne_zero).1 (sub_eq_zero.1 h0)

/-- The matrix at one. -/
theorem map_mulVec_comp (x : G → Laurent 1) : M.map θ *ᵥ (θ ∘ x) = θ ∘ (M *ᵥ x) :=
  funext fun i => (θ.map_mulVec M x i).symm

/-- **A complex over the Laurent polynomials with one line is not exact at one.** -/
theorem HasOneLine.not_isExact_map (h : HasOneLine χ M) (hM : M * M = 0)
    (hθ : θ (laurentUnit 0 : (Laurent 1)ˣ) = 1) : ¬ IsExact (M.map θ) := by
  obtain ⟨e, he, hk⟩ := h
  intro hex
  obtain ⟨v, hv1⟩ := he 1
  have hv : M *ᵥ v = 0 := v.2
  have hMM (w : G → Laurent 1) : M *ᵥ (M *ᵥ w) = 0 := by rw [mulVec_mulVec, hM, zero_mulVec]
  obtain ⟨w, hw⟩ := hex (θ ∘ v) (by rw [map_mulVec_comp, hv]; ext; simp)
  have hw' : θ ∘ (fun i => (w i : Laurent 1)) = w := funext fun i => map_intCast θ _
  obtain ⟨u, hu, hus⟩ := exists_smul_eq_of_comp_eq_zero (M := M) hθ
    (x := v - M *ᵥ fun i => (w i : Laurent 1)) (by rw [mulVec_sub, hv, hMM, sub_zero]) (by
      rw [← hw', map_mulVec_comp] at hw
      ext i
      simpa [sub_eq_zero] using (congrFun hw i).symm)
  have h1 : v = ⟨M *ᵥ fun i => (w i : Laurent 1), hMM _⟩ +
      (((laurentUnit 0 : (Laurent 1)ˣ) : Laurent 1) - 1) • ⟨u, hu⟩ :=
    Subtype.ext (eq_add_of_sub_eq' hus.symm)
  rw [h1, map_add, (hk _).2 ⟨_, rfl⟩, zero_add, map_smulₛₗ, map_sub, map_one, smul_eq_mul] at hv1
  obtain h2 | h2 := Int.isUnit_iff.1 ((laurentUnit 0).isUnit.map χ) <;> rw [h2] at hv1 <;> omega

/-- **At one the homology is killed by two**, if the variable does not act trivially. -/
theorem HasOneLine.exists_map_eq_two_smul (h : HasOneLine χ M) (hM : M * M = 0)
    (hθ : θ (laurentUnit 0 : (Laurent 1)ˣ) = 1) (hχ : χ (laurentUnit 0 : (Laurent 1)ˣ) ≠ 1)
    {v : G → ℤ} (hv : M.map θ *ᵥ v = 0) : ∃ w, M.map θ *ᵥ w = 2 • v := by
  obtain ⟨e, he, hk⟩ := h
  have h1 := (Int.isUnit_iff.1 ((laurentUnit 0).isUnit.map χ)).resolve_left hχ
  have hMM (w : G → Laurent 1) : M *ᵥ (M *ᵥ w) = 0 := by rw [mulVec_mulVec, hM, zero_mulVec]
  let v' (i : G) : Laurent 1 := v i
  have hv' : θ ∘ v' = v := funext fun i => map_intCast θ _
  obtain ⟨u, hu, hus⟩ := exists_smul_eq_of_comp_eq_zero (M := M) hθ (hMM v') (by
    rw [← map_mulVec_comp, hv', hv])
  have h2 := (hk ⟨M *ᵥ v', hMM v'⟩).2 ⟨v', rfl⟩
  rw [show (⟨M *ᵥ v', hMM v'⟩ : LinearMap.ker M.mulVecLin) =
    (((laurentUnit 0 : (Laurent 1)ˣ) : Laurent 1) - 1) • ⟨u, hu⟩ from Subtype.ext hus.symm,
    map_smulₛₗ, map_sub, map_one, h1, smul_eq_mul] at h2
  obtain ⟨w, hw⟩ := (hk ⟨u, hu⟩).1 (by omega)
  let x : LinearMap.ker M.mulVecLin :=
    ⟨v' - (((laurentUnit 0 : (Laurent 1)ˣ) : Laurent 1) - 1) • w, by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_smul, hw, hus, sub_self]⟩
  obtain ⟨y, hy⟩ := (hk ((((laurentUnit 0 : (Laurent 1)ˣ) : Laurent 1) + 1) • x)).1 (by
    rw [map_smulₛₗ, map_add, map_one, h1, neg_add_cancel, zero_smul])
  refine ⟨θ ∘ y, ?_⟩
  rw [map_mulVec_comp, hy, ← hv']
  ext i
  simp [x, hθ, one_add_one_eq_two]

end FloerTheory.TwistedInfinity
