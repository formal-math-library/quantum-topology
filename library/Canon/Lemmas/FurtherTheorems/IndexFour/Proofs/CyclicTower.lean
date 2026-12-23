import Canon.Lemmas.FurtherTheorems.IndexFour.CrossedCommutant
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.PhaseTower
import Canon.Lemmas.FurtherTheorems.IndexFour.TracialFactor

/-!
# The tower of an automorphism of finite outer period

Let `θ` be an automorphism of a star-algebra `A` with a faithful invariant trace. The fixed points
of the circle in the tower `M₂^{⊗ k} ⊗ (A ⋊ θ)` form a Jones tower whose first step is the inclusion
of `{x ⊕ θ x}` in `M₂(A)`. If `θ` has outer period `n` and obstruction `γ`, its lattice of relative
commutants depends on `n` and `γ` only.

## Main results

* `FurtherTheorems.IndexFour.isAlgebraicJonesTower_cyclic`: the tower.
* `FurtherTheorems.IndexFour.lattice_isomorphic_cyclic`: its lattice depends on `n` and `γ` only.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheorems.IndexFour

open TensorTower Subfactor Subfactor.JonesAmplification Crossed
open Subfactor.Tower (lattice)

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {θ : A ≃⋆ₐ[ℂ] A}

/-- The unitaries `U ^ (q - p)` of the crossed product. -/
def diffShift (θ : A ≃⋆ₐ[ℂ] A) (p q : Fin 2) : Crossed θ :=
  shift θ (Multiplicative.ofAdd ((q : ℤ) - (p : ℤ)))

omit [StarModule ℂ A] in
/-- They are unitary. -/
theorem diffShift_mul_star (p q : Fin 2) : diffShift θ p q * star (diffShift θ p q) = 1 :=
  Unitary.coe_mul_star_self _

/-- The phases at the site zero. -/
theorem siteWeight_zero (c : Circle) (p : Fin 2) : siteWeight c 0 p = c ^ (p : ℤ) := by
  unfold siteWeight
  fin_cases p
  · simp
  · simp

/-- The circle acts on the unitaries `U ^ (q - p)`. -/
theorem rot_diffShift (c : Circle) (p q : Fin 2) :
    rot θ c (diffShift θ p q) = ((c ^ ((q : ℤ) - (p : ℤ)) : Circle) : ℂ) • diffShift θ p q := by
  have h := rot_term c (1 : A) ((q : ℤ) - (p : ℤ)) (θ := θ)
  unfold term at h
  rwa [map_one, one_mul] at h

/-- The twisted matrix units are fixed by the circle. -/
theorem twistedUnit_mem_fixedLevel (p q : Fin 2) :
    twistedUnit (diffShift θ) p q ∈ fixedLevel phase (rot θ) 1 := by
  refine FixedTower.mem_level.2 ⟨tmul_mem_ampLevel ?_ _, fun c => ?_⟩
  · unfold level
    rw [Finset.range_one]
    exact siteUnit_mem_loc 0 p q
  · have h : siteWeight c 0 p / siteWeight c 0 q * c ^ ((q : ℤ) - (p : ℤ)) = 1 := by
      rw [siteWeight_zero, siteWeight_zero, zpow_sub, ← div_eq_mul_inv, div_mul_div_cancel,
        div_self']
    unfold twistedUnit
    rw [tensorHom_tmul, phase_siteUnit, rot_diffShift, TensorProduct.smul_tmul_smul,
      ← Circle.coe_mul, h, Circle.coe_one, one_smul]

/-- The first step of the tower has a basis. -/
theorem hasTwistedBasis_cyclic : HasTwistedBasis phase (rot θ) (diffShift θ) := by
  refine ⟨2 * 2, fun i => (2 : ℂ) • twistedUnit (diffShift θ) (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2,
    fun i => star (twistedUnit (diffShift θ) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2),
    fun i => SMulMemClass.smul_mem _ (twistedUnit_mem_fixedLevel _ _),
    fun i => star_mem (twistedUnit_mem_fixedLevel _ _), fun x _ => ?_⟩
  rw [Equiv.sum_comp finProdFinEquiv.symm fun j => (2 : ℂ) • twistedUnit (diffShift θ) j.1 j.2 * x *
    star (twistedUnit (diffShift θ) j.1 j.2), Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [smul_mul_assoc, smul_mul_assoc]

variable {φ : A →ₗ[ℂ] ℂ}

/-- The circle preserves the levels. -/
theorem phase_mem_level (c : Circle) (k : ℕ) (t : TensorTower 2) (ht : t ∈ level 2 k) :
    phase c t ∈ level 2 k := phase_mem_loc c ht

/-- **The tower of an automorphism.** -/
theorem isAlgebraicJonesTower_cyclic (hφ : IsTracialFactor φ) :
    IsAlgebraicJonesTower (fixedLevel phase (rot θ)) (fun k => jones 2 k ⊗ₜ[ℂ] (1 : Crossed θ))
      (ampTr TensorTower.tr (extendTrace θ φ)) :=
  isAlgebraicJonesTower_fixedLevel phase_mem_level phase_jones (extendTrace_one hφ.map_one)
    (extendTrace_mul_comm hφ.map_mul_comm (hφ.map_apply θ))
    (exists_pos_extendTrace (hφ.map_apply θ) hφ.exists_pos) diffShift_mul_star
    hasTwistedBasis_cyclic

/-- The fixed points of the circle are the coefficients. -/
theorem forall_rot_eq_iff {a : Crossed θ} : (∀ c, rot θ c a = a) ↔ a ∈ Set.range (coeffHom θ) :=
  ⟨fun h => ⟨_, (eq_coeffHom_of_rot h).symm⟩, by
    rintro ⟨b, rfl⟩ c
    exact rot_coeffHom c b⟩

/-- The commutant of the coefficients is the algebra of Laurent polynomials. -/
theorem forall_commute_iff_mem_range_loop {n : ℕ} {u : A} {γ : ℂ} (h : IsTwist θ n u γ)
    (hA : HasTrivialCentre A) (x : Crossed θ) :
    (∀ a, (∀ c, rot θ c a = a) → a * x = x * a) ↔ x ∈ Set.range h.loop := by
  constructor
  · intro hx
    refine h.mem_range_loop fun j => h.eq_of_intertwines hA fun a => ?_
    rw [← at_coeffHom_mul, hx _ fun c => rot_coeffHom c a, at_mul_coeffHom]
  · rintro ⟨y, rfl⟩ a ha
    obtain ⟨b, rfl⟩ := forall_rot_eq_iff.1 ha
    exact h.coeffHom_mul_loop b y

section Compare

variable {A' : Type*} [Ring A'] [StarRing A'] [Algebra ℂ A'] [StarModule ℂ A']
  {θ' : A' ≃⋆ₐ[ℂ] A'} {φ' : A' →ₗ[ℂ] ℂ} {H K : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- **The lattice of the tower of an automorphism depends only on its outer period and its
obstruction.** -/
theorem lattice_isomorphic_cyclic {n : ℕ} {u : A} {u' : A'} {γ : ℂ} (h : IsTwist θ n u γ)
    (h' : IsTwist θ' n u' γ) (hφ : IsTracialFactor φ) (hφ' : IsTracialFactor φ')
    (hJ : IsJonesTower N M (fixedLevel phase (rot θ)) (fun k => jones 2 k ⊗ₜ[ℂ] (1 : Crossed θ))
      (ampTr TensorTower.tr (extendTrace θ φ)))
    (hJ' : IsJonesTower P Q (fixedLevel phase (rot θ'))
      (fun k => jones 2 k ⊗ₜ[ℂ] (1 : Crossed θ')) (ampTr TensorTower.tr (extendTrace θ' φ'))) :
    (lattice hJ).Isomorphic (lattice hJ') := by
  have := hφ.nontrivial
  have := hφ'.nontrivial
  obtain ⟨c, hc⟩ := h.exists_circle
  have hr := forall_commute_iff_mem_range_loop h hφ.hasTrivialCentre
  have hr' := forall_commute_iff_mem_range_loop h' hφ'.hasTrivialCentre
  exact lattice_isomorphic_of_zero (A := TensorTower 2 ⊗[ℂ] Laurent) hJ hJ'
    (tensorHom (StarAlgHom.id ℂ _) h.loop) (tensorHom (StarAlgHom.id ℂ _) h'.loop)
    (tensorHom_id_injective h.loop_injective) (tensorHom_id_injective h'.loop_injective)
    (fun k => jones 2 k ⊗ₜ[ℂ] 1) (fixedLevel phase fun c => rot 1 (c ^ n))
    (diagMap fun p q => rot 1 (c ^ (-((q : ℤ) - (p : ℤ)))))
    (fun k => by rw [tensorHom_tmul, map_one]; rfl) (fun k => by rw [tensorHom_tmul, map_one]; rfl)
    (relativeCommutant_fixedLevel_zero h.loop_injective h.rot_loop hr)
    (relativeCommutant_fixedLevel_zero h'.loop_injective h'.rot_loop hr')
    (fun k y _ => lexp_tensorHom (isAlgebraicJonesTower_cyclic hφ) diffShift_mul_star
      hasTwistedBasis_cyclic (fun p q => h.shift_mul_loop hc _) (fun b => (hr _).2 ⟨b, rfl⟩) y)
    (fun k y _ => lexp_tensorHom (isAlgebraicJonesTower_cyclic hφ') diffShift_mul_star
      hasTwistedBasis_cyclic (fun p q => h'.shift_mul_loop hc _) (fun b => (hr' _).2 ⟨b, rfl⟩) y)

end Compare

end FurtherTheorems.IndexFour
