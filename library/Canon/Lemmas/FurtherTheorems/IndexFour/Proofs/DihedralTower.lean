import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.FirstLevel
import Canon.Lemmas.FurtherTheorems.IndexFour.Reflection

/-!
# The tower of two outer involutions

Let `σ` and `τ` be outer involutions of a star-algebra `A` with a faithful invariant trace. The
fixed points of the circle and of the exchange of the two basis vectors in the tower
`M₂^{⊗ k} ⊗ (A ⋊ τ σ)` form a Jones tower whose first step is the inclusion of `A ^ σ` in `A ⋊ τ`.
If `τ σ` has outer period `m` and obstruction `γ`, its lattice of relative commutants depends on
`m` and `γ` only.

## Main results

* `FurtherTheorems.IndexFour.IsInvolutionPair.isAlgebraicJonesTower`: the tower.
* `FurtherTheorems.IndexFour.lattice_isomorphic_dihedral`: its lattice depends on `m` and `γ` only.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheorems.IndexFour

open TensorTower Subfactor Subfactor.JonesAmplification Crossed
open Subfactor.Tower (lattice)

/-- Tensors with the same coefficients are equal. -/
theorem slice_ext {C : Type*} [Ring C] [Algebra ℂ C] {x y : TensorTower 2 ⊗[ℂ] C}
    (h : ∀ f, slice f x = slice f y) : x = y := by
  refine (TensorProduct.equivFinsuppOfBasisLeft
    (Module.Free.chooseBasis ℂ (TensorTower 2))).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact h _

/-- The sum over a basis made of `2 × 2` matrix units and of a unitary that commutes with `x`. -/
theorem sum_four_mul {R : Type*} [Ring R] [StarRing R] {E : Fin 2 → Fin 2 → R} {x y : R}
    (h1 : E 0 0 + E 1 1 = 1) (hE : ∀ p q r s, E p q * E r s = if q = r then E p s else 0)
    (hs : ∀ p q, star (E p q) = E q p) (hy : y * star y = 1) (hyx : y * x = x * y) :
    ∑ i, ![1, (E 0 0 - E 1 1) * y, E 0 1 + E 1 0, (E 0 1 + E 1 0) * ((E 0 0 - E 1 1) * y)] i * x *
        star ![1, (E 0 0 - E 1 1) * y, E 0 1 + E 1 0,
          (E 0 1 + E 1 0) * ((E 0 0 - E 1 1) * y)] i =
      2 • ∑ p, ∑ q, E p q * x * E q p := by
  have h2 : (E 0 1 + E 1 0) * (E 0 0 - E 1 1) = E 1 0 - E 0 1 := by
    simp [add_mul, mul_sub, hE]
  have h3 : (E 0 0 - E 1 1) * (E 0 1 + E 1 0) = E 0 1 - E 1 0 := by
    simp [sub_mul, mul_add, hE, ← sub_eq_add_neg]
  have h4 : y * x * star y = x := by rw [hyx, mul_assoc, hy, mul_one]
  have h5 : (E 0 0 - E 1 1) * y * x * star ((E 0 0 - E 1 1) * y) =
      (E 0 0 - E 1 1) * x * (E 0 0 - E 1 1) := by
    rw [star_mul, star_sub, hs, hs]
    calc (E 0 0 - E 1 1) * y * x * (star y * (E 0 0 - E 1 1)) =
          (E 0 0 - E 1 1) * (y * x * star y) * (E 0 0 - E 1 1) := by simp only [mul_assoc]
      _ = _ := by rw [h4]
  have h6 : (E 0 1 + E 1 0) * ((E 0 0 - E 1 1) * y) * x *
      star ((E 0 1 + E 1 0) * ((E 0 0 - E 1 1) * y)) = (E 1 0 - E 0 1) * x * (E 0 1 - E 1 0) := by
    rw [star_mul, star_add, hs, hs, add_comm (E 1 0) (E 0 1)]
    calc (E 0 1 + E 1 0) * ((E 0 0 - E 1 1) * y) * x *
          (star ((E 0 0 - E 1 1) * y) * (E 0 1 + E 1 0)) =
          (E 0 1 + E 1 0) * ((E 0 0 - E 1 1) * y * x * star ((E 0 0 - E 1 1) * y)) *
            (E 0 1 + E 1 0) := by simp only [mul_assoc]
      _ = (E 0 1 + E 1 0) * (E 0 0 - E 1 1) * x * ((E 0 0 - E 1 1) * (E 0 1 + E 1 0)) := by
          rw [h5]
          simp only [mul_assoc]
      _ = _ := by rw [h2, h3]
  rw [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  show 1 * x * star 1 + (E 0 0 - E 1 1) * y * x * star ((E 0 0 - E 1 1) * y) +
    (E 0 1 + E 1 0) * x * star (E 0 1 + E 1 0) + (E 0 1 + E 1 0) * ((E 0 0 - E 1 1) * y) * x *
      star ((E 0 1 + E 1 0) * ((E 0 0 - E 1 1) * y)) = _
  rw [h5, h6, star_one, star_add, hs, hs]
  nth_rewrite 1 [show (1 : R) * x * 1 = (E 0 0 + E 1 1) * x * (E 0 0 + E 1 1) by rw [h1]]
  noncomm_ring

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {σ τ : A ≃⋆ₐ[ℂ] A} {w : A}

/-- The twisted matrix units are the images of the matrix units. -/
theorem twistedUnit_eq_matrixHom (θ : A ≃⋆ₐ[ℂ] A) (p q : Fin 2) :
    twistedUnit (diffShift θ) p q = matrixHom θ (Matrix.single p q 1) := by
  have h0 : ∀ k l, ¬ (p = k ∧ q = l) → siteUnit 0 k l ⊗ₜ[ℂ]
      twistedEntry θ k l (Matrix.single p q (1 : A) k l) = 0 := fun k l hkl => by
    have h1 : twistedEntry θ k l (Matrix.single p q (1 : A) k l) = twistedEntry θ k l 0 :=
      congrArg _ (Matrix.single_apply_of_ne _ _ _ _ _ hkl)
    rw [h1, ← zero_smul ℂ (0 : A), twistedEntry_smul, zero_smul, TensorProduct.tmul_zero]
  have h2 : twistedEntry θ p q (Matrix.single p q (1 : A) p q) = diffShift θ p q := by
    refine (congrArg _ (Matrix.single_apply_same _ _ _)).trans ?_
    rw [twistedEntry_eq_term, map_one]
    unfold term
    rw [map_one, one_mul]
    rfl
  rw [matrixHom_apply, Finset.sum_eq_single p, Finset.sum_eq_single q, h2]
  · rfl
  · exact fun l _ hl => h0 p l fun h => hl h.2.symm
  · exact fun h => absurd (Finset.mem_univ q) h
  · exact fun k _ hk => Finset.sum_eq_zero fun l _ => h0 k l fun h => hk h.1.symm
  · exact fun h => absurd (Finset.mem_univ p) h

/-- The circle and the exchange of the basis vectors preserve the levels. -/
theorem exchangePhase_mem_level (i : Option Circle) (k : ℕ) (t : TensorTower 2)
    (ht : t ∈ level 2 k) :
    (Option.elim' (permute (Equiv.swap 0 1)) phase i : TensorTower 2 →⋆ₐ[ℂ] TensorTower 2) t ∈
      level 2 k := by
  cases i with
  | none => exact permute_mem_loc _ ht
  | some c => exact phase_mem_loc c ht

/-- The circle and the exchange of the basis vectors fix the Jones projections. -/
theorem exchangePhase_jones (i : Option Circle) (k : ℕ) :
    (Option.elim' (permute (Equiv.swap 0 1)) phase i : TensorTower 2 →⋆ₐ[ℂ] TensorTower 2)
      (jones 2 k) = jones 2 k := by
  cases i with
  | none => exact permute_jones _ k
  | some c => exact phase_jones c k

namespace IsInvolutionPair

/-- The action of the circle and of the reflection on the crossed product. -/
def action (h : IsInvolutionPair σ τ w) :
    Option Circle → Crossed (τ * σ) →⋆ₐ[ℂ] Crossed (τ * σ) :=
  Option.elim' (reflect (τ * σ) σ h.mul_mul_eq) (rot (τ * σ))

/-- The fixed points of the action are those of `σ` in `A`. -/
theorem forall_action_iff (h : IsInvolutionPair σ τ w) {a : Crossed (τ * σ)} :
    (∀ i, h.action i a = a) ↔ ∃ b, σ b = b ∧ coeffHom (τ * σ) b = a := by
  constructor
  · intro ha
    obtain ⟨b, rfl⟩ := forall_rot_eq_iff.1 fun c => ha (some c)
    exact ⟨b, coeffHom_injective ((reflect_coeffHom h.mul_mul_eq b).symm.trans (ha none)), rfl⟩
  · rintro ⟨b, hb, rfl⟩ (- | c)
    · exact (reflect_coeffHom h.mul_mul_eq b).trans (by rw [hb])
    · exact rot_coeffHom c b

/-- The exchange of the basis vectors together with the reflection of the crossed product. -/
def exchange (h : IsInvolutionPair σ τ w) :
    TensorTower 2 ⊗[ℂ] Crossed (τ * σ) →⋆ₐ[ℂ] TensorTower 2 ⊗[ℂ] Crossed (τ * σ) :=
  tensorHom (permute (Equiv.swap 0 1)) (reflect (τ * σ) σ h.mul_mul_eq)

/-- The levels are the fixed points of the exchange in those of the circle. -/
theorem mem_fixedLevel_iff (h : IsInvolutionPair σ τ w) {k : ℕ}
    {x : TensorTower 2 ⊗[ℂ] Crossed (τ * σ)} :
    x ∈ fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action k ↔
      x ∈ fixedLevel phase (rot (τ * σ)) k ∧ h.exchange x = x := by
  unfold fixedLevel
  rw [FixedTower.mem_level, FixedTower.mem_level, Option.forall, and_assoc, and_comm (b := _ = x)]
  rfl

/-- The exchange acts on the matrices over `A`. -/
theorem exchange_matrixHom (h : IsInvolutionPair σ τ w) (b : Matrix (Fin 2) (Fin 2) A) :
    h.exchange (matrixHom (τ * σ) b) =
      matrixHom (τ * σ) (Matrix.of fun p q => τ (b (Equiv.swap 0 1 p) (Equiv.swap 0 1 q))) := by
  have h1 : ∀ (p : Fin 2) (a : A), σ (((τ * σ) ^ (-(p : ℤ))) a) =
      ((τ * σ) ^ (-((Equiv.swap 0 1 p : Fin 2) : ℤ))) (τ a) := fun p a => by
    have h2 : ∀ a, (τ * σ)⁻¹ a = σ (τ a) := fun a => by
      refine (τ * σ).symm_apply_eq.2 ?_
      show a = τ (σ (σ (τ a)))
      rw [h.sigma_sigma, h.tau_tau]
    fin_cases p
    · show σ (((τ * σ) ^ (0 : ℤ)) a) = ((τ * σ) ^ (-1 : ℤ)) (τ a)
      rw [zpow_zero, zpow_neg_one, h2, h.tau_tau]
      rfl
    · show σ (((τ * σ) ^ (-1 : ℤ)) a) = ((τ * σ) ^ (0 : ℤ)) (τ a)
      rw [zpow_zero, zpow_neg_one, h2, h.sigma_sigma]
      rfl
  have h3 : ∀ p q : Fin 2, -((q : ℤ) - (p : ℤ)) =
      ((Equiv.swap 0 1 q : Fin 2) : ℤ) - ((Equiv.swap 0 1 p : Fin 2) : ℤ) := by decide
  rw [matrixHom_apply, matrixHom_apply, map_sum, ← Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, ← Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold exchange
  rw [tensorHom_tmul, permute_siteUnit, twistedEntry_eq_term, reflect_term, h1, h3,
    twistedEntry_eq_term, Equiv.swap_apply_self, Equiv.swap_apply_self, Matrix.of_apply]

/-- A matrix of the form `((a, b), (τ b, τ a))` gives an element of the first level. -/
theorem matrixHom_mem_fixedLevel (h : IsInvolutionPair σ τ w) (a b : A) :
    matrixHom (τ * σ) !![a, b; τ b, τ a] ∈
      fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action 1 := by
  refine h.mem_fixedLevel_iff.2 ⟨matrixHom_mem _, ?_⟩
  rw [exchange_matrixHom]
  congr 1
  ext p q
  fin_cases p <;> fin_cases q <;> simp [h.tau_tau]

/-- The first step of the tower has a basis. -/
theorem hasTwistedBasis (h : IsInvolutionPair σ τ w) {φ : A →ₗ[ℂ] ℂ} (hφ : IsTracialFactor φ) :
    HasTwistedBasis (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action
      (diffShift (τ * σ)) := by
  obtain ⟨E, hE⟩ : ∃ E : Fin 2 → Fin 2 → TensorTower 2 ⊗[ℂ] Crossed (τ * σ),
      ∀ p q, matrixHom (τ * σ) (Matrix.single p q 1) = E p q := ⟨_, fun _ _ => rfl⟩
  have hstar : ∀ p q, star (E p q) = E q p := fun p q => by
    rw [← hE, ← hE, ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  have hmul : ∀ p q r s, E p q * E r s = if q = r then E p s else 0 := fun p q r s => by
    rw [← hE, ← hE, ← map_mul]
    split_ifs with hqr
    · rw [hqr, Matrix.single_mul_single_same, mul_one, hE]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ hqr, map_zero]
  have hS : E 0 1 + E 1 0 = matrixHom (τ * σ) !![0, 1; τ 1, τ 0] := by
    rw [← hE, ← hE, ← map_add]
    congr 1
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  have hZ : E 0 0 - E 1 1 = matrixHom (τ * σ) (Matrix.diagonal ![1, -1]) := by
    rw [← hE, ← hE, ← map_sub]
    congr 1
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  obtain ⟨W, hW⟩ : ∃ W, (1 : TensorTower 2) ⊗ₜ[ℂ] coeffHom (τ * σ) w = W := ⟨_, rfl⟩
  have hD : (E 0 0 - E 1 1) * W = matrixHom (τ * σ) !![w, 0; τ 0, τ w] := by
    have hw : (τ * σ) w = -τ w := by
      show τ (σ w) = -τ w
      rw [h.sigma_apply, map_neg]
    rw [hZ, ← hW, ← matrixHom_diagonal, ← map_mul, Matrix.diagonal_mul_diagonal, hw]
    congr 1
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  have hu : ∀ i,
      ![1, (E 0 0 - E 1 1) * W, E 0 1 + E 1 0, (E 0 1 + E 1 0) * ((E 0 0 - E 1 1) * W)] i ∈
        fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action 1 := fun i => by
    rw [hD, hS]
    fin_cases i
    · exact one_mem _
    · exact h.matrixHom_mem_fixedLevel w 0
    · exact h.matrixHom_mem_fixedLevel 0 1
    · exact mul_mem (h.matrixHom_mem_fixedLevel 0 1) (h.matrixHom_mem_fixedLevel w 0)
  refine ⟨4, _, _, hu, fun i => star_mem (hu i), fun x hx => ?_⟩
  have hWx : W * x = x * W := slice_ext fun f => by
    rw [← hW, slice_one_tmul_mul, slice_mul_one_tmul]
    have := hφ.nontrivial
    refine h.coeffHom_mul_comm hφ.hasTrivialCentre hφ.eq_zero (fun b hb => ?_) w
    rw [← slice_one_tmul_mul, hx _ (h.forall_action_iff.2 ⟨b, hb, rfl⟩), slice_mul_one_tmul]
  have hWW : W * star W = 1 := by
    rw [← hW]
    show (1 : TensorTower 2) ⊗ₜ[ℂ] coeffHom (τ * σ) w *
      (star (1 : TensorTower 2) ⊗ₜ[ℂ] star (coeffHom (τ * σ) w)) = 1
    rw [star_one, Algebra.TensorProduct.tmul_mul_tmul, ← map_star, ← map_mul, h.mul_star_self,
      map_one, one_mul]
    rfl
  refine (sum_four_mul ?_ hmul hstar hWW hWx).trans ?_
  · rw [← hE, ← hE, ← map_add, ← map_one (matrixHom (τ * σ))]
    congr 1
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  · simp only [twistedUnit_eq_matrixHom, hE, hstar]
    rw [two_smul ℕ, two_smul ℂ]

/-- **The tower of two outer involutions.** -/
theorem isAlgebraicJonesTower (h : IsInvolutionPair σ τ w) {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsTracialFactor φ) :
    IsAlgebraicJonesTower (fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action)
      (fun k => jones 2 k ⊗ₜ[ℂ] (1 : Crossed (τ * σ)))
      (ampTr TensorTower.tr (extendTrace (τ * σ) φ)) :=
  isAlgebraicJonesTower_fixedLevel exchangePhase_mem_level exchangePhase_jones
    (extendTrace_one hφ.map_one) (extendTrace_mul_comm hφ.map_mul_comm (hφ.map_apply _))
    (exists_pos_extendTrace (hφ.map_apply _) hφ.exists_pos) diffShift_mul_star
    (h.hasTwistedBasis hφ)

end IsInvolutionPair

/-- An element that commutes with the fixed points commutes with the coefficients. -/
theorem IsInvolutionPair.forall_commute_iff (h : IsInvolutionPair σ τ w) {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsTracialFactor φ) (x : Crossed (τ * σ)) :
    (∀ a, (∀ i, h.action i a = a) → a * x = x * a) ↔
      ∀ a, (∀ c, rot (τ * σ) c a = a) → a * x = x * a := by
  have := hφ.nontrivial
  refine ⟨fun hx a ha => ?_, fun hx a ha => hx a fun c => ha (some c)⟩
  obtain ⟨b, rfl⟩ := forall_rot_eq_iff.1 ha
  exact h.coeffHom_mul_comm hφ.hasTrivialCentre hφ.eq_zero
    (fun b hb => hx _ (h.forall_action_iff.2 ⟨b, hb, rfl⟩)) b

/-- The commutant of the fixed points is the algebra of Laurent polynomials. -/
theorem IsDihedralTwist.forall_commute_iff_mem_range_loop {m : ℕ} {u : A} {γ : ℂ}
    (h : IsDihedralTwist σ τ m u w γ) {φ : A →ₗ[ℂ] ℂ} (hφ : IsTracialFactor φ)
    (x : Crossed (τ * σ)) :
    (∀ a, (∀ i, h.toIsInvolutionPair.action i a = a) → a * x = x * a) ↔
      x ∈ Set.range h.isTwist.loop :=
  have := hφ.nontrivial
  (h.forall_commute_iff hφ x).trans
    (FurtherTheorems.IndexFour.forall_commute_iff_mem_range_loop h.isTwist hφ.hasTrivialCentre x)

/-- The action on the algebra of Laurent polynomials. -/
theorem IsDihedralTwist.action_loop {m : ℕ} {u : A} {γ : ℂ} (h : IsDihedralTwist σ τ m u w γ)
    (hu : σ u * u = 1) (i : Option Circle) (y : Laurent) :
    h.toIsInvolutionPair.action i (h.isTwist.loop y) = h.isTwist.loop
      ((Option.elim' invert (fun c => rot 1 (c ^ m)) i : Laurent →⋆ₐ[ℂ] Laurent) y) := by
  cases i with
  | none => exact h.reflect_loop hu y
  | some c => exact h.isTwist.rot_loop c y

section Compare

variable {A' : Type*} [Ring A'] [StarRing A'] [Algebra ℂ A'] [StarModule ℂ A']
  {σ' τ' : A' ≃⋆ₐ[ℂ] A'} {w' : A'} {φ : A →ₗ[ℂ] ℂ} {φ' : A' →ₗ[ℂ] ℂ} {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- **The lattice of the tower of two outer involutions depends only on the outer period and the
obstruction of their product.** -/
theorem lattice_isomorphic_dihedral {m : ℕ} {u : A} {u' : A'} {γ : ℂ}
    (h : IsDihedralTwist σ τ m u w γ) (hu : σ u * u = 1) (h' : IsDihedralTwist σ' τ' m u' w' γ)
    (hu' : σ' u' * u' = 1) (hφ : IsTracialFactor φ) (hφ' : IsTracialFactor φ')
    (hJ : IsJonesTower N M
      (fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.toIsInvolutionPair.action)
      (fun k => jones 2 k ⊗ₜ[ℂ] (1 : Crossed (τ * σ)))
      (ampTr TensorTower.tr (extendTrace (τ * σ) φ)))
    (hJ' : IsJonesTower P Q
      (fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h'.toIsInvolutionPair.action)
      (fun k => jones 2 k ⊗ₜ[ℂ] (1 : Crossed (τ' * σ')))
      (ampTr TensorTower.tr (extendTrace (τ' * σ') φ'))) :
    (lattice hJ).Isomorphic (lattice hJ') := by
  have := hφ.nontrivial
  have := hφ'.nontrivial
  obtain ⟨c, hc⟩ := h.isTwist.exists_circle
  have hr := h.forall_commute_iff_mem_range_loop hφ
  have hr' := h'.forall_commute_iff_mem_range_loop hφ'
  exact lattice_isomorphic_of_zero (A := TensorTower 2 ⊗[ℂ] Laurent) hJ hJ'
    (tensorHom (StarAlgHom.id ℂ _) h.isTwist.loop) (tensorHom (StarAlgHom.id ℂ _) h'.isTwist.loop)
    (tensorHom_id_injective h.isTwist.loop_injective)
    (tensorHom_id_injective h'.isTwist.loop_injective) (fun k => jones 2 k ⊗ₜ[ℂ] 1)
    (fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase)
      (Option.elim' invert fun c => rot 1 (c ^ m)))
    (diagMap fun p q => rot 1 (c ^ (-((q : ℤ) - (p : ℤ)))))
    (fun k => by rw [tensorHom_tmul, map_one]; rfl) (fun k => by rw [tensorHom_tmul, map_one]; rfl)
    (relativeCommutant_fixedLevel_zero h.isTwist.loop_injective (h.action_loop hu) hr)
    (relativeCommutant_fixedLevel_zero h'.isTwist.loop_injective (h'.action_loop hu') hr')
    (fun k y _ => lexp_tensorHom (h.isAlgebraicJonesTower hφ) diffShift_mul_star
      (h.hasTwistedBasis hφ) (fun p q => h.isTwist.shift_mul_loop hc _)
      (fun b => (hr _).2 ⟨b, rfl⟩) y)
    (fun k y _ => lexp_tensorHom (h'.isAlgebraicJonesTower hφ') diffShift_mul_star
      (h'.hasTwistedBasis hφ') (fun p q => h'.isTwist.shift_mul_loop hc _)
      (fun b => (hr' _).2 ⟨b, rfl⟩) y)

end Compare

end FurtherTheorems.IndexFour
