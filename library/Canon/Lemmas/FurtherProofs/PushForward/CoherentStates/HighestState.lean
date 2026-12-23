/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveMap
import Canon.Lemmas.Lie.CompactReal.Conjugation
import Canon.Lemmas.Lie.CompactStrata.Weights
import Canon.Lemmas.Lie.HighestWeightCharacter.WeylFormula
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.WeightCoefficient
import Canon.Lemmas.WittenVolume.Semisimple

/-!
# Unitary representations with a highest weight vector of length one

Every dominant weight of a simply connected compact group is the highest weight of an irreducible
unitary representation.  Its character on the maximal torus is the Weyl character.

## Main definitions

* `FurtherProofs.CoherentStates.weightValue`: the values of the group ring on the torus;
* `FurtherProofs.CoherentStates.IsHighestState`: such a representation.

## Main results

* `FurtherProofs.CoherentStates.exists_isHighestState`: existence.
-/

open Module LieAlgebra LieAlgebra.IsKilling LieStrata Matrix NormedSpace KTheory
  KTheory.ConjugationTwisting QuantumGroup
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.CoherentStates

variable {ι : Type*} [Fintype ι]

/-- The value of an element of the group ring of the weights at a point of the torus. -/
def weightValue (z : ι → ℝ) : AddMonoidAlgebra ℤ (ι → ℤ) →+* ℂ :=
  (AddMonoidAlgebra.lift ℤ ℂ (ι → ℤ)
    { toFun := fun c => weightCharacter c.toAdd z
      map_one' := by simp [weightCharacter, weightForm_apply]
      map_mul' := fun c c' => by
        simp only [weightCharacter, weightForm_apply, toAdd_mul, Pi.add_apply, ← Complex.exp_add]
        congr 1
        push_cast
        simp only [mul_add, Finset.sum_add_distrib] }).toRingHom

/-- The value is a sum over the weights. -/
theorem weightValue_apply (z : ι → ℝ) (f : AddMonoidAlgebra ℤ (ι → ℤ)) :
    weightValue z f = f.coeff.sum fun c a => (a : ℂ) * weightCharacter c z := by
  show AddMonoidAlgebra.lift ℤ ℂ _ _ f = _
  rw [AddMonoidAlgebra.lift_apply]
  exact Finsupp.sum_congr fun c _ => zsmul_eq_mul _ _

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
  {τ : L →ₛₗ[starRingEnd ℂ] L} {C : CartanDatum ι}

variable (G φ b τ C) in
/-- An irreducible unitary representation of the group with its differential and a highest weight
vector of length one, of the weight with the values `c` at the simple coroots. -/
structure IsHighestState (c : ι → ℕ) {k : ℕ} (π : G →* Matrix (Fin k) (Fin k) ℂ)
    (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ) : Prop where
  /-- The representation is continuous and irreducible. -/
  irreducible : WittenVolume.MatrixIrrep π
  /-- It is unitary. -/
  unitary : ∀ g, π g ∈ Matrix.unitaryGroup (Fin k) ℂ
  /-- Its differential. -/
  exp_eq : ∀ w, τ w = w → ∀ g : G, toMatrix G g = exp (φ w) → π g = exp (ρ w)
  /-- The differential is a representation. -/
  map_lie : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x
  /-- The vector has the weight. -/
  weight : IsWeightVector b ρ (fun j => (c j : ℂ)) v
  /-- The positive root vectors kill it. -/
  highest : ∀ β : ι → ℤ, 0 ≤ β → β ≠ 0 → ∀ x ∈ b.weightSpace β, ρ x *ᵥ v = 0
  /-- It has length one. -/
  norm_eq_one : star v ⬝ᵥ v = 1
  /-- The character on the torus is the Weyl character. -/
  trace_eq : ∀ (z : ι → ℝ) (g : G), toMatrix G g = torusPoint b φ z →
    (π g).trace = weightValue z (C.weylCharacter fun i => (c i : ℤ))

omit [DecidableEq n] [Fintype n] in
/-- **The character on the torus** of a representation of highest weight `c`. -/
theorem trace_exp_cartanVec (hC : ∀ i j, b.A i j = C.cartan j i) (c : ι → ℕ) {μ : Dual ℂ H}
    (hμ : ∀ j, μ (b.h' j) = c j) {k : ℕ} {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, ρ x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : Fin k → ℂ} (hv : v ≠ 0)
    (hpos : letI := b.isCartanSubalgebra; ∀ α : H.root, b.base.IsPos α →
      ∀ x ∈ rootSpace H (α.1 : H → ℂ), ρ x *ᵥ v = 0)
    (hwt : ∀ h : H, ρ (h : L) *ᵥ v = μ h • v) (z : ι → ℝ) :
    (exp (ρ ((2 * Real.pi * Complex.I : ℂ) • cartanVec b z))).trace =
      weightValue z (C.weylCharacter fun i => (c i : ℤ)) := by
  let := b.isCartanSubalgebra
  obtain ⟨ω, hω⟩ := exists_weightHom (b := b.base) H b.baseSupportEquiv
  have hcor : ∀ i, (rootSystem H).coroot (b.baseSupportEquiv i : H.root) = b.h' i := b.coroot_eq_h'
  have hμω : μ = ω fun i => (c i : ℤ) := dual_ext_simpleCoroots b.baseSupportEquiv fun i => by
    rw [hω, hcor, hμ, Int.cast_natCast]
  have hpair : ∀ i i', (rootSystem H).pairing (b.baseSupportEquiv i' : H.root)
      (b.baseSupportEquiv i : H.root) = (C.cartan i i' : ℂ) := fun i i' => by
    rw [← hC i' i, ← b.base.algebraMap_cartanMatrixIn_apply ℤ]
    have h1 := congrFun (congrFun b.cartanMatrix_base_eq (b.baseSupportEquiv i'))
      (b.baseSupportEquiv i)
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
    rw [← h1]
    rfl
  have hdom : IsDominantWeight H b.base (ω fun i => (c i : ℤ)) :=
    isDominantWeight_of_forall_mem_support b.base fun α hα => by
      obtain ⟨j, hj⟩ := b.baseSupportEquiv.surjective ⟨α, hα⟩
      have h1 := hω (fun i => (c i : ℤ)) j
      rw [hj, Int.cast_natCast] at h1
      exact ⟨c j, h1⟩
  let t : ι → ℂ := fun j => 2 * Real.pi * Complex.I * z j
  let h : H := ∑ j, t j • b.h' j
  have hh : (h : L) = (2 * Real.pi * Complex.I : ℂ) • cartanVec b z := by
    simp only [h, t, cartanVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, smul_smul,
      AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [← hh, trace_exp_of_highest ρ hρ hirr hv hpos hwt h, hμω,
    highestWeightCharacter_eq_mapDomain_weylCharacter b.base hω hpair hdom, weightValue_apply]
  rw [show (AddMonoidAlgebra.mapDomain ω (C.weylCharacter fun i => (c i : ℤ))).coeff =
      Finsupp.mapDomain ω (C.weylCharacter fun i => (c i : ℤ)).coeff from rfl,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  refine Finsupp.sum_congr fun y _ => ?_
  have hy : ω y h = 2 * Real.pi * Complex.I * (weightForm y z : ℂ) := by
    rw [weightForm_apply, map_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hcor, hω, smul_eq_mul, mul_assoc]
  rw [hy]
  rfl

/-- **Every dominant weight is the highest weight of a unitary representation.** -/
theorem exists_isHighestState [CompactSpace G] (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)
    (hC : ∀ i j, b.A i j = C.cartan j i) (c : ι → ℕ) :
    ∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ) (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
      (v : Fin k → ℂ), IsHighestState G φ b τ C c π ρ v := by
  let := b.isCartanSubalgebra
  obtain ⟨μ, hμ⟩ := b.exists_dual fun j => (c j : ℂ)
  have hdom : IsDominantWeight H b.base μ :=
    isDominantWeight_of_forall_mem_support b.base fun α hα => by
      obtain ⟨j, hj⟩ := b.baseSupportEquiv.surjective ⟨α, hα⟩
      have h := b.coroot_eq_h' j
      rw [hj] at h
      exact ⟨c j, by rw [h, hμ]⟩
  obtain ⟨k, ρ, hk, hρ, hirr, v, hv, hpos, hwt⟩ := exists_irreducible_highest_matrix H hdom
  have hG := hF.isCompactForm
  have := hG.simplyConnectedSpace
  obtain ⟨ψ, hψ⟩ := hG.exists_clm ρ
  obtain ⟨π, hπ, hπexp⟩ := Gauge.exists_monoidHom_forall_exp hG.isCompact.isClosed hG.exists_inv ψ
    fun X hX Y hY => by
      obtain ⟨a, -, rfl⟩ := (hF.mem_lieAlgebra X).1 hX
      obtain ⟨c, -, rfl⟩ := (hF.mem_lieAlgebra Y).1 hY
      rw [← hG.map_lie, hψ, hψ, hψ, hρ]
  have hd : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra (matrixSubmonoid G)) (t : ℝ),
      π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x) := fun x hx t => by rw [hπexp _ hx t, hψ]
  have hirrπ := eq_bot_or_eq_top_of_differential hG.injective hG.range_eq hd hirr
  let f : G →* matrixSubmonoid G :=
    { toFun := fun g => ⟨toMatrix G g, toMatrix_mem_matrixSubmonoid g⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨P, Q, π', hPQ, hQP, hπ', hu, hconj⟩ :=
    WittenVolume.exists_conj_unitary (ι := π.comp f) (hπ.comp hf)
  let ρ' : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    (LinearMap.mulLeft ℂ P).comp ((LinearMap.mulRight ℂ Q).comp ρ)
  have hρ' : ∀ x, ρ' x = P * ρ x * Q := fun x => (mul_assoc P (ρ x) Q).symm
  have hact : ∀ x u, ρ' x *ᵥ (P *ᵥ u) = P *ᵥ (ρ x *ᵥ u) := fun x u => by
    rw [hρ', mulVec_mulVec, mul_assoc, hQP, mul_one, ← mulVec_mulVec]
  have hw : P *ᵥ v ≠ 0 := fun h0 => hv (by
    have := congrArg (Q *ᵥ ·) h0
    simpa [mulVec_mulVec, hQP] using this)
  have hexp : ∀ w, τ w = w → ∀ g : G, toMatrix G g = exp (φ w) → π (f g) = exp (ρ w) :=
    fun w hw g hg => by
      refine (congrArg π (Subtype.ext ?_)).trans
        ((hd w ((hF.mem_lieAlgebra _).2 ⟨w, hw, rfl⟩) 1).trans (by rw [one_smul]))
      show toMatrix G g = exp ((1 : ℝ) • φ w)
      rw [one_smul, hg]
  have hconj_exp : ∀ A : Matrix (Fin k) (Fin k) ℂ, exp (P * A * Q) = P * exp A * Q := fun A =>
    Matrix.exp_units_conj ⟨P, Q, hPQ, hQP⟩ A
  obtain ⟨r, hr, hrw⟩ : ∃ r : ℝ, 0 < r ∧ star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = (r : ℂ) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have h0 : 0 < ∑ i, ‖(P *ᵥ v) i‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩
    refine ⟨√(∑ i, ‖(P *ᵥ v) i‖ ^ 2), Real.sqrt_pos.2 h0, ?_⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt h0.le, dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨k, π', ρ', (r : ℂ)⁻¹ • (P *ᵥ v), ⟨hk, hπ', fun W hW => ?_⟩, hu, fun w hw g hg => ?_,
    fun x y => ?_, fun j => ?_, fun β hβ hβ0 x hx => ?_, ?_, fun z g hg => ?_⟩
  · have key := hirrπ (W.comap P.mulVecLin) fun g' u hu => by
      obtain ⟨g, hg⟩ := exists_toMatrix_eq g'.2
      rw [show g' = f g from Subtype.ext hg.symm]
      have h1 := hW g _ hu
      rw [hconj, mulVecLin_apply, mulVec_mulVec, mul_assoc, hQP, mul_one, ← mulVec_mulVec] at h1
      exact h1
    refine key.imp (fun h0 => (Submodule.eq_bot_iff _).2 fun w hw => ?_)
      fun h0 => eq_top_iff.2 fun w _ => ?_
    · have h1 : Q *ᵥ w ∈ W.comap P.mulVecLin := by
        rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, hPQ, one_mulVec]
        exact hw
      rw [h0, Submodule.mem_bot] at h1
      rw [← one_mulVec w, ← hPQ, ← mulVec_mulVec, h1, mulVec_zero]
    · have h1 : Q *ᵥ w ∈ W.comap P.mulVecLin := h0 ▸ Submodule.mem_top
      rwa [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, hPQ, one_mulVec] at h1
  · rw [hconj, hρ', hconj_exp, ← hexp w hw g hg]
    rfl
  · have h1 : ∀ A B : Matrix (Fin k) (Fin k) ℂ, P * A * Q * (P * B * Q) = P * (A * B) * Q :=
      fun A B => by simp only [mul_assoc, ← mul_assoc Q P, hQP, one_mul]
    rw [hρ', hρ', hρ', hρ, mul_sub, sub_mul, h1, h1]
  · rw [mulVec_smul, hact, show b.h j = ((b.h' j : H) : L) from rfl, hwt, hμ, mulVec_smul,
      smul_comm]
  · rw [mulVec_smul, hact, mulVec_eq_zero_of_nonneg hρ (fun i => ?_) hβ hβ0 hx, mulVec_zero,
      smul_zero]
    refine hpos (b.baseSupportEquiv i) (b.base.isPos_of_mem_support (b.baseSupportEquiv i).2) _ ?_
    refine LieModule.weightSpace_le_genWeightSpace L _ ?_
    rw [LieModule.mem_weightSpace]
    intro h
    exact (b.baseSupp_apply_smul_e i h).symm
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hrw, smul_eq_mul, smul_eq_mul]
    simp only [star_inv₀, RCLike.star_def, Complex.conj_ofReal]
    field_simp
  · rw [hconj, trace_mul_comm, ← mul_assoc, hQP, one_mul, MonoidHom.comp_apply,
      hexp _ (hF.conj_smul_cartanVec (2 * Real.pi) z) g
        (by rw [hg, torusPoint, IsCompactFrame.torusDir_eq]),
      ← trace_exp_cartanVec hC c hμ hρ hirr hv hpos hwt z]
    push_cast
    rfl

end FurtherProofs.CoherentStates
