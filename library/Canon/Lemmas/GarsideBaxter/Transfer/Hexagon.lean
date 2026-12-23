/-
The hexagon identity of the universal R-matrix in its first factor.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.NodeDegree
import Canon.Lemmas.QuantumGroup.RMatrix.Multiplicative
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.Pi.Interval

/-!
# The hexagon identity

A family `Θ_β` that satisfies the relations with the `e_o` satisfies, on a tensor product of two
modules over the Borel algebra in the first factor, `(Δ ⊗ 1) Θ_γ = ∑ Θ^{13}_{γ-β} k_β Θ^{23}_β`,
provided a combination of monomials of nonzero degree in the `f_o` that commutes with every `e_o`
is zero.  The difference of the two sides, at a degree below which it vanishes, commutes with
every `1 ⊗ e_o`.

## Main statements

* `GarsideBaxter.Transfer.IsCoproduct.hexagon`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- A combination of monomials of nonzero degree in the `f_o` that commutes with every `e_o` is
zero. -/
def DetectsLowering (e₀ : borel C q) (f₀ : QuantumLoop C q) : Prop :=
  ∀ β : Option I → ℕ, β ≠ 0 → ∀ y ∈ loweringSpan C q f₀ β,
    (∀ o, (nodeE C q e₀ o : QuantumLoop C q) * y = y * (nodeE C q e₀ o : QuantumLoop C q)) → y = 0

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}

section family

variable {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
variable (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
include hΘ

/-- `Θ_β` is a combination of tensors of degree `β`. -/
theorem mem_span_tmul (β : Option I → ℕ) : Θ β ∈ Submodule.span ℂ
    {t | ∃ a ∈ raisingSpan C q e₀ β, ∃ y ∈ loweringSpan C q f₀ β, t = a ⊗ₜ[ℂ] y} := by
  refine Submodule.span_mono ?_ (rMatrix_mem_span hΘ β)
  rintro _ ⟨l, l', hl, hl', rfl⟩
  exact ⟨_, Submodule.subset_span ⟨l, hl, rfl⟩, _, Submodule.subset_span ⟨l', hl', rfl⟩, rfl⟩

/-- The commutator of `Θ_{β + α_o}` with `1 ⊗ e_o`. -/
theorem commutator_nodeE (β : Option I → ℕ) (o : Option I) :
    Θ (β + Pi.single o 1) * ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) -
        ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) * Θ (β + Pi.single o 1) =
      (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q 1 o : QuantumLoop C q)) * Θ β -
        Θ β * (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q (-1) o : QuantumLoop C q)) := by
  have h := rMatrix_exchange hΘ (β + Pi.single o 1) o
  have h1 : (β + Pi.single o 1 : Option I → ℕ) o ≠ 0 := by simp
  rw [if_neg h1, add_tsub_cancel_right] at h
  rw [sub_eq_sub_iff_add_eq_add, add_comm (_ * Θ β)]
  exact h

/-- `Θ_β` commutes with `1 ⊗ e_o` if `α_o` does not occur in `β`. -/
theorem commute_nodeE {β : Option I → ℕ} {o : Option I} (ho : β o = 0) :
    Commute (Θ β) ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) := by
  have h := rMatrix_exchange hΘ β o
  rw [if_pos ho, zero_mul, mul_zero, add_zero, add_zero] at h
  exact h

/-- `k^μ ⊗ k^μ` commutes with every `Θ_β`. -/
theorem commute_torus_tmul_torus (μ : I → ℤ) (β : Option I → ℕ) :
    Commute (torus C q μ ⊗ₜ[ℂ] (torus C q μ : QuantumLoop C q)) (Θ β) := by
  have h := mem_span_tmul hΘ β
  generalize Θ β = x at h ⊢
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, ha, y, hy, rfl⟩ := ht
    have ha' := torus_mul_of_mem (mem_adWeight_of_mem_raisingSpan (rMatrix_nodePair hΘ) ha) μ
    rw [← Subalgebra.coe_mul, ← Subalgebra.coe_mul, ← Subalgebra.coe_smul, Subtype.coe_inj] at ha'
    rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, ha',
      torus_mul_of_mem (mem_adWeight_of_mem_loweringSpan (rMatrix_nodePair hΘ) hy) μ,
        smul_tmul_smul,
      pairQ_neg_right, Units.mul_inv, one_smul]
  | zero => exact Commute.zero_right _
  | add s t _ _ hs ht => exact hs.add_right ht
  | smul c t _ ht => exact ht.smul_right c

end family

section hexagon

variable (C q)
variable {M N T : Type*} [AddCommGroup M] [Module ℂ M] [Module (borel C q) M]
  [IsScalarTower ℂ (borel C q) M] [AddCommGroup N] [Module ℂ N] [Module (borel C q) N]
  [IsScalarTower ℂ (borel C q) N] [AddCommGroup T] [Module ℂ T] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T]

/-- `Φ` identifies the maps of `T` with those of `M ⊗ N` so that the `k^μ` and the `e_o` act by
`Δ k = k ⊗ k` and `Δ e = e ⊗ 1 + k ⊗ e`. -/
structure IsCoproduct (e₀ : borel C q) (Φ : End ℂ M ⊗[ℂ] End ℂ N →ₐ[ℂ] End ℂ T) : Prop where
  /-- The coproduct of the monomials in the `k_i`. -/
  map_torus : ∀ μ, Algebra.lsmul ℂ ℂ T (torus C q μ) =
    Φ (Algebra.lsmul ℂ ℂ M (torus C q μ) ⊗ₜ[ℂ] Algebra.lsmul ℂ ℂ N (torus C q μ))
  /-- The coproduct of the `e_o`. -/
  map_nodeE : ∀ o, Algebra.lsmul ℂ ℂ T (nodeE C q e₀ o) =
    Φ (Algebra.lsmul ℂ ℂ M (nodeE C q e₀ o) ⊗ₜ[ℂ] 1) +
      Φ (Algebra.lsmul ℂ ℂ M (nodeK C q 1 o) ⊗ₜ[ℂ] Algebra.lsmul ℂ ℂ N (nodeE C q e₀ o))

variable (Φ : End ℂ M ⊗[ℂ] End ℂ N →ₐ[ℂ] End ℂ T)

/-- The first factor acting on `M`. -/
noncomputable def leftLeg :
    borel C q ⊗[ℂ] QuantumLoop C q →ₐ[ℂ] End ℂ T ⊗[ℂ] QuantumLoop C q :=
  Algebra.TensorProduct.map
    (Φ.comp ((Algebra.TensorProduct.includeLeft (S := ℂ)).comp (Algebra.lsmul ℂ ℂ M)))
    (AlgHom.id ℂ _)

/-- The first factor acting on `N`. -/
noncomputable def rightLeg :
    borel C q ⊗[ℂ] QuantumLoop C q →ₐ[ℂ] End ℂ T ⊗[ℂ] QuantumLoop C q :=
  Algebra.TensorProduct.map
    (Φ.comp (Algebra.TensorProduct.includeRight.comp (Algebra.lsmul ℂ ℂ N)))
    (AlgHom.id ℂ _)

variable (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q)

/-- The right-hand side `∑ Θ^{13}_{γ-β} k_β Θ^{23}_β` of the hexagon identity. -/
noncomputable def hexagonSum (γ : Option I → ℕ) : End ℂ T ⊗[ℂ] QuantumLoop C q :=
  ∑ β ∈ Finset.Iic γ, leftLeg C q Φ (Θ (γ - β)) *
    leftLeg C q Φ (torus C q (degreeRoot C β) ⊗ₜ[ℂ] 1) * rightLeg C q Φ (Θ β)

variable {C q Φ Θ}

omit [Module (borel C q) N] [IsScalarTower ℂ (borel C q) N] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- The value of `leftLeg` on a tensor. -/
theorem leftLeg_tmul (a : borel C q) (y : QuantumLoop C q) :
    leftLeg C q Φ (a ⊗ₜ[ℂ] y) = Φ (Algebra.lsmul ℂ ℂ M a ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] y := rfl

omit [Module (borel C q) M] [IsScalarTower ℂ (borel C q) M] [Module (borel C q) T]
  [IsScalarTower ℂ (borel C q) T] in
/-- The value of `rightLeg` on a tensor. -/
theorem rightLeg_tmul (a : borel C q) (y : QuantumLoop C q) :
    rightLeg C q Φ (a ⊗ₜ[ℂ] y) = Φ (1 ⊗ₜ[ℂ] Algebra.lsmul ℂ ℂ N a) ⊗ₜ[ℂ] y := rfl

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- The two legs commute when the loop factor of one is `1`. -/
theorem commute_leftLeg_rightLeg_one (a : borel C q) (x : borel C q ⊗[ℂ] QuantumLoop C q) :
    Commute (leftLeg C q Φ (a ⊗ₜ[ℂ] 1)) (rightLeg C q Φ x) ∧
      Commute (leftLeg C q Φ x) (rightLeg C q Φ (a ⊗ₜ[ℂ] 1)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b y =>
    simp only [leftLeg_tmul, rightLeg_tmul, Commute, SemiconjBy,
      Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, one_mul, mul_one, and_self]
  | add s t hs ht =>
    rw [map_add, map_add]
    exact ⟨hs.1.add_right ht.1, hs.2.add_left ht.2⟩

/-- `Δ(e_o) ⊗ y = (e_o ⊗ y)^{13} + k_o^{13} (e_o ⊗ y)^{23}`. -/
theorem IsCoproduct.map_nodeE_tmul (hΦ : IsCoproduct C q e₀ Φ) (o : Option I)
    (y : QuantumLoop C q) :
    Algebra.lsmul ℂ ℂ T (nodeE C q e₀ o) ⊗ₜ[ℂ] y =
      leftLeg C q Φ (nodeE C q e₀ o ⊗ₜ[ℂ] y) +
        leftLeg C q Φ (nodeK C q 1 o ⊗ₜ[ℂ] 1) * rightLeg C q Φ (nodeE C q e₀ o ⊗ₜ[ℂ] y) := by
  simp only [hΦ.map_nodeE, add_tmul, leftLeg_tmul, rightLeg_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, one_mul, mul_one]

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- Either leg fixes `1 ⊗ y`. -/
theorem leg_one_tmul (y : QuantumLoop C q) :
    leftLeg C q Φ (1 ⊗ₜ[ℂ] y) = 1 ⊗ₜ[ℂ] y ∧ rightLeg C q Φ (1 ⊗ₜ[ℂ] y) = 1 ⊗ₜ[ℂ] y := by
  simp only [leftLeg_tmul, rightLeg_tmul, map_one]
  exact ⟨congrArg (· ⊗ₜ[ℂ] y) Φ.toRingHom.map_one, congrArg (· ⊗ₜ[ℂ] y) Φ.toRingHom.map_one⟩

variable (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
include hΘ

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- `(e_o ⊗ k_o⁻¹)^{13}` commutes with `k_β^{13} Θ^{23}_β`. -/
theorem commute_leftLeg_nodeE (o : Option I) (β : Option I → ℕ) :
    Commute (leftLeg C q Φ (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q (-1) o : QuantumLoop C q)))
      (leftLeg C q Φ (torus C q (degreeRoot C β) ⊗ₜ[ℂ] 1) * rightLeg C q Φ (Θ β)) := by
  have h := mem_span_tmul hΘ β
  generalize Θ β = x at h ⊢
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, -, y, hy, rfl⟩ := ht
    have he := torus_mul_of_mem (nodeE_mem_adWeight (rMatrix_nodePair hΘ) o) (degreeRoot C β)
    rw [← Subalgebra.coe_mul, ← Subalgebra.coe_mul, ← Subalgebra.coe_smul, Subtype.coe_inj] at he
    have hk : (nodeK C q (-1) o : QuantumLoop C q) * y =
        (pairQ C q (degreeRoot C β) (Loop.affineRoot C o) : ℂ) •
          (y * (nodeK C q (-1) o : QuantumLoop C q)) := by
      rw [nodeK_eq_torus,
        torus_mul_of_mem (mem_adWeight_of_mem_loweringSpan (rMatrix_nodePair hΘ) hy),
        pairQ_neg_right, Units.val_neg, Units.val_one, neg_one_smul, pairQ_neg_left, inv_inv,
        pairQ_comm]
    simp only [leftLeg_tmul, rightLeg_tmul, Commute, SemiconjBy,
      Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, one_mul, mul_one, hk]
    rw [he]
    simp only [map_smul, ← smul_tmul', tmul_smul]
  | zero => simp
  | add s t _ _ hs ht => rw [map_add, mul_add]; exact hs.add_right ht
  | smul c t _ ht => rw [map_smul, mul_smul_comm]; exact ht.smul_right c

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- The right-hand side has the degree of the left. -/
theorem hexagonSum_mem (γ : Option I → ℕ) :
    hexagonSum C q Φ Θ γ ∈ Words.tensorSpan (End ℂ T) (loweringSpan C q f₀ γ) := by
  refine Submodule.sum_mem _ fun β hβ => ?_
  have h := mem_span_tmul hΘ (γ - β)
  generalize Θ (γ - β) = x at h ⊢
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, -, y, hy, rfl⟩ := ht
    have h' := mem_span_tmul hΘ β
    generalize Θ β = x' at h' ⊢
    induction h' using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨b, -, z, hz, rfl⟩ := hs
      refine Submodule.subset_span ⟨_, y * z, ?_, by
        simp only [leftLeg_tmul, rightLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl⟩
      have := mul_mem_loweringSpan hy hz
      rwa [tsub_add_cancel_of_le (Finset.mem_Iic.1 hβ)] at this
    | zero => simp
    | add s s' _ _ hs hs' => rw [map_add, mul_add]; exact add_mem hs hs'
    | smul c s _ hs => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c hs
  | zero => simp
  | add s t _ _ hs ht => rw [map_add, add_mul, add_mul]; exact add_mem hs ht
  | smul c t _ ht => rw [map_smul, smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ c ht

omit [Module (borel C q) T] [IsScalarTower ℂ (borel C q) T] in
/-- If `α_o` does not occur in `γ`, the right-hand side commutes with `1 ⊗ e_o`. -/
theorem commute_hexagonSum {γ : Option I → ℕ} {o : Option I} (ho : γ o = 0) :
    Commute (hexagonSum C q Φ Θ γ) (1 ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) := by
  refine Commute.sum_left _ _ _ fun β hβ => ?_
  have h : ∀ δ, δ o = 0 → Commute (Θ δ) ((1 : borel C q) ⊗ₜ[ℂ]
      (nodeE C q e₀ o : QuantumLoop C q)) := fun δ => commute_nodeE hΘ
  refine Commute.mul_left (Commute.mul_left ?_ ?_) ?_
  · rw [← (leg_one_tmul (Φ := Φ) _).1]
    exact (h _ (by simp [ho])).map _
  · rw [← (leg_one_tmul (Φ := Φ) _).1]
    refine Commute.map ?_ _
    simp [Commute, SemiconjBy]
  · rw [← (leg_one_tmul (Φ := Φ) _).2]
    exact (h _ (Nat.eq_zero_of_le_zero (ho ▸ Finset.mem_Iic.1 hβ o))).map _

/-- The commutator of the right-hand side with `1 ⊗ e_o`. -/
theorem hexagonSum_commutator (hΦ : IsCoproduct C q e₀ Φ) (γ : Option I → ℕ) (o : Option I) :
    hexagonSum C q Φ Θ (γ + Pi.single o 1) * (1 ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) -
        (1 ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) * hexagonSum C q Φ Θ (γ + Pi.single o 1) =
      (Algebra.lsmul ℂ ℂ T (nodeE C q e₀ o) ⊗ₜ[ℂ] (nodeK C q 1 o : QuantumLoop C q)) *
          hexagonSum C q Φ Θ γ -
        hexagonSum C q Φ Θ γ *
          (Algebra.lsmul ℂ ℂ T (nodeE C q e₀ o) ⊗ₜ[ℂ] (nodeK C q (-1) o : QuantumLoop C q)) := by
  set σ : Option I → ℕ := Pi.single o 1 with hσ
  set E := (nodeE C q e₀ o : QuantumLoop C q)
  set L := leftLeg C q Φ
  set R := rightLeg C q Φ
  set K := fun β => L (torus C q (degreeRoot C β) ⊗ₜ[ℂ] 1)
  set Ko := L (nodeK C q 1 o ⊗ₜ[ℂ] 1)
  set P := fun u : ℤˣ => L (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q u o : QuantumLoop C q))
  set Q := fun u : ℤˣ => R (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q u o : QuantumLoop C q))
  have hKE : ∀ β, Commute (K β) (1 ⊗ₜ[ℂ] E) := fun β => by
    rw [← (leg_one_tmul (Φ := Φ) E).1]
    exact Commute.map (by simp [Commute, SemiconjBy]) _
  have hKadd : ∀ β, K (β + σ) = K β * Ko := fun β => by
    simp only [K, Ko, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, nodeK_eq_torus,
      torus_mul_torus, degreeRoot_add, hσ, degreeRoot_single, Units.val_one, one_smul]
  have hsplit : ∀ β, L (Θ (γ + σ - β)) * K β * R (Θ β) * (1 ⊗ₜ[ℂ] E) -
      (1 ⊗ₜ[ℂ] E) * (L (Θ (γ + σ - β)) * K β * R (Θ β)) =
      L (Θ (γ + σ - β) * (1 ⊗ₜ[ℂ] E) - (1 ⊗ₜ[ℂ] E) * Θ (γ + σ - β)) * K β * R (Θ β) +
        L (Θ (γ + σ - β)) * K β * R (Θ β * (1 ⊗ₜ[ℂ] E) - (1 ⊗ₜ[ℂ] E) * Θ β) := fun β => by
    simp only [L, R, map_sub, map_mul, (leg_one_tmul (Φ := Φ) E).1, (leg_one_tmul (Φ := Φ) E).2]
    set a := leftLeg C q Φ (Θ (γ + σ - β))
    set b := rightLeg C q Φ (Θ β)
    have h1 : a * ((1 ⊗ₜ[ℂ] E) * (K β * b)) = a * (K β * ((1 ⊗ₜ[ℂ] E) * b)) := by
      rw [← mul_assoc (1 ⊗ₜ[ℂ] E), ← (hKE β).eq, mul_assoc (K β)]
    simp only [sub_mul, mul_sub, mul_assoc, h1]
    abel
  have hfirst : ∑ β ∈ Finset.Iic (γ + σ),
      L (Θ (γ + σ - β) * (1 ⊗ₜ[ℂ] E) - (1 ⊗ₜ[ℂ] E) * Θ (γ + σ - β)) * K β * R (Θ β) =
        P 1 * hexagonSum C q Φ Θ γ - hexagonSum C q Φ Θ γ * P (-1) := by
    rw [← Finset.sum_subset (Finset.Iic_subset_Iic.2 (self_le_add_right γ σ)) fun β hβ hβ' => ?_]
    · simp only [hexagonSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [← tsub_add_eq_add_tsub (Finset.mem_Iic.1 hβ), commutator_nodeE hΘ, map_sub, map_mul,
        map_mul, sub_mul, sub_mul]
      have hc := (commute_leftLeg_nodeE hΘ (Φ := Φ) o β).eq
      simp only [mul_assoc] at hc ⊢
      simp only [P, L, K, R]
      rw [← hc]
    · have h1 : (γ + σ - β : Option I → ℕ) o = 0 := by
        rw [Finset.mem_Iic] at hβ hβ'
        obtain ⟨p, hp⟩ := not_forall.1 hβ'
        have h2 := hβ p
        rcases eq_or_ne p o with rfl | hpo
        · simp [σ] at hp h2 ⊢; omega
        · simp [σ, hpo] at hp h2; omega
      rw [(commute_nodeE hΘ h1).eq, sub_self, map_zero, zero_mul, zero_mul]
  have hsecond : ∑ β ∈ Finset.Iic (γ + σ),
      L (Θ (γ + σ - β)) * K β * R (Θ β * (1 ⊗ₜ[ℂ] E) - (1 ⊗ₜ[ℂ] E) * Θ β) =
        Ko * Q 1 * hexagonSum C q Φ Θ γ - hexagonSum C q Φ Θ γ * (Ko * Q (-1)) := by
    have hsub : (Finset.Iic γ).map (addRightEmbedding σ) ⊆ Finset.Iic (γ + σ) := fun β hβ => by
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_map.1 hβ
      exact Finset.mem_Iic.2 (add_le_add (Finset.mem_Iic.1 hδ) le_rfl)
    rw [← Finset.sum_subset hsub fun β hβ hβ' => ?_, Finset.sum_map]
    · simp only [addRightEmbedding_apply, hexagonSum, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [add_tsub_add_eq_tsub_right, hKadd, commutator_nodeE hΘ]
      set a := Θ (γ - β)
      set b := Θ β
      have hk : Ko * Q 1 = L (nodeK C q 1 o ⊗ₜ[ℂ] (nodeK C q 1 o : QuantumLoop C q)) *
          R (nodeE C q e₀ o ⊗ₜ[ℂ] 1) := by
        simp only [Ko, Q, L, R, leftLeg_tmul, rightLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one]
      have hca : Commute (Ko * Q 1) (L a * K β) := by
        rw [hk]
        refine Commute.mul_left ?_ ?_
        · simp only [K, L, ← map_mul]
          refine Commute.map (Commute.mul_right ?_ ?_) _
          · rw [nodeK_eq_torus]
            exact commute_torus_tmul_torus hΘ _ _
          · simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
              nodeK_eq_torus, (torus_comm _ _).eq]
        · exact (Commute.mul_left (commute_leftLeg_rightLeg_one _ _).2
            (commute_leftLeg_rightLeg_one _ _).2).symm
      have hkb : Commute Ko (R b) := (commute_leftLeg_rightLeg_one _ _).1
      rw [map_sub, map_mul, map_mul, mul_sub]
      congr 1
      · rw [← mul_assoc (Ko * Q 1), hca.eq]
        simp only [Q, R, mul_assoc]
      · simp only [Q, R, mul_assoc]
        rw [← mul_assoc (rightLeg C q Φ b) Ko, ← hkb.eq, mul_assoc]
    · have h1 : β o = 0 := by
        by_contra h
        refine hβ' (Finset.mem_map.2 ⟨β - σ, Finset.mem_Iic.2 (tsub_le_iff_right.2
          (Finset.mem_Iic.1 hβ)), funext fun p => ?_⟩)
        rcases eq_or_ne p o with rfl | hpo
        · simp [σ]; omega
        · simp [σ, hpo]
      rw [(commute_nodeE hΘ h1).eq, sub_self, map_zero, mul_zero]
  rw [hexagonSum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun β _ => hsplit β, Finset.sum_add_distrib, hfirst, hsecond]
  simp only [hΦ.map_nodeE_tmul, P, Q, Ko, L, R, add_mul, mul_add]
  abel

/-- **The hexagon identity**: `(Δ ⊗ 1) Θ_γ = ∑ Θ^{13}_{γ-β} k_β Θ^{23}_β` on a tensor product. -/
theorem IsCoproduct.hexagon (hdet : DetectsLowering C q e₀ f₀) (hΦ : IsCoproduct C q e₀ Φ)
    (γ : Option I → ℕ) :
    Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ T) (AlgHom.id ℂ _) (Θ γ) =
      hexagonSum C q Φ Θ γ := by
  set π : borel C q ⊗[ℂ] QuantumLoop C q →ₐ[ℂ] End ℂ T ⊗[ℂ] QuantumLoop C q :=
    Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ T) (AlgHom.id ℂ _)
  have hπ : ∀ a y, π (a ⊗ₜ[ℂ] y) = Algebra.lsmul ℂ ℂ T a ⊗ₜ[ℂ] y := fun _ _ => rfl
  induction γ using WellFoundedLT.induction with
  | _ γ ih =>
  by_cases hγ : γ = 0
  · subst hγ
    have h0 : Finset.Iic (0 : Option I → ℕ) = {0} := Finset.Iic_bot
    rw [hexagonSum, h0, Finset.sum_singleton, tsub_zero, rMatrix_zero hΘ, degreeRoot_zero,
      torus_zero, ← Algebra.TensorProduct.one_def]
    simp only [leftLeg, rightLeg, π, Algebra.TensorProduct.one_def, Algebra.TensorProduct.map_tmul,
      map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine sub_eq_zero.1 (Words.eq_zero_of_mem_tensorSpan_of_commute
    (ε := fun o => (nodeE C q e₀ o : QuantumLoop C q)) (hdet γ hγ)
    (sub_mem ?_ (hexagonSum_mem hΘ γ)) fun o => (Commute.symm ?_).eq)
  · have h := mem_span_tmul hΘ γ
    generalize Θ γ = x at h ⊢
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a, -, y, hy, rfl⟩ := ht
      exact Submodule.subset_span ⟨_, y, hy, hπ a y⟩
    | zero => simp
    | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
    | smul c t _ ht => rw [map_smul]; exact Submodule.smul_mem _ c ht
  have h1 : π ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) =
      1 ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q) := by rw [hπ, map_one]
  by_cases ho : γ o = 0
  · exact Commute.sub_left (h1 ▸ (commute_nodeE hΘ ho).map π) (commute_hexagonSum hΘ ho)
  obtain ⟨δ, rfl⟩ : ∃ δ, γ = δ + Pi.single o 1 := ⟨γ - Pi.single o 1, funext fun p => by
    rcases eq_or_ne p o with rfl | hpo
    · simp; omega
    · simp [hpo]⟩
  have h2 := congrArg π (commutator_nodeE hΘ δ o)
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, h1, hπ, hπ] at h2
  have h3 := hexagonSum_commutator hΘ hΦ δ o
  rw [← ih δ (lt_add_of_pos_right δ (by simp)), ← h2] at h3
  rw [Commute, SemiconjBy, sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]
  exact h3.symm

end hexagon

end GarsideBaxter.Transfer
