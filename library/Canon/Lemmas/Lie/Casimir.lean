import Canon.Lie.InvariantTensor
import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.Lie.LegPair

/-!
# The Casimir lemma

Let `t` be a symmetric invariant tensor of a Lie algebra `g` over a commutative `ℚ`-algebra.
Its image `C` under the multiplication `g ⊗ g → U(g)` is the Casimir element: it is central in
`U(g)`, and its coproduct is `C ⊗ 1 + 1 ⊗ C + 2 t₁₂`.  An invariant element of `U(g) ⊗ U(g)`
commutes with the coproduct of every element of `U(g)` and with the central elements `C ⊗ 1`
and `1 ⊗ C`; hence it commutes with `t₁₂`, and a series with invariant coefficients commutes
with `exp(ℏ t / 2)`.

## Main results

* `UniversalEnvelopingAlgebra.commute_legPair_of_mem_invariants`: `t₁₂` commutes with the
  invariants of `U(g) ⊗ U(g)`.
* `UniversalEnvelopingAlgebra.commute_expHalf_of_forall_coeff_mem_invariants`: the series
  `exp(ℏ t / 2)` commutes with the series with invariant coefficients.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

section Casimir

/-- The multiplication `a ⊗ b ↦ a b` from `g ⊗ g` to `U(g)`; the image of a symmetric invariant
tensor is its Casimir element. -/
private noncomputable def mulι : g ⊗[k] g →ₗ[k] UniversalEnvelopingAlgebra k g :=
  TensorProduct.lift ((LinearMap.mul k _).compl₁₂
    (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
    (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap)

/-- On a pure tensor the multiplication map is the product of the two images in the
enveloping algebra. -/
private theorem mulι_tmul (a b : g) : mulι k g (a ⊗ₜ[k] b) = ι k a * ι k b := by
  simp [mulι]

/-- The commutator of `z` in `g` with the product of a tensor is the product of `z · s`. -/
private theorem ι_mul_mulι_sub (z : g) (s : g ⊗[k] g) :
    ι k z * mulι k g s - mulι k g s * ι k z = mulι k g ⁅z, s⁆ := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, mulι_tmul, mulι_tmul, mulι_tmul,
      LieHom.map_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  | add s₁ s₂ h₁ h₂ =>
    rw [lie_add, map_add, map_add, mul_add, add_mul, ← h₁, ← h₂]
    abel

/-- The Casimir element of an invariant tensor is central in `U(g)`. -/
private theorem commute_mulι {t : g ⊗[k] g} (ht : ∀ z : g, ⁅z, t⁆ = 0)
    (a : UniversalEnvelopingAlgebra k g) : Commute (mulι k g t) a := by
  have h := algHom_mem_of_forall_ι (AlgHom.id k (UniversalEnvelopingAlgebra k g))
    (Subalgebra.centralizer k {mulι k g t}) (fun z => by
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      have h1 := ι_mul_mulι_sub k g z t
      rw [ht z, map_zero, sub_eq_zero] at h1
      exact h1.symm) a
  rw [Subalgebra.mem_centralizer_iff] at h
  exact h _ rfl

/-- The coproduct of the product of a tensor `s`: the product in each factor, plus `s₁₂`, plus
`s₂₁`. -/
private theorem comul_mulι (s : g ⊗[k] g) :
    comul k g (mulι k g s) =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 (mulι k g s) +
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 (mulι k g s) +
        legPair k g 2 0 1 s + legPair k g 2 0 1 (TensorProduct.comm k g g s) := by
  have hc : ∀ a : g, comul k g (ι k a) = legι k g 2 0 a + legι k g 2 1 a := by
    intro a
    rw [comul, lift_ι_apply, legSum_apply, Fin.sum_univ_two]
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | tmul a b =>
    rw [mulι_tmul, map_mul, map_mul, map_mul, hc, hc, TensorProduct.comm_tmul, legPair_tmul,
      legPair_tmul, ← legι_apply, ← legι_apply, ← legι_apply, ← legι_apply,
      (legι_commute k g 2 (show (0 : Fin 2) ≠ 1 by decide) b a).eq]
    simp only [add_mul, mul_add]
    abel
  | add s₁ s₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    abel

variable [Algebra ℚ k]

/-- For a symmetric invariant tensor `t`, the element `t₁₂` of the tensor square of `U(g)`
commutes with every invariant element. -/
theorem commute_legPair_of_mem_invariants {t : g ⊗[k] g}
    (ht : LieAlgebra.IsSymmInvariantTensor k t)
    {x : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g} (hx : x ∈ invariants k g 2) :
    Commute (legPair k g 2 0 1 t) x := by
  obtain ⟨hsymm, hinv⟩ := ht
  -- `x` commutes with the coproduct of every element
  have h1 : ∀ a : UniversalEnvelopingAlgebra k g, Commute (comul k g a) x := by
    intro a
    have h := lift_mem_of_forall_mem (legSum k g 2 Finset.univ) (Subalgebra.centralizer k {x})
      (fun z => by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        rw [invariants, Subalgebra.mem_centralizer_iff] at hx
        exact (hx _ ⟨z, rfl⟩).symm) a
    rw [Subalgebra.mem_centralizer_iff] at h
    exact (h _ rfl).symm
  -- the Casimir element in one factor is central
  have h2 : ∀ i : Fin 2, Commute (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i (mulι k g t)) x := by
    intro i
    have h := tensorPower_algHom_mem
      (AlgHom.id k (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
      (Subalgebra.centralizer k {PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i (mulι k g t)})
      (fun j z => by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        by_cases hij : i = j
        · subst hij
          change _ * legι k g 2 i z = legι k g 2 i z * _
          rw [legι_apply, ← map_mul, ← map_mul, (commute_mulι k g hinv (ι k z)).eq]
        · exact (single_commute k g 2 hij _ _).eq) x
    rw [Subalgebra.mem_centralizer_iff] at h
    exact h _ rfl
  have h3 : legPair k g 2 0 1 t + legPair k g 2 0 1 t =
      comul k g (mulι k g t) -
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 (mulι k g t) -
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 (mulι k g t) := by
    rw [comul_mulι, hsymm]
    abel
  have h4 : Commute (legPair k g 2 0 1 t + legPair k g 2 0 1 t) x := by
    rw [h3]
    exact ((h1 _).sub_left (h2 0)).sub_left (h2 1)
  have h5 : legPair k g 2 0 1 t =
      algebraMap ℚ k (1 / 2) • (legPair k g 2 0 1 t + legPair k g 2 0 1 t) := by
    rw [← two_smul k (legPair k g 2 0 1 t), smul_smul]
    have h6 : algebraMap ℚ k (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
      norm_num
    rw [h6, one_smul]
  rw [h5]
  exact h4.smul_left _

/-- Two series all of whose coefficients commute with each other commute. -/
private theorem commute_of_forall_commute_coeff' {A : Type*} [Semiring A] {x y : PowerSeries A}
    (h : ∀ i j, Commute (PowerSeries.coeff i x) (PowerSeries.coeff j y)) : Commute x y := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun p => PowerSeries.coeff p.1 y * PowerSeries.coeff p.2 x)]
  exact Finset.sum_congr rfl fun p _ => (h p.1 p.2).eq

/-- For a symmetric invariant tensor `t`, the series `exp(ℏ t / 2)` commutes with every series
with invariant coefficients. -/
theorem commute_expHalf_of_forall_coeff_mem_invariants {t : g ⊗[k] g}
    (ht : LieAlgebra.IsSymmInvariantTensor k t)
    {x : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hx : ∀ n, PowerSeries.coeff n x ∈ invariants k g 2) : Commute (expHalf k g t) x := by
  refine commute_of_forall_commute_coeff' fun i j => ?_
  rw [coeff_expHalf]
  exact ((commute_legPair_of_mem_invariants k g ht (hx j)).pow_left i).smul_left _

end Casimir

end UniversalEnvelopingAlgebra
