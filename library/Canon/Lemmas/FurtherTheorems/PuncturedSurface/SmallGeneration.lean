/-
A faithful representation of a small quantum group generates all others in a natural way.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.HopfImage

/-!
# Natural generation by a faithful representation

Let `P` be a finite-dimensional representation of a Hopf algebra `K` over a field whose kernel
also acts by zero on the trivial representation, on `P ⊗ P` and on `P*`.  The image of `K` is a
Frobenius algebra, so it is a summand of a power of `P`: there are maps `r i : P → K`, linear over
`K` up to the kernel, and vectors `p i` with `∑ r i (p i) = 1` up to the kernel.  Thus a vector `w`
of any representation killed by the kernel is the sum of the values at `p i` of the maps
`x ↦ r i x w` of representations, which are natural in `w`.

* `FurtherTheorems.PuncturedSurface.exists_natural_generation`: the maps and the vectors.
* `FurtherTheorems.PuncturedSurface.exists_natural_generation_of_isHopfSubalgebra`: for a Hopf
  subalgebra of an algebra that acts.
-/

open TensorProduct Coalgebra ChainFactorization.SmallImage

noncomputable section

namespace FurtherTheorems.PuncturedSurface

universe u

variable {k K P : Type*} [Field k] [Ring K] [HopfAlgebra k K] [AddCommGroup P] [Module k P]
  [Module.Finite k P]

/-- **Natural generation**: if the kernel of `P` kills the trivial representation, `P ⊗ P` and
`P*`, then `1` is, up to this kernel, a sum of values of maps from `P` to `K`. -/
theorem exists_natural_generation (ρ : K →ₐ[k] Module.End k P)
    (hε : ∀ x, ρ x = 0 → counit (R := k) x = 0)
    (hΔ : ∀ x, ρ x = 0 → Hopf.tensorRep ρ ρ x = 0)
    (hS : ∀ x, ρ x = 0 → Hopf.dualRep ρ x = 0) :
    ∃ (n : ℕ) (r : Fin n → P →ₗ[k] K) (p : Fin n → P),
      ∀ {W : Type u} [AddCommGroup W] [Module k W] (σ : K →ₐ[k] Module.End k W),
        (∀ x, ρ x = 0 → σ x = 0) →
          (∀ i a x, σ (r i (ρ a x)) = σ a * σ (r i x)) ∧ ∑ i, σ (r i (p i)) = 1 := by
  let J : Ideal K := RingHom.ker ρ
  have : J.IsTwoSided := ⟨fun {a} b (ha : ρ a = 0) => show ρ (a * b) = 0 by
    rw [map_mul, ha, zero_mul]⟩
  let mk := Ideal.Quotient.mkₐ k J
  let reg : K →ₐ[k] Module.End k (K ⧸ J) := (Algebra.lmul k (K ⧸ J)).comp mk
  obtain ⟨n, f, p, hf, hsum⟩ := exists_sum_apply_eq ρ hε hΔ hS reg
    (fun x hx => by
      have : mk x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
      rw [show reg x = Algebra.lmul k (K ⧸ J) (mk x) from rfl, this, map_zero]) (1 : K ⧸ J)
  obtain ⟨s, hs⟩ := mk.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 Ideal.Quotient.mk_surjective)
  have hs' : ∀ y, mk (s y) = y := fun y => LinearMap.congr_fun hs y
  refine ⟨n, fun i => s ∘ₗ f i, p, fun {W} _ _ σ hσ => ?_⟩
  let σ' : K ⧸ J →ₐ[k] Module.End k W := Ideal.Quotient.liftₐ J σ fun x hx => hσ x hx
  have hσ' : ∀ y, σ (s y) = σ' y := fun y => by
    conv_rhs => rw [← hs' y]
    exact (Ideal.Quotient.liftₐ_apply J σ _ (mk (s y))).symm ▸ rfl
  refine ⟨fun i a x => ?_, ?_⟩
  · have h : f i (ρ a x) = mk a * f i x := LinearMap.congr_fun (hf i a) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hσ', hσ', h, map_mul]
    rfl
  · simp only [LinearMap.comp_apply, hσ']
    rw [← map_sum, hsum, map_one]

/-- Natural generation for a Hopf subalgebra `L` of a Hopf algebra that acts on `P`. -/
theorem exists_natural_generation_of_isHopfSubalgebra {L : Subalgebra k K}
    (hL : HopfAlgebra.IsHopfSubalgebra L) (ρ : K →ₐ[k] Module.End k P)
    (hε : ∀ a ∈ L, ρ a = 0 → counit (R := k) a = 0)
    (hΔ : ∀ a ∈ L, ρ a = 0 → Hopf.tensorRep ρ ρ a = 0)
    (hS : ∀ a ∈ L, ρ a = 0 → Hopf.dualRep ρ a = 0) :
    ∃ (n : ℕ) (r : Fin n → P →ₗ[k] K) (p : Fin n → P), (∀ i x, r i x ∈ L) ∧
      ∀ {W : Type u} [AddCommGroup W] [Module k W] (σ : K →ₐ[k] Module.End k W),
        (∀ a ∈ L, ρ a = 0 → σ a = 0) →
          (∀ i, ∀ a ∈ L, ∀ x, σ (r i (ρ a x)) = σ a * σ (r i x)) ∧ ∑ i, σ (r i (p i)) = 1 := by
  have hΔ' : ∀ x : L, comul (R := k) (x : K) ∈ (L.tensorVal (K := k)).range := fun x => by
    obtain ⟨y, hy⟩ := hL.comul_mem x x.2
    refine ⟨y, ?_⟩
    rw [← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hε' : ∀ x : L, counit (R := k) (x : K) ∈ (algebraMap k k).range := fun x => ⟨_, rfl⟩
  have hS' : ∀ x : L, HopfAlgebra.antipode k (x : K) ∈ L := fun x => hL.antipode_mem x x.2
  let i := L.hopfAlgebraOfFractionRing hΔ' hε' hS'
  obtain ⟨n, r, p, h⟩ := exists_natural_generation.{u} (ρ.comp L.val)
    (fun x hx => (L.algebraMap_counitOfFractionRing hε' x).trans (hε x x.2 hx))
    (fun x hx => by
      refine Eq.trans ?_ (hΔ x x.2 hx)
      change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (ρ.comp L.val) (ρ.comp L.val)
            (L.comulOfFractionRing hΔ' x)) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ρ ρ (comul (x : K)))
      rw [← L.tensorVal_comulOfFractionRing hΔ' x]
      congr 1
      generalize L.comulOfFractionRing hΔ' x = y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb])
    (fun x hx => LinearMap.ext fun φ => LinearMap.ext fun u =>
      LinearMap.congr_fun (LinearMap.congr_fun (hS x x.2 hx) φ) u)
  refine ⟨n, fun j => L.val.toLinearMap ∘ₗ r j, p, fun j x => (r j x).2, fun {W} _ _ σ hσ => ?_⟩
  obtain ⟨h1, h2⟩ := h (σ.comp L.val) fun x hx => hσ x x.2 hx
  exact ⟨fun j a ha x => h1 j ⟨a, ha⟩ x, h2⟩

end FurtherTheorems.PuncturedSurface

end
