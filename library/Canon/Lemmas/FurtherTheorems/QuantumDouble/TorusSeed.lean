import Canon.Lemmas.Cluster.Exchange
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.QuantumTorus.Pentagon

/-!
# The quantum seed of a quantum torus

A quantum torus with a basis of its lattice and a compatible exchange matrix gives a quantum seed in
its skew field of fractions: the toric frame sends a vector to the generator of the vector that has
it as coordinates.

## Main definitions

* `FurtherTheorems.QuantumDouble.torusSeed`: the seed, with the form `torusSeed_form`.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open Cluster Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField Matrix

/-- A biadditive form is given by its Gram matrix. -/
theorem dotProduct_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (η : (ι → ℤ) →+ (ι → ℤ) →+ ℤ)
    (α β : ι → ℤ) :
    α ⬝ᵥ (Matrix.of fun i j => η (Pi.single i 1) (Pi.single j 1)) *ᵥ β = η α β := by
  have h : ∀ γ : ι → ℤ, γ = ∑ i, γ i • Pi.single i (1 : ℤ) := fun γ => by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  conv_rhs => rw [h α, h β]
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, dotProduct,
    mulVec, of_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {R : Type*} [CommRing R] [IsDomain R] {t : Rˣ} {L : Type*} [AddCommGroup L]
  [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The **seed of a quantum torus** for a basis `G` of its lattice and an exchange matrix `B`, with
the form `η` in terms of a parameter `v`. -/
def torusSeed (v : Rˣ) (G : (ι → ℤ) ≃+ L) (η : (ι → ℤ) →+ (ι → ℤ) →+ ℤ) (B : Matrix ι ex ℤ)
    (hη : ∀ α, η α α = 0) (hB : ∀ α (k : ex), η α (fun j => B j k) = α k)
    (hG : ∀ α β, v ^ η α β = t ^ ω (G α) (G β)) : QuantumSeed v (FractionField R t ω) ex where
  B := B
  Λ := Matrix.of fun i j => η (Pi.single i 1) (Pi.single j 1)
  M α := toFractionField t ω (e t ω (G α))
  principal_skew i j := (hB (fun l => B l j) i).symm.trans
    ((form_antisymm hη _ _).trans (congrArg Neg.neg (hB (fun l => B l i) j)))
  Λ_skew i j := form_antisymm hη _ _
  compatible := ⟨1, fun _ => one_pos, (QuantumSeed.compatible_iff_form _ _ _).2 fun α k => by
    rw [dotProduct_gram, hB, Pi.one_apply, mul_one]⟩
  M_mul α β := by
    rw [toFractionField_e_mul, ← hG, ← map_add, dotProduct_gram]
    rfl
  M_linearIndependent := by
    have h1 : LinearIndependent R fun α => (basis (R := R) t ω) (G α) :=
      (basis t ω).linearIndependent.comp _ G.injective
    have h2 := h1.map' (toFractionField (R := R) t ω).toLinearMap
      (LinearMap.ker_eq_bot.2 toFractionField_injective)
    simp only [Function.comp_def, basis_apply] at h2
    exact h2
  M_fractions x := by
    have key : ∀ P : QuantumTorus R t ω, toFractionField t ω P ∈
        Submodule.span R (Set.range fun α => toFractionField (R := R) t ω (e t ω (G α))) := by
      intro P
      have hP : P ∈ Submodule.span R (Set.range (e t ω : L → QuantumTorus R t ω)) := by
        rw [span_e]
        exact Submodule.mem_top
      have := Submodule.mem_map_of_mem (f := (toFractionField (R := R) t ω).toLinearMap) hP
      rw [Submodule.map_span, ← Set.range_comp] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨y, rfl⟩
      exact ⟨G.symm y, by simp⟩
    obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_inv_mul x
    exact ⟨_, key Q, _, key P, toFractionField_ne_zero hQ, rfl⟩

/-- The form of the seed of a quantum torus. -/
theorem torusSeed_form (v : Rˣ) (G : (ι → ℤ) ≃+ L) (η : (ι → ℤ) →+ (ι → ℤ) →+ ℤ)
    (B : Matrix ι ex ℤ) (hη : ∀ α, η α α = 0) (hB : ∀ α (k : ex), η α (fun j => B j k) = α k)
    (hG : ∀ α β, v ^ η α β = t ^ ω (G α) (G β)) (α β : ι → ℤ) :
    (torusSeed v G η B hη hB hG).form α β = η α β :=
  dotProduct_gram η α β

end FurtherTheorems.QuantumDouble
