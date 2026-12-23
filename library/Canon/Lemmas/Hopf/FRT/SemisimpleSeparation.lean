/-
The hypotheses of separation for a bialgebra whose matrix representations are semisimple.
-/
import Canon.Lemmas.Hopf.FRT.BlockSlices
import Canon.Lemmas.Hopf.FRT.Separation
import Canon.Lemmas.QuantumGroup.WeylModule
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Separation data from semisimplicity

For a semisimple module of column vectors the matrices of the algebra are everything that
commutes with the endomorphisms. So if all matrix representations of a bialgebra are semisimple,
the tensor powers of one of them span the commutant of their intertwiners, and every nonzero
invariant function has an invariant vector at which it does not vanish.

## Main results

* `Bialgebra.FRT.exists_eq_of_forall_commutant`: the bicommutant.
* `Bialgebra.FRT.mem_span_wordRep_of_forall_intertwiner`: the bicommutant of the tensor powers.
* `Bialgebra.FRT.exists_intertwines_mul_ne_zero`: invariant vectors.
-/

open Matrix QuantumGroup

universe u v

namespace Bialgebra.FRT

section Bicommutant

variable {k : Type u} [Field k] {U : Type v} [Ring U] [Algebra k U]
  {σ : Type} [Fintype σ] [DecidableEq σ]

/-- In a semisimple representation a matrix that commutes with the commutant is in the image. -/
theorem exists_eq_of_forall_commutant (R : U →ₐ[k] Matrix σ σ k)
    [IsSemisimpleModule U (RepModule (columnRep R))] {X : Matrix σ σ k}
    (hX : ∀ Y : Matrix σ σ k, (∀ x, R x * Y = Y * R x) → X * Y = Y * X) :
    ∃ x, R x = X := by
  set e := RepModule.of (columnRep R)
  have hact : ∀ x z, x • e z = e (R x *ᵥ z) := fun x z => by
    rw [RepModule.smul_of, columnRep_apply]
  let f : Module.End (Module.End U (RepModule (columnRep R))) (RepModule (columnRep R)) :=
    { toFun := fun z => e (X *ᵥ e.symm z)
      map_add' := fun z w => by simp [Matrix.mulVec_add]
      map_smul' := fun φ z => by
        let φ' : (σ → k) →ₗ[k] σ → k := e.symm.toLinearMap ∘ₗ
          (LinearMap.restrictScalars k φ) ∘ₗ e.toLinearMap
        have hφ : ∀ x v, φ' (R x *ᵥ v) = R x *ᵥ φ' v := fun x v => by
          apply e.injective
          have hv : ∀ w, e (φ' w) = φ (e w) := fun w => e.apply_symm_apply _
          rw [hv, ← hact, map_smul, ← hact, hv]
        have hY := hX (LinearMap.toMatrix' φ') fun x => by
          refine Matrix.ext_of_mulVec_single fun j => ?_
          rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
            LinearMap.toMatrix'_mulVec, hφ]
        have h := congrArg (fun M => e (M *ᵥ e.symm z)) hY
        simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec] at h
        exact h }
  obtain ⟨x, hx⟩ := jacobson_density f (Finset.univ.map
    ⟨fun j => e (Pi.single j 1), fun a b h => by
      by_contra hab
      simpa [hab] using congrFun (e.injective h) a⟩)
  refine ⟨x, Matrix.ext_of_mulVec_single fun j => e.injective ?_⟩
  rw [← hact]
  exact (hx _ (Finset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩)).symm.trans
    (congrArg (fun z => e (X *ᵥ z)) (e.symm_apply_apply _))

end Bicommutant

variable {k : Type u} [Field k] {U : Type v} [Ring U] [Bialgebra k U]
  {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : U →ₐ[k] Matrix ι ι k}
  (hss : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (R : U →ₐ[k] Matrix σ σ k),
    IsSemisimpleModule U (RepModule (columnRep R)))
include hss

/-- The commutant of the intertwiners of the tensor powers up to `M` is spanned by them. -/
theorem mem_span_wordRep_of_forall_intertwiner (M : ℕ) (X : BlockIndex ι M → k)
    (hX : ∀ (a b : Fin (M + 1)) (g : Matrix (Fin b → ι) (Fin a → ι) k),
      (∀ x, wordRep ρ b x * g = g * wordRep ρ a x) →
      (Matrix.of fun I J => X ⟨b, I, J⟩) * g = g * Matrix.of fun I J => X ⟨a, I, J⟩) :
    X ∈ Submodule.span k (Set.range fun u : U => fun s : BlockIndex ι M =>
      wordRep ρ s.1 u s.2.1 s.2.2) := by
  let R : U →ₐ[k] Matrix (Σ a : Fin (M + 1), Fin a → ι) (Σ a : Fin (M + 1), Fin a → ι) k :=
    { (blockDiagonal'RingHom (fun a : Fin (M + 1) => Fin a → ι) k).comp
        (RingHom.pi fun a : Fin (M + 1) => (wordRep ρ (a : ℕ)).toRingHom) with
      commutes' := fun c => by
        change blockDiagonal' (fun a : Fin (M + 1) => wordRep ρ (a : ℕ) (algebraMap k U c)) = _
        ext ⟨a, I⟩ ⟨b, J⟩
        rcases eq_or_ne a b with rfl | hab
        · simp [Matrix.algebraMap_matrix_apply]
        · simp [Matrix.algebraMap_matrix_apply, blockDiagonal'_apply_ne, hab] }
  have hR : ∀ x, R x = blockDiagonal' fun a : Fin (M + 1) => wordRep ρ (a : ℕ) x := fun x => rfl
  have := hss _ R
  obtain ⟨x, hx⟩ := exists_eq_of_forall_commutant R
    (X := blockDiagonal' fun a => Matrix.of fun I J => X ⟨a, I, J⟩) fun Y hY => by
    ext ⟨b, I⟩ ⟨a, J⟩
    have h := congrFun (congrFun (hX a b (Matrix.of fun I J => Y ⟨b, I⟩ ⟨a, J⟩) fun x => by
      ext I J
      have h := congrFun (congrFun (hY x) ⟨b, I⟩) ⟨a, J⟩
      simpa [hR, Matrix.mul_apply, Fintype.sum_sigma, blockDiagonal'_apply, apply_dite] using h)
      I) J
    simpa [Matrix.mul_apply, Fintype.sum_sigma, blockDiagonal'_apply, apply_dite] using h
  refine Submodule.subset_span ⟨x, funext fun ⟨a, I, J⟩ => ?_⟩
  simpa [hR] using congrFun (congrFun hx ⟨a, I⟩) ⟨a, J⟩

/-- Every nonzero invariant function has an invariant vector at which it does not vanish. -/
theorem exists_intertwines_mul_ne_zero (m : ℕ) (g : Matrix (Fin 0 → ι) (Fin m → ι) k)
    (hg : Intertwines (coordFun ρ) g) (hg0 : g ≠ 0) :
    ∃ v : Matrix (Fin m → ι) (Fin 0 → ι) k, Intertwines (coordFun ρ) v ∧ g * v ≠ 0 := by
  have hinst := hss _ (wordRep ρ m)
  set e := RepModule.of (columnRep (wordRep ρ m))
  have hact : ∀ x z, e.symm (x • z) = wordRep ρ m x *ᵥ e.symm z := fun x z => by
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [RepModule.smul_of, columnRep_apply, e.symm_apply_apply, e.symm_apply_apply]
  have hker : ∀ x z, g *ᵥ (wordRep ρ m x *ᵥ z) = Coalgebra.counit (R := k) x • g *ᵥ z :=
    fun x z => by
      rw [mulVec_mulVec, ← wordRep_mul_comm_of_intertwines hg, ← smul_mulVec]
      congr 1
      simp [wordRep, Algebra.algebraMap_eq_smul_one]
  let N : Submodule U (RepModule (columnRep (wordRep ρ m))) :=
    { carrier := {z | g *ᵥ e.symm z = 0}
      add_mem' := fun {a b} ha hb => by simp_all [mulVec_add]
      zero_mem' := by simp
      smul_mem' := fun x z hz => by
        simp only [Set.mem_ofPred_eq] at hz ⊢
        rw [hact, hker, hz, smul_zero] }
  obtain ⟨Q, hQ⟩ := exists_isCompl N
  obtain ⟨z, hz⟩ : ∃ z, g *ᵥ z ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (Matrix.ext_of_mulVec_single fun j => by rw [h, zero_mulVec])
  obtain ⟨n, hn, w, hw, hnw⟩ :=
    Submodule.mem_sup.1 (hQ.sup_eq_top.ge (Submodule.mem_top (x := e z)))
  set v := e.symm w
  have hv : g *ᵥ v = g *ᵥ z := by
    rw [← e.symm_apply_apply z, ← hnw, map_add, mulVec_add, show g *ᵥ e.symm n = 0 from hn,
      zero_add]
  have hinv : ∀ x, wordRep ρ m x *ᵥ v = Coalgebra.counit (R := k) x • v := fun x => by
    have h1 : x • w - algebraMap k U (Coalgebra.counit x) • w ∈ N ⊓ Q := by
      refine ⟨?_, sub_mem (Q.smul_mem _ hw) (Q.smul_mem _ hw)⟩
      change g *ᵥ e.symm _ = 0
      rw [map_sub, hact, algebraMap_smul, map_smul, mulVec_sub, mulVec_smul, sub_eq_zero]
      exact hker x v
    rw [hQ.inf_eq_bot, Submodule.mem_bot, sub_eq_zero, algebraMap_smul] at h1
    rw [← hact, h1, map_smul]
  refine ⟨Matrix.of fun I _ => v I, intertwines_coordFun ρ (Algebra.adjoin_univ k U) fun x _ => ?_,
    fun h => hz (funext fun I => ?_)⟩
  · ext I J
    refine (congrFun (hinv x) I).trans ?_
    rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim J default]
    simp [wordRep, Matrix.algebraMap_matrix_apply, mul_comm]
  · rw [← hv]
    exact congrFun (congrFun h I) Fin.elim0

end Bialgebra.FRT
