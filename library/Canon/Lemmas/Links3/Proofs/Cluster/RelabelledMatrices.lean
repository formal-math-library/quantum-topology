import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.Links3.Proofs.Cluster.QuantumSeed
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Relabelling
import Canon.Published.Cluster.Relabelling

/-!
# Quantum seeds with relabelled matrices

The proofs name the bijection of the indices that carries the matrices of one quantum seed to those
of another one, and allow seeds over different rings and in different skew fields.  Over one ring
such a bijection exists exactly when an isomorphism of the skew fields carries some relabelling of
the first seed to the second one.

## Main results

* `Published3.Links.QuantumSeed.haveRelabelledMatrices_iff_reindex`: one bijection, any rings.
* `Published3.Links.QuantumSeed.existsUnique_algEquiv`: two seeds with the same compatibility
  matrix, in two skew fields, are carried to each other by exactly one isomorphism.
* `Published3.Links.QuantumSeed.exists_haveRelabelledMatrices_iff`: the relation in terms of the
  official relabelling of quantum seeds.
-/

namespace Published3.Links.QuantumSeed

open Skein
open Published.Cluster (relabelQuantumSeed)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k] {v : kˣ}
  {F F' : Type*} [DivisionRing F] [Algebra k F] [DivisionRing F'] [Algebra k F']

/-- A bijection of the indices carries the matrices of one seed to those of another one exactly when
it maps the mutable indices to the mutable ones and reindexes both matrices. -/
theorem haveRelabelledMatrices_iff_reindex {ι' : Type*} [DecidableEq ι'] [Fintype ι']
    {ex' : Finset ι'} {k' : Type*} [CommRing k'] {v' : k'ˣ} {F' : Type*} [DivisionRing F']
    [Algebra k' F'] (e : ι ≃ ι') (S : Canon.QuantumSeed v F ex) (S' : Canon.QuantumSeed v' F' ex') :
    S.HaveRelabelledMatrices e S' ↔ ∃ h : ∀ i, i ∈ ex ↔ e i ∈ ex',
      S'.B = Matrix.reindex e (e.subtypeEquiv h) S.B ∧ S'.Λ = Matrix.reindex e e S.Λ := by
  constructor
  · intro H
    refine ⟨fun i => (H.mem_iff i).symm, ?_, ?_⟩
    · ext i j
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := (e.subtypeEquiv fun i => (H.mem_iff i).symm).surjective j
      simpa using H.exchangeMatrix_eq i j ((H.mem_iff j).2 j.2)
    · ext i j
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      simpa using H.compatibilityMatrix_eq i j
  · rintro ⟨h, hB, hΛ⟩
    refine ⟨fun j => (h j).symm, fun j l hl => ?_, fun j l => ?_⟩
    · have := congrFun (congrFun hB (e j)) (e.subtypeEquiv h l)
      simpa using this
    · have := congrFun (congrFun hΛ (e j)) (e l)
      simpa using this

/-- The skew field of a quantum seed is the skew field of fractions of the quantum torus of its
compatibility matrix, the frame corresponding to the monomials. -/
private theorem exists_model [IsDomain k] (S : Cluster.QuantumSeed v F ex) {Λ : Matrix ι ι ℤ}
    (hΛ : S.Λ = Λ) : ∃ φ : QuantumTorus.FractionField k v (Cluster.TorusModel.form Λ) ≃ₐ[k] F,
      ∀ α, φ (Cluster.TorusModel.monomial v Λ α) = S.M α := by
  subst hΛ
  have h0 : S.M 0 = 1 := by
    have h1 : S.M 0 * S.M 0 = S.M 0 := by simpa using S.M_mul 0 0
    exact mul_left_cancel₀ (S.M_ne_zero 0) (h1.trans (mul_one _).symm)
  let f : QuantumTorus k v (Cluster.TorusModel.form S.Λ) →ₐ[k] F :=
    QuantumTorus.lift S.M (fun α β => S.M_mul α β) h0
  have hf : ∀ α, f (QuantumTorus.e v _ α) = S.M α := QuantumTorus.lift_e _ _ _
  have hlin : f.toLinearMap = Finsupp.linearCombination k S.M ∘ₗ
      (QuantumTorus.basis v (Cluster.TorusModel.form S.Λ)).repr.toLinearMap :=
    QuantumTorus.linearMap_ext fun α => by simp [hf, QuantumTorus.repr_e]
  have hinj : Function.Injective f := by
    have h : Function.Injective f.toLinearMap := by
      rw [hlin, LinearMap.coe_comp]
      exact Function.Injective.comp S.M_linearIndependent (LinearEquiv.injective _)
    exact h
  have hspan : ∀ a ∈ Submodule.span k (Set.range S.M), ∃ t, f t = a := fun a ha => by
    have h : Submodule.span k (Set.range S.M) ≤ LinearMap.range f.toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨α, rfl⟩; exact ⟨_, hf α⟩)
    exact h ha
  have hsurj : Function.Surjective (QuantumTorus.FractionField.lift f hinj) :=
    QuantumTorus.FractionField.lift_surjective f hinj fun d => by
      obtain ⟨a, ha, b, hb, ha0, rfl⟩ := S.M_fractions d
      obtain ⟨Q, rfl⟩ := hspan a ha
      obtain ⟨P, rfl⟩ := hspan b hb
      exact ⟨P, Q, fun hQ => ha0 (by rw [hQ, map_zero]), rfl⟩
  refine ⟨AlgEquiv.ofBijective _ ⟨QuantumTorus.FractionField.lift_injective f hinj, hsurj⟩,
    fun α => ?_⟩
  exact (QuantumTorus.FractionField.lift_toFractionField f hinj _).trans (hf α)

/-- **Seeds with the same compatibility matrix.** Exactly one isomorphism of the skew fields carries
the frame of a quantum seed to the frame of another one with the same compatibility matrix. -/
theorem existsUnique_algEquiv (S : Cluster.QuantumSeed v F ex) (S' : Cluster.QuantumSeed v F' ex)
    (h : S'.Λ = S.Λ) : ∃! φ : F ≃ₐ[k] F', ∀ α, φ (S.M α) = S'.M α := by
  have hk : Function.Injective (algebraMap k F) := fun a b hab =>
    S.M_linearIndependent.smul_left_injective 0 (by simp [Algebra.smul_def, hab])
  have : IsDomain k := hk.isDomain (algebraMap k F)
  obtain ⟨φ, hφ⟩ := exists_model S rfl
  obtain ⟨ψ, hψ⟩ := exists_model S' h
  refine ⟨φ.symm.trans ψ, fun α => ?_, fun χ hχ => AlgEquiv.ext fun x => ?_⟩
  · rw [AlgEquiv.trans_apply, ← hφ, φ.symm_apply_apply, hψ]
  · have hs : Submodule.span k (Set.range S.M) ≤
        LinearMap.eqLocus χ.toLinearMap (φ.symm.trans ψ).toLinearMap :=
      Submodule.span_le.2 (by
        rintro _ ⟨α, rfl⟩
        change χ (S.M α) = ψ (φ.symm (S.M α))
        rw [hχ, ← hφ, φ.symm_apply_apply, hψ])
    obtain ⟨a, ha, b, hb, -, rfl⟩ := S.M_fractions x
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    exact congrArg₂ (fun s t => s⁻¹ * t) (hs ha) (hs hb)

/-- **Relabelled matrices** of two quantum seeds over one ring: some permutation of the indices
carries the matrices of the first seed to those of the second one exactly when, for some relabelling
of the first seed with the matrices of the second one, an isomorphism of the skew fields carries its
frame to that of the second one. -/
theorem exists_haveRelabelledMatrices_iff (S : Canon.QuantumSeed v F ex)
    (S' : Canon.QuantumSeed v F' ex) :
    (∃ σ : Equiv.Perm ι, S.HaveRelabelledMatrices σ S') ↔
      ∃ (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex) (φ : F ≃ₐ[k] F'),
        (relabelQuantumSeed σ hσ (seedEquiv S)).B = S'.B ∧
        (relabelQuantumSeed σ hσ (seedEquiv S)).Λ = S'.Λ ∧
        ∀ α, φ ((relabelQuantumSeed σ hσ (seedEquiv S)).M α) = S'.M α := by
  refine exists_congr fun σ => (haveRelabelledMatrices_iff_reindex σ S S').trans ⟨?_, ?_⟩
  · rintro ⟨h, hB, hΛ⟩
    obtain ⟨φ, hφ, -⟩ := existsUnique_algEquiv
      (relabelQuantumSeed σ (fun i => (h i).symm) (seedEquiv S)) (seedEquiv S') hΛ
    exact ⟨fun i => (h i).symm, φ, hB.symm, hΛ.symm, hφ⟩
  · rintro ⟨hσ, -, hB, hΛ, -⟩
    exact ⟨fun i => (hσ i).symm, hB.symm, hΛ.symm⟩

end Published3.Links.QuantumSeed
