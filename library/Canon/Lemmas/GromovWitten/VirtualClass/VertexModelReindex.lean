/-
The polar maps of a chart with new labels of the poles.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModel

/-!
# New labels of the poles in a chart

## Main results

* `GromovWitten.VertexModel.IsComplete.reindex`: the laws do not depend on the labels.
-/

open Function Set OnePoint StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n m r k k' : ℕ} {μ : Fin k → ℕ} {μ' : Fin k' → ℕ} {σ : Fin k' ≃ Fin k}

/-- Every polar map arises from new labels. -/
theorem PolarMap.exists_relabel_eq (hμ : ∀ i, μ (σ i) = μ' i) (P : PolarMap μ) :
    ∃ Q : PolarMap μ', Q.relabel hμ = P := by
  refine ⟨P.relabel (σ := σ.symm) fun i => by rw [← hμ, σ.apply_symm_apply], ?_⟩
  obtain ⟨⟨X, l, p, x, h1, h2, h3⟩, f, h4, h5, h6, h7⟩ := P
  have h : (x ∘ σ.symm.symm) ∘ σ.symm = x := funext fun i => by simp
  simp only [relabel]
  congr 1
  · simp only [h]
    rfl
  all_goals exact proof_irrel_heq _ _

/-- **The laws do not depend on the labels.** -/
theorem VertexModel.IsComplete.reindex {X : VertexModel g n m r μ} (hX : X.IsComplete)
    (hμ : ∀ i, μ (σ i) = μ' i) : (X.reindex σ hμ).IsComplete where
  exists_isMap x hx := by
    obtain ⟨P, t, h⟩ := hX.exists_isMap x hx
    obtain ⟨Q, rfl⟩ := PolarMap.exists_relabel_eq hμ P
    refine ⟨Q, t ∘ σ, ?_⟩
    change X.IsMap x _ fun i => t (σ (σ.symm i))
    simpa only [σ.apply_symm_apply] using h
  mem_zeros h := hX.mem_zeros h
  isStable h := (PolarMap.isStable_relabel_iff hμ).1 (hX.isStable h)
  isRootVector h i := by
    have := hX.isRootVector h (σ i)
    rwa [PolarMap.isRootVector_relabel_iff, σ.symm_apply_apply] at this
  exists_of_isStable {P t} hP ht := by
    refine hX.exists_of_isStable ((PolarMap.isStable_relabel_iff hμ).2 hP) fun i => ?_
    obtain ⟨i, rfl⟩ := σ.surjective i
    rw [PolarMap.isRootVector_relabel_iff, σ.symm_apply_apply]
    exact ht i
  eq_iff {_ P t _ _ u} h h' := (hX.eq_iff h h').trans <| exists_congr fun e =>
    and_congr (PolarMap.isIso_relabel_iff hμ) (σ.symm.surjective.forall (p := fun i =>
      StableMappingClass.Recon.curveDeriv e.toEquiv (P.curve.mark i) (t i) = u i)).symm
  branchPoints_eq h := hX.branchPoints_eq h

end GromovWitten
