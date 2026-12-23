/-
The weights of the entries of the matrices of a quiver.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.StandardGrading
import Canon.Lemmas.QuantumGroup.FullForm.WeightSpace

/-!
# The weights of a standard action

* `FurtherNotions.QuantumQuiver.Weights.entryWeight_eq`: the weight of an entry in coordinates.
* `FurtherNotions.QuantumQuiver.Weights.iSup_weightSpace`: an algebra that the entries generate is the
  sum of its weight spaces.
* `FurtherNotions.QuantumQuiver.Weights.weightPiece_le`: the weights of products for a natural action.
-/

namespace FurtherNotions.QuantumQuiver.Weights

open QuantumGroup SourceTargetQuiver ReductiveDatum

variable {Q : SourceTargetQuiver} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

/-- The weight of an entry at a vertex. -/
theorem entryWeight_eq (v : Q.I₀) (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) : (fun k : Fin (d v) =>
      ((if Q.doubledSource x = v ∧ k.val = i.val then 1 else 0) -
        if Q.doubledTarget x = v ∧ k.val = j.val then 1 else 0 : ℤ)) =
      entryWeight v ⟨x, i, j⟩ := by
  have key : ∀ (r : Q.I₀) (i : Fin (d r)) (k : Fin (d v)),
      (if r = v ∧ k.val = i.val then 1 else 0 : ℤ) = vectorWeight v r i k := by
    intro r i k
    rw [vectorWeight]
    split_ifs with h h' h' <;> simp_all [Pi.single_apply, Fin.ext_iff]
  funext k
  rw [entryWeight, Pi.sub_apply, key, key]

section Standard

variable {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A] {G : Q.MatrixFamily d A}
  {ρ : QuantumGlModuleAlgebra q d A}

omit [DecidableEq Q.I₀] in
/-- The weights add up in products. -/
theorem gradedMonoid_weightSpace (ρ : QuantumGlModuleAlgebra q d A) (v : Q.I₀) :
    SetLike.GradedMonoid (LusztigUq.weightSpace (gl (d v)) q (ρ.fullAtVertex v).act) where
  one_mem := LusztigUq.one_mem_weightSpace _
  mul_mem _ _ _ _ := LusztigUq.mul_mem_weightSpace

variable (hρ : IsStandardAction G ρ)

include hρ

/-- The entries are weight vectors of a standard action. -/
theorem entry_mem_weightSpace (v : Q.I₀) (e : Q.Entry d) :
    entry G e ∈ LusztigUq.weightSpace (gl (d v)) q (ρ.fullAtVertex v).act (entryWeight v e) := by
  have h (μ) : vertexWeight v (Q.doubledSource e.1) μ e.2.1 -
      vertexWeight v (Q.doubledTarget e.1) μ e.2.2 = μ (entryWeight v e) := by
    rw [vertexWeight_eq, vertexWeight_eq, ← map_sub]
    rfl
  refine LusztigUq.mem_weightSpace.2 fun μ => ⟨?_, fun n => ?_⟩
  · rw [← h, ← LusztigUq.ofRestricted_K]
    exact hρ.act_K v e.1 e.2.1 e.2.2 μ
  · rw [← h]
    exact hρ.act_binom v e.1 e.2.1 e.2.2 μ n

/-- An algebra that the entries generate is the sum of its weight spaces. -/
theorem iSup_weightSpace (hG : Algebra.adjoin ℂ (Set.range (entry G)) = ⊤) (v : Q.I₀) :
    ⨆ y, LusztigUq.weightSpace (gl (d v)) q (ρ.fullAtVertex v).act y = ⊤ := by
  have := gradedMonoid_weightSpace ρ v
  rw [Submodule.iSup_eq_toSubmodule_range, Algebra.toSubmodule_eq_top, ← top_le_iff, ← hG,
    Algebra.adjoin_le_iff]
  rintro _ ⟨e, rfl⟩
  exact ⟨DirectSum.of _ _ ⟨_, entry_mem_weightSpace hρ v e⟩, DirectSum.coeAlgHom_of ..⟩

end Standard

/-- A product of entries is a weight vector of a natural action. -/
theorem weightPiece_le {Z : Type*} [Ring Z] [Algebra ℂ Z] {G : Q.MatrixFamily d Z}
    {σ : GlModuleAlgebra d Z} (hσ : IsNaturalAction G σ) (v : Q.I₀) (y : Fin (d v) → ℤ) :
    weightPiece (entry G) (entryWeight v) y ≤
      envelopingAlgebra.weightSpace (gl (d v)) ℂ (σ.atVertex v).act y := fun z hz => by
  refine weightPiece_induction (p := fun y z => z ∈ envelopingAlgebra.weightSpace (gl (d v)) ℂ
    (σ.atVertex v).act y) (fun _ => Submodule.zero_mem _) (fun _ _ _ => Submodule.add_mem _)
    (fun _ c _ => Submodule.smul_mem _ c) (envelopingAlgebra.mem_weightSpace.2 fun μ => ?_)
    (fun e y z _ hz => envelopingAlgebra.mem_weightSpace.2 fun μ => ?_) hz
  · rw [(σ.atVertex v).act_one, envelopingAlgebra.counit_ι, map_zero, Int.cast_zero, zero_smul]
  · have he : (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d v)) ℂ μ))
        (entry G e) = (μ (entryWeight v e) : ℂ) • entry G e := by
      refine (hσ.act_h v e.1 e.2.1 e.2.2 μ).trans ?_
      rw [vertexWeight_eq, vertexWeight_eq, ← map_sub]
      rfl
    rw [(σ.atVertex v).act_mul, envelopingAlgebra.comul_ι]
    simp [TensorProduct.add_tmul, envelopingAlgebra.mem_weightSpace.1 hz μ, he, add_smul]

end FurtherNotions.QuantumQuiver.Weights
