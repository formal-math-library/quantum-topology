import Canon.AlgebraicTopology.KTheory.Global.Connective.RankFiltration

/-!
# The rank of a product is the product of the ranks

Products in disjoint variables of two orthonormal families are orthonormal, so the product of
finite-dimensional subspaces of the symmetric algebras of `ℂⁿ` and `ℂᵖ` has as dimension the
product of their dimensions.  Hence the total dimension of configurations is exactly
multiplicative under the product of `ku`, it is unchanged by orthogonal matrices, and it is one
at a unit point with a finite label.
-/

open scoped OnePoint InnerProductSpace Matrix

noncomputable section

namespace FoundationalLemmas.GlobalKTheory

open _root_.GlobalKTheory

variable {n p k : ℕ}

/-- The product of two finite-dimensional subspaces in disjoint variables has the product of
their dimensions. -/
theorem finrank_subspaceProduct (h : n + p = k) (S : Submodule ℂ (Fock n))
    (T : Submodule ℂ (Fock p)) [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] :
    Module.finrank ℂ ↥(subspaceProduct h S T) = Module.finrank ℂ S * Module.finrank ℂ T := by
  classical
  refine le_antisymm (finrank_subspaceProduct_le h S T) ?_
  set b := stdOrthonormalBasis ℂ S with hb
  set c := stdOrthonormalBasis ℂ T with hc
  set z : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ T) → Fock k :=
    fun q => Fock.mulMap h (b q.1 : Fock n) (c q.2 : Fock p) with hz
  have horth : ∀ q q', ⟪z q, z q'⟫_ℂ = if q = q' then 1 else 0 := fun q q' => by
    rw [hz, Fock.inner_mulMap, ← Submodule.coe_inner, ← Submodule.coe_inner,
      orthonormal_iff_ite.1 b.orthonormal, orthonormal_iff_ite.1 c.orthonormal]
    by_cases h1 : q.1 = q'.1 <;> by_cases h2 : q.2 = q'.2 <;> simp [h1, h2, Prod.ext_iff]
  have hli : LinearIndependent ℂ z := (orthonormal_iff_ite.2 horth).linearIndependent
  have hle : Submodule.span ℂ (Set.range z) ≤ subspaceProduct h S T := Submodule.span_le.2 <| by
    rintro _ ⟨q, rfl⟩
    exact mulMap_mem_subspaceProduct h (b q.1).2 (c q.2).2
  have := finiteDimensional_subspaceProduct h (S := S) (T := T) inferInstance inferInstance
  have h4 := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h4

/-- The members of a product of two configurations span the product of their spans. -/
theorem iSup_space_levelMul (h : n + p = k) (E : Level n) (F : Level p) :
    (⨆ a, (levelMul h E F).space a) = subspaceProduct h (⨆ a, E.space a) (⨆ b, F.space b) := by
  refine le_antisymm (iSup_le fun b => mul_le_mul' (Submodule.map_mono (le_iSup E.space _))
    (Submodule.map_mono (le_iSup F.space _))) ?_
  simp only [subspaceProduct, Submodule.map_iSup, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun b => iSup_le fun a => ?_
  induction a using OnePoint.rec with
  | infty => simp [E.space_basepoint]
  | coe v =>
    induction b using OnePoint.rec with
    | infty => simp [F.space_basepoint]
    | coe w =>
      refine le_iSup_of_le
        ((Fin.append v w ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)) ?_
      rw [space_levelMul]
      have hl : (Fin.append v w ∘ Fin.cast h.symm) ∘ Fock.inlIdx h = v := funext fun i => by
        simp [Fock.inlIdx]
      have hr : (Fin.append v w ∘ Fin.cast h.symm) ∘ Fock.inrIdx h = w := funext fun i => by
        simp [Fock.inrIdx]
      rw [hl, hr]
      exact le_rfl

/-- The total dimension of a product is the product of the total dimensions: the dimension
function is multiplicative. -/
theorem totalDim_levelMul (h : n + p = k) (E : Level n) (F : Level p) :
    totalDim (levelMul h E F) = totalDim E * totalDim F := by
  have := E.finiteDimensional_iSup
  have := F.finiteDimensional_iSup
  show Module.finrank ℂ ↥(⨆ a, (levelMul h E F).space a) = _
  rw [iSup_space_levelMul, finrank_subspaceProduct]
  rfl

/-- An orthogonal matrix keeps the total dimension. -/
theorem totalDim_levelAct (A : Matrix.orthogonalGroup (Fin n) ℝ) (E : Level n) :
    totalDim (levelAct A E) = totalDim E := by
  refine le_antisymm (totalDim_levelAct_le A E) ?_
  have h := totalDim_levelAct_le A⁻¹ (levelAct A E)
  rwa [← levelAct_mul, inv_mul_cancel, levelAct_one] at h

/-- The unit point with a finite label has total dimension one. -/
theorem totalDim_unitPoint_coe (v : Fin n → ℝ) :
    totalDim (unitPoint n (v : OnePoint (Fin n → ℝ))) = 1 := by
  classical
  refine le_antisymm (totalDim_unitPoint_le _) ?_
  have := (unitPoint n (v : OnePoint (Fin n → ℝ))).finiteDimensional_iSup
  refine le_trans ?_ (Submodule.finrank_mono (le_iSup (unitPoint n _).space (v : OnePoint _)))
  rw [space_unitPoint, if_pos rfl]
  exact (finrank_span_singleton (fun h => one_ne_zero (α := MvPolynomial (Fin n) ℂ) h)).ge

/-- The product of two points lies in `ku[m]` exactly when the product of their ranks is at
most `m`. -/
theorem μ_mem_level_iff (m : ℕ) (h : n + p = k) (E : Level n) (F : Level p) :
    ku.obj.μ n p k h E F ∈ kuRankFiltration.level m k ↔ totalDim E * totalDim F ≤ m :=
  show totalDim (levelMul h E F) ≤ m ↔ _ by rw [totalDim_levelMul]

/-- Structure maps with a finite suspension coordinate keep the rank, so a suspended point lies
in `ku[m]` exactly when the point does. -/
theorem σ_mem_level_iff (m : ℕ) (h : n + p = k) (E : Level n) (v : Fin p → ℝ) :
    ku.obj.σ n p k h E (v : OnePoint (Fin p → ℝ)) ∈ kuRankFiltration.level m k ↔
      E ∈ kuRankFiltration.level m n :=
  show totalDim (levelMul h E (unitPoint p v)) ≤ m ↔ totalDim E ≤ m by
    rw [totalDim_levelMul, totalDim_unitPoint_coe, mul_one]

end FoundationalLemmas.GlobalKTheory
