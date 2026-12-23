import Canon.Lemmas.Links.CompactQuantumGroup.GeneratedByPowers
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.LinkedPair

/-!
# Generation by the powers of the fundamental corepresentation

That the tensor powers of the fundamental corepresentation generate all corepresentations of a
compact matrix quantum group is said in two ways. In `Published.IsTensorGeneratedBy` every unitary
corepresentation is a subquotient of a direct sum of the powers. In `FreeOrth.IsGeneratedByPowers`
the ranges of the intertwiners from the powers to the corepresentation span, the powers being
matrices with words for indices. The two properties are equivalent.

## Main results

* `Published.Links.GeneratedByPowers.mat_submatrix_powEquiv`: the matrices of the powers agree.
* `Published.Links.GeneratedByPowers.isGeneratedByPowers_iff`: the two properties are equivalent.
-/

noncomputable section

universe u

namespace Published.Links.GeneratedByPowers

open CategoryTheory MonoidalCategory Matrix UnitaryCorep TensorCat.DaggerCategory BraidRep

variable {n : ℕ} (G : CompactMatrixQuantumGroup.{u} n)

/-- The words of length `k` in the basis vectors number the basis vectors of the `k`-th tensor power
of the fundamental corepresentation. -/
def powEquiv : ∀ k : ℕ, (Fin k → Fin n) ≃ Fin (tensorPow (fundamental G) k).dim
  | 0 => Equiv.ofUnique (Fin 0 → Fin n) (Fin 1)
  | k + 1 => (Fin.consEquiv fun _ => Fin n).symm.trans
      (((Equiv.refl (Fin n)).prodCongr (powEquiv k)).trans finProdFinEquiv)

/-- The matrix of the `k`-th tensor power of the fundamental corepresentation is
`FreeOrth.wordPow G.fund k`. -/
theorem mat_submatrix_powEquiv (k : ℕ) :
    (tensorPow (fundamental G) k).mat.submatrix (powEquiv G k) (powEquiv G k) =
      FreeOrth.wordPow G.fund k := by
  induction k with
  | zero =>
    rw [FreeOrth.wordPow_zero]
    exact Matrix.submatrix_one_equiv (Equiv.ofUnique (Fin 0 → Fin n) (Fin 1))
  | succ k ih =>
    ext I J
    rw [FreeOrth.wordPow_apply, List.ofFn_succ, List.prod_cons]
    exact (finKron_apply _ _ _ _ _ _).trans (congrArg (G.fund (I 0) (J 0) * ·)
      (congrFun (congrFun ih fun i => I i.succ) fun i => J i.succ))

variable {G}

/-- An intertwiner to a tensor power of the fundamental corepresentation, with words for the rows
of its matrix. -/
theorem submatrix_powEquiv_mem {V : UnitaryCorep G} {k : ℕ}
    (f : V ⟶ tensorPow (fundamental G) k) : (Hom.matrix f).submatrix (powEquiv G k) id ∈
      FreeOrth.intertwiners V.mat (FreeOrth.wordPow G.fund k) := by
  rw [← mat_submatrix_powEquiv]
  exact FreeOrth.submatrix_mem_intertwiners (Equiv.refl _) (powEquiv G k) f.2

/-- Every intertwiner to the matrix `FreeOrth.wordPow G.fund k` is one to a tensor power. -/
theorem exists_hom_of_mem {V : UnitaryCorep G} {k : ℕ} {S : Matrix (Fin k → Fin n) (Fin V.dim) ℂ}
    (hS : S ∈ FreeOrth.intertwiners V.mat (FreeOrth.wordPow G.fund k)) :
    ∃ f : V ⟶ tensorPow (fundamental G) k, (Hom.matrix f).submatrix (powEquiv G k) id = S := by
  have h := FreeOrth.submatrix_mem_intertwiners (Equiv.refl _) (powEquiv G k).symm hS
  rw [← mat_submatrix_powEquiv, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h
  exact ⟨⟨_, h⟩, by ext; simp [Hom.matrix]⟩

/-- **Generation by the powers.** The intertwiners from the tensor powers of the fundamental
corepresentation span every unitary corepresentation, as `FreeOrth.IsGeneratedByPowers` asks,
exactly when the fundamental corepresentation generates the tensor category of all unitary
corepresentations. -/
theorem isGeneratedByPowers_iff :
    FreeOrth.IsGeneratedByPowers G ↔ IsTensorGeneratedBy fun _ : Unit => fundamental G := by
  have hw (k : ℕ) := FreeOrth.wordPow_mem_unitary G.fund G.fund_mem_unitary k
  constructor
  · intro h
    refine CompactQuantumGroup.isTensorGeneratedBy_fundamental_iff.2 fun V hV => ?_
    obtain ⟨m, f, T, hT, hsum⟩ := h V
    obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
      by_contra! h0
      have : Nonempty (Fin V.dim) := ⟨⟨0, Nat.pos_of_ne_zero hV.1⟩⟩
      simp [h0] at hsum
    obtain ⟨g, hg⟩ := exists_hom_of_mem
      (FreeOrth.conjTranspose_mem_intertwiners (hw (f a)) V.mat_mem_unitary (hT a))
    refine ⟨f a, g, ?_⟩
    rintro rfl
    exact ha (conjTranspose_eq_zero.1 hg.symm)
  · intro h V
    obtain ⟨N, W, ⟨e⟩, hW⟩ :=
      CompactQuantumGroup.exists_iso_directSum_of_isTensorGeneratedBy h V
    have hWgen (i : Fin N) :
        FreeOrth.IsGenerated (fun k => FreeOrth.wordPow G.fund k) (W i).mat := by
      obtain ⟨k, f, hf⟩ := hW i
      refine (FreeOrth.IsGenerated.member _ k).of_isometry (hw k) (W i).mat_mem_unitary
        (submatrix_powEquiv_mem f) ?_
      rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
      exact congrArg Hom.matrix hf
    have hgen : FreeOrth.IsGenerated (fun k => FreeOrth.wordPow G.fund k)
        (blockDiagonal' fun i => (W i).mat) :=
      .of_cover hWgen FreeOrth.blockIncl (FreeOrth.blockIncl_mem_intertwiners _)
        FreeOrth.sum_blockIncl
    let σ : (Σ i, Fin (W i).dim) ≃ Fin (directSum W).dim := finSigmaFinEquiv
    have hσ : (directSum W).mat.submatrix σ σ = blockDiagonal' fun i => (W i).mat := by
      ext x y
      exact CompactQuantumGroup.directSum_mat_apply W x y
    have hu : (blockDiagonal' fun i => (W i).mat) ∈ unitary _ :=
      FreeOrth.blockDiagonal'_mem_unitary fun i => (W i).mat_mem_unitary
    have hT := FreeOrth.submatrix_mem_intertwiners (Equiv.refl _) σ e.hom.2
    rw [hσ] at hT
    obtain ⟨U, hU, hUU, -⟩ := FreeOrth.exists_unitary_intertwiner V.mat_mem_unitary hu hT
      (S := (Hom.matrix e.inv).submatrix id σ)
      (FreeOrth.submatrix_mul_submatrix_eq_one (Equiv.refl _) σ (congrArg Hom.matrix e.hom_inv_id))
      (FreeOrth.submatrix_mul_submatrix_eq_one σ (Equiv.refl _) (congrArg Hom.matrix e.inv_hom_id))
    exact hgen.of_isometry hu V.mat_mem_unitary hU hUU

end Published.Links.GeneratedByPowers

end
