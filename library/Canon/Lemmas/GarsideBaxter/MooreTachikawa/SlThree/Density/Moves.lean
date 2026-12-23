/-
Points of the trinion of SL₃ with a non-zero tensor or cotensor, moved to the cell.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Cell
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.DimensionCount
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsHolonomic
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Stability

/-!
# Charts at the points with a non-zero tensor or cotensor

An index shift, after the duality if need be, is an automorphism of the functions on the trinion
that keeps each moment among the linear forms of its leg and brings a chosen non-zero coordinate
of the tensor or cotensor to the corner.  So each such point has the coordinates of a cell, in
which every function is a polynomial, and fifteen elements give it over the moment of either
outer leg.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.Density.cellValues φ`: the coordinates of the cell and the
  inverse of the corner at a point.
* `GarsideBaxter.MooreTachikawa.SlThree.Density.KeepsMoments π`: each moment stays on its leg.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.Density.exists_move`: the automorphism.
* `GarsideBaxter.MooreTachikawa.SlThree.Density.exists_moved_params`: fifteen elements.
-/

noncomputable section

open AlgebraicIndependent MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree.Density

variable {L : Type} [Field L] [Algebra ℂ L]

/-- The values of the coordinates of the cell at a point, and the inverse of that of the corner. -/
def cellValues (φ : PantsFunctions →ₐ[ℂ] L) (o : Option CellVar) : L :=
  o.elim (φ (coord (cellVar .t)))⁻¹ fun i ↦ φ (coord (cellVar i))

/-- On the cell every function is a polynomial in the values of the coordinates of the cell. -/
theorem exists_aeval_cellValues_eq (a : PantsFunctions) :
    ∃ q : MvPolynomial (Option CellVar) ℂ, ∀ {K : Type} [Field K] [Algebra ℂ K]
      (φ : PantsFunctions →ₐ[ℂ] K), φ (coord (cellVar .t)) ≠ 0 →
        φ a = aeval (cellValues φ) q := by
  obtain ⟨G, N, h⟩ := exists_cellPolynomial pantsPoisson_coord a
  refine ⟨X none ^ N * rename some G, fun {K} _ _ φ hφ ↦ ?_⟩
  have h' : φ (coord (cellVar .t)) ^ N * φ a = φ (aeval (coord ∘ cellVar) G) := by
    rw [← map_pow, ← map_mul, h]
  have hG : φ (aeval (coord ∘ cellVar) G) = aeval (cellValues φ ∘ some) G :=
    (comp_aeval_apply (f := coord ∘ cellVar) φ G).trans rfl
  rw [map_mul, map_pow, aeval_X, aeval_rename, ← hG, ← h', ← mul_assoc, ← mul_pow,
    show cellValues φ none * φ (coord (cellVar .t)) = 1 from inv_mul_cancel₀ hφ, one_pow, one_mul]

/-- An automorphism keeps the moments: the entries of each moment stay among the linear forms of
its leg. -/
def KeepsMoments (π : PantsFunctions ≃ₐ[ℂ] PantsFunctions) : Prop :=
  ∀ l i j, ∃ (c : ℂ) (i' j' : Fin 3), π (coord (.moment l i j)) = c • coord (.moment l i' j')

/-- The index shift as an automorphism. -/
def shiftAlgEquiv (k : Fin 3 → Fin 3) : PantsFunctions ≃ₐ[ℂ] PantsFunctions :=
  let σ : (Fin 3 → Fin 3) → PantsFunctions →ₐ[ℂ] PantsFunctions := fun k ↦
    pantsSubst (rename (shiftVar k)) fun _ ↦ rename_shiftVar_mem_pantsIdeal k
  have h : ∀ k x, σ k (coord x) = coord (shiftVar k x) := fun k x ↦
    congrArg (Ideal.Quotient.mk pantsIdeal) (rename_X _ x)
  have hinv : ∀ k, (σ k).comp (σ (-k)) = AlgHom.id ℂ _ := fun k ↦
    AlgHom.ext_of_adjoin_eq_top adjoin_range_coord (by
      rintro _ ⟨x, rfl⟩
      cases x <;> simp [h, shiftVar])
  AlgEquiv.ofAlgHom (σ k) (σ (-k)) (hinv k) (by simpa using hinv (-k))

/-- The duality as an automorphism. -/
def dualAlgEquiv : PantsFunctions ≃ₐ[ℂ] PantsFunctions :=
  let σ : PantsFunctions →ₐ[ℂ] PantsFunctions :=
    pantsSubst dualHom fun _ ↦ dualHom_mem_pantsIdeal
  have h : ∀ x, σ (coord x) = -coord (dualVar x) := fun x ↦
    (congrArg (Ideal.Quotient.mk pantsIdeal) (dualHom_X x)).trans (map_neg _ _)
  have hinv : σ.comp σ = AlgHom.id ℂ _ :=
    AlgHom.ext_of_adjoin_eq_top adjoin_range_coord (by
      rintro _ ⟨x, rfl⟩
      cases x <;> simp [h, dualVar])
  AlgEquiv.ofAlgHom σ σ hinv hinv

/-- The shift of a coordinate. -/
theorem shiftAlgEquiv_coord (k : Fin 3 → Fin 3) (x : Var) :
    shiftAlgEquiv k (coord x) = coord (shiftVar k x) :=
  congrArg (Ideal.Quotient.mk pantsIdeal) (rename_X _ x)

/-- The dual of a coordinate. -/
theorem dualAlgEquiv_coord (x : Var) : dualAlgEquiv (coord x) = -coord (dualVar x) :=
  (congrArg (Ideal.Quotient.mk pantsIdeal) (dualHom_X x)).trans (map_neg _ _)

/-- A point with a non-zero tensor or cotensor is moved to the cell. -/
theorem exists_move (φ : PantsFunctions →ₐ[ℂ] L)
    (h : ∃ u, φ (coord (.tensor u)) ≠ 0 ∨ φ (coord (.cotensor u)) ≠ 0) :
    ∃ π : PantsFunctions ≃ₐ[ℂ] PantsFunctions,
      KeepsMoments π ∧ φ (π (coord (cellVar .t))) ≠ 0 := by
  obtain ⟨u, hu | hu⟩ := h
  · refine ⟨shiftAlgEquiv u, fun l i j ↦ ⟨1, i + u l, j + u l, ?_⟩, ?_⟩
    · rw [shiftAlgEquiv_coord, one_smul]
      rfl
    · simpa [shiftAlgEquiv_coord, cellVar, shiftVar] using hu
  · refine ⟨(shiftAlgEquiv u).trans dualAlgEquiv,
      fun l i j ↦ ⟨-1, j + u l, i + u l, ?_⟩, ?_⟩
    · rw [AlgEquiv.trans_apply, shiftAlgEquiv_coord, shiftVar, dualAlgEquiv_coord, neg_one_smul]
      rfl
    · simpa [shiftAlgEquiv_coord, dualAlgEquiv_coord, cellVar, shiftVar, dualVar] using hu

/-- The value of a coordinate is a coordinate of the triple of values. -/
theorem mem_coordSet_ofCoord (φ : PantsFunctions →ₐ[ℂ] L) (v : Var) :
    φ (coord v) ∈ (Triple.ofCoord (φ ∘ coord)).coordSet := by
  cases v with
  | moment l i j => exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, (i, j), rfl⟩))
  | tensor u =>
    exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨u 0, (u 1, u 2),
      congrArg (fun w ↦ φ (coord (.tensor w))) (vecCons_three_eta u)⟩))
  | cotensor u =>
    exact Or.inr (Set.mem_iUnion.2 ⟨u 0, (u 1, u 2),
      congrArg (fun w ↦ φ (coord (.cotensor w))) (vecCons_three_eta u)⟩)

/-- Every value lies in a subfield containing those of the coordinates. -/
theorem apply_mem_of_coord {K : IntermediateField ℂ L} {φ : PantsFunctions →ₐ[ℂ] L}
    (h : ∀ v, φ (coord v) ∈ K) (a : PantsFunctions) : φ a ∈ K := by
  have : Algebra.adjoin ℂ (Set.range coord) ≤ K.toSubalgebra.comap φ :=
    Algebra.adjoin_le (Set.range_subset_iff.2 h)
  exact this (adjoin_range_coord.ge Algebra.mem_top)

/-- On the cell fifteen elements give every value over the moment of an outer leg. -/
theorem exists_cell_params (φ : PantsFunctions →ₐ[ℂ] L) (ht : φ (coord (cellVar .t)) ≠ 0)
    {l : Fin 3} (hl : l = 0 ∨ l = 2) :
    ∃ s : Set L, s.encard ≤ 15 ∧ ∀ v, φ (coord v) ∈ algebraicSpan ℂ
      (Set.range (fun p : Fin 3 × Fin 3 ↦ φ (coord (.moment l p.1 p.2))) ∪ s) := by
  obtain ⟨h, h', h''⟩ := relations_ofCoord φ
  set x := Triple.ofCoord (φ ∘ coord)
  have htx : x.tensor 0 0 0 ≠ 0 := by
    have e : cellVar .t = .tensor ![0, 0, 0] := congrArg Var.tensor (vecCons_three_eta 0).symm
    rwa [e] at ht
  rcases hl with rfl | rfl
  · have h3 : x.rotLast.rotLast.rotLast = x :=
      Triple.ext (funext fun r ↦ by fin_cases r <;> rfl) rfl rfl
    obtain ⟨s, hs, hsub⟩ := Triple.exists_cellFibre_params h' h'' (by rwa [h3]) htx
    exact ⟨s, hs, fun v ↦ hsub (x.coordSet_subset_rotLast (mem_coordSet_ofCoord φ v))⟩
  · obtain ⟨s, hs, hsub⟩ := Triple.exists_cellFibre_params h h' h'' htx
    exact ⟨s, hs, fun v ↦ hsub (mem_coordSet_ofCoord φ v)⟩

/-- A moved point also takes fifteen elements over the moment of an outer leg. -/
theorem exists_moved_params (φ : PantsFunctions →ₐ[ℂ] L)
    {π : PantsFunctions ≃ₐ[ℂ] PantsFunctions} (hπ : KeepsMoments π)
    (ht : φ (π (coord (cellVar .t))) ≠ 0) {l : Fin 3} (hl : l = 0 ∨ l = 2) :
    ∃ s : Set L, s.encard ≤ 15 ∧ ∀ v, φ (coord v) ∈ algebraicSpan ℂ
      (Set.range (fun p : Fin 3 × Fin 3 ↦ φ (coord (.moment l p.1 p.2))) ∪ s) := by
  obtain ⟨s, hs, hsub⟩ := exists_cell_params (φ.comp π.toAlgHom) ht hl
  refine ⟨s, hs, fun v ↦ ?_⟩
  have hD : Set.range (fun p : Fin 3 × Fin 3 ↦ φ (π (coord (.moment l p.1 p.2)))) ∪ s ⊆
      algebraicSpan ℂ
        (Set.range (fun p : Fin 3 × Fin 3 ↦ φ (coord (.moment l p.1 p.2))) ∪ s) := by
    refine Set.union_subset ?_ (Set.subset_union_right.trans (subset_algebraicSpan _))
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨c, i', j', h⟩ := hπ l i j
    simp only [h, map_smul, Algebra.smul_def]
    exact mul_mem (IntermediateField.algebraMap_mem _ c)
      (subset_algebraicSpan _ (Or.inl ⟨(i', j'), rfl⟩))
  have := apply_mem_of_coord (φ := φ.comp π.toAlgHom)
    (fun w ↦ algebraicSpan_le hD (hsub w)) (π.symm (coord v))
  simpa using this

end GarsideBaxter.MooreTachikawa.SlThree.Density
