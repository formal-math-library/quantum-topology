/-
The entries of a cycle step of thickness one.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepSides
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeCriterion
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamCongr

/-!
# Entries and degrees of cycle steps

An entry of the colour matrix of a step of thickness one depends on the decoration only by its
value at the pigment of the membrane, and is not zero only at a change by that pigment.  The step
back has the bichrome surfaces of the step, hence its degree.

* `GlFoam.isPigmentStep_rev_iff`: changes read backwards.
* `GlFoam.IsCycleStep.hasWeightDegree_symm`: the degree of the step back.
* `GlFoam.IsCycleStep.exists_colourMatrix_eq`: the entries of a step of thickness one.
* `GlFoam.SlabFoam.colourBlock_stack`: the block of a composite.
-/

namespace GlFoam

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {m : ℕ} {left : Bool}
  {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {S : Finset (Fin N)}

/-- A change by the pigments of a membrane read backwards. -/
theorem isPigmentStep_rev_iff :
    IsPigmentStep γ' γ S (P ∘ Fin.rev) ↔ IsPigmentStep γ γ' S P :=
  ⟨fun h => by simpa [Function.comp_def, Fin.rev_rev] using h.rev, IsPigmentStep.rev⟩

namespace SlabFoam

/-- The block of a composite through a web all colourings of which can be filled. -/
theorem colourBlock_stack {Γ'' : PlaneWeb} (W : SlabFoam Γ Γ') (W' : SlabFoam Γ' Γ'')
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ) :
    colourBlock (colourMatrix N (W.stack W')) =
      colourBlock (colourMatrix N W) * colourBlock (colourMatrix N W') := by
  rw [colourMatrix_stack W W' hΓ']
  exact colourBlock_mul (fun _ _ _ h => colourMatrix_eq_zero W fun hh => h hh.2) _

end SlabFoam

/-- **The degree of the step back** is that of the step. -/
theorem IsCycleStep.hasWeightDegree_symm (h : IsCycleStep Γ Γ' m P left)
    {D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ} {e : ℕ} (hD : D.1.IsHomogeneous e) {d : ℤ}
    (hd : 2 * d = 4 * (e : ℤ) - 2 * ((m : ℤ) * ((N : ℤ) - m)) +
      ∑ k, legWeight N m (Γ.netFlow (P (k - 1)) (P k)) (Γ.netFlow (P k) (P (k + 1)))) :
    SlabFoam.HasWeightDegree N (h.symm.slab D) d := fun c' => by
  refine ⟨e, ?_, ?_⟩
  · erw [h.symm.numerator_slab D c']
    exact hD.rename_isHomogeneous
  · obtain ⟨c, ec, et, -⟩ := h.exists_colouring D ((h.symm.slab D).isColouring_topPigments c')
      ((h.symm.slab D).isColouring_bottomPigments c') (h.symm.card_membrane c')
      (isPigmentStep_rev_iff.1 (h.symm.isPigmentStep D c'))
    have := h.two_mul_sum_eulerChar D c
    rw [Finset.sum_congr rfl fun p _ => h.eulerChar_bichrome_symm D D et.symm ec.symm p.1 p.2]
    linarith

namespace IsCycleStep

variable (h : IsCycleStep Γ Γ' 1 P left) (D : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)

/-- An entry of a step of thickness one that is not zero joins colourings that differ by one
pigment. -/
theorem exists_pigment_of_ne_zero
    (hne : SlabFoam.colourMatrix N (h.slab D) γ γ' ≠ 0) :
    ∃ a, IsPigmentStep γ γ' {a} P := by
  classical
  obtain ⟨c, hc, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hc).2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h.card_membrane c)
  exact ⟨a, ha ▸ h.isPigmentStep D c⟩

/-- **The entries of a step of thickness one.** -/
theorem exists_colourMatrix_eq (hγ : Γ.IsColouring γ) (hγ' : Γ'.IsColouring γ')
    (hf : FoamBetween.IsFillable γ) (hf' : FoamBetween.IsFillable γ') {a : Fin N}
    (hs : IsPigmentStep γ γ' {a} P) :
    ∃ c : Colouring N h.foam, (h.slab 1).bottomPigments c = γ ∧ (h.slab 1).topPigments c = γ' ∧
      c.1 h.membraneFacet = {a} ∧
      ∀ D, SlabFoam.colourMatrix N (h.slab D) γ γ' =
        algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.rename (fun _ => a) D.1) *
          SlabFoam.transferWeight (h.slab 1) c := by
  obtain ⟨c, hb, ht, hS⟩ := h.exists_colouring 1 hγ hγ' (Finset.card_singleton a) hs
  refine ⟨c, hb, ht, hS, fun D => ?_⟩
  have e := h.colourMatrix_eq D c
  have hemb : ⇑((c.1 h.membraneFacet).orderEmbOfFin (h.card_membrane c)) = fun _ => a := by
    funext x
    have := Finset.orderEmbOfFin_mem (c.1 h.membraneFacet) (h.card_membrane c) x
    simpa only [hS, Finset.mem_singleton] using this
  rw [hemb, SlabFoam.transferWeight_congr_toFoam (W := h.slab D) (W' := h.slab 1) rfl
    (y' := c) (fun t t' ht => congrArg c.pigments (Fin.ext ht)) rfl rfl
    (hb.symm ▸ hf : FoamBetween.IsFillable ((h.slab D).bottomPigments c))
    (ht.symm ▸ hf' : FoamBetween.IsFillable ((h.slab D).topPigments c))] at e
  rw [← hb, ← ht]
  exact e

end IsCycleStep

end GlFoam
