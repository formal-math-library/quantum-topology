/-
Fredholm operators which correspond to each other, with borders.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation

/-!
# Operators which correspond to each other

Let two Fredholm operators of the same index correspond to each other by an injective map and one
with dense range.  Then both are isomorphisms as soon as one of them is.  Operators at the ends of a
path of Fredholm operators have the same index, also with further unknowns and equations.

## Main results

* `FurtherProofs.InstantonKnot.isInvertible_iff_of_comp`: operators of the same index.
* `FloerAnalysis.Orientation.isInvertible_bordered_iff`: operators at the ends of a path, with
  further unknowns and equations.
-/

open Set
open ContinuousLinearMap (IsFredholm)

/-- Isomorphisms have the index zero. -/
private theorem ContinuousLinearMap.IsInvertible.index_eq_zero {W E : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] {S : W →L[ℝ] E}
    (hS : S.IsInvertible) : S.toLinearMap.index = 0 := by
  obtain ⟨e, rfl⟩ := hS
  exact e.toLinearEquiv.index_eq_zero

/-- Of two Fredholm operators of the same index which correspond to each other by an injective map
and one with dense range, both are isomorphisms if one of them is. -/
theorem FurtherProofs.InstantonKnot.isInvertible_iff_of_comp {W E : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W' E' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {S : W →L[ℝ] E}
    {S' : W' →L[ℝ] E'} (hS : IsFredholm S) (hS' : IsFredholm S')
    (hi : S.toLinearMap.index = S'.toLinearMap.index) {f : W →L[ℝ] W'} {g : E →L[ℝ] E'}
    (hf : Function.Injective f) (hg : DenseRange g) (h : ∀ x, S' (f x) = g (S x)) :
    S.IsInvertible ↔ S'.IsInvertible := by
  refine ⟨fun hS1 => ?_, fun hS1 => ?_⟩
  · have h1 : Function.Surjective S' := by
      have h2 : DenseRange S' := (hg.comp hS1.surjective.denseRange g.continuous).mono (by
        rintro _ ⟨x, rfl⟩
        exact ⟨f x, h x⟩)
      exact range_eq_univ.1 ((show IsClosed (range S') from
        S'.coe_range ▸ hS'.isClosed_range).closure_eq.symm.trans h2.closure_range)
    have := hS'.finite_ker
    rw [hS1.index_eq_zero, LinearMap.index_of_surjective (f := S'.toLinearMap) h1, eq_comm,
      Int.natCast_eq_zero, Submodule.finrank_eq_zero] at hi
    exact ⟨.ofBijective S' hi (LinearMap.range_eq_top.2 h1),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · have h1 : Function.Injective S := (injective_iff_map_eq_zero _).2 fun x hx =>
      (injective_iff_map_eq_zero _).1 hf x ((injective_iff_map_eq_zero _).1 hS1.injective _ (by
        rw [h, hx, map_zero]))
    have : FiniteDimensional ℝ (E ⧸ S.range) := hS.finite_coker
    rw [hS1.index_eq_zero, LinearMap.index_of_injective (f := S.toLinearMap) h1, neg_eq_zero,
      Int.natCast_eq_zero, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at hi
    exact ⟨.ofBijective S (LinearMap.ker_eq_bot.2 h1) hi,
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

namespace FloerAnalysis.Orientation

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {m n : ℕ}

/-- Operators with further unknowns and equations depend continuously on the operator, the unknowns
and the equations. -/
theorem _root_.Continuous.bordered {Z : Type*} [TopologicalSpace Z] {L : Z → W →L[ℝ] E}
    (hL : Continuous L) {e : Z → Fin m → E} (he : Continuous e) {ℓ : Z → Fin n → W →L[ℝ] ℝ}
    (hℓ : Continuous ℓ) (M : Matrix (Fin n) (Fin m) ℝ) :
    Continuous fun z => bordered (L z) (e z) (ℓ z) M := by
  have h1 (z : Z) : ContinuousLinearMap.pi (ℓ z) =
      ∑ i, (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i) ∘L ℓ z i := by
    ext w i
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : Continuous fun z => ContinuousLinearMap.pi (ℓ z) := by
    simp only [h1]
    fun_prop
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (.prodMk (by fun_prop) (by fun_prop))

variable [CompleteSpace W] [CompleteSpace E] {L : ℝ → W →L[ℝ] E} (hL : Continuous L)
  (h : ∀ r ∈ Icc (0 : ℝ) 1, IsFredholm (L r))
include hL h

/-- The index does not change along a path of Fredholm operators. -/
theorem index_bordered_eq (e e' : Fin m → E) (ℓ ℓ' : Fin n → W →L[ℝ] ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    (bordered (L 0) e ℓ M).toLinearMap.index = (bordered (L 1) e' ℓ' M).toLinearMap.index := by
  have h1 (r : Icc (0 : ℝ) 1) := isFredholm_bordered (h r r.2) (AffineMap.lineMap e e' (r : ℝ))
    (AffineMap.lineMap ℓ ℓ' (r : ℝ)) M
  have h2 := (isFredholm_index_eq_of_preconnected (.bordered (hL.comp continuous_subtype_val)
    (AffineMap.lineMap_continuous.comp continuous_subtype_val)
    (AffineMap.lineMap_continuous.comp continuous_subtype_val) M)
    (fun r => ⟨(h1 r).finite_ker, (h1 r).isClosed_range⟩) (h1 ⟨1, zero_le_one, le_rfl⟩)
    ⟨0, le_rfl, zero_le_one⟩).2
  simpa using h2

/-- Let the operators at the ends of a path of Fredholm operators correspond to each other, with
further unknowns and equations, by an injective map and one with dense range.  Then both are
isomorphisms if one of them is. -/
theorem isInvertible_bordered_iff {f : W →L[ℝ] W} {g : E →L[ℝ] E} (hf : Function.Injective f)
    (hg : DenseRange g) (hfg : ∀ x, L 1 (f x) = g (L 0 x)) {e e' : Fin m → E}
    (he : ∀ j, e' j = g (e j)) {ℓ ℓ' : Fin n → W →L[ℝ] ℝ} (hℓ : ∀ i x, ℓ' i (f x) = ℓ i x)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    (bordered (L 0) e ℓ M).IsInvertible ↔ (bordered (L 1) e' ℓ' M).IsInvertible := by
  refine FurtherProofs.InstantonKnot.isInvertible_iff_of_comp
    (isFredholm_bordered (h 0 ⟨le_rfl, zero_le_one⟩) e ℓ M)
    (isFredholm_bordered (h 1 ⟨zero_le_one, le_rfl⟩) e' ℓ' M) (index_bordered_eq hL h e e' ℓ ℓ' M)
    (f := f.prodMap (.id ℝ _)) (g := g.prodMap (.id ℝ _)) (hf.prodMap Function.injective_id)
    (hg.prodMap denseRange_id) fun x => ?_
  rw [bordered_apply, bordered_apply]
  simp [hfg, he, hℓ]

end FloerAnalysis.Orientation
