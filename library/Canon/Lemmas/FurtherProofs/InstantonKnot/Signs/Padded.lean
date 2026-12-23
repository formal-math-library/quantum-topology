/-
Operators with different numbers of further unknowns and equations are compared.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Orientation
import Mathlib.Algebra.Module.LinearMap.Index
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Operators with the same corner

Invertible operators with finitely many further unknowns and equations which have the same corner
differ by limits of operators of finite rank when they are padded.

## Main results

* `FurtherProofs.InstantonKnot.padded_sub_mem`
-/

open Filter Module Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The index of the corner of an invertible operator. -/
theorem index_corner [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] {S : E × U →L[ℝ] F × W}
    (hS : S.IsInvertible) :
    (corner S).toLinearMap.index = finrank ℝ W - finrank ℝ U := by
  obtain ⟨e, rfl⟩ := hS
  let f : E →ₗ[ℝ] E × U := .inl ℝ E U
  let g : E × U →ₗ[ℝ] F := .fst ℝ F W ∘ₗ e.toLinearEquiv.toLinearMap
  have hf : Function.Injective f := LinearMap.inl_injective
  have hg : Function.Surjective g := Prod.fst_surjective.comp e.surjective
  let a : W ≃ₗ[ℝ] g.ker := .ofBijective
    ((e.symm.toLinearEquiv.toLinearMap ∘ₗ .inr ℝ F W).codRestrict g.ker fun w => by simp [g])
    ⟨fun w w' h => by simpa using congrArg (fun x : g.ker => (e x).2) h, fun x => ⟨(e x).2, by
      have h : (e x).1 = 0 := x.2
      ext1
      simp [← h]⟩⟩
  let b : ((E × U) ⧸ f.range) ≃ₗ[ℝ] U :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl ..)).trans
      (LinearMap.quotKerEquivOfSurjective (.snd ℝ E U) Prod.snd_surjective)
  have := b.symm.finiteDimensional
  have := a.finiteDimensional
  have h1 : FiniteDimensional ℝ f.ker := by
    rw [LinearMap.ker_eq_bot.2 hf]
    infer_instance
  have h2 : FiniteDimensional ℝ (F ⧸ g.range) := by
    rw [LinearMap.range_eq_top.2 hg]
    infer_instance
  have h3 : (corner (e : E × U →L[ℝ] F × W)).toLinearMap = g ∘ₗ f := rfl
  rw [h3, LinearMap.index_comp, LinearMap.index_of_surjective hg, LinearMap.index_of_injective hf,
    ← a.finrank_eq, b.finrank_eq]
  exact eq_sub_iff_add_eq.2 (neg_add_cancel_right _ _)

variable {p q p' q' : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
  {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)}

theorem isInvertible_padded (hS : S.IsInvertible) : (padded S).IsInvertible := by
  obtain ⟨e, rfl⟩ := hS
  exact ⟨((ContinuousLinearEquiv.refl ℝ E).prodCongr (Tail.cons p).symm).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ E (Fin p → ℝ) Tail).symm.trans
    ((e.prodCongr (.refl ℝ Tail)).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ F (Fin q → ℝ) Tail).trans
        ((ContinuousLinearEquiv.refl ℝ F).prodCongr (Tail.cons q))))), rfl⟩

theorem continuous_padded : Continuous (padded (E := E) (F := F) (p := p) (q := q)) := by
  unfold padded
  have h : Continuous fun S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ) => S.prodMap (.id ℝ Tail) :=
    continuous_id.prod_mapL ℝ continuous_const
  fun_prop

/-- Up to an operator of finite rank a padded operator is its corner and a shift. -/
theorem padded_sub_prodMap_mem (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) :
    padded S - (corner S).prodMap (Tail.shift p q) ∈ approximable (E × Tail) (F × Tail) := by
  let a : Tail →L[ℝ] (Fin p → ℝ) := .fst ℝ (Fin p → ℝ) Tail ∘L ((Tail.cons p).symm : Tail →L[ℝ] _)
  refine mem_approximable_prod ?_ ?_
  · convert comp_mem_approximable (.fst ℝ F (Fin q → ℝ) ∘L S ∘L .inr ℝ E (Fin p → ℝ))
      (mem_approximable_of_finiteDimensional (a ∘L .snd ℝ E Tail) (.inr inferInstance)) using 1
    refine ContinuousLinearMap.ext fun x => ?_
    change (S (x.1, a x.2)).1 - (S (x.1, 0)).1 = (S (0, a x.2)).1
    rw [← Prod.fst_sub, ← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
  · convert comp_mem_approximable ((Tail.cons q : _ →L[ℝ] Tail) ∘L .inl ℝ (Fin q → ℝ) Tail)
      (mem_approximable_of_finiteDimensional (.snd ℝ F (Fin q → ℝ) ∘L S ∘L
        (ContinuousLinearMap.id ℝ E).prodMap a) (.inr inferInstance)) using 1
    refine ContinuousLinearMap.ext fun x => ?_
    change Tail.cons q ((S (x.1, a x.2)).2, ((Tail.cons p).symm x.2).2) -
      Tail.cons q (0, ((Tail.cons p).symm x.2).2) = Tail.cons q ((S (x.1, a x.2)).2, 0)
    rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]

/-- Invertible operators with the same corner differ by a limit of operators of finite rank. -/
theorem padded_sub_mem (hS : S.IsInvertible) (hS' : S'.IsInvertible) (h : corner S = corner S') :
    padded S' - padded S ∈ approximable (E × Tail) (F × Tail) := by
  have h1 := index_corner hS
  rw [h, index_corner hS'] at h1
  simp only [finrank_fin_fun] at h1
  have h2 := add_mem (sub_mem (padded_sub_prodMap_mem S') (padded_sub_prodMap_mem S))
    (prodMap_mem_approximable (zero_mem (approximable E F))
      (Tail.shift_sub_mem (m := p') (n := q') (m' := p) (n' := q) (by omega)))
  convert h2 using 1
  rw [h]
  ext x <;> simp
  ring

/-- Relative signs of invertible operators with the same corner are locally constant. -/
theorem eventually_relSign_padded_eq [CompleteSpace E] (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (h : corner S = corner S') :
    ∀ᶠ x : (E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) × (E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ))
      in 𝓝 (S, S'), corner x.1 = corner x.2 →
        relSign (padded x.1) (padded x.2) = relSign (padded S) (padded S') := by
  have h1 : ContinuousAt (Prod.map padded padded) (S, S') :=
    (continuous_padded.prodMap continuous_padded).continuousAt
  filter_upwards [h1.eventually (eventually_relSign_eq (isInvertible_padded hS)
    (isInvertible_padded hS') (padded_sub_mem hS hS' h)), hS.eventually_nhds.prod_inl_nhds S',
      hS'.eventually_nhds.prod_inr_nhds S] with x hx h2 h3 h4
  exact hx (padded_sub_mem h2 h3 h4)

end FurtherProofs.InstantonKnot
