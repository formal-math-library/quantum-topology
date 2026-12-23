import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.UnderVertex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# The arrows out of a strongly initial vertex

A boundary in the arrows out of a vertex `a`, with a filler of its projection, is a boundary of
one dimension more that starts at `a`.  So if `a` is strongly initial the projection forgetting it
is a trivial fibration.

## Main results

* `InfinityCat.underVertex.rlp_monomorphisms_forget`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HomotopicalAlgebra

namespace InfinityCat.underVertex

variable {T : SSet.{u}} {a : T _⦋0⦌}

/-- The arrows out of a strongly initial vertex are trivially fibred over the simplicial set. -/
theorem rlp_monomorphisms_forget (ha : IsStronglyInitial a) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (forget a) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {top bot} sq => ?_⟩
  suffices ∃ w : (underVertex a) _⦋m⦌,
      (forget a).app _ w = SSet.yonedaEquiv bot ∧ ∂Δ[m].ι ≫ SSet.yonedaEquiv.symm w = top by
    obtain ⟨w, hw, hw'⟩ := this
    exact ⟨⟨⟨SSet.yonedaEquiv.symm w, hw', SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hw])⟩⟩⟩
  obtain _ | N := m
  · obtain ⟨σ, hσ⟩ := boundary.exists_desc₁ (X := T)
      ![bot, SSet.yonedaEquiv.symm a]
    have h0 : σ.app _ (boundaryVertex 0 0) = a := by
      have h := congrArg SSet.yonedaEquiv (hσ 1)
      rw [yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex] at h
      exact h.trans (Equiv.apply_symm_apply _ _)
    obtain ⟨τ, hτ⟩ := ha 0 σ h0
    have hδ : ∀ j : Fin 2, T.δ j (SSet.yonedaEquiv τ) =
        SSet.yonedaEquiv (![bot, SSet.yonedaEquiv.symm a] j) :=
      fun j => by rw [← stdSimplex.yonedaEquiv_δ_comp, ← hσ j, ← hτ, boundary.ι_ι_assoc]
    refine ⟨⟨SSet.yonedaEquiv τ, ?_⟩, ?_, boundary.hom_ext₀⟩
    · have : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
      change T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op _ = a
      rw [this]
      exact (hδ 1).trans (Equiv.apply_symm_apply _ _)
    · exact (forget_app_eq_δ _).trans (hδ 0)
  · let t : Fin (N + 2) → (underVertex a) _⦋N⦌ := fun j => SSet.yonedaEquiv (boundary.ι j ≫ top)
    have ht : ∀ j, (forget a).app _ (t j) = T.δ j (SSet.yonedaEquiv bot) := fun j => by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w,
        boundary.ι_ι_assoc]
    let f : Fin (N + 3) → ((Δ[N + 1] : SSet.{u}) ⟶ T) :=
      Fin.cases bot fun j => SSet.yonedaEquiv.symm (t j).1
    obtain ⟨σ, hσ⟩ := boundary.exists_desc f fun j k hjk => SSet.yonedaEquiv.injective (by
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
      induction k using Fin.cases with
      | zero => exact absurd hjk (Fin.not_lt_zero _)
      | succ k =>
        induction j using Fin.cases with
        | zero =>
          simp only [f, Fin.cases_zero, Fin.cases_succ, Equiv.apply_symm_apply, Fin.pred_succ,
            Fin.castPred_zero]
          rw [← forget_app_eq_δ, ht]
        | succ j =>
          simp only [f, Fin.cases_succ, Equiv.apply_symm_apply, Fin.pred_succ]
          rw [show j.succ.castPred (Fin.ne_last_of_lt hjk) =
            (j.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.1 hjk))).succ from rfl]
          have hjk' : j < k := Fin.succ_lt_succ_iff.1 hjk
          obtain _ | M := N
          · obtain rfl : j = 0 := Fin.ext (by simp; omega)
            obtain rfl : k = 1 := Fin.ext (by simp; omega)
            have e : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by decide
            change T.map (SimplexCategory.δ (1 : Fin 2)).op (t 0).1 =
              T.map (SimplexCategory.δ (1 : Fin 2)).op (t 1).1
            rw [e]
            exact (t 0).2.trans (t 1).2.symm
          obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjk')
          rw [← δ_val, ← δ_val]
          refine congrArg Subtype.val ?_
          change (underVertex a).δ k' (SSet.yonedaEquiv _) =
            (underVertex a).δ _ (SSet.yonedaEquiv _)
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
          refine congrArg SSet.yonedaEquiv ?_
          rw [← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ top) ((cancel_mono ∂Δ[M + 2].ι).1 ?_)
          rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
          have hle : j.castPred (Fin.ne_last_of_lt hjk') ≤ k' :=
            Fin.le_def.2 (by simpa [Fin.lt_def, Nat.lt_succ_iff] using hjk')
          simpa using (stdSimplex.δ_comp_δ hle).symm)
    have h0 : σ.app _ (boundaryVertex (N + 1) 0) = a := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hσ (0 : Fin (N + 2)).succ) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      rw [comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex,
        Fin.succ_succAbove_zero] at h
      refine h.trans (Eq.trans ?_ (t 0).2)
      simp only [f, Fin.cases_succ]
      rfl
    obtain ⟨τ, hτ⟩ := ha (N + 1) σ h0
    have hδ : ∀ j, T.δ j (SSet.yonedaEquiv τ) = SSet.yonedaEquiv (f j) := fun j => by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← hσ j, ← hτ, boundary.ι_ι_assoc]
    refine ⟨⟨SSet.yonedaEquiv τ, ?_⟩, ?_, boundary.hom_ext fun j => SSet.yonedaEquiv.injective ?_⟩
    · have : SimplexCategory.const ⦋0⦌ ⦋N + 2⦌ 0 =
          SimplexCategory.const ⦋0⦌ ⦋N + 1⦌ 0 ≫ SimplexCategory.δ (0 : Fin (N + 2)).succ := by
        rw [SimplexCategory.const_comp]
        rfl
      change T.map (SimplexCategory.const ⦋0⦌ ⦋N + 2⦌ 0).op _ = a
      rw [this, op_comp, T.map_comp_apply]
      exact (congrArg (T.map _) ((hδ _).trans (Equiv.apply_symm_apply _ _))).trans (t 0).2
    · exact (forget_app_eq_δ _).trans (hδ 0)
    · rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg ((underVertex a).δ j) (Equiv.apply_symm_apply _ _)).trans ?_
      refine Subtype.ext ((δ_val _ _).trans ?_)
      exact (hδ j.succ).trans (Equiv.apply_symm_apply _ _)

end InfinityCat.underVertex
