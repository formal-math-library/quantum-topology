/-
Kan fibrations of Kan complexes as isofibrations.
-/
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn

/-!
# Kan fibrations of Kan complexes are isofibrations

A Kan fibration lifts every edge from every point over its source, and in a Kan complex every
edge is invertible.

## Main results

* `InfinityCat.isIsofibration_of_fibration`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat

/-- A Kan fibration of Kan complexes is an isofibration. -/
theorem isIsofibration_of_fibration {A B : SSet.{w}} [KanComplex A] [KanComplex B]
    (r : A ⟶ B) [Fibration r] : InfinityCat.IsIsofibration r := by
  refine ⟨inferInstance, inferInstance, ⟨?_⟩, fun a b f _ => ?_⟩
  · rintro _ _ _ ⟨i, -, -⟩
    infer_instance
  · have sq : CommSq ((Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{w}).Subcomplex).ι ≫ SSet.const a)
        (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{w}).Subcomplex).ι r
        (SSet.yonedaEquiv.symm f.edge) :=
      ⟨horn.hom_ext' fun j hj => by
        obtain rfl : j = 1 := by fin_cases j <;> simp_all
        rw [horn.ι_ι_assoc, Category.assoc, const_comp, comp_const, comp_const]
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, f.src_eq]⟩
    have hsrc : A.δ 1 (SSet.yonedaEquiv sq.lift) = a := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide), Category.assoc,
        sq.fac_left, comp_const, comp_const, yonedaEquiv_const]
    refine ⟨_, Edge.mk (SSet.yonedaEquiv sq.lift) hsrc rfl,
      SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := Edge.mk' (SSet.yonedaEquiv sq.lift)) rfl
        (SSet.nonempty_invStruct_of_kanComplex (Edge.mk (SSet.yonedaEquiv sq.lift) hsrc rfl)),
      ?_⟩
    change r.app _ (SSet.yonedaEquiv sq.lift) = f.edge
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

end InfinityCat
