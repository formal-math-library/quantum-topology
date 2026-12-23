/-
Precomposition with a symmetric monoidal functor restricts symmetric monoidal functors.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.InfinityCat.CoCartesianSections

/-!
# Restriction of symmetric monoidal functors along a symmetric monoidal functor

## Main results

* `InfinityCat.range_pre_le_funTensor`: precomposition with a symmetric monoidal functor takes
  symmetric monoidal functors, and all their simplices, to symmetric monoidal functors.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory

noncomputable section

namespace InfinityCat

universe u

variable {C D V : SSet.{u}} {p : C ⟶ NFin.{u}} {p' : D ⟶ NFin.{u}}

/-- **Precomposition with a symmetric monoidal functor takes symmetric monoidal functors to
symmetric monoidal functors.** -/
theorem range_pre_le_funTensor {f : C ⟶ D} (hf : IsSymMonFunctor p p' f) (q : V ⟶ NFin.{u}) :
    Subcomplex.range ((FunTensor p' q).ι ≫ (MonoidalClosed.pre f).app V) ≤ FunTensor p q := by
  rintro d _ ⟨z, rfl⟩
  obtain ⟨hz, hv⟩ := z.2
  refine ⟨?_, fun v => ?_⟩
  · obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨θ, ?_⟩
    have hn := ConcreteCategory.congr_hom (congr_app ((MonoidalClosed.pre f).naturality q) d) z.1
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hn
    have hpt : ((MonoidalClosed.pre f).app NFin.{u}).app (op ⦋0⦌) (homVertexEquiv D NFin.{u} p') =
        homVertexEquiv C NFin.{u} p := by
      rw [← hf.1]
      rfl
    refine Eq.trans ?_ hn
    rw [← hθ, ← hpt]
    exact (NatTrans.naturality_apply ((MonoidalClosed.pre f).app NFin.{u}) θ.op _).symm
  · have hv' := hv v
    rw [Set.mem_ofPred_eq] at hv'
    have hn := (NatTrans.naturality_apply ((MonoidalClosed.pre f).app V) v.op z.1).symm
    show IsSymMonFunctor p q ((homVertexEquiv C V).symm _)
    refine (congrArg (fun x => IsSymMonFunctor p q ((homVertexEquiv C V).symm x)) hn).mpr ?_
    rw [homVertexEquiv_symm_pre_app]
    exact ⟨(Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hv'.1).trans hf.1),
      fun e he => hv'.2 _ (hf.2 e he)⟩

end InfinityCat
