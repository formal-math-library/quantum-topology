/-
Edges between symmetric monoidal functors.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Edges between symmetric monoidal functors

The edges of the `∞`-category of symmetric monoidal functors are the natural transformations over
pointed finite sets, invertible or not.

## Main results

* `FurtherNotions.nonempty_edge_funTensor_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherNotions

/-- The ends of the edge that a map out of the interval is. -/
theorem δ_yonedaEquiv_interval {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    X.δ 1 (SSet.yonedaEquiv f) = f.app _ (stdSimplex.obj₀Equiv.symm 0) ∧
      X.δ 0 (SSet.yonedaEquiv f) = f.app _ (stdSimplex.obj₀Equiv.symm 1) := by
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  rw [Equiv.apply_symm_apply]
  constructor <;>
    exact congrArg (fun a : ⦋0⦌ ⟶ ⦋1⦌ => X.map a.op e) (by ext i; fin_cases i; rfl)

variable {C D : SSet.{u}} {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}}

/-- An edge between two symmetric monoidal functors is a natural transformation over pointed
finite sets. -/
theorem nonempty_edge_funTensor_iff {x y : (FunTensor p q : SSet.{u}) _⦋0⦌} :
    Nonempty (Edge x y) ↔ ∃ H : C ⊗ Δ[1] ⟶ D, H ≫ q = fst C Δ[1] ≫ p ∧
      ι₀ ≫ H = (homVertexEquiv C D).symm x.1 ∧ ι₁ ≫ H = (homVertexEquiv C D).symm y.1 := by
  have hend (g : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D) (i : Fin 2) : (homVertexEquiv C D).symm
      (g.app _ (stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ MonoidalClosed.uncurry g :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _
  have hp : SSet.const (homVertexEquiv C NFin.{u} p) =
    MonoidalClosed.curry (fst C Δ[1] ≫ p) := rfl
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := SSet.yonedaEquiv.surjective e.edge
    have hq : (f ≫ (FunTensor p q).ι) ≫ (ihom C).map q =
        SSet.const (homVertexEquiv C NFin.{u} p) := by
      ext d z
      obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (f.app d z).2.1
      refine hθ.symm.trans ?_
      exact congrArg (fun ψ : d.unop ⟶ ⦋0⦌ => ((ihom C).obj NFin.{u}).map ψ.op _)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Subsingleton.elim (α := Fin 1) _ _)))
    refine ⟨MonoidalClosed.uncurry (f ≫ (FunTensor p q).ι), ?_, ?_, ?_⟩
    · rw [← MonoidalClosed.uncurry_natural_right, hq, hp, MonoidalClosed.uncurry_curry]
    · rw [← e.src_eq, ← hf, (δ_yonedaEquiv_interval f).1]
      exact (hend (f ≫ (FunTensor p q).ι) 0).symm
    · rw [← e.tgt_eq, ← hf, (δ_yonedaEquiv_interval f).2]
      exact (hend (f ≫ (FunTensor p q).ι) 1).symm
  · rintro ⟨H, hq, h₀, h₁⟩
    have hx : (MonoidalClosed.curry H).app _ (stdSimplex.obj₀Equiv.symm 0) = x.1 := by
      apply (homVertexEquiv C D).symm.injective
      rw [hend, MonoidalClosed.uncurry_curry, ← h₀]
      rfl
    have hy : (MonoidalClosed.curry H).app _ (stdSimplex.obj₀Equiv.symm 1) = y.1 := by
      apply (homVertexEquiv C D).symm.injective
      rw [hend, MonoidalClosed.uncurry_curry, ← h₁]
      rfl
    have hT : Subcomplex.range (MonoidalClosed.curry H) ≤ FunTensor p q := by
      refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun z => ?_)
      · rw [← MonoidalClosed.curry_natural_right, hq, hp]
      · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
        fin_cases i
        · exact hx ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2.2
        · exact hy ▸ (vertex_mem_fullSubcomplex_iff _).1 y.2.2
    let f := Subcomplex.lift (MonoidalClosed.curry H) hT
    exact ⟨Edge.mk (SSet.yonedaEquiv f) ((δ_yonedaEquiv_interval f).1.trans (Subtype.ext hx))
      ((δ_yonedaEquiv_interval f).2.trans (Subtype.ext hy))⟩

end FurtherNotions
