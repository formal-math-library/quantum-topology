/-
Edges between objects over an object.
-/
import Canon.Lemmas.InfinityCat.TerminalOverEquivalence

/-!
# Edges of an over-category from triangles

An edge between two objects over `d` is an edge between their sources and a triangle on it and the
two arrows to `d`.

## Main results

* `FurtherNotions.exists_edge_pointOfEdge`: a triangle gives an edge over `d`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.overObjects

noncomputable section

namespace FurtherNotions

variable {C D : SSet.{u}} {F : C ⟶ D} {d : D _⦋0⦌}

/-- On the lower end of the prism the collapse is the face of the triangle opposite to the last
vertex. -/
theorem ι₀_collapse : ι₀ ≫ collapse.{u} = SSet.stdSimplex.δ 2 :=
  SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)

/-- On the upper end of the prism the collapse is constant at the last vertex of the triangle. -/
theorem ι₁_collapse : ι₁ ≫ collapse.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 2) :=
  SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)

/-- On a side of the prism the collapse is a face of the triangle that holds the last vertex. -/
theorem δ_whiskerRight_collapse (i : Fin 2) :
    (SSet.stdSimplex.δ (n := 0) i ▷ Δ[1]) ≫ collapse.{u} = snd _ _ ≫ SSet.stdSimplex.δ i.castSucc :=
  SSet.hom_ext fun ⟨⟨q⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ =>
    SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ (i : Fin 2) (z : Fin 1) (b : Fin 2),
      (if b = 0 then (if i.succAbove z = 0 then (0 : Fin 3) else 1) else 2) =
        i.castSucc.succAbove b) i (z l) (t l)

/-- An edge between the sources of two arrows to `d`, with a triangle on it and the two arrows, is
an edge over `d`. -/
theorem exists_edge_pointOfEdge {a b : C _⦋0⦌} (f : Edge a b) {δ : Edge (F.app _ a) d}
    {ε : Edge (F.app _ b) d} (s : Edge.CompStruct (f.map F) ε δ) :
    ∃ e : Edge (SSet.yonedaEquiv (pointOfEdge δ)) (SSet.yonedaEquiv (pointOfEdge ε)),
      (base F d).app _ e.edge = f.edge := by
  let τ : Δ[2] ⟶ D := SSet.yonedaEquiv.symm s.simplex
  let g : Δ[1] ⟶ overObjects F d := mk (SSet.yonedaEquiv.symm f.edge) (collapse ≫ τ)
    (by
      rw [← Category.assoc, ι₀_collapse, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
      exact (SSet.yonedaEquiv_symm_comp _ _).symm)
    (by
      rw [← Category.assoc, ι₁_collapse, const_comp, ← ε.tgt_eq,
        ← yonedaEquiv_symm_app_rev ε.edge 0, ← s.d₀, ← stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (fun z => SSet.const (τ.app _ z)) (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have hg : ∀ i : Fin 2, SSet.stdSimplex.δ (n := 0) i ≫ g =
      SSet.yonedaEquiv.symm ((overObjects F d).δ i (SSet.yonedaEquiv g)) := fun i => by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv g) ?_ ?_, ?_⟩
  · refine ((Equiv.symm_apply_eq _).1 ((hg 1).symm.trans (hom_ext ?_ ?_)))
    · rw [Category.assoc, mk_base, pointOfEdge_base, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq]
    · rw [homotopy_comp, homotopy_mk, homotopy_pointOfEdge, reassoc_of% (δ_whiskerRight_collapse 1)]
      change snd _ _ ≫ SSet.stdSimplex.δ 1 ≫ τ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
  · refine ((Equiv.symm_apply_eq _).1 ((hg 0).symm.trans (hom_ext ?_ ?_)))
    · rw [Category.assoc, mk_base, pointOfEdge_base, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq]
    · rw [homotopy_comp, homotopy_mk, homotopy_pointOfEdge, reassoc_of% (δ_whiskerRight_collapse 0)]
      change snd _ _ ≫ SSet.stdSimplex.δ 0 ≫ τ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]
  · refine (SSet.yonedaEquiv_comp g (base F d)).symm.trans ?_
    rw [mk_base, Equiv.apply_symm_apply]

end FurtherNotions
