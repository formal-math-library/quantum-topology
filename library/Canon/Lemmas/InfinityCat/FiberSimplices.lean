import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley

/-!
# The simplices of a fibre of a map of simplicial sets

For `q : C ⟶ X` and a vertex `v` of `X`, the fibre `SSet.fiber q v` is the pullback of `q` along
the vertex `Δ⁰ ⟶ X`. This file describes it simplex by simplex.

* `SSet.exists_simplex_fiber_iff`, `SSet.fiber_fst_app_injective`: the simplices of the fibre are
  the simplices of `C` lying over the constant simplex at `v`, each counted once.
* `SSet.exists_vertex_fiber_iff`: its vertices are the vertices of `C` lying over `v`.
* `SSet.fiberIsoOfMono`: the fibre of a monomorphism over a vertex in its image is a point.
* `SSet.fiberConstIso`: the fibre of a constant map over its value is the whole source.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace SSet

variable {C X : SSet.{u}}

/-- The simplices of the fibre of `q` over a vertex `v` are the simplices of `C` lying over the
constant simplex at `v`. -/
theorem exists_simplex_fiber_iff (q : C ⟶ X) (v : X _⦋0⦌) {n : ℕ} (s : C _⦋n⦌) :
    (∃ c : (fiber q v) _⦋n⦌, (pullback.fst q (const v)).app _ c = s) ↔
      yonedaEquiv.symm s ≫ q = const v := by
  constructor
  · rintro ⟨c, rfl⟩
    have h : yonedaEquiv.symm ((pullback.fst q (const v)).app _ c) =
        yonedaEquiv.symm c ≫ pullback.fst q (const v) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h, Category.assoc, pullback.condition, comp_const, comp_const]
  · intro h
    have w : yonedaEquiv.symm s ≫ q = stdSimplex.isTerminalObj₀.from Δ[n] ≫ const v := by
      rw [h, comp_const]
    refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm s) _ w), ?_⟩
    have h1 := congrArg yonedaEquiv (pullback.lift_fst (yonedaEquiv.symm s) _ w)
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
    exact h1

/-- A simplex of the fibre is determined by its image in `C`. -/
theorem fiber_fst_app_injective (q : C ⟶ X) (v : X _⦋0⦌) (n : ℕ) :
    Function.Injective fun c : (fiber q v) _⦋n⦌ => (pullback.fst q (const v)).app _ c := by
  intro c c' h
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The vertices of the fibre of `q` over `v` are the vertices of `C` over `v`. -/
theorem exists_vertex_fiber_iff (q : C ⟶ X) (v : X _⦋0⦌) (x : C _⦋0⦌) :
    (∃ c : (fiber q v) _⦋0⦌, (pullback.fst q (const v)).app _ c = x) ↔ q.app _ x = v := by
  rw [exists_simplex_fiber_iff]
  constructor
  · intro h
    have h1 := congrArg yonedaEquiv h
    rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const] at h1
  · intro h
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const, h]

/-- The fibre of a monomorphism over a vertex in its image is a point. -/
def fiberIsoOfMono (q : C ⟶ X) [Mono q] (x : C _⦋0⦌) : fiber q (q.app _ x) ≅ Δ[0] where
  hom := pullback.snd q (const (q.app _ x))
  inv := pullback.lift (const x) (𝟙 _) (by rw [const_comp, Category.id_comp])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono q, Category.assoc,
        const_comp, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, Category.comp_id]
  inv_hom_id := pullback.lift_snd _ _ _

/-- The fibre of a constant map over its value is the whole source. -/
def fiberConstIso (K : SSet.{u}) (v : X _⦋0⦌) : fiber (const v : K ⟶ X) v ≅ K where
  hom := pullback.fst (const v) (const v)
  inv := pullback.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) (by
    rw [Category.id_comp, comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, Category.comp_id]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

end SSet
