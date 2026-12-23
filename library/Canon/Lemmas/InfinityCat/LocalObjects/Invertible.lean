import Canon.Lemmas.InfinityCat.LocalObjects.Cells
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Orthogonality of the coherent isomorphism

For a map that lifts homotopies from the end `1`, an edge that extends to the coherent
isomorphism, such as a degenerate edge, is orthogonal at its end `0`: both ends of the coherent
isomorphism are deformation retracts.

## Main results

* `InfinityCat.LiftsHomotopiesFromOne.isOrth_coherentIso`: such an edge is orthogonal.
* `InfinityCat.LiftsHomotopiesFromOne.isOrth_const_zero_const`: degenerate edges are orthogonal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {R C : SSet.{u}} {π : R ⟶ C}

/-- Two simplices of the coherent isomorphism with the same vertices are equal. -/
theorem coherentIso_ext {d : SimplexCategoryᵒᵖ} {y y' : (coherentIso.{u}).obj d}
    (h : ∀ l, y.obj l = y'.obj l) : y = y' :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim (α := Unit) _ _

/-- The contraction of the coherent isomorphism onto a vertex. -/
def contractCoherentIso (a : WalkingIso.{u}) :
    (coherentIso.{u} ⊗ Δ[1] : SSet.{u}) ⟶ coherentIso.{u} where
  app d := ↾fun q =>
    { obj := fun l => if stdSimplex.asOrderHom q.2 l = 0 then q.1.obj l else a
      map := fun _ => Unit.unit }
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun q => coherentIso_ext fun l => ?_
    rfl

/-- Each vertex of the coherent isomorphism is orthogonal. -/
theorem LiftsHomotopiesFromOne.isOrth_const_coherentIso (hπ : LiftsHomotopiesFromOne π)
    (p : coherentIso.{u} ⟶ C) (v : coherentIso.{u} _⦋0⦌) :
    IsOrth π p (SSet.const v : Δ[0] ⟶ coherentIso.{u}) := by
  let f : Δ[0] ⟶ coherentIso.{u} := SSet.const v
  have hv : ∀ d (x : (Δ[0] : SSet.{u}).obj d) l, (f.app d x).obj l = v.obj 0 := fun d x l =>
    congrArg v.obj (Subsingleton.elim (α := Fin 1) _ 0)
  have hf : f ≫ stdSimplex.isTerminalObj₀.from coherentIso.{u} = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono f := mono_of_mono_fac hf
  have h : IsOrth π p (Subcomplex.range f).ι := by
    refine hπ.isOrth_of_deformation _ p (contractCoherentIso (v.obj 0)) ?_ ?_ ?_
    · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
      refine coherentIso_ext fun l => ?_
      change (if stdSimplex.asOrderHom (endSimplex.{u} d 0) l = 0 then y.obj l else v.obj 0) = y.obj l
      exact if_pos rfl
    · rintro d _ t ⟨x, rfl⟩
      refine ⟨x, coherentIso_ext fun l => ?_⟩
      change _ = if stdSimplex.asOrderHom t l = 0 then (f.app d x).obj l else v.obj 0
      exact (hv _ _ l).trans (by split <;> rfl)
    · intro d y
      refine ⟨(stdSimplex.isTerminalObj₀.from coherentIso.{u}).app d y,
        coherentIso_ext fun l => ?_⟩
      refine (hv _ _ l).trans ?_
      change _ = if (1 : Fin 2) = 0 then y.obj l else v.obj 0
      exact (if_neg one_ne_zero).symm
  have h' := h.iso_comp (asIso (Subcomplex.toRange f))
  rwa [asIso_hom, Subcomplex.toRange_ι] at h'

/-- An edge that extends to the coherent isomorphism is orthogonal at its end `0`. -/
theorem LiftsHomotopiesFromOne.isOrth_coherentIso (hπ : LiftsHomotopiesFromOne π)
    (G : coherentIso.{u} ⟶ C) :
    IsOrth π (SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ G)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  let e : Δ[1] ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have he : ∀ d (t : (Δ[1] : SSet.{u}).obj d) l, (e.app d t).obj l =
      (coherentIso.hom.edge : ComposableArrows WalkingIso.{u} 1).obj (stdSimplex.asOrderHom t l) :=
    fun d t l => rfl
  have hobj : Function.Injective
      (coherentIso.hom.edge : ComposableArrows WalkingIso.{u} 1).obj := fun i j h => by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd (congrArg WalkingIso.equivBool h) (by decide)
  have : Mono e := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun t t' htt' => stdSimplex.ext _ _ fun l => hobj
      ((he d t l).symm.trans ((congrArg (fun y => y.obj l) htt').trans (he d t' l)))
  have hend : ∀ i : Fin 2, (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ e =
      SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm i)) := fun i => const_comp _ _
  have h₁ : IsOrth π G e := IsOrth.of_comp_left hπ (hπ.isOrth_const_one _) (by
    rw [hend]; exact hπ.isOrth_const_coherentIso G _)
  refine IsOrth.of_comp_right ?_ h₁
  rw [hend]
  exact hπ.isOrth_const_coherentIso G _

/-- A degenerate edge is orthogonal at its end `0`. -/
theorem LiftsHomotopiesFromOne.isOrth_const_zero_const (hπ : LiftsHomotopiesFromOne π)
    (x : C _⦋0⦌) :
    IsOrth π (SSet.const x : Δ[1] ⟶ C)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  have h := hπ.isOrth_coherentIso (SSet.const x)
  rwa [comp_const] at h

end InfinityCat
