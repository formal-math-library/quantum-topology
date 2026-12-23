import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionAdjoint

/-!
# Propagation of final objects along edges

An object over an edge of `K` is determined up to equivalence by its restriction to the start of
the edge.  So if there is a pointwise final object over every edge, an object over an edge that
is final at the start is final at the end too, which is the hypothesis under which pointwise right
Kan extensions exist: for pushforward of sheaves this is base change along maps of affines.

## Main results

* `InfinityCat.LocalComma.isPointwiseFinal_of_start`: propagation.
* `InfinityCat.LocalComma.exists_isPointwiseFinal_of_edges`: existence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.LocalComma

open MarkedPair

variable {X S K Z : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌} [Quasicategory S] [Quasicategory K]

/-- An object over an edge that is final at the start is pointwise final, if some object over the
edge is. -/
theorem isPointwiseFinal_of_start (hq : IsCoCartesianFibration q) {σ : Δ[1] ⟶ K}
    {u : (comma q v z d σ) _⦋0⦌} (hu : IsPointwiseFinal u) {w : (comma q v z d σ) _⦋0⦌}
    (hw : IsStronglyFinal ((map q v z d (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])
      (σ' := SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ σ) rfl).app _ w)) :
    IsPointwiseFinal w := by
  let H : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 0]
  let P := map q v z d H.ι (σ' := H.ι ≫ σ) rfl
  have hP : trivialFibrations P := trivialFibrations_map_horn hq (0 : Fin 2) Fin.last_pos _
  have hfin : ∀ {x : (comma q v z d σ) _⦋0⦌}, IsStronglyFinal ((map q v z d
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])
      (σ' := SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ σ) rfl).app _ x) → IsStronglyFinal x := by
    intro x hx
    refine IsStronglyFinal.of_trivialFibration hP (IsPointwiseFinal.isStronglyFinal hq
      fun y σy hy => ?_)
    have hk : (SSet.yonedaEquiv.symm y) ≫ H.ι =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
      obtain ⟨y, hyH⟩ := y
      refine (SSet.yonedaEquiv_symm_comp _ _).trans ((SSet.yonedaEquiv_symm_zero _).trans ?_)
      congr 1
      obtain ⟨j, hj, hy⟩ := (mem_horn_iff_notMem_range y 0).1 hyH
      obtain rfl : j = 1 := (by decide : ∀ j : Fin 2, j ≠ 0 → j = 1) j hj
      refine SSet.stdSimplex.ext _ _ fun i => ?_
      change y i = 0
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) (y i) with h | h
      · exact h
      · exact absurd ⟨i, h⟩ hy
    have hσ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ σ = σy := by
      rw [← hk, Category.assoc, hy]
    subst hσ
    rw [← map_comp (SSet.yonedaEquiv.symm y) H.ι hy rfl rfl hk] at hx
    exact hx
  have := quasicategory_comma (v := v) (z := z) (d := d) hq.1 σ
  obtain ⟨e⟩ := (hfin hw).nonempty_edge u
  have hu' := hu (stdSimplex.obj₀Equiv.symm 0)
    ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ σ)
    (by rw [SSet.yonedaEquiv_symm_zero])
  simp only [SSet.yonedaEquiv_symm_zero] at hu'
  exact hu.of_invertible hq.1 ((hfin hu').isInvertibleEdge (hfin hw) e)

/-- **Pointwise right Kan extensions exist** when final objects exist at points and pointwise
final ones over edges. -/
theorem exists_isPointwiseFinal_of_edges (hq : IsCoCartesianFibration q)
    (hpoint : ∀ y : Δ[0] ⟶ K, ∃ w : (comma q v z d y) _⦋0⦌, IsStronglyFinal w)
    (hedge : ∀ σ : Δ[1] ⟶ K, ∃ u : (comma q v z d σ) _⦋0⦌, IsPointwiseFinal u) :
    ∃ u : (restrictionComma q v z d) _⦋0⦌,
      IsStronglyFinal u ∧ IsPointwiseFinal ((toComma q v z d).app _ u) :=
  exists_isPointwiseFinal_toComma hq hpoint fun σ _ hw =>
    isPointwiseFinal_of_start hq (hedge σ).choose_spec hw

end InfinityCat.LocalComma
