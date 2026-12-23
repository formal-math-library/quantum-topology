import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare

/-!
# The pushout squares of an edge with identities

The two degenerate triangles of an edge of a quasicategory are the halves of a pushout square, in
either order.

## Main results

* `InfinityCat.isPushoutSquare_compId_idComp`, `InfinityCat.isPushoutSquare_idComp_compId`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- A map out of the interval takes degenerate triangles to degenerate triangles. -/
theorem yonedaEquiv_symm_app_triangle (i : Fin 2) (s : C _⦋1⦌) {t : (Δ[1] : SSet.{u}) _⦋2⦌}
    (ht : t = (Δ[1] : SSet.{u}).σ i (SSet.yonedaEquiv (𝟙 _))) :
    (SSet.yonedaEquiv.symm s).app _ t = C.σ i s := by
  rw [ht, σ_naturality_apply]
  exact congrArg (C.σ i) (SSet.yonedaEquiv_symm_app_id s)

variable [Quasicategory C] {x y : C _⦋0⦌} (e : Edge x y)

/-- An edge is a pushout of itself along an identity. -/
theorem isPushoutSquare_compId_idComp : IsPushoutSquare (.compId e) (.idComp e) :=
  (NerveSquare.isPushoutSquare_congr
    (yonedaEquiv_symm_app_triangle 1 e.edge (SSet.stdSimplex.ext _ _ fun a => by
      fin_cases a <;> rfl))
    (yonedaEquiv_symm_app_triangle 0 e.edge (SSet.stdSimplex.ext _ _ fun a => by
      fin_cases a <;> rfl))).2.2.1
    ((isPushoutSquareMap_iff _).1 (isPushoutSquareMap_snd (SSet.yonedaEquiv.symm e.edge)))

/-- An identity is a pushout of an identity along an edge. -/
theorem isPushoutSquare_idComp_compId : IsPushoutSquare (.idComp e) (.compId e) :=
  (NerveSquare.isPushoutSquare_congr
    (yonedaEquiv_symm_app_triangle 0 e.edge (SSet.stdSimplex.ext _ _ fun a => by
      fin_cases a <;> rfl))
    (yonedaEquiv_symm_app_triangle 1 e.edge (SSet.stdSimplex.ext _ _ fun a => by
      fin_cases a <;> rfl))).2.2.1
    ((isPushoutSquareMap_iff _).1 (isPushoutSquareMap_fst (SSet.yonedaEquiv.symm e.edge)))

end InfinityCat
