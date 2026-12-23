import Canon.Lemmas.HigherCat.CobarEvaluation

/-!
# Vertices of the cobar resolution that do not come from the diagram

An edge of the value of a diagram at an object `d`, cut by a function on the arrows out of `d`,
gives a vertex of the cobar resolution. If it is in the image of the diagram, then the two ends of
the edge have the same image under every arrow on which the function has the value `1`.

* `Published3.CobarVertex.map_eq_map_of_unit_eq_cutPath`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published3.CobarVertex

variable {D : Type} [SmallCategory D] {G : D ⥤ SSet.{u}} {d e : D}

/-- The value at the identity of the family of a vertex is the vertex. -/
theorem eval_unit (y : (G.obj d) _⦋0⦌) :
    (cobar.eval G d).app _ (((cobar.unit G).app d).app _ y) = y :=
  congrArg (fun f : G.obj d ⟶ G.obj d => f.app _ y) (cobar.unit_eval G d)

/-- If the vertex given by an edge `g` and a cut comes from the diagram, the ends of `g` have the
same image under an arrow on which the cut has the value `1`. -/
theorem map_eq_map_of_unit_eq_cutPath (f : d ⟶ e) (g : Δ[1] ⟶ G.obj d) (χ : ∀ e, (d ⟶ e) → Fin 2)
    (hχ : ∀ (e e' : D) (p : d ⟶ e) (q : e ⟶ e'), χ e p ≤ χ e' (p ≫ q)) (h0 : χ d (𝟙 d) = 0)
    (h1 : χ e f = 1) (x : (G.obj d) _⦋0⦌) (hx : ((cobar.unit G).app d).app _ x =
      (cobar.cutPath χ hχ g).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) :
    (G.map f).app _ (g.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      (G.map f).app _ (g.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
  have hc (y : ((cobar G).obj e) _⦋0⦌) (z : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (SSet.const y : Δ[1] ⟶ _).app (op ⦋0⦌) z = y := by
    have h : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
    exact (congrArg (fun f => ((cobar G).obj e).map (Quiver.Hom.op f) y) h).trans
      (Functor.map_id_apply _ _ _)
  have hn : ((cobar.unit G).app e).app _ ((G.map f).app _ x) =
      ((cobar G).map f).app _ (((cobar.unit G).app d).app _ x) :=
    congrArg (fun g : G.obj d ⟶ (cobar G).obj e => g.app (op ⦋0⦌) x) ((cobar.unit G).naturality f)
  have h2 := congrArg (fun p : Δ[1] ⟶ (cobar G).obj e =>
    p.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) (cobar.cutPath_map_of_eq_one χ hχ g f h1)
  have h3 := (hn.trans (congrArg (((cobar G).map f).app (op ⦋0⦌)) hx)).trans (h2.trans (hc _ _))
  rw [← (eval_unit x).symm.trans
    ((congrArg _ hx).trans (cobar.eval_cutPath_app_zero χ hχ g h0))]
  exact (eval_unit _).symm.trans
    ((congrArg ((cobar.eval G e).app (op ⦋0⦌)) h3).trans (eval_unit _))

end Published3.CobarVertex
