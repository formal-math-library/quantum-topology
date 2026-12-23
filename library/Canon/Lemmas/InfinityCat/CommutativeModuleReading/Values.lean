import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Basic

/-!
# The values of a simplex of modules at the semi-inert maps

A simplex of the infinity-category of modules over an algebra has a value at each semi-inert map out
of a member of its chain.  The value lies over the target of the map, and the inert maps that keep
the member of the chain go to coCartesian edges.

## Main results

* `InfinityCat.commutativeModulesOver.isCoCartesianEdge_valuesOver`: inert maps go to coCartesian
  edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  {n : ℕ} (x : (commutativeModulesOver q A : SSet.{u}) _⦋n⦌) {σ : ComposableArrows FinPtd.{u} n}
  (h : (commutativeModulesOver.proj q A).app _ x = σ)

/-- The values of a simplex of modules lie over the targets of the semi-inert maps. -/
theorem commutativeModulesOver.valuesOver_comp : commutativeModulesOver.valuesOver x h ≫ q =
    nerveMap (SemiInertOver.toArrows σ) ≫ semiInertArrows.target :=
  commutativeModules.valueMap_comp _ _ _

/-- The value at a semi-inert map lies over its target. -/
theorem commutativeModulesOver.proj_valuesOver_vertex (a : SemiInertOver σ) :
    q.app (op ⦋0⦌) ((commutativeModulesOver.valuesOver x h).app (op ⦋0⦌) (nerveEquiv.symm a)) =
      nerveEquiv.symm a.obj.right :=
  (congrArg (fun φ : nerve (SemiInertOver σ) ⟶ NFin.{u} => φ.app (op ⦋0⦌) (nerveEquiv.symm a))
    (commutativeModulesOver.valuesOver_comp x h)).trans (ComposableArrows.ext₀ rfl)

/-- The value of a simplex of modules at a map of semi-inert maps lies over the map of their
targets. -/
theorem commutativeModulesOver.proj_valuesOver {a b : SemiInertOver σ} (g : a ⟶ b) :
    q.app (op ⦋1⦌) ((nerve.edgeMk g).map (commutativeModulesOver.valuesOver x h)).edge =
      (nerve.edgeMk g.hom.right).edge :=
  (congrArg (fun φ : nerve (SemiInertOver σ) ⟶ NFin.{u} => φ.app (op ⦋1⦌) (nerve.edgeMk g).edge)
    (commutativeModulesOver.valuesOver_comp x h)).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

/-- A map between semi-inert maps out of one member of the chain keeps the position in the
chain. -/
theorem SemiInertOver.toSimplex_edgeMk {a b : SemiInertOver σ} (g : a ⟶ b)
    (hab : a.obj.left = b.obj.left) : (SemiInertOver.toSimplex σ).app (op ⦋1⦌)
      (nerve.edgeMk g).edge = (Δ[n] : SSet.{u}).σ 0 ((SemiInertOver.toSimplex σ).app (op ⦋0⦌)
        (nerveEquiv.symm a)) := by
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  fin_cases i
  · rfl
  · exact hab.symm

/-- The values of a simplex of modules at inert maps between semi-inert maps out of one member of
the chain are coCartesian. -/
theorem commutativeModulesOver.isCoCartesianEdge_valuesOver {a b : SemiInertOver σ} (g : a ⟶ b)
    (hab : a.obj.left = b.obj.left)
    (hg : FinPtd.IsInert (show a.obj.right ⟶ b.obj.right from g.hom.right)) :
    IsCoCartesianEdge q ((nerve.edgeMk g).map (commutativeModulesOver.valuesOver x h)).edge := by
  have hF : ∀ F : Δ[n] ⟶ commutativeModules q,
      F.app (op ⦋1⦌) ((SemiInertOver.toSimplex σ).app (op ⦋1⦌) (nerve.edgeMk g).edge) =
        (commutativeModules q).σ 0
          (F.app (op ⦋0⦌) ((SemiInertOver.toSimplex σ).app (op ⦋0⦌) (nerveEquiv.symm a))) :=
    fun F => (congrArg (F.app (op ⦋1⦌)) (SemiInertOver.toSimplex_edgeMk g hab)).trans
      (σ_naturality_apply F 0 _)
  exact (congrArg (IsCoCartesianEdge q) (commutativeModules.value_congr
    (hF (SSet.yonedaEquiv.symm x ≫ (commutativeModulesOver q A).ι)) rfl _)).mpr
      (commutativeModules.isCoCartesianEdge_value _
        ((nerveMap (SemiInertOver.toArrows σ)).app (op ⦋1⦌) (nerve.edgeMk g).edge) hg _)

end InfinityCat
