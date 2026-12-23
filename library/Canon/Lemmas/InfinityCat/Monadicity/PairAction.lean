/-
The action on the modules of a final pair.
-/
import Canon.Lemmas.InfinityCat.Monadicity.ModuleAction
import Canon.Lemmas.InfinityCat.Monadicity.PairComparison

/-!
# Actions on the modules of a final pair

Along a map of intervals the marked entry of the module at an object `d` is the value at `d` of
an edge in `S` to the final vertex; for the action its source is the value of the pair at that
vertex, for the last vertex the vertex
itself.

## Main results

* `InfinityCat.Monadicity.exists_pairComparison_marked`: the marked entries along any map of
  intervals.
* `InfinityCat.Monadicity.exists_pairComparison_action`,
  `InfinityCat.Monadicity.exists_pairComparison_last`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

variable {C D S : SSet.{u}} {p : S ⟶ (ihom D).obj C}
  {e : (compatiblePairs p : SSet.{u}) _⦋0⦌} {t : S _⦋0⦌}
  (he : IsStronglyFinal e) (ht : IsStronglyFinal t) [Quasicategory C]

omit [Quasicategory C] in
/-- The marked entry of the values at any simplex of the relative nerve. -/
theorem markedEntry_nerveMapTensor_lastValue {k : SimplexCategory} (d : D.obj (op k))
    (s : RelativeNerveSimplex (pairDiagram p) k) {Y : SmallDeltaOp.{u}}
    (h : s.chain.obj (Fin.last k.len) = Y) :
    markedEntry ((nerveMapTensor (pairsToEvaluation p)).app (op k) (d, s)) =
      ((ihom.ev D).app C).app (op k)
        (d, p.app (op k) (show (pairPower p Y.len : SSet.{u}).obj (op k) from
          lastValue s h).1.2.2) := by
  subst h
  refine ((markedEntry_nerveMapTensor (pairsToEvaluation p) d _).trans
    (tensorApp_pairsToEvaluation_marked _ _ _)).trans ?_
  refine congrArg (((ihom.ev D).app C).app (op k)) ?_
  refine congrArg₂ Prod.mk (D.map_id_apply (op k) d) ?_
  exact congrArg (fun w : (pairPower p (s.chain.obj (Fin.last k.len)).len : SSet.{u}).obj (op k) =>
    p.app (op k) w.1.2.2) (map_eqToHom_heq (pairDiagram p) rfl _).eq.symm

/-- The map of `N(Δᵒᵖ)` given by a map of intervals, in the small copy of `Δᵒᵖ`. -/
def intervalArrow {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (AsSmall.up.obj (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌)) : SmallDeltaOp.{u}) ⟶
      AsSmall.up.obj (op (DeltaN.of fun _ : Fin 1 => ⦋m⦌)) :=
  AsSmall.up.map (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋m⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ from
    fun _ => θ).op

/-- The marked entry of the module at `d` along a map of intervals is the value at `d` of an edge
to the final vertex, from its image under the entries that act. -/
theorem exists_pairComparison_marked {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (d : D _⦋0⦌) :
    ∃ ε : Edge ((MonoidNerve.segProd (M := EndofunctorSimplex S (op ⦋0⦌))
        (fun _ : Fin n => e.1.2) (SmallDeltaOp.vertexMap (intervalArrow.{u} θ) (Fin.last m)) n).eval t)
        t,
      markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm
          ((pairComparison he ht).app _ d).1.1).app _ (NDelta.edgeOf θ).edge) =
        (evalVertex C d).app _ (p.app _ ε.edge) := by
  let σ := pairNerveSection he ht
  obtain ⟨c, hc⟩ := exists_component_edge (pairNerveSection_proj he ht) _
    (pairNerveSection_objVertex he ht) (intervalArrow θ)
  let π : (pairPower p m : SSet.{u}) ⟶ S := (pairPower p m).ι ≫ snd _ _ ≫ snd _ _
  refine ⟨(c.map π).ofEq rfl rfl, ?_⟩
  let a : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf θ).edge
  have hm : (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm
      ((pairComparison he ht).app _ d).1.1 = lift (𝟙 _) (SSet.const d) ≫ pairModuleMap he ht :=
    (congrArg (homVertexEquiv _ _).symm (pairComparison_app he ht d)).trans
      (homVertexEquiv_symm_curry_app (pairModuleMap he ht) d)
  let d₁ : D _⦋1⦌ := (SSet.const d : Δ[1] ⟶ D).app _ (stdSimplex.objEquiv.symm (𝟙 _))
  have ha : SmallDeltaOp.fromNDelta.app _ a = homEdge (intervalArrow θ) :=
    (fromNDelta_edge a).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  let s : RelativeNerveSimplex (pairDiagram p) ⦋1⦌ := σ.app _ (homEdge (intervalArrow θ))
  refine (congrArg (fun φ : NDelta.{u} 1 ⟶ evaluationTotal C => markedEntry (φ.app _ a))
    hm).trans ?_
  refine Eq.trans (congrArg (fun v => markedEntry ((nerveMapTensor (pairsToEvaluation p)).app
    (op ⦋1⦌) (d₁, v))) (congrArg (σ.app _) ha)) ?_
  refine Eq.trans (markedEntry_nerveMapTensor_lastValue d₁ s (congrArg
    (fun c : ComposableArrows SmallDeltaOp.{u} 1 => c.obj (Fin.last 1))
    (simplexAt_chain σ (pairNerveSection_proj he ht) (homEdge (intervalArrow θ))))) ?_
  exact congrArg (fun w : (pairPower p m : SSet.{u}) _⦋1⦌ =>
    ((ihom.ev D).app C).app (op ⦋1⦌) (d₁, p.app _ w.1.2.2)) hc

/-- The action on the module at `d` is the value at `d` of an edge to the final vertex. -/
theorem exists_pairComparison_action (d : D _⦋0⦌) :
    ∃ ε : Edge ((pairAt p t).app _ e) t,
      moduleActionSimplex (pairMonad he ht) ((pairComparison he ht).app _ d) =
        (evalVertex C d).app _ (p.app _ ε.edge) := by
  obtain ⟨ε, hε⟩ := exists_pairComparison_marked he ht (SimplexCategory.δ (1 : Fin 2)) d
  refine ⟨ε.ofEq ?_ rfl, hε⟩
  change (MonoidNerve.segProd (M := EndofunctorSimplex S (op ⦋0⦌)) (fun _ : Fin 1 => e.1.2)
    0 1).eval t = _
  refine (congrArg (EndofunctorSimplex.eval · t)
    (MonoidNerve.segProd_succ (M := EndofunctorSimplex S (op ⦋0⦌))
      (fun _ : Fin 1 => e.1.2) 0 Nat.one_pos)).trans ?_
  exact (congrArg (EndofunctorSimplex.eval (k := op ⦋0⦌) e.1.2)
    (SSet.const_app_vertex t e).symm)

/-- The edge of the module at `d` at the last vertex is the value at `d` of an edge of the final
vertex to itself. -/
theorem exists_pairComparison_last (d : D _⦋0⦌) :
    ∃ ε : Edge t t,
      markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm
          ((pairComparison he ht).app _ d).1.1).app _
          (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge) =
        (evalVertex C d).app _ (p.app _ ε.edge) := by
  obtain ⟨ε, hε⟩ := exists_pairComparison_marked he ht (SimplexCategory.δ (0 : Fin 2)) d
  refine ⟨ε.ofEq ?_ rfl, hε⟩
  change (MonoidNerve.segProd (M := EndofunctorSimplex S (op ⦋0⦌)) (fun _ : Fin 1 => e.1.2)
    1 1).eval t = t
  exact congrArg (EndofunctorSimplex.eval · t) (MonoidNerve.segProd_self _ _)

end InfinityCat.Monadicity
