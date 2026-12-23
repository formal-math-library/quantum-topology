import Canon.HigherCat.Cell
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.DeloopingSpaceKMonoidal
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# A contractible monoidal 2-category with a cell that is not globular

Replacing every set by the nerve of the codiscrete category on it turns a functor from
multi-indices to nonempty sets into a diagram of contractible Kan complexes, which is a
1-monoidal complete n-fold Segal space in delooped form whatever the sets are, as long as those at
the multi-indices with first entry `0` are points. Its cells need therefore not be degenerate where
globularity only makes them equivalent to degenerate ones. For the functions to truth values on two
vertices of the first direction, one of the second and two of the third that are false where the
first two are equal, this gives a square whose facets in the second direction of the delooped
category are the identity of the unit object, while a facet in its first direction is not.

## Main definitions and results

* `HigherCat.codiscreteLoopDelooping`, `HigherCat.codiscreteLoopMonoidal`: the delooping and
  the monoidal structure.
* `HigherCat.codiscreteLoopCell`: the square.
* `HigherCat.δ_codiscreteLoopCell`, `HigherCat.side_codiscreteLoopCell_ne`: its facets.
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory

namespace HigherCat

/-- At a multi-index `K` the functions to truth values on two vertices of `K 0`, a vertex of `K 1`
and two vertices of `K 2` that are false where the two vertices of `K 0` are equal, restricted along
monotone maps. -/
def vertexPairTest : (Fin (1 + 2) → SimplexCategory)ᵒᵖ ⥤ Type where
  obj K := {f : Fin ((K.unop 0).len + 1) → Fin ((K.unop 0).len + 1) → Fin ((K.unop 1).len + 1) →
    Fin ((K.unop 2).len + 1) → Fin ((K.unop 2).len + 1) → Bool // ∀ p x u v, f p p x u v = false}
  map g := ↾fun f => ⟨fun p q x u v => f.1 ((g.unop 0).toOrderHom p) ((g.unop 0).toOrderHom q)
    ((g.unop 1).toOrderHom x) ((g.unop 2).toOrderHom u) ((g.unop 2).toOrderHom v),
    fun _ _ _ _ => f.2 _ _ _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (K : (Fin (1 + 2) → SimplexCategory)ᵒᵖ) : Nonempty (vertexPairTest.obj K) :=
  ⟨⟨fun _ _ _ _ _ => false, fun _ _ _ _ => rfl⟩⟩

/-- The diagram of the nerves of the codiscrete categories on the sets of `vertexPairTest`. -/
def codiscreteLoopDelooping : NUpleSimplicialSpace.{0} (1 + 2) :=
  vertexPairTest ⋙ Codiscrete.functorToCat ⋙ nerveFunctor

/-- Every level is a Kan complex. -/
theorem kanComplex_codiscreteLoopDelooping (K : (Fin (1 + 2) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (codiscreteLoopDelooping.obj K) :=
  kanComplex_nerve_codiscrete _

/-- Every map to a point of a level is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hom_discrete_punit (K : (Fin (1 + 2) → SimplexCategory)ᵒᵖ)
    (c : codiscreteLoopDelooping.obj K ⟶ discrete.obj PUnit) : IsWeakEquivalence c := by
  refine IsWeakEquivalence.of_comp_right
    ((isWeakEquivalence_toUnit_discrete_iff PUnit).2 ⟨inferInstance⟩) ?_
  rw [toUnit_unique (c ≫ toUnit _) (toUnit _)]
  exact isWeakEquivalence_toUnit_nerve_codiscrete _

/-- The map to the constant diagram at the point. -/
def codiscreteLoopToPoint :
    codiscreteLoopDelooping ⟶ NUpleSimplicialSpace.const (1 + 2) (discrete.obj PUnit) where
  app _ := discreteHomEquiv.symm fun _ => PUnit.unit
  naturality _ _ _ := by ext; rfl

/-- The diagram is a 1-monoidal complete 2-fold Segal space in delooped form: all its levels are
contractible Kan complexes. -/
theorem isKMonoidal_codiscreteLoopDelooping : IsKMonoidal 1 0 codiscreteLoopDelooping := by
  have : SSet.KanComplex (discrete.obj (PUnit : Type)) := discrete_kanComplex _
  have hc := (isCompleteNFoldSegal_iff_of_isWeakEquivalence codiscreteLoopToPoint
    (fun K => isWeakEquivalence_hom_discrete_punit K _) kanComplex_codiscreteLoopDelooping
    (fun _ => inferInstanceAs (SSet.KanComplex (discrete.obj PUnit)))).2
    (isCompleteNFoldSegal_const_of_kanComplex _ _)
  exact ⟨⟨hc.1, hc.2.1, fun i _ => hc.2.2 i, fun j _ k => ⟨PUnit,
    Functor.whiskerLeft (freezeFunctor j k).op codiscreteLoopToPoint,
    fun x => isWeakEquivalence_hom_discrete_punit _ _⟩⟩,
    fun j _ i _ k => isWeakEquivalence_toUnit_nerve_codiscrete _⟩

/-- The levels `(1, a, b)` of the delooping. -/
abbrev codiscreteLoopShift : NUpleSimplicialSpace.{0} 2 :=
  (shiftIndexFunctor 1 2).op ⋙ codiscreteLoopDelooping

/-- The monoidal structure on the levels `(1, a, b)`. -/
def codiscreteLoopMonoidal :
    KTuplyMonoidalStructure 1 codiscreteLoopShift :=
  KTuplyMonoidalStructure.ofDelooping codiscreteLoopDelooping isKMonoidal_codiscreteLoopDelooping

/-- The object of the delooping at which every truth value is false. -/
def codiscreteLoopBase : codiscreteLoopMonoidal.delooping.Obj :=
  nerveEquiv.symm (Codiscrete.mk (⟨fun _ _ _ _ _ => false, fun _ _ _ _ => rfl⟩ :
    vertexPairTest.obj (op (zeroIndex (1 + 2)))))

/-- The square that is true exactly at two different vertices of the delooping direction, the first
vertex of the first direction and two different vertices of the second. -/
def codiscreteLoopCell :
    ((codiscreteLoopShift.slice 1 (cellIndex 2 1)) _⦋1⦌)
      _⦋0⦌ :=
  nerveEquiv.symm (Codiscrete.mk (⟨fun p q x u v => decide (p ≠ q ∧ (x : ℕ) = 0 ∧ (u : ℕ) ≠ v),
    fun _ _ _ _ => decide_eq_false fun h => h.1 rfl⟩ : vertexPairTest.obj
      (op ((shiftIndexFunctor 1 2).obj ((sliceFunctor 1 (cellIndex 2 1)).obj ⦋1⦌)))))

/-- The source and the target of the square are the identity of the unit object. -/
theorem δ_codiscreteLoopCell (k : Fin 2) :
    ((codiscreteLoopShift.slice 1 (cellIndex 2 1)).δ k).app
        (op ⦋0⦌) codiscreteLoopCell =
      ((codiscreteLoopShift.map
        (toZero ((sliceFunctor 1 (cellIndex 2 1)).obj ⦋0⦌)).op).app (op ⦋0⦌))
        ((codiscreteLoopMonoidal.shiftIso.hom.app (op (zeroIndex 2))).app (op ⦋0⦌)
          ((codiscreteLoopMonoidal.delooping.map
            (toZero ((shiftIndexFunctor 1 2).obj (zeroIndex 2))).op).app (op ⦋0⦌)
            codiscreteLoopBase)) := by
  apply (nerveCodiscreteVertexIso (vertexPairTest.obj
    (op ((shiftIndexFunctor 1 2).obj
      ((sliceFunctor 1 (cellIndex 2 1)).obj ⦋0⦌))))).toEquiv.injective
  refine Subtype.ext (funext fun p => funext fun q => funext fun x => funext fun u =>
    funext fun v => ?_)
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : v = 0 := Fin.fin_one_eq_zero v
  refine decide_eq_false ?_
  rintro ⟨-, -, h⟩
  exact h rfl

/-- A facet of the square in the first direction is not the identity of the unit object. -/
theorem side_codiscreteLoopCell_ne :
    ∃ (k : Fin 2 → SimplexCategory) (g : k ⟶ (sliceFunctor 1 (cellIndex 2 1)).obj ⦋1⦌),
      k 0 = ⦋0⦌ ∧
      (codiscreteLoopShift.map g.op).app (op ⦋0⦌)
          codiscreteLoopCell ≠
        (codiscreteLoopShift.map (toZero k).op).app (op ⦋0⦌)
          ((codiscreteLoopMonoidal.shiftIso.hom.app (op (zeroIndex 2))).app (op ⦋0⦌)
            ((codiscreteLoopMonoidal.delooping.map
              (toZero ((shiftIndexFunctor 1 2).obj (zeroIndex 2))).op).app (op ⦋0⦌)
              codiscreteLoopBase)) := by
  let k : Fin 2 → SimplexCategory := fun j => if j = 0 then ⦋0⦌ else ⦋1⦌
  refine ⟨k, fun j => match j with
    | 0 => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
    | 1 => 𝟙 ⦋1⦌, rfl, fun h => ?_⟩
  exact Bool.false_ne_true (congrArg (fun c =>
    ((nerveCodiscreteVertexIso (vertexPairTest.obj (op ((shiftIndexFunctor 1 2).obj k)))).hom c).1
      0 1 0 0 1) h).symm

end HigherCat
