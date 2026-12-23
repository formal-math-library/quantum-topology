/-
Homotopies as 2-simplices of the ∞-category of spaces.
-/
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Homotopies as 2-simplices of the ∞-category of spaces

The ∞-category `S = SSet.kanComplexNerve` of spaces is the simplicial nerve of the simplicial
category of Kan complexes, and not the nerve of the category of Kan complexes: a 2-simplex of
`S` is a triangle of maps of Kan complexes that commutes up to a chosen homotopy. This file
tells the two apart.

* `SSet.constHomotopyEdge K y`: the edge of the mapping object from `K` to `Y` given by an edge
  `y` of `Y`, a homotopy from the constant map at the source of `y` to the constant map at its
  target.
* `SSet.exists_two_simplex_kanComplexNerve`: `S` has a 2-simplex whose face opposite to the
  vertex `0` is degenerate and whose other two faces are different edges, a homotopy between
  two different maps into the singular complex of the real line.  The nerve of a category has no
  such 2-simplex (`SSet.nerve_δ_one_eq_δ_two`).
* `SSet.exists_two_simplex_of_injective`: such 2-simplices are carried along maps of simplicial
  sets that are injective on edges.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

namespace SSet

/-- The edge of the mapping object from `K` to `Y` given by an edge `y` of `Y`: the homotopy,
constant in `K`, from the constant map at the source of `y` to the constant map at the target
of `y`. -/
def constHomotopyEdge (K : SSet.{u}) {Y : SSet.{u}} (y : Y _⦋1⦌) : (sHom K Y) _⦋1⦌ where
  app d a := ↾fun _ => Y.map a y
  naturality f a := by
    ext x
    exact Functor.map_comp_apply Y a f y

/-- The two ends of the homotopy `constHomotopyEdge K y` are the constant maps at the two ends
of the edge `y`. -/
theorem δ_constHomotopyEdge (K : SSet.{u}) {Y : SSet.{u}} (y : Y _⦋1⦌) (i : Fin 2) :
    (sHom K Y).δ i (constHomotopyEdge K y) = homEquiv' K Y (const (Y.δ i y)) := by
  refine Functor.functorHom_ext fun d a => ?_
  ext x
  have ha : a = (SimplexCategory.const d.unop ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  subst ha
  exact Functor.map_comp_apply Y (SimplexCategory.δ i).op _ y

/-- The Kan complex of singular simplices of the real line, in the universe `u`. -/
noncomputable abbrev singularLine :
    ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
  ⟨TopCat.toSSet.obj (TopCat.of (ULift.{u} ℝ)), inferInstance⟩

/-- The path from `0` to `1` in the real line, in the universe `u`. -/
def linePath : _root_.Path (ULift.up 0 : ULift.{u} ℝ) (ULift.up 1) where
  toFun t := ULift.up (t : ℝ)
  continuous_toFun := continuous_uliftUp.comp continuous_subtype_val
  source' := rfl
  target' := rfl

/-- The constant map of the singular complex of the real line at the real number `t`. -/
noncomputable def singularLineConst (t : ℝ) : singularLine.{u} ⟶ singularLine.{u} :=
  ObjectProperty.homMk (const (SingularSimplex.vertexAt (ULift.up t : ULift.{u} ℝ)))

/-- The constant maps of the singular complex of the real line at `0` and at `1` are
different. -/
theorem singularLineConst_zero_ne_one : singularLineConst.{u} 0 ≠ singularLineConst.{u} 1 := by
  intro h
  have h' : (const (SingularSimplex.vertexAt (ULift.up 0 : ULift.{u} ℝ)) :
      TopCat.toSSet.obj (TopCat.of (ULift.{u} ℝ)) ⟶ _).app (op ⦋0⦌)
        (SingularSimplex.vertexAt (ULift.up 0 : ULift.{u} ℝ)) =
      (const (SingularSimplex.vertexAt (ULift.up 1 : ULift.{u} ℝ)) :
        TopCat.toSSet.obj (TopCat.of (ULift.{u} ℝ)) ⟶ _).app (op ⦋0⦌)
          (SingularSimplex.vertexAt (ULift.up 0 : ULift.{u} ℝ)) :=
    congrArg (fun f : singularLine.{u} ⟶ singularLine.{u} =>
      f.hom.app (op ⦋0⦌) (SingularSimplex.vertexAt (ULift.up 0 : ULift.{u} ℝ))) h
  rw [const_app_vertex, const_app_vertex] at h'
  exact zero_ne_one (congrArg ULift.down (SingularSimplex.vertexAt_injective h'))

/-- The ∞-category `S` of spaces has a 2-simplex whose face opposite to the vertex `0` is
degenerate and whose faces opposite to the vertices `1` and `2` are different edges: a homotopy
between the constant maps of the singular complex of the real line at `0` and at `1`. -/
theorem exists_two_simplex_kanComplexNerve :
    ∃ (S : kanComplexNerve.{u} _⦋2⦌) (v : kanComplexNerve.{u} _⦋0⦌),
      kanComplexNerve.{u}.δ 0 S = kanComplexNerve.{u}.σ 0 v ∧
        kanComplexNerve.{u}.δ 1 S ≠ kanComplexNerve.{u}.δ 2 S := by
  obtain ⟨S, h0, h1, h2⟩ := (CoherentNerve.exists_two_simplex_iff
    (singularLineConst.{u} 0) (singularLineConst.{u} 1)).2
    ⟨constHomotopyEdge _ (SingularSimplex.ofPath linePath.{u}),
      (δ_constHomotopyEdge _ _ 1).trans
        (congrArg (fun w => homEquiv' _ _ (const w)) (SingularSimplex.δ_one_ofPath _)),
      (δ_constHomotopyEdge _ _ 0).trans
        (congrArg (fun w => homEquiv' _ _ (const w)) (SingularSimplex.δ_zero_ofPath _))⟩
  refine ⟨S, (CoherentNerve.ofNerve _).app (op ⦋0⦌) (ComposableArrows.mk₀ singularLine.{u}),
    ?_, ?_⟩
  · rw [h0, ← nerve.σ₀_mk₀_eq]
    exact NatTrans.naturality_apply (CoherentNerve.ofNerve _) (SimplexCategory.σ 0).op _
  · rw [h1, h2]
    intro h
    have h' := CoherentNerve.ofNerve_app_injective _ _ h
    apply singularLineConst_zero_ne_one.{u}
    exact (Arrow.mk_inj _ _).1 (congrArg (fun F : ComposableArrows _ 1 =>
      Arrow.mk (F.map' 0 1)) h')

/-- A 2-simplex whose face opposite to the vertex `0` is degenerate and whose other two faces
are different is carried to such a 2-simplex by a map of simplicial sets that is injective on
edges. -/
theorem exists_two_simplex_of_injective {A B : SSet.{u}} (φ : A ⟶ B)
    (hφ : Function.Injective (φ.app (op ⦋1⦌)))
    (h : ∃ (T : A _⦋2⦌) (v : A _⦋0⦌), A.δ 0 T = A.σ 0 v ∧ A.δ 1 T ≠ A.δ 2 T) :
    ∃ (S : B _⦋2⦌) (w : B _⦋0⦌), B.δ 0 S = B.σ 0 w ∧ B.δ 1 S ≠ B.δ 2 S := by
  obtain ⟨T, v, h0, h12⟩ := h
  refine ⟨φ.app _ T, φ.app _ v, ?_, fun h => h12 (hφ ?_)⟩
  · exact (NatTrans.naturality_apply φ (SimplexCategory.δ 0).op T).symm.trans
      ((congrArg (φ.app _) h0).trans (NatTrans.naturality_apply φ (SimplexCategory.σ 0).op v))
  · exact (NatTrans.naturality_apply φ (SimplexCategory.δ 1).op T).trans
      (h.trans (NatTrans.naturality_apply φ (SimplexCategory.δ 2).op T).symm)

end SSet
