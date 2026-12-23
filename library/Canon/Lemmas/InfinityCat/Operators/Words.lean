import Canon.Lemmas.HigherCat.SlicePowerMap
import Canon.Lemmas.InfinityCat.CartesianUnit
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.Operators.Insertion
import Canon.Lemmas.InfinityCat.Operators.Pointwise
import Canon.Lemmas.InfinityCat.Proofs.WordLimits

/-!
# Words of algebras in the homotopy category of operators

The value of an algebra at a word consists of the values at its letters.  So it consists of the
value at the word without its last letter, and the value at this letter.  For a family of algebras
the same holds in the category of families.

## Main definitions and results

* `InfinityCat.Operators.pointwiseDiagram`: a family of diagrams as one diagram.
* `InfinityCat.Operators.isSplit_word`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat.Operators

section Families

variable (C : SymmetricMonoidalInfinityCategory.{u}) {B K : SSet.{u}} {b : B ⟶ NFin.{u}}
  {Φ : B ⊗ K ⟶ C.total}

/-- A family of diagrams over one map to the base, as a diagram of families. -/
def pointwiseDiagram (h : Φ ≫ C.proj = fst _ _ ≫ b) : B ⟶ (pointwise C K).total :=
  (isPullback_pointwise C K).lift (curry ((β_ K B).hom ≫ Φ)) b (by
    rw [← MonoidalClosed.curry_natural_right, Category.assoc, h, ←
      MonoidalClosed.curry_natural_left]
    refine congrArg curry ?_
    rw [whiskerLeft_snd]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) (braiding_hom_fst K B)))

variable {C} (h : Φ ≫ C.proj = fst _ _ ≫ b)

/-- It lies over the given map. -/
theorem pointwiseDiagram_proj : pointwiseDiagram C h ≫ (pointwise C K).proj = b :=
  (isPullback_pointwise C K).lift_snd _ _ _

/-- Its values are the members of the family. -/
theorem pointwiseDiagram_fun : pointwiseDiagram C h ≫ pointwiseFun C K = curry ((β_ K B).hom ≫ Φ) :=
  (isPullback_pointwise C K).lift_fst _ _ _

/-- Its edges are coCartesian if those of the members are. -/
theorem isCoCartesianEdge_pointwiseDiagram {e : B _⦋1⦌}
    (he : ∀ k : K _⦋0⦌, IsCoCartesianEdge C.proj (Φ.app _ (e, K.σ 0 k))) :
    IsCoCartesianEdge (pointwise C K).proj ((pointwiseDiagram C h).app _ e) := by
  refine isCoCartesianEdge_pointwise C K _ fun k => ?_
  have e₁ : (pointwiseFun C K).app _ ((pointwiseDiagram C h).app _ e) =
      (curry ((β_ K B).hom ≫ Φ)).app _ e :=
    congrArg (fun f => f.app (op ⦋1⦌) e) (pointwiseDiagram_fun h)
  have e₂ : K ◁ curry ((β_ K B).hom ≫ Φ) ≫ (ihom.ev K).app C.total = (β_ K B).hom ≫ Φ :=
    (MonoidalClosed.uncurry_eq _).symm.trans (MonoidalClosed.uncurry_curry _)
  rw [e₁]
  exact (congrArg (fun f : K ⊗ B ⟶ C.total => IsCoCartesianEdge C.proj
    (f.app (op ⦋1⦌) (K.σ 0 k, e))) e₂).mpr (he k)

end Families

variable {I : Fin 1 → SimplexCategory} {k : ℕ}

/-- The word without its last letter. -/
abbrev restWord (ω : (DeltaN.of.{u} fun _ : Fin 1 => ⦋k + 1⦌) ⟶ DeltaN.of I) :
    (DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌) ⟶ DeltaN.of I :=
  (fun _ => SimplexCategory.δ (Fin.last (k + 1)) :
    (DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋k + 1⦌) ≫ ω

/-- The word without its last letter, as a part. -/
def restHom (ω : (DeltaN.of.{u} fun _ : Fin 1 => ⦋k + 1⦌) ⟶ DeltaN.of I) :
    Over.mk (restWord ω) ⟶ Over.mk ω :=
  Over.homMk _ rfl

/-- A letter of a word, as a part. -/
def letterPart {J : Fin 1 → SimplexCategory} (ω : DeltaN.of.{u} J ⟶ DeltaN.of I)
    (c : DeltaN.Cell J) : Over.mk (DeltaN.cellHom J c ≫ ω) ⟶ Over.mk ω :=
  Over.homMk (DeltaN.cellHom J c) rfl

/-- The edges that pick out one point, with the points numbered in another way. -/
theorem rho_edge_eq {m n : ℕ} (h : m = n) {j : Fin m} {i : Fin n} (hj : (j : ℕ) = i) :
    (NFin.rho.{u} m j).edge = (NFin.rho n i).edge := by
  subst h
  rw [Fin.ext hj]

variable (D : SymmetricMonoidalInfinityCategory.{u}) {Ψ : NDelta.over.{u} I ⟶ D.total}
  (hΨ : Ψ ≫ D.proj = NDelta.overProj I ≫ NDelta.cut 1)
  (hi : ∀ e : (NDelta.over.{u} I) _⦋1⦌, NDelta.IsInertEdge ((NDelta.overProj I).app _ e) →
    IsCoCartesianEdge D.proj (Ψ.app _ e))
include hΨ hi

/-- The letters of a word form a tuple. -/
theorem isOperatorTuple_letters (ω : (DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌) ⟶ DeltaN.of I) :
    IsOperatorTuple (homotopyIndex D.proj) fun i : Fin k =>
      (nerveHoFunctor Ψ).map (letterPart ω fun _ => i).op := by
  intro i
  let e := (nerve.edgeMk (letterPart ω fun _ => i).op).map Ψ
  have he : (NDelta.overProj I).app _ (nerve.edgeMk (letterPart ω fun _ => i).op).edge =
      (NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋k⦌) fun _ => i).edge :=
    letterEdge_proj (Over.mk ω) _
  have hin : NDelta.IsInertEdge ((NDelta.overProj I).app _
      (nerve.edgeMk (letterPart ω fun _ => i).op).edge) := by
    rw [he]
    exact fun k i => by fin_cases i <;> simp [NDelta.cellEdge] <;> rfl
  refine (isUniversalArrow_edgeClass D (e := e) (hi _ hin)).isStronglyCocartesian
    (isHomLift_homMk (projNerve D) e _ ?_)
  have h₁ := congrArg (fun f => f.app (op ⦋1⦌) (nerve.edgeMk (letterPart ω fun _ => i).op).edge) hΨ
  refine Eq.trans h₁ ((congrArg ((NDelta.cut.{u} 1).app _) he).trans ?_)
  rw [NDelta.cut_cellEdge_edge]
  exact rho_edge_eq (by simp [DeltaN.numCells]) (by simp [DeltaN.cellEquiv_val])

/-- The letters of a word form a tuple, written in any way. -/
theorem isOperatorTuple_letters_of_eq (ω : (DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌) ⟶ DeltaN.of I)
    {ξ : Fin k → (DeltaN.corolla.{u} 1 ⟶ DeltaN.of I)}
    (h : ∀ i, DeltaN.cellHom (fun _ : Fin 1 => ⦋k⦌) (fun _ => i) ≫ ω = ξ i) :
    IsOperatorTuple (homotopyIndex D.proj) fun i => (nerveHoFunctor Ψ).map
      (Over.homMk (U := Over.mk (ξ i)) (V := Over.mk ω)
        (DeltaN.cellHom (fun _ : Fin 1 => ⦋k⦌) fun _ => i) (h i)).op := by
  obtain rfl := funext h
  exact isOperatorTuple_letters D hΨ hi ω

omit hi in
/-- A word lies over its number of letters. -/
theorem homotopyIndex_obj_word (ω : (DeltaN.of.{u} fun _ : Fin 1 => ⦋k⦌) ⟶ DeltaN.of I) :
    (homotopyIndex D.proj).obj ((nerveHoFunctor Ψ).obj (op (Over.mk ω))) = FinPtd.of k := by
  have h₁ := congrArg (fun f => f.app (op ⦋0⦌) (wordVertex (Over.mk ω))) hΨ
  have h₂ : (NDelta.cut.{u} 1).app _ ((NDelta.overProj I).app _ (wordVertex (Over.mk ω))) =
      NFin.pt (DeltaN.numCells fun _ : Fin 1 => ⦋k⦌) := ComposableArrows.ext₀ rfl
  refine (congrArg nerveEquiv (Eq.trans h₁ h₂)).trans ?_
  exact (nerveEquiv.apply_symm_apply _).trans (congrArg FinPtd.of (by simp [DeltaN.numCells]))

/-- **The value at a word** consists of the value at the word without its last letter and the value
at this letter. -/
theorem isSplit_word (ω : (DeltaN.of.{u} fun _ : Fin 1 => ⦋k + 1⦌) ⟶ DeltaN.of I) :
    IsSplit (homotopyIndex D.proj) ((nerveHoFunctor Ψ).map (restHom ω).op)
      ((nerveHoFunctor Ψ).map (letterPart ω fun _ => Fin.last k).op) := by
  have hP := isOperatorCategory_homotopyIndex D
  have e (i : Fin k) : DeltaN.cellHom (fun _ : Fin 1 => ⦋k⦌) (fun _ => i) ≫ restWord ω =
      DeltaN.cellHom (fun _ : Fin 1 => ⦋k + 1⦌) (fun _ => i.castSucc) ≫ ω := by
    rw [← Category.assoc]
    refine congrArg (· ≫ ω) (funext fun j => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x => ?_)))
    fin_cases x
    · exact Fin.succAbove_last_apply _
    · exact (Fin.succAbove_last_apply _).trans (Fin.succ_castSucc i).symm
  refine isSplit_of_tuples hP (isOperatorTuple_letters D hΨ hi ω) (homotopyIndex_obj_word D hΨ ω)
    (isOperatorTuple_letters_of_eq D hΨ hi (restWord ω) e)
    (homotopyIndex_obj_word D hΨ (restWord ω)) _ fun i => ?_
  rw [← Functor.map_comp, ← op_comp]
  refine congrArg (fun f => (nerveHoFunctor Ψ).map (Quiver.Hom.op f)) (Over.OverMorphism.ext ?_)
  exact funext fun j => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
    fin_cases x
    · exact Fin.succAbove_last_apply _
    · exact (Fin.succAbove_last_apply _).trans (Fin.succ_castSucc i).symm))

end InfinityCat.Operators

end
