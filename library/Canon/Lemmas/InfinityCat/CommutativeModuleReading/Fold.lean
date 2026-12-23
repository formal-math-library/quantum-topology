import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Basic

/-!
# The functor of pairs of a map of modules over the fold

Let `X` be a pair of modules among presentable infinity-categories and `Y` a module, over the same
algebra `B`.  An edge `f` from `X` to `Y` over the active map `⟨2⟩ ⟶ ⟨1⟩` has values at the
semi-inert maps out of `⟨2⟩` and out of `⟨1⟩`.  So it gives functors from the infinity-categories of
`X` at the sets with two marked points to those of `Y` at the sets with one, where the two points
become one.

## Main definitions

* `InfinityCat.SemiInertFrom.mergeMarks`: two marked points become one.
* `InfinityCat.PrLTensor.foldDiagram f`: the infinity-categories of the edge.
* `InfinityCat.PrLTensor.IsFoldFunctor f sT mX mY P`: the functor of pairs `P` is the edge `f`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherTheory

namespace InfinityCat

section Values

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  {m n : ℕ} {x : (commutativeModulesOver q A : SSet.{u}) _⦋n⦌} {σ : ComposableArrows FinPtd.{u} n}
  (h : (commutativeModulesOver.proj q A).app _ x = σ)
  {x' : (commutativeModulesOver q A : SSet.{u}) _⦋m⦌} {σ' : ComposableArrows FinPtd.{u} m}
  (h' : (commutativeModulesOver.proj q A).app _ x' = σ')

/-- The values of a face or degeneracy are values of the simplex. -/
theorem commutativeModulesOver.valuesOver_map (α : ⦋m⦌ ⟶ ⦋n⦌)
    (hx : (commutativeModulesOver q A : SSet.{u}).map α.op x = x') {d : SimplexCategoryᵒᵖ}
    {y : (nerve (SemiInertOver σ)).obj d} {y' : (nerve (SemiInertOver σ')).obj d}
    (hs : (SemiInertOver.toSimplex σ).app d y =
      (SSet.stdSimplex.map α).app d ((SemiInertOver.toSimplex σ').app d y'))
    (ha : (nerveMap (SemiInertOver.toArrows σ)).app d y =
      (nerveMap (SemiInertOver.toArrows σ')).app d y') :
    (commutativeModulesOver.valuesOver x h).app d y =
      (commutativeModulesOver.valuesOver x' h').app d y' := by
  have e : SSet.yonedaEquiv.symm x' = SSet.stdSimplex.map α ≫ SSet.yonedaEquiv.symm x := by
    rw [← hx]
    exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (yonedaEquiv_naturality α _ ▸ congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm))
  have e' : (SSet.yonedaEquiv.symm x).app d ((SemiInertOver.toSimplex σ).app d y) =
      (SSet.yonedaEquiv.symm x').app d ((SemiInertOver.toSimplex σ').app d y') := by
    rw [hs, e]
    rfl
  exact commutativeModules.value_congr (q := q) (congrArg Subtype.val e') ha _

end Values

namespace SemiInertFrom

/-- Of two added points make one. -/
def merge (n : ℕ) : Fin (n + 2) → Option (Fin (n + 1)) :=
  Fin.addCases (fun i => some (Fin.castAdd 1 i)) fun _ => some (Fin.natAdd n 0)

/-- Making one point of two is natural. -/
theorem merge_comp {m n : ℕ} (f : Fin m → MarkedPos (Fin 2) n) (i : Fin (m + 2)) :
    (keepMap id f i).bind (merge n) =
      (merge m i).bind (keepMap (fun _ => 0) fun j => (f j).relabel NMarked.keepBoth) := by
  induction i using Fin.addCases with
  | left i => rcases h : f i with _ | a | j <;>
      simp [merge, keepMap, h, MarkedPos.relabel, NMarked.keepBoth]
  | right i => simp [merge, keepMap]

/-- Over the active map `⟨2⟩ ⟶ ⟨1⟩` the two marked points of a set become one. -/
def mergeMarks : marked.{u} (id : Fin 2 → Fin 2) ⋙ inclStart (f := FinPtd.fold 2) ⟶
    MarkedFin.relabel NMarked.keepBoth ⋙ marked (fun _ => 0) ⋙ inclEnd where
  app x := ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le (1 : Fin 2))
      right := show FinPtd.of.{u} (x.card + 2) ⟶ FinPtd.of (x.card + 1) from merge x.card
      w := funext fun i => (Fin.addCases_right i :
        merge x.card (Fin.natAdd x.card i) = some (Fin.natAdd x.card 0)).symm }
  naturality _ _ f := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (funext fun i => merge_comp f i))

/-- The family of the maps that make one point of the two marked ones, as a family of arrows. -/
noncomputable def mergeArrow : NMarked.{u} (Fin 2) ⟶ (ihom (Δ[1] : SSet.{u})).obj
    (nerve (SemiInertOver (ComposableArrows.mk₁ (FinPtd.fold.{u} 2)))) :=
  MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy mergeMarks)

end SemiInertFrom

/-- The active map in another universe. -/
theorem NFin.fold_edge_eq (n : ℕ) : (NFin.fold.{u + 1} n).edge =
    (ComposableArrows.mk₁ (FinPtd.fold.{u} n) ⋙ FinPtd.changeUniverse : ComposableArrows _ 1) :=
  ComposableArrows.ext₁ rfl rfl (by simp; rfl)

namespace PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  {X Y : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌}
  (hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt 2)
  (hY : (commutativeModulesOver.proj proj.{w, u} B).app _ Y = NFin.pt 1)
  (f : Edge X Y)
  (hf : (commutativeModulesOver.proj proj.{w, u} B).app _ f.edge = (NFin.fold 2).edge)

/-- The infinity-categories of an edge over the active map `⟨2⟩ ⟶ ⟨1⟩`. -/
noncomputable abbrev foldDiagram : SSet.uliftFunctor.{u + 1, u}.obj
    (nerve (SemiInertOver (ComposableArrows.mk₁ (FinPtd.fold.{u} 2)))) ⟶ CatInfty.{u} :=
  valuesDiagram f.edge (hf.trans (NFin.fold_edge_eq 2))

/-- At the maps out of `⟨2⟩` they are those of the source. -/
theorem valuesDiagram_source :
    valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of.{u} 2)) X hX =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap SemiInertFrom.inclStart) ≫ foldDiagram f hf := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg ((inclusion ≫ CatInftyTimes.product).app d) ?_
  exact (commutativeModulesOver.valuesOver_map _ _ (SimplexCategory.δ 1) f.src_eq
    (SSet.stdSimplex.ext _ _ fun _ => congrArg (SimplexCategory.δ (n := 0) 1)
      (Subsingleton.elim (α := Fin 1) 0 _)) rfl).symm

/-- At the maps out of `⟨1⟩` they are those of the target. -/
theorem valuesDiagram_target :
    valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of.{u} 1)) Y hY =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap SemiInertFrom.inclEnd) ≫ foldDiagram f hf := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg ((inclusion ≫ CatInftyTimes.product).app d) ?_
  exact (commutativeModulesOver.valuesOver_map _ _ (SimplexCategory.δ 0) f.tgt_eq
    (SSet.stdSimplex.ext _ _ fun _ => congrArg (SimplexCategory.δ (n := 0) 0)
      (Subsingleton.elim (α := Fin 1) 0 _)) rfl).symm

/-- The part of the elements of the edge over the sets with two marked points. -/
theorem markedDiagram_source : markedDiagram X hX (id : Fin 2 → Fin 2) =
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.marked id) ≫
      nerveMap SemiInertFrom.inclStart) ≫ foldDiagram f hf :=
  congrArg (_ ≫ ·) (valuesDiagram_source hX f hf)

/-- The part of the elements of the edge over the sets with one marked point. -/
theorem markedDiagram_target : markedDiagram Y hY (fun _ : Unit => 0) =
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.marked fun _ : Unit => 0) ≫
      nerveMap SemiInertFrom.inclEnd) ≫ foldDiagram f hf :=
  congrArg (_ ≫ ·) (valuesDiagram_target hY f hf)

/-- The coCartesian edges over the maps that make one point of two. -/
noncomputable abbrev foldArrows : SSet.{u} :=
  coCartesianArrowsOver (catElements.proj (foldDiagram f hf)) SemiInertFrom.mergeArrow

variable {W T : SSet.{u}} (sT : T ⟶ NMarked.{u} Unit)

/-- Let `X` be a pair of modules, whose pairs of objects are `W` by `mX`, and `Y` a module, which is
`T` by `mY`.  The functor `P` of pairs *is the edge* `f` from `X` to `Y` if it agrees with transport
along the maps that make one point of the two marked ones. -/
def IsFoldFunctor (mX : catElements (markedDiagram X hX (id : Fin 2 → Fin 2)) ⟶ W)
    (mY : catElements (markedDiagram Y hY fun _ : Unit => 0) ⟶ T) (P : W ⟶ T) : Prop :=
  ∃ (a : foldArrows f hf ⟶ catElements (markedDiagram X hX (id : Fin 2 → Fin 2)))
    (b : foldArrows f hf ⟶ catElements (markedDiagram Y hY fun _ : Unit => 0)),
    a ≫ partOf (markedDiagram_source hX f hf) = coCartesianArrowsOver.start _ _ ∧
      b ≫ partOf (markedDiagram_target hY f hf) = coCartesianArrowsOver.finish _ _ ∧
        AreNaturallyEquivalentOver sT (a ≫ mX ≫ P) (b ≫ mY)

end PrLTensor

end InfinityCat
