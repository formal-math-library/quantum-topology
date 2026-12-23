import Canon.HigherCat.Core
import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.IsoNerveArrows
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.ToComponents

/-!
# Discrete spaces of arrows

The spaces of arrows of the classification diagram of a category are homotopically discrete, and
so are those of every 1-uple simplicial space with Kan levels that receives a levelwise weak
equivalence from it: discreteness passes along weak equivalences and along paths of the ends.

## Main results

* `HigherCat.IsHomotopicallyDiscrete.isWeakEquivalence`: between homotopically discrete simplicial
  sets a bijection of path components is a weak homotopy equivalence.
* `HigherCat.isHomotopicallyDiscrete_homSpace_ofSimplicial_isoNerve`
* `HigherCat.isHomotopicallyDiscrete_homSpace_congr`: moving the ends.
* `HigherCat.isHomotopicallyDiscrete_homSpace_of_isWeakEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

open NUpleSimplicialSpace (ofSimplicial objMap homSpaceMapOfEq)

/-- A map of homotopically discrete simplicial sets that is bijective on path components is a weak
homotopy equivalence. -/
theorem IsHomotopicallyDiscrete.isWeakEquivalence {K L : SSet.{u}}
    (hK : IsHomotopicallyDiscrete K) (hL : IsHomotopicallyDiscrete L) {f : K ⟶ L}
    (h : Function.Bijective (SSet.mapπ₀ f)) : IsWeakEquivalence f := by
  have e : f ≫ discreteHomEquiv.symm (id : SSet.π₀ L → SSet.π₀ L) =
      discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K) ≫ discrete.map (↾(SSet.mapπ₀ f)) := by
    apply discrete_hom_ext
    intro x
    change (discreteHomEquiv.symm id).app (op ⦋0⦌) (f.app _ x) =
      SSet.mapπ₀ f ((discreteHomEquiv.symm id).app (op ⦋0⦌) x)
    rw [discreteHomEquiv_symm_app, discreteHomEquiv_symm_app]
    rfl
  refine IsWeakEquivalence.of_comp_right hL ?_
  rw [e]
  exact hK.comp ((isWeakEquivalence_discrete_map_iff _).2 h)

variable {A Z : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex Z]

/-- The homotopy fibres over two points in one component are homotopically discrete together. -/
theorem isHomotopicallyDiscrete_hoPullback_congr (f : A ⟶ Z) {z z' : Z _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk z') :
    IsHomotopicallyDiscrete (hoPullback f (SSet.const z : Δ[0] ⟶ Z)) ↔
      IsHomotopicallyDiscrete (hoPullback f (SSet.const z' : Δ[0] ⟶ Z)) := by
  induction (SSet.π₀.mk_eq_mk_iff z z').1 h with
  | rel z z' e =>
    obtain ⟨e⟩ := e
    exact (isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
        (isWeakEquivalence_hoPullback_map_const f (SSet.yonedaEquiv.symm e.edge) 0
          ((Category.comp_id _).trans (intervalVertex_zero_comp_edge e).symm))).trans
      (isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
        (isWeakEquivalence_hoPullback_map_const f (SSet.yonedaEquiv.symm e.edge) 1
          ((Category.comp_id _).trans (intervalVertex_one_comp_edge e).symm))).symm
  | refl => exact Iff.rfl
  | symm _ _ e ih => exact (ih ((SSet.π₀.mk_eq_mk_iff _ _).2 e)).symm
  | trans _ _ _ e e' ih ih' =>
    exact (ih ((SSet.π₀.mk_eq_mk_iff _ _).2 e)).trans (ih' ((SSet.π₀.mk_eq_mk_iff _ _).2 e'))

variable {Y : NUpleSimplicialSpace.{u} 1}

/-- The spaces of arrows between ends in the same components are homotopically discrete
together. -/
theorem isHomotopicallyDiscrete_homSpace_congr (kY : ∀ M, SSet.KanComplex (Y.obj M))
    {x x' y y' : Y.Obj} (hx : SSet.π₀.mk x = SSet.π₀.mk x')
    (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    IsHomotopicallyDiscrete (Y.homSpace x y).core ↔
      IsHomotopicallyDiscrete (Y.homSpace x' y').core := by
  let T : (Fin 0 → SimplexCategory)ᵒᵖ := op (zeroIndex 0)
  let d := (Y.map (toZero ((consFunctor 0).obj (⦋0⦌, T.unop))).op).app (op ⦋0⦌)
  have : SSet.KanComplex ((Y.curry _⦋1⦌).obj T) := kY _
  have : SSet.KanComplex ((Y.curry _⦋0⦌).obj T) := kY _
  have : SSet.KanComplex ((Y.curry _⦋0⦌).obj T ⊗ (Y.curry _⦋0⦌).obj T) := kanComplex_tensor _ _
  have : SSet.KanComplex ((Y.curry _⦋0⦌ ⊗ Y.curry _⦋0⦌).obj T) :=
    kanComplex_tensor ((Y.curry _⦋0⦌).obj T) ((Y.curry _⦋0⦌).obj T)
  have e : ∀ a b : Y.Obj, (lift (Y.objPoint a) (Y.objPoint b)).app T =
      (SSet.const ((d a, d b) : ((Y.curry _⦋0⦌).obj T ⊗ (Y.curry _⦋0⦌).obj T) _⦋0⦌) :
        Δ[0] ⟶ (Y.curry _⦋0⦌).obj T ⊗ (Y.curry _⦋0⦌).obj T) := fun a b =>
    SSet.yonedaEquiv.injective rfl
  have push : ∀ {A B : SSet.{u}} (φ : A ⟶ B) {a b : A _⦋0⦌},
      SSet.π₀.mk a = SSet.π₀.mk b → SSet.π₀.mk (φ.app _ a) = SSet.π₀.mk (φ.app _ b) :=
    fun φ _ _ h => (SSet.mapπ₀_mk φ _).symm.trans
      ((congrArg (SSet.mapπ₀ φ) h).trans (SSet.mapπ₀_mk φ _))
  have h := push (Y.map (toZero ((consFunctor 0).obj (⦋0⦌, T.unop))).op) hx
  have h' := push (Y.map (toZero ((consFunctor 0).obj (⦋0⦌, T.unop))).op) hy
  change IsHomotopicallyDiscrete (hoPullback _ ((lift (Y.objPoint x) (Y.objPoint y)).app T)) ↔
    IsHomotopicallyDiscrete (hoPullback _ ((lift (Y.objPoint x') (Y.objPoint y')).app T))
  rw [e, e]
  refine isHomotopicallyDiscrete_hoPullback_congr _ ?_
  have hc : ∀ (c t : ((Y.curry _⦋0⦌).obj T) _⦋0⦌), (SSet.const c :
      (Y.curry _⦋0⦌).obj T ⟶ (Y.curry _⦋0⦌).obj T).app (op ⦋0⦌) t = c := fun c t => by simp
  refine (Eq.trans ?_ ((push (lift (𝟙 _) (SSet.const (d y)) :
      (Y.curry _⦋0⦌).obj T ⟶ (Y.curry _⦋0⦌).obj T ⊗ (Y.curry _⦋0⦌).obj T) h).trans ?_)).trans
    ((push (lift (SSet.const (d x')) (𝟙 _) :
      (Y.curry _⦋0⦌).obj T ⟶ (Y.curry _⦋0⦌).obj T ⊗ (Y.curry _⦋0⦌).obj T) h').trans ?_)
  · exact congrArg SSet.π₀.mk (Prod.ext rfl (hc _ _).symm)
  · exact congrArg SSet.π₀.mk (Prod.ext (hc _ _).symm (hc _ _))
  · exact congrArg SSet.π₀.mk (Prod.ext (hc _ _) rfl)

/-- A levelwise weak equivalence from a space with discrete spaces of arrows makes those of the
target discrete. -/
theorem isHomotopicallyDiscrete_homSpace_of_isWeakEquivalence {F : NUpleSimplicialSpace.{u} 1}
    (φ : F ⟶ Y) (kF : ∀ M, SSet.KanComplex (F.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (hφ : ∀ M, IsWeakEquivalence (φ.app M))
    (hF : ∀ x y : F.Obj, IsHomotopicallyDiscrete (F.homSpace x y).core) (x y : Y.Obj) :
    IsHomotopicallyDiscrete (Y.homSpace x y).core := by
  obtain ⟨c, hc⟩ := (hφ (op (zeroIndex 1))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨d, hd⟩ := (hφ (op (zeroIndex 1))).bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨y', rfl⟩ := SSet.π₀.mk_surjective d
  rw [SSet.mapπ₀_mk] at hc hd
  exact (isHomotopicallyDiscrete_homSpace_congr kY hc hd).1
    ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
      (isWeakEquivalence_homSpaceMapOfEq_app φ (x := x') (x' := y') rfl rfl kF kY hφ
        (op (zeroIndex 0)))).1 (hF x' y'))

variable (C : Type u) [Category.{u} C]

/-- The spaces of arrows of the classification diagram of a category are homotopically
discrete. -/
theorem isHomotopicallyDiscrete_homSpace_ofSimplicial_isoNerve
    (x y : (ofSimplicial.obj (isoNerve C)).Obj) :
    IsHomotopicallyDiscrete ((ofSimplicial.obj (isoNerve C)).homSpace x y).core := by
  let T : (Fin 0 → SimplexCategory)ᵒᵖ := op (zeroIndex 0)
  let W := ofSimplicial.obj (isoNerve C)
  have h' : (lift (W.objPoint x) (W.objPoint y)).app T =
      lift (SSet.const x) (SSet.const y) := by
    have e : ∀ z : W.Obj, (W.objPoint z).app T = SSet.const z := fun z => by
      refine congrArg SSet.const ?_
      exact (NUpleSimplicialSpace.ofSimplicial_objZero (isoNerve C) z)
    rw [← e x, ← e y]
    rfl
  let a : (nerve C) _⦋0⦌ := ComposableArrows.mk₀ (isoNerveObj x)
  let b : (nerve C) _⦋0⦌ := ComposableArrows.mk₀ (isoNerveObj y)
  have ha : ((isoNerveIncl C).app (op ⦋0⦌)).app (op ⦋0⦌) a = x := isoNervePoint_isoNerveObj x
  have hb : ((isoNerveIncl C).app (op ⦋0⦌)).app (op ⦋0⦌) b = y := isoNervePoint_isoNerveObj y
  let S := {e : (nerve C) _⦋1⦌ //
    (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = a ∧
      (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = b}
  have sq := isPullback_isoNerveIncl_app_one C a b (S := S) Subtype.val Subtype.val_injective
    (fun e => ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun h => ⟨⟨e, h⟩, rfl⟩⟩)
    (SSet.stdSimplex.isTerminalObj₀.from _)
  rw [ha, hb] at sq
  have := fibration_lift_isoNerve_map_const C
  have hw := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  change IsHomotopicallyDiscrete (hoPullback _ ((lift (W.objPoint x) (W.objPoint y)).app T))
  rw [h']
  exact (isWeakEquivalence_toComponents_iff_of_isWeakEquivalence hw).1
    (isWeakEquivalence_toComponents_discrete S)

end HigherCat
