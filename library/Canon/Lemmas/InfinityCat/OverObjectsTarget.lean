/-
Objects over an object and functors of the target.
-/
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingAction
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.LocalObjects.OverContraction
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CommaSquares

/-!
# Objects over an object after a functor

Let `F` be a functor from `C` to `D` and `S` one from `D` to `E`.  If `S` is a weak homotopy
equivalence on the spaces of arrows from the values of `F` to an object `d`, then the objects of `C`
over `d` are those over the image of `d`, up to equivalence.  For both are right fibrations over
`C`, and a map of right fibrations that is an equivalence on the fibres is one.

## Main results

* `InfinityCat.LiftsHomotopiesFromOne.isEquivalence_of_fibres`: maps of right fibrations.
* `InfinityCat.overObjects.isEquivalence_mapSquare`: objects over an object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {B X Y M M' : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

/-- The opposite of a fibre is the fibre of the opposite map. -/
theorem isPullback_op_fibre {i : M ⟶ X} {b : B _⦋0⦌}
    (h : IsPullback i (stdSimplex.isTerminalObj₀.from M) p (SSet.const b)) :
    IsPullback (opFunctor.map i) (stdSimplex.isTerminalObj₀.from (opFunctor.obj M))
      (opFunctor.map p) (SSet.const (opObjEquiv.symm b)) := by
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  refine (h.map opFunctor).of_iso (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
    (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) ?_
  ext d x
  rfl

/-- A map of quasicategories is an equivalence if its opposite is. -/
theorem IsEquivalence.of_op [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y}
    (hf : IsEquivalence (opFunctor.map f)) : IsEquivalence f := by
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj Y) := hf.op.2.1
  have h := hf.op.comp (isEquivalence_of_isIso (opFunctorCompOpFunctorIso.hom.app Y))
  have e : (opFunctor ⋙ opFunctor).map f ≫ _ = _ := opFunctorCompOpFunctorIso.hom.naturality f
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj X) := hf.op.1
  exact (isEquivalence_of_isIso (opFunctorCompOpFunctorIso.hom.app X)).of_comp_left (e ▸ h)

/-- A map over the base is a weak homotopy equivalence on a fibre if it is one on other models of
the fibre. -/
theorem isWeakEquivalence_overFibreMap_of_isPullback {P Q : Over B} {f : P ⟶ Q} {b : B _⦋0⦌}
    {i : M ⟶ P.left} {i' : M' ⟶ Q.left} {m : M ⟶ M'}
    (hi : IsPullback i (stdSimplex.isTerminalObj₀.from M) P.hom (SSet.const b))
    (hi' : IsPullback i' (stdSimplex.isTerminalObj₀.from M') Q.hom (SSet.const b))
    (hm : i ≫ f.left = m ≫ i') (hw : HigherCat.IsWeakEquivalence m) :
    HigherCat.IsWeakEquivalence (overFibreMap f b) := by
  have key : hi.isoPullback.hom ≫ overFibreMap f b = m ≫ hi'.isoPullback.hom := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, pullback.lift_fst, hi'.isoPullback_hom_fst,
      hi.isoPullback_hom_fst_assoc, hm]
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso hi.isoPullback.hom) ?_
  rw [key]
  exact hw.comp (HigherCat.isWeakEquivalence_of_isIso _)

/-- **Right fibrations over a quasicategory.**  A map over the base that is a weak homotopy
equivalence of the fibres is an equivalence. -/
theorem LiftsHomotopiesFromOne.isEquivalence_of_fibres [Quasicategory B]
    (hp : LiftsHomotopiesFromOne p) (hq : LiftsHomotopiesFromOne q) {f : X ⟶ Y} (hf : f ≫ q = p)
    (h : ∀ b : B _⦋0⦌, ∃ (M M' : SSet.{u}) (_ : KanComplex M) (_ : KanComplex M') (i : M ⟶ X)
      (i' : M' ⟶ Y) (m : M ⟶ M'),
        IsPullback i (stdSimplex.isTerminalObj₀.from M) p (SSet.const b) ∧
        IsPullback i' (stdSimplex.isTerminalObj₀.from M') q (SSet.const b) ∧
        i ≫ f = m ≫ i' ∧ HigherCat.IsWeakEquivalence m) : IsEquivalence f := by
  have := hp.quasicategory
  have := hq.quasicategory
  have := SSet.JoyalHorn.quasicategory_op (S := B)
  have := SSet.JoyalHorn.quasicategory_op (S := X)
  have := SSet.JoyalHorn.quasicategory_op (S := Y)
  let F : Over.mk (opFunctor.map p) ⟶ Over.mk (opFunctor.map q) := Over.homMk (opFunctor.map f)
    ((opFunctor.map_comp f q).symm.trans (congrArg opFunctor.map hf))
  have hF : IsEquivalenceOver (opFunctor.map p) (opFunctor.map q) (opFunctor.map f) := by
    refine isEquivalenceOver_of_isWeakEquivalence_fibres hp.leftFibrations_op hq.leftFibrations_op
      F fun b => ?_
    obtain ⟨M, M', _, _, i, i', m, hi, hi', hm, hw⟩ := h (opObjEquiv b)
    exact isWeakEquivalence_overFibreMap_of_isPullback (isPullback_op_fibre hi)
      (isPullback_op_fibre hi') ((opFunctor.map_comp i f).symm.trans
        ((congrArg opFunctor.map hm).trans (opFunctor.map_comp m i')))
      (isHomotopyEquivalence_op (isHomotopyEquivalence_of_isWeakEquivalence hw)).isWeakEquivalence
  exact hF.isEquivalence.of_op

namespace overObjects

open FurtherTheory.AnimatedEquivalence (push family_push)

variable {C D E : SSet.{u}} {F : C ⟶ D} {F' : C ⟶ E} {S : D ⟶ E} {d : D _⦋0⦌} {e : E _⦋0⦌}

/-- The arrows from the value at an object, as objects over their target. -/
def ofMapSpace (F : C ⟶ D) (d : D _⦋0⦌) (c : C _⦋0⦌) :
    SSet.mapSpace D (F.app _ c) d ⟶ overObjects F d :=
  mk (SSet.const c) (MapSpace.family (𝟙 _))
    ((MapSpace.ι₀_family _).trans (SSet.const_comp _ _).symm) (MapSpace.ι₁_family _)

/-- The arrows from the value at an object are the fibre over this object. -/
theorem isPullback_ofMapSpace (F : C ⟶ D) (d : D _⦋0⦌) (c : C _⦋0⦌) :
    IsPullback (ofMapSpace F d c) (stdSimplex.isTerminalObj₀.from _) (base F d) (SSet.const c) := by
  have hb : ofMapSpace F d c ≫ base F d = SSet.const c := mk_base _ _ _ _
  have hf : ∀ {Z : SSet.{u}} (φ : Z ⟶ SSet.mapSpace D (F.app _ c) d),
      homotopy (φ ≫ ofMapSpace F d c) = MapSpace.family φ := fun φ => by
    rw [homotopy_comp, ofMapSpace, homotopy_mk, ← MapSpace.family_comp, Category.comp_id]
  have hs : ∀ s : PullbackCone (base F d) (SSet.const (X := Δ[0]) c),
      s.fst ≫ base F d = SSet.const c := fun s => s.condition.trans (SSet.comp_const _ _)
  have key : ∀ s : PullbackCone (base F d) (SSet.const (X := Δ[0]) c),
      ∃ φ : s.pt ⟶ SSet.mapSpace D (F.app _ c) d, MapSpace.family φ = homotopy s.fst := fun s =>
    MapSpace.exists_family_eq _ (by rw [ι₀_homotopy, hs, SSet.const_comp]) (ι₁_homotopy _)
  refine ⟨⟨hb.trans (SSet.comp_const _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (key s).choose) (fun s => hom_ext ?_ ?_)
      (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ => ?_⟩⟩
  · rw [Category.assoc, hb, SSet.comp_const, hs]
  · rw [hf, (key s).choose_spec]
  · exact MapSpace.hom_ext_family ((hf m).symm.trans ((congrArg homotopy hm).trans
      (key s).choose_spec.symm))

/-- **Another target.**  A functor that is a weak homotopy equivalence on the spaces of arrows to
`d` from the values of `F` gives an equivalence of the objects over `d`. -/
theorem isEquivalence_mapSquare [Quasicategory C] [Quasicategory D] [Quasicategory E]
    (h : F ≫ S = 𝟙 C ≫ F') (hd : S.app _ d = e)
    (hS : ∀ (c : C _⦋0⦌) (hc : S.app _ (F.app _ c) = F'.app _ c),
      HigherCat.IsWeakEquivalence (push S hc hd)) : IsEquivalence (mapSquare (𝟙 C) S h hd) := by
  have hb : mapSquare (𝟙 C) S h hd ≫ base F' e = base F d := by
    rw [mapSquare, mk_base, Category.comp_id]
  refine (liftsHomotopiesFromOne_base F d).isEquivalence_of_fibres
    (liftsHomotopiesFromOne_base F' e) hb fun c => ?_
  have hc : S.app _ (F.app _ c) = F'.app _ c :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) c
  refine ⟨_, _, underObjects.kanComplex_mapSpace _ _, underObjects.kanComplex_mapSpace _ _,
    _, _, push S hc hd, isPullback_ofMapSpace F d c, isPullback_ofMapSpace F' e c, ?_, hS c hc⟩
  refine hom_ext ?_ ?_
  · rw [Category.assoc, hb, Category.assoc, ofMapSpace, ofMapSpace, mk_base, mk_base,
      SSet.comp_const]
  · rw [homotopy_comp_mapSquare, homotopy_comp, ofMapSpace, ofMapSpace, homotopy_mk, homotopy_mk,
      ← MapSpace.family_comp, Category.comp_id, ← Category.id_comp (push S hc hd), family_push]

end overObjects

end InfinityCat
