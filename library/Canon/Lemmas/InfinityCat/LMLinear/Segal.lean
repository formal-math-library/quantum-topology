import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.FibreProduct
import Canon.Lemmas.InfinityCat.LMLinear.NerveModels
import Canon.Lemmas.InfinityCat.LMLinear.SegalSections
import Canon.Lemmas.InfinityCat.LMOperad

/-!
# The Segal condition along the diagram of a left module

Let `q` be an infinity-category left tensored over a monoidal one.  Its fibre over an object `s` of
`LM^⊗` is the product of those over the letters of `s`.  So coCartesian sections of `q` over the
maps out of `s` are determined by their values on the maps from `s` to the objects `([n], 0)` and
`([n], 1)` of `Δᵒᵖ × [1]`, and all values occur: `q` is a right Kan extension of its restriction
along `lcutGammaFunctor`.

## Main results

* `InfinityCat.LMLinear.splitsFibreOver_letters`: the letters split the fibres.
* `InfinityCat.LMLinear.descends_toUnder_gammaFunctor`: descent along `lcutGammaFunctor`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite ComplementaryLemmas

attribute [local instance] uliftCategory

namespace InfinityCat.LMLinear

variable {O : SSet.{u}} {q : O ⟶ lmNerve.{u}}

/-- A map of `LM^⊗` that keeps one entry lies over a projection of pointed finite sets. -/
theorem map_eq_proj {x : LM} {c : LM.Color} (f : x ⟶ LM.ofColor c) {i : Fin x.n}
    (hf : (LM.Hom.toAss f).fibre (0 : Fin 1) = [i]) :
    (LM.toAss ⋙ Ass.toFinPointed).map f = FinPointed.proj x.n i := by
  rw [← LM.entry_map]
  refine congrArg Ass.toFinPointed.map (CutArrows.assHom_ext (f := (LM.Hom.toAss f : Ass.Hom x.n 1))
    (g := (LM.Hom.toAss (LM.entry x i) : Ass.Hom x.n 1)) fun j => ?_)
  obtain rfl := Subsingleton.elim (0 : Fin 1) j
  exact hf

/-- **The letters split the fibres** of a left-tensored ∞-category. -/
theorem splitsFibreOver_letters (hq : SSet.IsLeftTensored q) {x : LM} {y : Fin x.n → LM}
    (f : ∀ i, x ⟶ y i) (hy : ∀ i, (y i).n = 1)
    (hf : ∀ i j, (LM.Hom.toAss (f i)).fibre j = [i]) {x' : lmNerve.{u} _⦋0⦌} (hx : x' = lmVertex x)
    {y' : Fin x.n → lmNerve.{u} _⦋0⦌} (e : ∀ i, Edge x' (y' i))
    (he : ∀ i, (e i).edge = lmEdge (f i)) : SplitsFibreOver q e := by
  have h (i) : ∃ c, y i = LM.ofColor c := by
    have h := hy i
    generalize y i = z at h
    obtain ⟨m, c⟩ := z
    obtain rfl : m = 1 := h
    exact ⟨c (0 : Fin 1), congrArg (LM.mk 1) (funext fun j => congrArg c (Subsingleton.elim _ _))⟩
  choose c hc using h
  obtain rfl : y = fun i => LM.ofColor (c i) := funext hc
  have h (i) := map_eq_proj (f i) (hf i (0 : Fin 1))
  have hp (i) : lmProj.{u}.app _ (e i).edge = finStarEdge (FinPointed.proj x.n i) := by
    rw [he]
    exact congrArg ULift.up ((NerveOperads.nerveMap_mk₁ (LM.toAss ⋙ Ass.toFinPointed) (f i)).trans
      (congrArg _ (h i)))
  refine TensorFunctor.exists_isEquivalence_pi_lift (isLeftTensored_iff_isOMonoidal.1 hq)
    (n := x.n) (hx ▸ congrArg ULift.up (ComposableArrows.ext₀ rfl)) fun i =>
      ⟨⟨?_, ?_⟩, (e i).src_eq, (e i).tgt_eq, hp i⟩
  · rw [hp]
    exact FinPointed.inert_proj x.n i
  · rw [he]
    exact isCocartesianEdge_uliftFunctor_nerveMap (LM.toAss ⋙ Ass.toFinPointed) (f i)
      (LM.isCoCartesian_of_inert (f i) (h i ▸ FinPointed.inert_proj x.n i))

/-- The category of maps out of an object of `LM^⊗`, in two models. -/
def underIso (s : LM) : (nerve (Under (ULift.up.{u} s)) : SSet.{u}) ≅
    nerve (Under ((AsSmall.up : LM ⥤ AsSmall.{u} LM).obj s)) where
  hom := { app := fun _ => ↾fun x => x ⋙
    { obj := fun y => Under.mk (Y := (AsSmall.up : LM ⥤ AsSmall.{u} LM).obj y.right.down) ⟨y.hom⟩
      map := fun f => Under.homMk ⟨f.right⟩ (ULift.ext _ _ (Under.w f)) } }
  inv := { app := fun _ => ↾fun x => x ⋙
    { obj := fun y => Under.mk (Y := ULift.up.{u} (AsSmall.down.obj y.right)) y.hom.down
      map := fun f => Under.homMk (AsSmall.down.map f.right) (congrArg ULift.down (Under.w f)) } }

/-- The category of maps from an object of `LM^⊗` to the diagram of a left module, in two models. -/
def structuredArrowIso (s : LM) :
    (nerve (StructuredArrow (ULift.up.{u} s) gammaFunctor.{u}) : SSet.{u}) ≅
      nerve (StructuredArrow ((AsSmall.up : LM ⥤ AsSmall.{u} LM).obj s)
        CutArrows.smallGamma.{u}) where
  hom := { app := fun _ => ↾fun x => x ⋙
    { obj := fun y => StructuredArrow.mk (Y := AsSmall.up.obj y.right.down) ⟨y.hom⟩
      map := fun f => StructuredArrow.homMk ⟨f.right⟩ (ULift.ext _ _ (StructuredArrow.w f)) } }
  inv := { app := fun _ => ↾fun x => x ⋙
    { obj := fun y => StructuredArrow.mk (Y := ULift.up (AsSmall.down.obj y.right)) y.hom.down
      map := fun f => StructuredArrow.homMk (AsSmall.down.map f.right)
        (congrArg ULift.down (StructuredArrow.w f)) } }

/-- The two models agree over the maps out of the object. -/
theorem structuredArrowIso_comp (s : LM) : nerveMap (StructuredArrow.toUnder _ gammaFunctor.{u}) ≫
    (underIso s).hom = (structuredArrowIso s).hom ≫
      nerveMap (StructuredArrow.toUnder _ CutArrows.smallGamma.{u}) :=
  rfl

/-- **Sections under an object of `LM^⊗` are given by the diagram of a left module**: coCartesian
sections of a left-tensored ∞-category over the maps out of `s` descend to the maps from `s` to the
values of `lcutGammaFunctor`. -/
theorem descends_toUnder_gammaFunctor (hq : SSet.IsLeftTensored q) (s : ULift.{u} LM) :
    MarkedPair.Descends q (nerveMap (Under.forget s) ≫ lmNerveIso.hom)
      (nerveMap (StructuredArrow.toUnder s gammaFunctor.{u})) := by
  obtain ⟨s⟩ := s
  have hq' := TensorFunctor.isCoCartesianFibration (isLeftTensored_iff_isOMonoidal.1 hq)
  let v := (underIso s).inv ≫ nerveMap (Under.forget (ULift.up.{u} s)) ≫ lmNerveIso.hom
  let T := StructuredArrow.toUnder ((AsSmall.up : LM ⥤ AsSmall.{u} LM).obj s)
    CutArrows.smallGamma.{u}
  have h : MarkedPair.Descends q v (nerveMap T) := by
    refine MarkedPair.Descends.of_comp_right (CutArrows.descends_letters hq' (nerveMap T ≫ v)
      fun x y a hy ha => splitsFibreOver_letters hq
        (fun i => lcutGammaFunctor.map (a i).hom.right) hy ha ?_ _ fun i => ?_) ?_
    · exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    · exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    · refine (congrArg (MarkedPair.Descends q v)
        (nerveMap_discreteFunctor_comp (CutArrows.smallLetter s) T)).mpr
          (MarkedPair.descends_discrete_of_isInitial hq'
            (Under.mkIdInitial (X := (AsSmall.up : LM ⥤ AsSmall.{u} LM).obj s))
            (c := fun i => T.obj (CutArrows.smallLetter s ⟨i⟩))
            (fun i => Under.homMk (CutArrows.smallLetter.{u} s ⟨i⟩).hom (Category.id_comp _)) v
            (splitsFibreOver_letters hq (fun i => (CutArrows.letter i).obj.hom)
              (fun i => CutArrows.isLetter_letter i) CutArrows.fibre_letter ?_ _ fun i => ?_))
      · exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
      · exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h' : MarkedPair.Descends q v ((structuredArrowIso s).hom ≫ nerveMap T) :=
    h.comp (MarkedPair.descends_of_isIso hq'.1 _)
  have e : (underIso s).hom ≫ v = nerveMap (Under.forget (ULift.up.{u} s)) ≫ lmNerveIso.hom :=
    Iso.hom_inv_id_assoc _ _
  exact e ▸ MarkedPair.Descends.of_comp_left (MarkedPair.descends_of_isIso hq'.1 (underIso s).hom)
    ((congrArg (MarkedPair.Descends q v) (structuredArrowIso_comp s)).mpr h')

end InfinityCat.LMLinear
