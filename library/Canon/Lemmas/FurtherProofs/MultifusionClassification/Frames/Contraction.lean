/-
Representations of algebroids contract if they have a model.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Pull
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Determined
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Models
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.CentralLift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Endomorphisms
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Contexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Strict

/-!
# Models contract representations

A model of the representations of some algebroids relates each of them to one representation.  The
pairs that belong together are a Morita context, and they map to both sides of the relation.  These
are two natural transformations which connect the identity functor with a constant functor.

## Main definitions

* `RepresentationModel.pairs M W`: the Morita context of pairs.
* `RepresentationModel.pairsFunctor M`: these contexts as representations.

## Main results

* `isEquivalence_map_of_corner`: a strict functor out of a Morita context is an equivalence on
  1-morphisms if it is one at one object.
* `RepresentationModel.contracts`: the representations contract.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion Limits TensorCat

namespace FurtherProofs.MultifusionClassification

open ShortProofs.HigherFusion
open LinearGrayCat.Functor (IsWeakEquivalence)

/-! ### Strict functors -/

section

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j : ι}

open Bicategory in
/-- Strict functors that are equivalences on 1-morphisms reflect evaluations. -/
theorem IsEvaluation.of_map (Φ : D ⟶ D')
    (hΦ : ∀ i j x y, ((Φ.fn i j).map x y).IsEquivalence) {x : D.hom i j} {y : D.hom j i}
    (p : D.tensor y x ⟶ D.unit j)
    (h : IsEvaluation D' (Φ.obj i j x) (Φ.obj j i y) (arr (((Φ.fn j j).map _ _).obj p))) :
    IsEvaluation D x y (arr p) := by
  obtain ⟨ev, coev, he, ⟨a⟩, ⟨b⟩⟩ := h
  let F₁ := (Φ.fn j j).map (D.tensor y x) (D.unit j)
  let F₂ := (Φ.fn i i).map (D.unit i) (D.tensor x y)
  obtain ⟨coev', ⟨c⟩⟩ := Functor.EssSurj.mem_essImage (F := F₂)
    (castArr coev (Φ.obj_unit i).symm (Φ.obj_tensor x y).symm)
  let e' : castArr (F₁.obj p) (Φ.obj_tensor y x) (Φ.obj_unit j) ≅ ev :=
    castIso (Iso.refl (F₁.obj p)) (by simp) he.symm
  let c' : castArr (F₂.obj coev') (Φ.obj_unit i) (Φ.obj_tensor x y) ≅ coev :=
    castIso c (by simp) (by simp)
  refine ⟨p, coev', rfl, ⟨((Φ.fn i j).map x x).preimageIso (castIso (whiskerLeftIso _
    (whiskerRightIso (((D'.right _).map _ _).mapIso c') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _
      (whiskerRightIso (((D'.left _).map _ _).mapIso e') _))) ≪≫ a) ?_ ?_)⟩,
    ⟨((Φ.fn j i).map y y).preimageIso (castIso (whiskerLeftIso _
    (whiskerRightIso (((D'.left _).map _ _).mapIso c') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _
      (whiskerRightIso (((D'.right _).map _ _).mapIso e') _))) ≪≫ b) ?_ ?_)⟩⟩
  · simp
    rw [mapArr_hcomp _ (D.tensor_assoc x y x), mapArr_rightArr, mapArr_leftArr]
    rfl
  · exact (congrArg arr ((Φ.fn i j).map_id x)).symm
  · simp
    rw [mapArr_hcomp _ (D.tensor_assoc y x y).symm, mapArr_rightArr, mapArr_leftArr]
    rfl
  · exact (congrArg arr ((Φ.fn j i).map_id y)).symm

/-- Strict functors that are faithful on 2-morphisms preserve objects that are not zero. -/
theorem not_isZero_obj (Φ : D ⟶ D') {x : D.hom i j} (h : ((Φ.fn i j).map x x).Faithful)
    (hx : ¬ IsZero (𝟙 x)) : ¬ IsZero (𝟙 (Φ.obj i j x)) := fun h₀ => hx <| by
  refine isZero_of_isZero_map (Φ.fn i j) ?_
  rw [(Φ.fn i j).map_id]
  exact h₀

/-- Pairs of 1-morphisms are equal, with their ends, if both members are. -/
theorem GrayRelation.arr_eq {R : GrayRelation D D'} {a b a' b' : R.pairs i j} {f : a ⟶ b}
    {f' : a' ⟶ b'} (ha : a = a') (hb : b = b')
    (h₁ : arr (PairPredicates.Hom.fst f) = arr (PairPredicates.Hom.fst f'))
    (h₂ : arr (PairPredicates.Hom.snd f) = arr (PairPredicates.Hom.snd f')) : arr f = arr f' := by
  subst ha hb
  exact congrArg arr (PairPredicates.Hom.ext (eq_of_arr h₁) (eq_of_arr h₂))

/-- Pairs of objects with a first member that is not zero are not zero. -/
theorem GrayRelation.not_isZero {R : GrayRelation D D'} {a : R.pairs i j}
    (h : ¬ IsZero (𝟙 (PairPredicates.Obj.fst a))) :
    ¬ IsZero (𝟙 a) := fun h₀ => h <| (IsZero.iff_id_eq_zero _).2
  (show 𝟙 (𝟙 (PairPredicates.Obj.fst a)) = 0 from (IsZero.iff_id_eq_zero (𝟙 a)).1 h₀)

end

/-- Morphisms that have the same strict functor and agree after a morphism that is faithful on
2-morphisms are equal. -/
theorem hom_ext_of_faithful {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
    {X Y Z : CentralCat.{w, u} k ι E} (Ψ : Y ⟶ Z)
    (hΨ : ∀ i j x y, ((Ψ.functor.fn i j).map x y).Faithful) {f g : X ⟶ Y}
    (h : f.functor = g.functor) (h' : f ≫ Ψ = g ≫ Ψ) : f = g := by
  refine Cells.centralHom_ext h fun i e => Cells.cell_of_mapFun (Ψ.functor.fn i i) (hΨ i i) rfl rfl
    (by rw [h]) HEq.rfl (Cells.mul_cell_cancel (Cells.compatIso Ψ i e) ?_)
  rw [← Cells.cell_compatIso_comp, ← Cells.cell_compatIso_comp, h']

/-- A strict functor out of a Morita context is an equivalence on 1-morphisms if it is one on the
endomorphisms of one object. -/
theorem isEquivalence_map_of_corner {k : Type u} [Field k] {n : ℕ}
    {X : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1} (hX : InvertibleContext k X) {ι : Type}
    {D : LinearGrayCat.{u, u} k ι} {F : Fin (n + 1) → ι}
    (Φ : LinearGrayCat.Functor X.toGrayCat D F) (o : Fin (n + 1))
    (h : ∀ r s : X.toGrayCat.hom o o, ((Φ.fn o o).map r s).IsEquivalence) (i j : Fin (n + 1))
    (x y : X.toGrayCat.hom i j) : ((Φ.fn i j).map x y).IsEquivalence :=
  isEquivalence_map_of_generates (Φ.fn i j)
    (WittInvertible.generates_tensor hX i o j)
    (fun x y => have h := (hX.isFiniteSemisimple i j x y).1
      ⟨h.toHasFiniteBiproducts, h.toIsIdempotentComplete⟩)
    (fun p _ => CoherentSections.isEquivalence_map_of_endomorphisms Φ hX.hasDuals h p.1 p.2 _) x y

/-! ### Pairs -/

namespace RepresentationModel

variable {k : Type u} [Field k] {n : ℕ} {z : BimoduleContext k 0}
  {m : Fin n → RealizedAlgebroid z} (M : RepresentationModel m) (W : Representation m)

/-- The pair of the frames with one name. -/
def frameObj (j : Fin n) (g : (m j).index) : (M.rel W).P.Obj j.succ 0 :=
  ⟨(W.frame j g).obj, (M.base.frame j g).obj, M.obj_frame W j g⟩

/-- The pair of the duals of the frames with one name. -/
def frameDual (j : Fin n) (g : (m j).index) : (M.rel W).P.Obj 0 j.succ :=
  ⟨(W.frame j g).dual, (M.base.frame j g).dual, M.obj_dual W j g⟩

/-- Every object of the context has a pair over the object `0` that is not zero. -/
theorem exists_not_isZero (i : Fin (n + 1)) :
    ∃ a : (M.rel W).P.Obj i 0, ¬ IsZero (𝟙 a.fst) := by
  refine Fin.cases ⟨(M.rel W).unitObj 0, ?_⟩ (fun j => ?_) i
  · have := W.context.isInvertible.isFusion 0
    have := IsFusion.simple_unit k ((gray W.context).EndUnit 0)
    exact Simple.not_isZero (MonoidalCategory.tensorUnit ((gray W.context).EndUnit 0))
  · obtain ⟨g⟩ := (m j).nonempty
    exact ⟨M.frameObj W j g, (W.frame j g).2.2⟩

/-- The first members of pairs are a weak equivalence. -/
theorem isWeakEquivalence_fst : IsWeakEquivalence (M.rel W).fstFunctor :=
  GrayRelation.isWeakEquivalence_fst W.context.isInvertible (M.exists_dual W)
    (M.exists_not_isZero W) (M.exists_one W)

/-- The context of pairs. -/
noncomputable def pairs : BimoduleContext k n where
  toCentralCat := ⟨(M.rel W).gray, pulledCentral (M.isWeakEquivalence_fst W)⟩
  isInvertible := InvertibleContext.of_isWeakEquivalence W.context.isInvertible (pulledHom _)
    (M.isWeakEquivalence_fst W) (GrayRelation.hasDuals_gray (M.exists_dual W)
      (M.isWeakEquivalence_fst W))

/-- The first members of pairs. -/
noncomputable def fst : M.pairs W ⟶ W.context :=
  ⟨pulledHom _, M.isWeakEquivalence_fst W⟩

/-- The frames of the context of pairs. -/
def pairFrame (j : Fin n) (g : (m j).index) : Frame (M.rel W).gray j.succ 0 :=
  ⟨(M.frameObj W j g, M.frameDual W j g, arr (B := (M.rel W).gray.hom _ _)
    (PairPredicates.Hom.mk (a := GrayRelation.tensorObj (M.frameObj W j g) (M.frameDual W j g))
      (b := (M.rel W).unitObj _) (W.frame j g).eval (M.base.frame j g).eval (M.one_eval W j g))),
    IsEvaluation.of_map (M.rel W).fstFunctor (M.isWeakEquivalence_fst W).isEquivalence _
      ((W.frame j g).arr_eval ▸ (W.frame j g).isEvaluation),
    GrayRelation.not_isZero (a := M.frameObj W j g) (W.frame j g).2.2⟩

theorem map_pairFrame (j : Fin n) (g : (m j).index) :
    Frame.map (M.fst W) (M.pairFrame W j g) = W.frame j g :=
  Subtype.ext (Prod.ext rfl (Prod.ext rfl (W.frame j g).arr_eval))

/-- The representation on pairs. -/
noncomputable def pairsRep : Representation m where
  context := M.pairs W
  corner := (corner 0).map (M.fst W) ≫ W.corner
  frame := M.pairFrame W
  toAlgebroid_eq j := by
    have h := congrArg (Algebroid.restrict (M.pairFrame W j))
      (((toAlgebroids (fun _ : Unit => j.succ) 0).map (M.fst W)).map_eq ())
    refine (W.toAlgebroid_eq j).trans ?_
    refine congrArg (Algebroid.map W.corner.1.functor) (Eq.trans ?_ h.symm)
    exact congrArg (Algebroid.ofFrames (gray W.context) 0)
      (funext fun g => (M.map_pairFrame W j g).symm)

/-- The first members. -/
noncomputable def fstRep : M.pairsRep W ⟶ W := ⟨M.fst W, rfl, M.map_pairFrame W⟩

/-- The strict functor of the second members, at the object `0`. -/
noncomputable abbrev sndCorner :
    ((corner 0).obj (M.pairs W)).toCentralCat.toGrayCat ⟶
      ((corner 0).obj M.base.context).toCentralCat.toGrayCat :=
  (LinearGrayCat.reindexFunctor fun _ => 0).map (M.rel W).sndFunctor

/-- Both members of a pair have the same image in `z`. -/
theorem sndCorner_comp : M.sndCorner W ≫ M.base.corner.1.functor =
    ((corner 0).map (M.fst W) ≫ W.corner).1.functor :=
  GrayCategories.functor_ext fun {i j x y p q} α => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    exact (M.corner_eq W (a := x) (b := y) (p := p) (q := q) (GrayRelation.two_second α)).symm

/-- The second members of pairs are a weak equivalence. -/
theorem isWeakEquivalence_snd : IsWeakEquivalence (M.rel W).sndFunctor := by
  have h₀ : IsWeakEquivalence (M.sndCorner W) := isWeakEquivalence_of_comp_right M.base.corner.2
    ((M.sndCorner_comp W).symm ▸ ((corner 0).map (M.fst W) ≫ W.corner).2)
  have h₁ := isEquivalence_map_of_corner (M.pairs W).isInvertible (M.rel W).sndFunctor 0
    (h₀.isEquivalence 0 0)
  refine ⟨h₁, fun i j y => ?_⟩
  obtain ⟨a, ha⟩ := GrayRelation.exists_not_isZero W.context.isInvertible (M.exists_dual W)
    (M.exists_not_isZero W) i j
  have hb : ¬ IsZero (𝟙 a.snd) := not_isZero_obj (M.rel W).sndFunctor (x := a)
    (h₁ i j a a).faithful (GrayRelation.not_isZero ha)
  obtain ⟨l, _, f, g, s, r, h⟩ := WittInvertible.generates_single
    M.base.context.isInvertible a.snd hb y
  exact ⟨l, fun _ => a, f, g, s, r, h⟩

/-- The second members are a morphism of contexts that respects the corners. -/
theorem exists_snd : ∃ Ψ : M.pairs W ⟶ M.base.context, Ψ.1.functor = (M.rel W).sndFunctor ∧
    (corner 0).map Ψ ≫ M.base.corner = (corner 0).map (M.fst W) ≫ W.corner := by
  obtain ⟨Θ, h, h'⟩ := Cells.exists_lift M.base.corner.1 M.base.corner.2.isEquivalence
    ((corner 0).map (M.fst W) ≫ W.corner).1 (M.sndCorner W) (M.sndCorner_comp W)
  have h₀ : IsWeakEquivalence (M.sndCorner W) := isWeakEquivalence_of_comp_right M.base.corner.2
    ((M.sndCorner_comp W).symm ▸ ((corner 0).map (M.fst W) ≫ W.corner).2)
  obtain ⟨Ψ, hΨ, hφ⟩ := exists_hom_of_corner 0 (M.isWeakEquivalence_snd W) ⟨Θ, h.symm ▸ h₀⟩ h.symm
  exact ⟨Ψ, hΨ, hφ.symm ▸ Subtype.ext h'⟩

/-- The second members. -/
noncomputable def sndRep : M.pairsRep W ⟶ M.base where
  hom := (M.exists_snd W).choose
  map_corner := (M.exists_snd W).choose_spec.2
  map_frame j g := by
    have h := (M.exists_snd W).choose_spec.1
    refine Subtype.ext ?_
    change (_, _, _) = _
    rw [h]
    exact Prod.ext rfl (Prod.ext rfl (M.base.frame j g).arr_eval)

variable {V : Representation m} {W}

/-- The strict functors of a morphism on both sides of the relations. -/
def relMap (f : V ⟶ W) : GrayRelation.Map (M.rel V) (M.rel W) :=
  ⟨f.hom.1.functor, 𝟙 _, M.map_obj f, M.map_one f⟩

/-- A morphism acts on the contexts of pairs. -/
theorem exists_map (f : V ⟶ W) : ∃ Ψ : M.pairs V ⟶ M.pairs W,
    Ψ.1.functor = (M.relMap f).gray ∧ Ψ ≫ M.fst W = M.fst V ≫ f.hom := by
  have h : (M.relMap f).gray ≫ (M.fst W).1.functor = (M.fst V ≫ f.hom).1.functor :=
    GrayCategories.functor_ext fun _ => rfl
  obtain ⟨Θ, h₁, h₂⟩ := Cells.exists_lift (M.fst W).1 (M.fst W).2.isEquivalence
    (M.fst V ≫ f.hom).1 (M.relMap f).gray h
  exact ⟨⟨Θ, h₁.symm ▸ isWeakEquivalence_of_comp_right (M.fst W).2
    (h.symm ▸ (M.fst V ≫ f.hom).2)⟩, h₁, Subtype.ext h₂⟩

/-- The action of a morphism on the contexts of pairs. -/
noncomputable def mapPairs (f : V ⟶ W) : M.pairs V ⟶ M.pairs W := (M.exists_map f).choose

theorem functor_mapPairs (f : V ⟶ W) : (M.mapPairs f).1.functor = (M.relMap f).gray :=
  (M.exists_map f).choose_spec.1

theorem mapPairs_fst (f : V ⟶ W) : M.mapPairs f ≫ M.fst W = M.fst V ≫ f.hom :=
  (M.exists_map f).choose_spec.2

/-- Morphisms to a context of pairs are equal if their strict functors and first members are. -/
theorem pairs_ext {X : BimoduleContext k n} {Ψ Ψ' : X ⟶ M.pairs W}
    (h : Ψ.1.functor = Ψ'.1.functor) (h' : Ψ ≫ M.fst W = Ψ' ≫ M.fst W) : Ψ = Ψ' :=
  Subtype.ext (hom_ext_of_faithful (M.fst W).1 (fun i j x y =>
    ((M.fst W).2.isEquivalence i j x y).faithful) h (congrArg Subtype.val h'))

/-- The representations on pairs, as a functor. -/
noncomputable def pairsFunctor : Representation m ⥤ Representation m where
  obj := M.pairsRep
  map {V W} f :=
    { hom := M.mapPairs f
      map_corner := by
        change (corner 0).map (M.mapPairs f) ≫ (corner 0).map (M.fst W) ≫ W.corner =
          (corner 0).map (M.fst V) ≫ V.corner
        rw [← f.map_corner, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, M.mapPairs_fst]
      map_frame := fun j g => by
        refine Subtype.ext ?_
        change (_, _, _) = _
        rw [M.functor_mapPairs]
        have h' := congrArg Subtype.val (f.map_frame j g)
        have h₁ : (M.relMap f).mapObj (M.frameObj V j g) = M.frameObj W j g :=
          PairPredicates.Obj.ext (congrArg (fun y => y.1) h') rfl
        have h₂ : (M.relMap f).mapObj (M.frameDual V j g) = M.frameDual W j g :=
          PairPredicates.Obj.ext (congrArg (fun y => y.2.1) h') rfl
        refine Prod.ext h₁ (Prod.ext h₂ (GrayRelation.arr_eq ?_ ?_ ?_ rfl))
        · exact ((M.relMap f).mapObj_tensorObj _ _).trans (congrArg₂ GrayRelation.tensorObj h₁ h₂)
        · exact (M.relMap f).gray.obj_unit _
        · refine Eq.trans ?_ (((congrArg (fun y => y.2.2) h')).trans (W.frame j g).arr_eval.symm)
          exact congrArg (mapArr (f.hom.1.functor.fn _ _)) (V.frame j g).arr_eval }
  map_id V := Representation.Hom.ext (M.pairs_ext ((M.functor_mapPairs (𝟙 V)).trans
    (GrayCategories.functor_ext fun _ => rfl)) ((M.mapPairs_fst (𝟙 V)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
  map_comp f g := Representation.Hom.ext <| M.pairs_ext
    ((M.functor_mapPairs (f ≫ g)).trans ((GrayCategories.functor_ext fun _ => rfl).trans
      (congrArg₂ (· ≫ ·) (M.functor_mapPairs f) (M.functor_mapPairs g)).symm)) (by
        change M.mapPairs (f ≫ g) ≫ M.fst _ = (M.mapPairs f ≫ M.mapPairs g) ≫ M.fst _
        rw [Category.assoc, M.mapPairs_fst, M.mapPairs_fst, ← Category.assoc, M.mapPairs_fst,
          Category.assoc]
        rfl)

/-- The corners of the second members are natural. -/
theorem corner_mapPairs_snd (f : V ⟶ W) : M.mapPairs f ≫ (M.sndRep W).hom = (M.sndRep V).hom := by
  have h (W : Representation m) : (M.sndRep W).hom.1.functor = (M.rel W).sndFunctor :=
    (M.exists_snd W).choose_spec.1
  have h₁ : (M.mapPairs f ≫ (M.sndRep W).hom).1.functor = (M.sndRep V).hom.1.functor := by
    refine (congrArg₂ (· ≫ ·) (M.functor_mapPairs f) (h W)).trans (Eq.trans ?_ (h V).symm)
    exact GrayCategories.functor_ext fun α => congrArg GrayCategories.cell
      (GrayRelation.second_eq (M.map_two f (GrayRelation.two_second α)))
  have h₂ := (M.pairsFunctor.map f ≫ M.sndRep W).map_corner.trans (M.sndRep V).map_corner.symm
  exact hom_ext_of_corner 0 h₁ (Subtype.ext (hom_ext_of_faithful M.base.corner.1 (fun i j x y =>
    (M.base.corner.2.isEquivalence i j x y).faithful)
      (congrArg (LinearGrayCat.reindexFunctor fun _ => 0).map h₁) (congrArg Subtype.val h₂)))

/-- **The representations contract to a model.** -/
theorem contracts (M : RepresentationModel m) : Contracts (Representation m) := by
  let η : M.pairsFunctor ⟶ 𝟭 _ :=
    { app := M.fstRep
      naturality := fun _ _ f => Representation.Hom.ext (M.mapPairs_fst f) }
  let θ : M.pairsFunctor ⟶ (Functor.const _).obj M.base :=
    { app := M.sndRep
      naturality := fun _ _ f => Representation.Hom.ext
        ((M.corner_mapPairs_snd f).trans (Category.comp_id _).symm) }
  exact ⟨M.base, .of_inv_hom η θ⟩

end RepresentationModel

end FurtherProofs.MultifusionClassification
