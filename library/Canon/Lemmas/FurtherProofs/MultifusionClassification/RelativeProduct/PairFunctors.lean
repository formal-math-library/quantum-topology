import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.BracketMaps

/-!
# Pairs of equivariant 2-functors

The pair of two equivariant 2-functors is equivariant for the action of each of the two factors.

## Main definitions

* `EquivariantFun.first F₁ F₂`, `EquivariantFun.second F₁ F₂`: the pair, for the actions of the
  first and of the second factors.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι ι' : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
  {X D : CentralCat.{w, u} k ι E} {Y C : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'}
  (F₁ : EquivariantFun t X Y i j i' j') (F₂ : EquivariantFun t D C i j i' j')

theorem IsPairWord.mapTwo {P Q : (relativeProduct X D).hom i j} {p q : P ⟶ Q}
    {w : Cells ((relativeProduct X D).hom i j)} {x : Cells (X.toGrayCat.hom i j)}
    {y : Cells (D.toGrayCat.hom i j)} (h : IsPairWord p q w x y) :
    IsPairWord (X := Y) (D := C) (((pairFun F₁ F₂).map P Q).obj p) (((pairFun F₁ F₂).map P Q).obj q)
      (mapFun (pairFun F₁ F₂) w) (mapFun F₁.fn x) (mapFun F₂.fn y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨_, mapFun_cell _ _, hu.map F₁ F₂⟩

namespace EquivariantFun

section

variable (P : (relativeProduct X D).hom i j) (e : E)

theorem snd_map_act_first :
    PairHom.snd (X := Y) (D := C) (((pairFun F₁ F₂).map P P).obj (act (firstProduct X D) P e)) =
      PairHom.snd (X := Y) (D := C) (act (firstProduct Y C) (pairObj F₁ F₂ P) (t.obj e)) :=
  (congrArg (F₂.fn.map _ _).obj (snd_act_first P e)).trans ((F₂.fn.map_id _).trans
    (snd_act_first (X := Y) (D := C) (pairObj F₁ F₂ P) (t.obj e)).symm)

/-- The isomorphisms of the pair for the actions on the first factors. -/
noncomputable def firstIso :
    ((pairFun F₁ F₂).map P P).obj (act (firstProduct X D) P e) ≅
      act (firstProduct Y C) (pairObj F₁ F₂ P) (t.obj e) :=
  pairIso (eqToIso (congrArg (F₁.fn.map _ _).obj (fst_act_first P e)) ≪≫ F₁.iso (Pair.fst P) e ≪≫
      eqToIso (fst_act_first (X := Y) (D := C) (pairObj F₁ F₂ P) (t.obj e)).symm)
    (eqToIso (snd_map_act_first F₁ F₂ P e))

theorem word_firstIso : IsPairWord (X := Y) (D := C)
    (((pairFun F₁ F₂).map P P).obj (act (firstProduct X D) P e))
    (act (firstProduct Y C) (pairObj F₁ F₂ P) (t.obj e)) (cell (firstIso F₁ F₂ P e).hom)
    (cell (F₁.iso (Pair.fst P) e).hom) 1 := by
  refine ((isPair_pairIso _ _).congr ?_ (cell_eqToHom (snd_map_act_first F₁ F₂ P e))).word
  exact cell_castHom (congrArg (F₁.fn.map _ _).obj (fst_act_first P e)) (F₁.iso (Pair.fst P) e).hom
    (fst_act_first (X := Y) (D := C) (pairObj F₁ F₂ P) (t.obj e)).symm

end

/-- The pair of two equivariant 2-functors, for the actions on the first factors. -/
noncomputable def first : EquivariantFun t (firstProduct X D) (firstProduct Y C) i j i' j' where
  obj := pairObj F₁ F₂
  fn := pairFun F₁ F₂
  iso := firstIso F₁ F₂
  natural P _ _ s := (((word_actMap_first P s).mapTwo F₁ F₂).comp (word_firstIso F₁ F₂ P _)).eq
    ((word_firstIso F₁ F₂ P _).comp (word_actMap_first _ _)) (F₁.natural _ s) (by rw [map_one])
  unit P := ((((word_actUnit_first P).mapTwo F₁ F₂).cast ((pairFun F₁ F₂).map_id P) rfl).comp
    (word_firstIso F₁ F₂ P _)).eq ((word_actUnit_first _).comp (word_actMap_first _ _))
      (F₁.unit (Pair.fst P)) (by rw [map_one])
  tensor P e e' := by
    refine ((((word_actTensor_first P e e').mapTwo F₁ F₂).cast ((pairFun F₁ F₂).map_comp _ _)
      rfl).comp (word_firstIso F₁ F₂ P _)).eq (((((word_firstIso F₁ F₂ P e).whiskerRight _).comp
        ((word_firstIso F₁ F₂ P e').whiskerLeft _)).comp (word_actTensor_first _ _ _)).comp
          (word_actMap_first _ _)) ((F₁.tensor (Pair.fst P) e e').trans ?_)
            (by simp only [map_one, mul_one])
    exact congrArg₂ (fun f g => right ((F₁.fn.map _ _).obj f) _ * left g _ * _ * _)
      (fst_act_first P e').symm (fst_act_first (X := Y) (D := C) (pairObj F₁ F₂ P) (t.obj e)).symm
  passage e p := by
    refine ((((word_pass_first e p).mapTwo F₁ F₂).cast ((pairFun F₁ F₂).map_comp _ _)
      ((pairFun F₁ F₂).map_comp _ _)).comp ((word_firstIso F₁ F₂ _ e).whiskerLeft _)).eq
        (((word_firstIso F₁ F₂ _ e).whiskerRight _).comp (word_pass_first _ _))
          (F₁.passage e (PairHom.fst p)) (by simp only [map_one])

section

variable (P : (relativeProduct X D).hom i j) (e : E)

theorem fst_map_act_second :
    PairHom.fst (X := Y) (D := C) (((pairFun F₁ F₂).map P P).obj (act (secondProduct X D) P e)) =
      PairHom.fst (X := Y) (D := C) (act (secondProduct Y C) (pairObj F₁ F₂ P) (t.obj e)) :=
  (congrArg (F₁.fn.map _ _).obj (fst_act_second P e)).trans ((F₁.fn.map_id _).trans
    (fst_act_second (X := Y) (D := C) (pairObj F₁ F₂ P) (t.obj e)).symm)

/-- The isomorphisms of the pair for the actions on the second factors. -/
noncomputable def secondIso :
    ((pairFun F₁ F₂).map P P).obj (act (secondProduct X D) P e) ≅
      act (secondProduct Y C) (pairObj F₁ F₂ P) (t.obj e) :=
  pairIso (eqToIso (fst_map_act_second F₁ F₂ P e))
    (eqToIso (congrArg (F₂.fn.map _ _).obj (snd_act_second P e)) ≪≫ F₂.iso (Pair.snd P) e ≪≫
      eqToIso (snd_act_second (X := Y) (D := C) (pairObj F₁ F₂ P) (t.obj e)).symm)

theorem word_secondIso : IsPairWord (X := Y) (D := C)
    (((pairFun F₁ F₂).map P P).obj (act (secondProduct X D) P e))
    (act (secondProduct Y C) (pairObj F₁ F₂ P) (t.obj e)) (cell (secondIso F₁ F₂ P e).hom) 1
    (cell (F₂.iso (Pair.snd P) e).hom) := by
  refine ((isPair_pairIso _ _).congr (cell_eqToHom (fst_map_act_second F₁ F₂ P e)) ?_).word
  exact cell_castHom (congrArg (F₂.fn.map _ _).obj (snd_act_second P e))
    (F₂.iso (Pair.snd P) e).hom
    (snd_act_second (X := Y) (D := C) (pairObj F₁ F₂ P) (t.obj e)).symm

end

/-- The pair of two equivariant 2-functors, for the actions on the second factors. -/
noncomputable def second : EquivariantFun t (secondProduct X D) (secondProduct Y C) i j i' j' where
  obj := pairObj F₁ F₂
  fn := pairFun F₁ F₂
  iso := secondIso F₁ F₂
  natural P _ _ s := (((word_actMap_second P s).mapTwo F₁ F₂).comp (word_secondIso F₁ F₂ P _)).eq
    ((word_secondIso F₁ F₂ P _).comp (word_actMap_second _ _)) (by rw [map_one]) (F₂.natural _ s)
  unit P := ((((word_actUnit_second P).mapTwo F₁ F₂).cast ((pairFun F₁ F₂).map_id P) rfl).comp
    (word_secondIso F₁ F₂ P _)).eq ((word_actUnit_second _).comp (word_actMap_second _ _))
      (by rw [map_one]) (F₂.unit (Pair.snd P))
  tensor P e e' := by
    refine ((((word_actTensor_second P e e').mapTwo F₁ F₂).cast ((pairFun F₁ F₂).map_comp _ _)
      rfl).comp (word_secondIso F₁ F₂ P _)).eq (((((word_secondIso F₁ F₂ P e).whiskerRight _).comp
        ((word_secondIso F₁ F₂ P e').whiskerLeft _)).comp (word_actTensor_second _ _ _)).comp
          (word_actMap_second _ _)) (by simp only [map_one, mul_one])
            ((F₂.tensor (Pair.snd P) e e').trans ?_)
    exact congrArg₂ (fun f g => right ((F₂.fn.map _ _).obj f) _ * left g _ * _ * _)
      (snd_act_second P e').symm
      (snd_act_second (X := Y) (D := C) (pairObj F₁ F₂ P) (t.obj e)).symm
  passage e p := by
    refine ((((word_pass_second e p).mapTwo F₁ F₂).cast ((pairFun F₁ F₂).map_comp _ _)
      ((pairFun F₁ F₂).map_comp _ _)).comp ((word_secondIso F₁ F₂ _ e).whiskerLeft _)).eq
        (((word_secondIso F₁ F₂ _ e).whiskerRight _).comp (word_pass_second _ _))
          (by simp only [map_one]) (F₂.passage e (PairHom.snd p))

theorem isSecond_second : (second F₁ F₂).IsSecond F₁ F₂ := ⟨rfl, .rfl, word_secondIso F₁ F₂⟩

theorem isFirst_first : (first F₁ F₂).IsFirst F₁ F₂ := by
  refine ⟨rfl, .rfl, fun P e => IsPair.word ⟨_, _, rfl, ?_, ?_⟩⟩
  · refine (congrArg cell (Category.assoc _ _ _)).trans ?_
    exact cell_castHom (fst_act_first (X := Y) (D := C) (pairObj F₁ F₂ P) (t.obj e))
      (F₁.iso (Pair.fst P) e).inv (congrArg (F₁.fn.map _ _).obj (fst_act_first P e)).symm
  · exact cell_eqToHom (snd_map_act_first F₁ F₂ P e).symm

end EquivariantFun

end FurtherProofs.RelativeProduct
