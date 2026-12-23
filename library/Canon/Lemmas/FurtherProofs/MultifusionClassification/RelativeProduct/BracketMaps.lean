import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.BracketFunctor

/-!
# Moving brackets is natural in equivariant 2-functors

## Main definitions

* `pairObj F G`, `pairFun F G`: the pair of two equivariant 2-functors.
* `EquivariantFun.IsSecond`, `EquivariantFun.IsFirst`: equivariant 2-functors of products that come
  from the two factors, for the actions of the second and of the first factor.

## Main results

* `cell_assocMap_map`: moving brackets is natural in three equivariant 2-functors.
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
  {X D D' : CentralCat.{w, u} k ι E} {Y C C' : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'}

section

variable (F : EquivariantFun t X Y i j i' j') (G : EquivariantFun t D C i j i' j')

/-- The map of objects of relative tensor products given by two equivariant 2-functors. -/
def pairObj (P : (relativeProduct X D).hom i j) : (relativeProduct Y C).hom i' j' := onObj F G P

/-- The strict 2-functor of relative tensor products given by two equivariant 2-functors. -/
noncomputable def pairFun : LinearTwoFun ((relativeProduct X D).hom i j)
    ((relativeProduct Y C).hom i' j') (pairObj F G) := mapTwoFun F G

variable {P Q : (relativeProduct X D).hom i j} {p q : P ⟶ Q}
  {w : Cells ((relativeProduct X D).hom i j)} {e : E} {x : Cells (X.toGrayCat.hom i j)}
  {y : Cells (D.toGrayCat.hom i j)}

theorem IsTensorWord.mapTwo (h : IsTensorWord p q w e x y) :
    IsTensorWord (X := Y) (D := C) (((pairFun F G).map P Q).obj p) (((pairFun F G).map P Q).obj q)
      (mapFun (pairFun F G) w) (t.obj e)
      (mapFun F.fn x * left ((F.fn.map _ _).obj (PairHom.fst q)) (cell (F.iso (Pair.fst Q) e).hom))
      (right ((G.fn.map _ _).obj (PairHom.snd p)) (cell (G.iso (Pair.snd P) e).inv) *
        mapFun G.fn y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨_, mapFun_cell _ _, hu.map F G⟩

end

/-- An equivariant 2-functor of products over the second factors that comes from both factors. -/
structure EquivariantFun.IsSecond
    (F : EquivariantFun t (secondProduct X D) (secondProduct Y C) i j i' j')
    (F₁ : EquivariantFun t X Y i j i' j') (F₂ : EquivariantFun t D C i j i' j') : Prop where
  /-- On objects it is the pair. -/
  obj : F.obj = pairObj F₁ F₂
  /-- It is the 2-functor of pairs. -/
  fn : F.fn ≍ pairFun F₁ F₂
  /-- Its isomorphisms are those of the second factor. -/
  iso (P : (relativeProduct X D).hom i j) (e : E) :
    IsPairWord (X := Y) (D := C) ((F.fn.map P P).obj (act (secondProduct X D) P e))
      (act (secondProduct Y C) (F.obj P) (t.obj e)) (cell (F.iso P e).hom) 1
      (cell (F₂.iso (Pair.snd P) e).hom)

/-- An equivariant 2-functor of products over the first factors that comes from both factors. -/
structure EquivariantFun.IsFirst
    (F : EquivariantFun t (firstProduct X D) (firstProduct Y C) i j i' j')
    (F₁ : EquivariantFun t X Y i j i' j') (F₂ : EquivariantFun t D C i j i' j') : Prop where
  /-- On objects it is the pair. -/
  obj : F.obj = pairObj F₁ F₂
  /-- It is the 2-functor of pairs. -/
  fn : F.fn ≍ pairFun F₁ F₂
  /-- Its isomorphisms are those of the first factor. -/
  iso (P : (relativeProduct X D).hom i j) (e : E) :
    IsPairWord (X := Y) (D := C) (act (firstProduct Y C) (F.obj P) (t.obj e))
      ((F.fn.map P P).obj (act (firstProduct X D) P e)) (cell (F.iso P e).inv)
      (cell (F₁.iso (Pair.fst P) e).inv) 1

variable {F₁ : EquivariantFun t X Y i j i' j'} {F₂ : EquivariantFun t D C i j i' j'}
  {F₃ : EquivariantFun t D' C' i j i' j'}
  {F : EquivariantFun t (secondProduct X D) (secondProduct Y C) i j i' j'}
  {G : EquivariantFun t (firstProduct D D') (firstProduct C C') i j i' j'}
  {P Q : (leftProduct X D D').hom i j} {p q : P ⟶ Q} {e e' : E} {x : Cells (X.toGrayCat.hom i j)}
  {y : Cells (D.toGrayCat.hom i j)} {z : Cells (D'.toGrayCat.hom i j)}

theorem IsLeft.map {u : p ⟶ q} (h : IsLeft u e e' x y z) (hF : F.IsSecond F₁ F₂) :
    IsLeft (X := Y) (D := C) (D' := C') (((pairFun F F₃).map P Q).map u) (t.obj e) (t.obj e')
      (mapFun F₁.fn x * left ((F₁.fn.map _ _).obj (hom₁ q)) (cell (F₁.iso (obj₁ Q) e).hom))
      (right ((F₂.fn.map _ _).obj (hom₂ p)) (cell (F₂.iso (obj₂ P) e).inv) * mapFun F₂.fn y *
        left ((F₂.fn.map _ _).obj (hom₂ q)) (cell (F₂.iso (obj₂ Q) e').hom))
      (right ((F₃.fn.map _ _).obj (hom₃ p)) (cell (F₃.iso (obj₃ P) e').inv) * mapFun F₃.fn z) := by
  obtain ⟨hobj, hfn, hiso⟩ := hF
  obtain ⟨obj, fn, iso, h₁, h₂, h₃, h₄⟩ := F
  dsimp only at hobj hfn
  subst hobj
  obtain rfl := eq_of_heq hfn
  obtain ⟨w, hw, hu⟩ := h
  refine ⟨_, ?_, hu.map _ F₃⟩
  have h₅ := ((hw.mapTwo F₁ F₂).cast rfl ((pairFun F₁ F₂).map_comp _ _)).comp
    ((hiso (Pair.fst Q) e').whiskerLeft (((pairFun F₁ F₂).map _ _).obj (PairHom.fst q)))
  refine h₅.congr rfl ?_ rfl
  rw [map_one, map_one, mul_one]
  exact congrArg (fun f => _ * left ((F₁.fn.map _ _).obj f) _) (fst_innerTarget q e')

theorem IsRight.map {P Q : (rightProduct X D D').hom i j} {p q : P ⟶ Q} {u : p ⟶ q}
    (h : IsRight u e e' x y z) (hG : G.IsFirst F₂ F₃) :
    IsRight (X := Y) (D := C) (D' := C') (((pairFun F₁ G).map P Q).map u) (t.obj e) (t.obj e')
      (mapFun F₁.fn x *
        left ((F₁.fn.map _ _).obj (PairHom.fst q)) (cell (F₁.iso (Pair.fst Q) e).hom))
      (right ((F₂.fn.map _ _).obj (PairHom.fst (X := D) (D := D') (PairHom.snd p)))
          (cell (F₂.iso (Pair.fst (X := D) (D := D') (Pair.snd P)) e).inv) * mapFun F₂.fn y *
        left ((F₂.fn.map _ _).obj (PairHom.fst (X := D) (D := D') (PairHom.snd q)))
          (cell (F₂.iso (Pair.fst (X := D) (D := D') (Pair.snd Q)) e').hom))
      (right ((F₃.fn.map _ _).obj (PairHom.snd (X := D) (D := D') (PairHom.snd p)))
        (cell (F₃.iso (Pair.snd (X := D) (D := D') (Pair.snd P)) e').inv) * mapFun F₃.fn z) := by
  obtain ⟨hobj, hfn, hiso⟩ := hG
  obtain ⟨obj, fn, iso, h₁, h₂, h₃, h₄⟩ := G
  dsimp only at hobj hfn
  subst hobj
  obtain rfl := eq_of_heq hfn
  obtain ⟨w, hw, hu⟩ := h
  refine ⟨_, ?_, hu.map F₁ _⟩
  have h₅ := ((hiso (Pair.snd P) e).whiskerRight (((pairFun F₂ F₃).map _ _).obj
    (PairHom.snd p))).comp_tensor ((hw.mapTwo F₂ F₃).cast ((pairFun F₂ F₃).map_comp _ _) rfl)
  refine h₅.congr rfl (mul_assoc _ _ _).symm ?_
  rw [map_one, map_one, one_mul]
  exact congrArg (fun f => right ((F₃.fn.map _ _).obj f) _ * _)
    (id_comp_of_eq_id (snd_act_first _ _))

theorem cell_assocMap_map (hF : F.IsSecond F₁ F₂) (hG : G.IsFirst F₂ F₃) (u : p ⟶ q) :
    GrayCategories.cell (assocMap (X := Y) (D := C) (D' := C') (((pairFun F F₃).map P Q).map u)) =
      GrayCategories.cell (((pairFun F₁ G).map (assocObj i j P) (assocObj i j Q)).map
        (assocMap u)) := by
  obtain ⟨_, _, _, _, _, h⟩ := exists_isLeft u
  have h₁ := (h.map (F₃ := F₃) hF).assocMap
  have h₂ := h.assocMap.map (F₁ := F₁) hG
  obtain ⟨hobj, hfn, -⟩ := hF
  obtain ⟨hobj', hfn', -⟩ := hG
  obtain ⟨obj, fn, iso, _, _, _, _⟩ := F
  obtain ⟨obj', fn', iso', _, _, _, _⟩ := G
  dsimp only at hobj hfn hobj' hfn'
  subst hobj hobj'
  obtain rfl := eq_of_heq hfn
  obtain rfl := eq_of_heq hfn'
  exact congrArg GrayCategories.cell (h₁.eq h₂)

end FurtherProofs.RelativeProduct
