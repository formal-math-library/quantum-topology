import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Associativity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverReindex

/-!
# Associativity of relative tensor products and morphisms

## Main definitions

* `mapSecond Φ Ψ`: the relative tensor product of two morphisms.

## Main results

* `mapSecond_comp_secondAssoc`: the associativity is natural in the three factors.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)
open MultifusionClassification (restricted)

section

variable {k : Type w} [Field k] [IsAlgClosed k] {ι ι' : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
  {X D : CentralCat.{w, u} k ι E} {Y C : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'}
  {F₁ : EquivariantFun t X Y i j i' j'} {F₂ : EquivariantFun t D C i j i' j'}

/-- An equivariant 2-functor that comes from both factors is their pair. -/
theorem EquivariantFun.IsSecond.eq
    {F : EquivariantFun t (secondProduct X D) (secondProduct Y C) i j i' j'}
    (h : F.IsSecond F₁ F₂) : F = second F₁ F₂ := by
  obtain ⟨hobj, hfn, hiso⟩ := h
  obtain ⟨obj, fn, iso, _, _, _, _⟩ := F
  dsimp only at hobj hfn
  subst hobj
  obtain rfl := eq_of_heq hfn
  have h : iso = secondIso F₁ F₂ := funext fun P => funext fun e =>
    Iso.ext (cell_injective ((hiso P e).eq (word_secondIso F₁ F₂ P e) rfl rfl))
  subst h
  rfl

end

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X Y D C D' C' : CentralCat.{w, u} k ι E} {i j : ι}

/-- The product of two morphisms, with the central functors of the second factors. -/
noncomputable def mapSecond (Φ : X ⟶ Y) (Ψ : D ⟶ C) : secondProduct X D ⟶ secondProduct Y C :=
  productHom (overIdentity Φ) (overIdentity Ψ) Ψ rfl

theorem isSecond_mapSecond (Φ : X ⟶ Y) (Ψ : D ⟶ C) (i j : ι) :
    (EquivariantFun.ofHom (overIdentity (mapSecond Φ Ψ)) i j).IsSecond
      (EquivariantFun.ofHom (overIdentity Φ) i j) (EquivariantFun.ofHom (overIdentity Ψ) i j) := by
  refine ⟨rfl, .rfl, fun P e => ?_⟩
  have h := (liesOver_productHom (overIdentity Φ) (overIdentity Ψ) Ψ rfl i e).actRight
    ((mapSecond Φ Ψ).functor.obj i j P)
  refine (h.cast ?_ rfl).congr (value_eq (overIdentity (mapSecond Φ Ψ)) P e).symm (map_one _)
    (value_eq (overIdentity Ψ) (Pair.snd P) e).symm
  exact (CategoryTheory.Functor.congr_obj ((mapSecond Φ Ψ).functor.actRight_comp_fn P) _).symm

theorem cell_compatIso_secondAssoc (i : ι) (e : E) :
    cell (compatIso (secondAssoc X D D') i e).hom = 1 := by
  refine cell_compatIso_comp_eq_one (cell_eqToHom (endMap_bracket X D D'.central i e)) ?_
  refine ((liesOver_productHom (X := X) (D := firstProduct D D') (Y := X)
    (D' := secondProduct D D') (J := productCentral D D'.central)
      (J' := productCentral D D'.central) (overIdentity (𝟙 X)) (overIdentity (balanceHom D D'))
        (𝟙 (secondProduct D D')) rfl) i e).eq (IsPairWord.one rfl) rfl
          (cell_compatIso_id (secondProduct D D') i e)

section

variable {P Q : (leftProduct X D D').hom i j} {p q : P ⟶ Q}
  {w : Cells ((leftProduct X D D').hom i j)} {w₁ : Cells ((relativeProduct X D).hom i j)}
  {w₂ : Cells ((relativeProduct D D').hom i j)} {x : Cells (X.toGrayCat.hom i j)}
  {y : Cells (D.toGrayCat.hom i j)} {z : Cells (D'.toGrayCat.hom i j)}

theorem IsPairWord.secondAssoc (h : IsPairWord (X := secondProduct X D) (D := D') p q w w₁ z)
    (h₁ : IsPairWord (X := X) (D := D) (PairHom.fst p) (PairHom.fst q) w₁ x y)
    (h₂ : IsPairWord (X := D) (D := D') (hom₂₃ p) (hom₂₃ q) w₂ y z) :
    IsPairWord (X := X) (D := secondProduct D D')
      ((((RelativeProduct.secondAssoc X D D').functor.fn i j).map P Q).obj p)
      ((((RelativeProduct.secondAssoc X D D').functor.fn i j).map P Q).obj q)
      (mapFun ((RelativeProduct.secondAssoc X D D').functor.fn i j) w) x w₂ := by
  have h₃ := (h.bracket h₁ h₂).map (Y := X) (D' := secondProduct D D') (overIdentity (𝟙 X))
    (overIdentity (balanceHom D D'))
  obtain ⟨u, rfl, -⟩ := h
  refine h₃.congr ?_ (mapFun_id _) (mapFun_id _)
  exact congrArg _ (mapFun_cell _ _)

end

theorem functor_mapSecond_comp_secondAssoc (Φ : X ⟶ Y) (Ψ : D ⟶ C) (Ψ' : D' ⟶ C') :
    (mapSecond (mapSecond Φ Ψ) Ψ').functor ≫ (secondAssoc Y C C').functor =
      (secondAssoc X D D').functor ≫ (mapSecond Φ (mapSecond Ψ Ψ')).functor :=
  GrayCategories.functor_ext fun {i j _ _ _ _} α => by
    have h := cell_secondAssoc_map (EquivariantFun.ofHom (overIdentity Φ) i j)
      (EquivariantFun.ofHom (overIdentity Ψ) i j) (EquivariantFun.ofHom (overIdentity Ψ') i j) α
    rw [← (isSecond_mapSecond Φ Ψ i j).eq, ← (isSecond_mapSecond Ψ Ψ' i j).eq] at h
    exact h

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem PairHom.eq_of {P Q : Pair X D i j} {p q : PairHom P Q} (h : p.fst = q.fst)
    (h' : p.snd = q.snd) : p = q := by
  obtain ⟨_, _⟩ := p
  obtain ⟨_, _⟩ := q
  dsimp only at h h'
  rw [h, h']

theorem mapSecond_comp_secondAssoc (Φ : X ⟶ Y) (Ψ : D ⟶ C) (Ψ' : D' ⟶ C') :
    mapSecond (mapSecond Φ Ψ) Ψ' ≫ secondAssoc Y C C' =
      secondAssoc X D D' ≫ mapSecond Φ (mapSecond Ψ Ψ') := by
  refine comp_eq_comp_of_functor (functor_mapSecond_comp_secondAssoc Φ Ψ Ψ')
    cell_compatIso_secondAssoc cell_compatIso_secondAssoc fun i e => ?_
  have h₁ := liesOver_productHom (overIdentity (mapSecond Φ Ψ)) (overIdentity Ψ') Ψ' rfl i e
  have h₂ := liesOver_productHom (overIdentity Ψ) (overIdentity Ψ') Ψ' rfl i e
  have h₃ := liesOver_productHom (overIdentity Φ) (overIdentity (mapSecond Ψ Ψ')) (mapSecond Ψ Ψ')
    rfl i e
  have h := (LinearGrayCat.Functor.endMap_comp_eq _ _ i).symm.trans ((congrArg
    (fun F => LinearGrayCat.Functor.endMap F i) (functor_mapSecond_comp_secondAssoc Φ Ψ Ψ')).trans
      (LinearGrayCat.Functor.endMap_comp_eq _ _ i))
  have h₄ := CategoryTheory.Functor.congr_obj h
    ((productFn (secondProduct X D) D'.central i).obj e)
  refine (IsPairWord.secondAssoc h₁ (x := 1) (y := 1)
    (.one (fst_endMap (overIdentity (mapSecond Φ Ψ)) (overIdentity Ψ') _))
    (IsPairWord.cast h₂ ?_ rfl)).eq (IsPairWord.cast h₃ h₄.symm rfl) rfl rfl
  exact PairHom.eq_of ((fst_endMap (overIdentity Ψ) (overIdentity Ψ') _).trans
      (congrArg (PairHom.snd (X := Y) (D := C))
        (fst_endMap (overIdentity (mapSecond Φ Ψ)) (overIdentity Ψ') _)).symm)
    ((snd_endMap (overIdentity Ψ) (overIdentity Ψ') _).trans
      (snd_endMap (overIdentity (mapSecond Φ Ψ)) (overIdentity Ψ') _).symm)

end FurtherProofs.RelativeProduct
