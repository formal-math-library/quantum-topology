import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.AssociativityReindex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.DenseProducts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Delooping

/-!
# Density of the associativity of relative tensor products

## Main results

* `bijective_assocMap`: moving brackets is bijective on 2-morphisms.
* `isDenseEmbedding_secondAssoc`: the associativity of relative tensor products is a dense
  embedding.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct exists_homObject IsDenseEmbedding)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D D' : CentralCat.{w, u} k ι E} {i j : ι}

theorem bijective_eval {d d' : D.toGrayCat.hom i j} {g g₀ g' : d ⟶ d'} (h : g = g₀) (e : E) :
    Function.Bijective fun s : e ⟶ homObject D g₀ g' => (centralAct D d).map s ▷ g ≫
      castHom (congrArg (act D d _ ≫ ·) h) (eval D g₀ g') rfl := by
  subst h
  simp only [castHom, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (exists_homObject D g g').choose_spec.choose_spec e

variable {P Q : (leftProduct X D D').hom i j} (p q : P ⟶ Q)

/-- The 2-morphism to the last two 1-morphisms given by a morphism of coefficients. -/
noncomputable def evalTwoComp {e : E} (s : e ⟶ outerCoeff p q) :
    act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p ⟶ hom₂₃ q :=
  (PureTensor.mk (X := D) (D := D') (p := act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p)
    (q := hom₂₃ q) (innerCoeff p q) (castHom (fst_innerSource p e)
      ((centralAct D (obj₂ P)).map s ▷ hom₂ p ≫ castHom rfl (eval D _ _) rfl) (snd_innerTarget q _))
        (castHom (congrArg (act D' (obj₃ P) (innerCoeff p q) ≫ ·) (snd_innerSource p e))
          (eval D' _ _) rfl)).toHom

theorem evalTwoComp_eq {e : E} (s : e ⟶ outerCoeff p q) : evalTwoComp p q s =
    (centralAct (firstProduct D D') (obj₂₃ P)).map s ▷ hom₂₃ p ≫ evalTwo p q := by
  have hw : IsTensorWord (X := D) (D := D')
      (act (firstProduct D D') (obj₂₃ P) (outerCoeff p q) ≫ hom₂₃ p) (hom₂₃ q) (cell (evalTwo p q))
      (innerCoeff p q) (cell (eval D (hom₂ p) (PairHom.snd (X := X) (D := D) (innerHom p q))))
      (cell (eval D' (hom₃ p) (hom₃ q))) :=
    ⟨evalTwo p q, rfl, _, _, rfl, cell_castHom _ _ _, cell_castHom _ _ _⟩
  have h := ((word_actMap_first (X := D) (D := D') (obj₂₃ P) s).whiskerRight
    (hom₂₃ p)).comp_tensor hw
  refine cell_injective ((IsTensorWord.eq (X := D) (D := D') ⟨evalTwoComp p q s, rfl, _, _, rfl,
    cell_castHom _ _ _, cell_castHom _ _ _⟩ h ?_ ?_).trans ?_)
  · refine (cell_comp _ _).trans (congrArg₂ (· * ·) (right_cell _ _).symm (cell_castHom _ _ _))
  · rw [map_one, map_one, one_mul]
  · exact ((cell_comp _ _).trans (congrArg (· * _) (right_cell _ _).symm)).symm

theorem bijective_evalTwo (e : E) : Function.Bijective fun s : e ⟶ outerCoeff p q =>
    (centralAct (firstProduct D D') (obj₂₃ P)).map s ▷ hom₂₃ p ≫ evalTwo p q := by
  have h₃ := bijective_toHom (X := D) (D := D') (p := act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p)
    (q := hom₂₃ q) (bijective_eval (D := D') (snd_innerSource p e))
  have h₂ := bijective_eqToHom_comp (fst_innerSource p e) (snd_innerTarget q (innerCoeff p q))
  have h₁ := bijective_eval (D := D) (g := hom₂ p)
    (g' := PairHom.snd (X := X) (D := D) (innerHom p q)) rfl e
  have h : Function.Bijective fun s : e ⟶ outerCoeff p q => evalTwoComp p q s :=
    h₃.comp (h₂.comp h₁)
  exact (funext (evalTwoComp_eq p q) : _ = _) ▸ h

theorem bijective_toHom_mk {X D : CentralCat.{w, u} k ι E} {x y : X.toGrayCat.hom i j}
    {d d' : D.toGrayCat.hom i j} {f g : x ⟶ y} {f' g' : d ⟶ d'} {a : E} {b : act D d a ≫ f' ⟶ g'}
    (hb : ∀ e, Function.Bijective fun s : e ⟶ a => (centralAct D d).map s ▷ f' ≫ b) :
    Function.Bijective fun η : f ⟶ g ≫ act X y a => (PureTensor.mk (P := ⟨x, d⟩) (Q := ⟨y, d'⟩)
      (p := ⟨f, f'⟩) (q := ⟨g, g'⟩) a η b).toHom :=
  bijective_toHom (P := ⟨x, d⟩) (Q := ⟨y, d'⟩) (p := ⟨f, f'⟩) (q := ⟨g, g'⟩) hb

theorem bijective_assocMap : Function.Bijective fun u : p ⟶ q => assocMap u := by
  have h₁ := bijective_toHom_mk (X := X) (D := firstProduct D D') (x := obj₁ P) (y := obj₁ Q)
    (f := hom₁ p) (g := hom₁ q) (bijective_evalTwo p q)
  have h₂ := bijective_eqToHom_comp (x := hom₁ p) rfl
    (congrArg (· ≫ act X (obj₁ Q) (outerCoeff p q)) (fst_innerTarget q (innerCoeff p q)))
  exact h₁.comp h₂

variable (X D D')

theorem isDenseEmbedding_bracket : IsDenseEmbedding (bracket X D D') where
  faithful _ _ := ⟨fun {p q} => (bijective_assocMap p q).injective⟩
  full _ _ := ⟨fun {p q} => (bijective_assocMap p q).surjective⟩
  exists_retract h := ⟨PairHom.mk (PairHom.mk (PairHom.fst (X := X) (D := firstProduct D D') h)
    (PairHom.fst (X := D) (D := D') (PairHom.snd (X := X) (D := firstProduct D D') h)))
      (PairHom.snd (X := D) (D := D') (PairHom.snd (X := X) (D := firstProduct D D') h)), ⟨.refl h⟩⟩
  exists_retract_id y := ⟨Pair.mk (X := secondProduct X D) (D := D')
    (Pair.mk (X := X) (D := D) (Pair.fst (X := X) (D := firstProduct D D') y)
      (Pair.fst (X := D) (D := D') (Pair.snd (X := X) (D := firstProduct D D') y)))
        (Pair.snd (X := D) (D := D') (Pair.snd (X := X) (D := firstProduct D D') y)), 𝟙 y, 𝟙 y,
          ⟨.ofIso (Bicategory.leftUnitor _).symm⟩⟩

theorem isDenseEmbedding_secondAssoc : IsDenseEmbedding (secondAssoc X D D').functor :=
  (isDenseEmbedding_bracket X D D').comp (isDenseEmbedding_mapProduct (t := 𝟭 E)
    (Φ := overIdentity (𝟙 X)) (MultifusionClassification.isDenseEmbedding_id _)
      (Ψ := overIdentity (balanceHom D D')) (MultifusionClassification.isDenseEmbedding_id _))

end FurtherProofs.RelativeProduct
