import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Balance

/-!
# The actions on a relative tensor product in words

The two factors of a relative tensor product give two actions on its 1-morphisms.  Each acts on one
component, and its structure isomorphisms are pairs of those of this factor and the identity.

## Main results

* `word_actMap_second`, `word_actTensor_second`, `word_pass_second`: the action of the second
  factor.
* `word_actMap_first`, `word_actTensor_first`, `word_pass_first`: the action of the first factor.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j l : ι}

section

variable {P Q : (relativeProduct X D).hom i j} {p q : P ⟶ Q}

/-- The inverse of a pair. -/
theorem IsPairWord.inv {φ : p ≅ q} {f f' : Pair.fst P ⟶ Pair.fst Q} {g g' : Pair.snd P ⟶ Pair.snd Q}
    {a : f ≅ f'} {b : g ≅ g'} (hf : PairHom.fst p = f) (hf' : PairHom.fst q = f')
    (hg : PairHom.snd p = g) (hg' : PairHom.snd q = g')
    (h : IsPairWord p q (cell φ.hom) (cell a.hom) (cell b.hom)) :
    IsPairWord q p (cell φ.inv) (cell a.inv) (cell b.inv) := by
  subst hf hf' hg hg'
  have e : φ = pairIso a b := Iso.ext (by
    obtain ⟨u, hu, h⟩ := h
    exact (cell_injective hu).trans (h.eq (isPair_pairIso a b)))
  subst e
  exact ⟨_, rfl, _, _, rfl, rfl, rfl⟩

end

section Second

variable (P : (relativeProduct X D).hom i j) (e e' : E)

theorem fst_act_second : PairHom.fst (act (secondProduct X D) P e) = 𝟙 (Pair.fst P) :=
  fst_actRight P _

theorem snd_act_second : PairHom.snd (act (secondProduct X D) P e) = act D (Pair.snd P) e :=
  snd_actRight P _

variable {e e'} in
theorem word_actMap_second (s : e ⟶ e') :
    IsPairWord (act (secondProduct X D) P e) (act (secondProduct X D) P e')
      (actMap (secondProduct X D) P s) 1 (actMap D (Pair.snd P) s) :=
  ((word_productMap X D.central i s).actRight P).congr
    (actMap_eq (secondProduct X D) P s).symm (map_one _) (actMap_eq D (Pair.snd P) s).symm

theorem word_actUnit_second :
    IsPairWord (𝟙 P) (act (secondProduct X D) P (tensorUnit E))
      (cell (actUnit (secondProduct X D) P).hom) 1 (cell (actUnit D (Pair.snd P)).hom) :=
  (((word_productUnit X D.central i).actRight P).cast ((congrArg (castEnd _).obj
    (((relativeProduct X D).right P).map_id _)).trans (castEnd_id _)) rfl).congr
      (cell_actUnit (secondProduct X D) P).symm (map_one _) (cell_actUnit D (Pair.snd P)).symm

theorem word_actTensor_second :
    IsPairWord (act (secondProduct X D) P e ≫ act (secondProduct X D) P e')
      (act (secondProduct X D) P (tensorObj e e'))
      (cell (actTensor (secondProduct X D) P e e').hom) 1
      (cell (actTensor D (Pair.snd P) e e').hom) :=
  (((word_productMul X D.central i e e').actRight P).cast
    ((relativeProduct X D).actRight_comp P _ _) rfl).congr
      (cell_actTensor (secondProduct X D) P e e').symm (map_one _)
        (cell_actTensor D (Pair.snd P) e e').symm

variable {P} in
theorem word_pass_second {Q : (relativeProduct X D).hom i j} (p : P ⟶ Q) :
    IsPairWord (act (secondProduct X D) P e ≫ p) (p ≫ act (secondProduct X D) Q e)
      (cell (pass (secondProduct X D) e p).hom) 1 (cell (pass D e (PairHom.snd p)).hom) :=
  (IsPairWord.swapRight (((secondProduct X D).central.fn i).obj e) p).congr
    (cell_pass (secondProduct X D) e p).symm (cross_id_left _ _ _)
      (cell_pass D e (PairHom.snd p)).symm

end Second

section First

variable (P : (relativeProduct X D).hom i j) (e e' : E)

theorem fst_act_first : PairHom.fst (act (firstProduct X D) P e) = act X (Pair.fst P) e :=
  fst_actRight_first P _

theorem snd_act_first : PairHom.snd (act (firstProduct X D) P e) = 𝟙 (Pair.snd P) :=
  snd_actRight_first P _

variable {e e'} in
theorem word_actMap_first (s : e ⟶ e') :
    IsPairWord (act (firstProduct X D) P e) (act (firstProduct X D) P e')
      (actMap (firstProduct X D) P s) (actMap X (Pair.fst P) s) 1 :=
  ((word_firstMap D X.central i s).actRight P).congr
    (actMap_eq (firstProduct X D) P s).symm (actMap_eq X (Pair.fst P) s).symm (map_one _)

theorem word_actUnit_first :
    IsPairWord (𝟙 P) (act (firstProduct X D) P (tensorUnit E))
      (cell (actUnit (firstProduct X D) P).hom) (cell (actUnit X (Pair.fst P)).hom) 1 :=
  (((word_firstUnit D X.central i).actRight P).cast ((congrArg (castEnd _).obj
    (((relativeProduct X D).right P).map_id _)).trans (castEnd_id _)) rfl).congr
      (cell_actUnit (firstProduct X D) P).symm (cell_actUnit X (Pair.fst P)).symm (map_one _)

theorem word_actTensor_first :
    IsPairWord (act (firstProduct X D) P e ≫ act (firstProduct X D) P e')
      (act (firstProduct X D) P (tensorObj e e'))
      (cell (actTensor (firstProduct X D) P e e').hom) (cell (actTensor X (Pair.fst P) e e').hom)
      1 :=
  (((word_firstMul D X.central i e e').actRight P).cast
    ((relativeProduct X D).actRight_comp P _ _) rfl).congr
      (cell_actTensor (firstProduct X D) P e e').symm
        (cell_actTensor X (Pair.fst P) e e').symm (map_one _)

theorem word_actUnit_first_inv :
    IsPairWord (act (firstProduct X D) P (tensorUnit E)) (𝟙 P)
      (cell (actUnit (firstProduct X D) P).inv) (cell (actUnit X (Pair.fst P)).inv) 1 :=
  (IsPairWord.inv (a := actUnit X (Pair.fst P)) (b := Iso.refl (𝟙 (Pair.snd P))) rfl
    (fst_act_first P _) rfl (snd_act_first P _)
    ((word_actUnit_first P).congr rfl rfl (cell_id _).symm)).congr rfl rfl (cell_id _)

theorem word_actTensor_first_inv :
    IsPairWord (act (firstProduct X D) P (tensorObj e e'))
      (act (firstProduct X D) P e ≫ act (firstProduct X D) P e')
      (cell (actTensor (firstProduct X D) P e e').inv) (cell (actTensor X (Pair.fst P) e e').inv)
      1 :=
  (IsPairWord.inv (a := actTensor X (Pair.fst P) e e') (b := Iso.refl (𝟙 (Pair.snd P)))
    (congrArg₂ (· ≫ ·) (fst_act_first P e) (fst_act_first P e')) (fst_act_first P _)
    ((congrArg₂ (· ≫ ·) (snd_act_first P e) (snd_act_first P e')).trans
      (Bicategory.Strict.id_comp _)) (snd_act_first P _)
    ((word_actTensor_first P e e').congr rfl rfl (cell_id _).symm)).congr rfl rfl (cell_id _)

variable {P} in
theorem word_pass_first {Q : (relativeProduct X D).hom i j} (p : P ⟶ Q) :
    IsPairWord (act (firstProduct X D) P e ≫ p) (p ≫ act (firstProduct X D) Q e)
      (cell (pass (firstProduct X D) e p).hom) (cell (pass X e (PairHom.fst p)).hom) 1 :=
  (IsPairWord.swapRight (((firstProduct X D).central.fn i).obj e) p).congr
    (cell_pass (firstProduct X D) e p).symm (cell_pass X e (PairHom.fst p)).symm
      (cross_id_left _ _ _)

end First

end FurtherProofs.RelativeProduct
