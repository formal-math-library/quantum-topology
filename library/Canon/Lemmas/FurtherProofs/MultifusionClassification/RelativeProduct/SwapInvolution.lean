import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Dense
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Swap

/-!
# The exchange of the factors is an involution

## Main results

* `swapMap_swapMap`: to exchange the factors of a relative tensor product twice does nothing.
* `isDenseEmbedding_swap`: the exchange is a dense embedding.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct)
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j l : ι}

/-- A pair of isomorphisms. -/
noncomputable def pairMapIso {P Q : (relativeProduct X D).hom i j} {f f' : Pair.fst P ⟶ Pair.fst Q}
    {g g' : Pair.snd P ⟶ Pair.snd Q} (a : f ≅ f') (b : g ≅ g') : pairHom f g ≅ pairHom f' g' :=
  pairIso (p := pairHom f g) (q := pairHom f' g') a b

section

variable {P Q : (relativeProduct X D).hom i j} (e : E) (f : Pair.fst P ⟶ Pair.fst Q)
  (g : Pair.snd P ⟶ Pair.snd Q)

/-- The passage of an object of `E` in the other order. -/
theorem swapMap_crossIso : swapMap (X := D) (D := X) (crossIso e f g).hom =
    moveTensor (X := D) (D := X) (P := swapObj D X i j P) (Q := swapObj D X i j Q) (pass X e f).hom
      (pass D e g).hom := by
  obtain ⟨a, b, h, h₁, h₂⟩ := (word_crossIso e f g).isTensor
  obtain rfl := cell_injective h₁
  obtain rfl := cell_injective h₂
  rw [h]
  exact swapMap_toHom (X := D) (D := X) _

private theorem mul_inverse {M : Type*} [Monoid M] {a a' b b' c c' : M} (ha : a * a' = 1)
    (hb : b * b' = 1) (hc : c' * c = 1) : a * (c' * b) * (b' * c * a') = 1 := by
  calc _ = a * (c' * (b * b') * c) * a' := by simp only [mul_assoc]
    _ = 1 := by rw [hb, mul_one, hc, mul_one, ha]

theorem cell_swapMap_crossIso_inv : cell (swapMap (X := D) (D := X) (crossIso e f g).inv) =
    cell (pairMap (X := D) (D := X) (P := swapObj D X i j P) (Q := swapObj D X i j Q)
        (pass D e g).inv (𝟙 f)) *
      cell (crossIso (X := D) (D := X) (P := swapObj D X i j P) (Q := swapObj D X i j Q) e g
        f).hom *
      cell (pairMap (X := D) (D := X) (P := swapObj D X i j P) (Q := swapObj D X i j Q) (𝟙 g)
        (pass X e f).inv) := by
  have h := congrArg cell ((swapMap_comp (X := D) (D := X) (crossIso e f g).inv
    (crossIso e f g).hom).symm.trans ((congrArg (swapMap (X := D) (D := X))
      (crossIso e f g).inv_hom_id).trans (swapMap_id _)))
  rw [cell_comp, cell_id, swapMap_crossIso] at h
  exact left_inv_eq_right_inv ((congrArg (_ * ·) (cell_moveTensor (X := D) (D := X)
    (P := swapObj D X i j P) (Q := swapObj D X i j Q) _ _).symm).trans h) (mul_inverse
    (cell_hom_inv (pairMapIso (X := D) (D := X) (P := swapObj D X i j P) (Q := swapObj D X i j Q)
      (Iso.refl g) (pass X e f)))
    (cell_hom_inv (pairMapIso (X := D) (D := X) (P := swapObj D X i j P) (Q := swapObj D X i j Q)
      (pass D e g) (Iso.refl f))) (cell_inv_hom _))

variable {e f g} {f' : Pair.fst P ⟶ Pair.fst Q} {g' : Pair.snd P ⟶ Pair.snd Q}

theorem word_swap_moveTensor (a : g ⟶ g' ≫ act D (Pair.snd Q) e)
    (b : act X (Pair.fst P) e ≫ f ⟶ f') :
    IsTensorWord (X := D) (D := X) (pairHom (P := swapObj D X i j P) (Q := swapObj D X i j Q) g f)
      (pairHom (P := swapObj D X i j P) (Q := swapObj D X i j Q) g' f')
      (cell (swapMap (X := D) (D := X) (moveTensor a b))) e (cell a) (cell b) := by
  have h₁ := (word_mapSecond f a).swap (X := D) (D := X)
  have h₂ := (word_mapFirst b g').swap (X := D) (D := X)
  have h₃ := (((word_mapFirst (X := D) (D := X) (P := swapObj D X i j P) (Q := swapObj D X i j Q)
    (pass D e g').inv f).comp_tensor (word_crossIso (X := D) (D := X) (P := swapObj D X i j P)
      (Q := swapObj D X i j Q) e g' f)).comp (word_mapSecond (X := D) (D := X)
        (P := swapObj D X i j P) (Q := swapObj D X i j Q) g' (pass X e f).inv))
  refine ((h₁.comp_tensor h₃).comp h₂).congr ?_ ?_ ?_
  · refine (congrArg (fun w => mapFun (swapTwoFun D X i j) (cell (pairMap (𝟙 f) a)) * w *
      mapFun (swapTwoFun D X i j) (cell (pairMap b (𝟙 g')))) ((cell_swapMap_crossIso_inv e f
        g').symm.trans (mapFun_cell (swapTwoFun D X i j) _).symm)).trans
          (Eq.trans ?_ (mapFun_cell (swapTwoFun D X i j) (moveTensor a b)))
    rw [cell_moveTensor, map_mul, map_mul, mul_assoc]
  · rw [map_one, mul_one, mul_one]
    exact (congrArg (_ * ·) (cell_inv_hom (pass D e g'))).trans (mul_one _)
  · rw [map_one, one_mul, one_mul]
    exact (congrArg (· * _) (cell_hom_inv (pass X e f))).trans (one_mul _)

end

/-- The exchange of the factors is an involution. -/
theorem swapMap_swapMap {P Q : (relativeProduct D X).hom i j} {p q : P ⟶ Q} (u : p ⟶ q) :
    swapMap (X := D) (D := X) (swapMap u) = u := by
  obtain ⟨e, _, _, a, b, rfl, rfl, rfl⟩ := exists_isTensor u
  rw [swapMap_toHom]
  exact (word_swap_moveTensor (P := swapObj X D i j P) (Q := swapObj X D i j Q) a b).isTensor.eq
    ⟨a, b, rfl, rfl, rfl⟩

theorem swapMap_bijective {P Q : (relativeProduct D X).hom i j} (p q : P ⟶ Q) :
    Function.Bijective fun u : p ⟶ q => swapMap u :=
  Function.bijective_iff_has_inverse.2 ⟨fun v => swapMap (X := D) (D := X) v, swapMap_swapMap,
    swapMap_swapMap (X := D) (D := X)⟩

variable (X D) in
/-- The exchange of the factors is a dense embedding. -/
theorem isDenseEmbedding_swap : MultifusionClassification.IsDenseEmbedding (swap X D) where
  faithful _ _ := ⟨fun {p q} => (swapMap_bijective p q).injective⟩
  full _ _ := ⟨fun {p q} => (swapMap_bijective p q).surjective⟩
  exists_retract h := ⟨swapHom (X := D) (D := X) h, ⟨.refl h⟩⟩
  exists_retract_id y := ⟨swapObj D X _ _ y, 𝟙 y, 𝟙 y,
    ⟨.ofIso (Bicategory.leftUnitor _).symm⟩⟩

end FurtherProofs.RelativeProduct
