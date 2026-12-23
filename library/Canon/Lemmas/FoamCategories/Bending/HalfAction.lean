/-
An action of a quiver Hecke algebra from images of the arrows of Rouquier's category `B`.
-/
import Canon.CategoryTheory.Preadditive.Graded
import Canon.Lemmas.KacMoody.HalfHead
import Canon.Lemmas.KacMoody.HalfKLRCorner

/-!
# Actions of `R(ν)` from functors on `B`

A linear functor on the words with the letters of `ν` in Rouquier's category `B` gives an action
of `R(ν)` on the formal sum of the images of the words: the entry of `r` from the word `y` to the
word `z` is the image of the arrow of the corner `1_z r 1_y`.

* `FoamCat.HalfModel`: the images of the words and of the arrows between them.
* `FoamCat.HalfModel.action`: the action on the sum of the images.
* `FoamCat.HalfModel.action_homKLR`: the elements of arrows act by their images.
-/

universe u w x₁ x₂

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

noncomputable section

namespace FoamCat

variable {k : Type w} [CommRing k]

section Arrows

variable {I : Type u}

/-- The arrow of `B` of the corner `1_z r 1_y`. -/
def cornerArrow {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I} (y z : WordOf ν) :
    KLRAlgebra Q ν →ₗ[k] HalfHom Q y.1 z.1 where
  toFun r := open Classical in arrowsRep Q ν y.1 r (Pi.single y (Hom₂.one _ () y.1)) z
  map_add' r s := by simp
  map_smul' c r := by simp

variable {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

/-- The element of the arrow of a corner. -/
theorem homKLR_cornerArrow (y z : WordOf ν) (r : KLRAlgebra Q ν) :
    homKLR Q ν y.1 z.1 (cornerArrow y z r) = wordIdem Q ν z.1 * r * wordIdem Q ν y.1 := by
  classical
  have : Fintype (Seq ν) := Fintype.ofFinite _
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  have h1 : homKLR Q ν y.1 y.1 (Hom₂.one _ () y.1) = wordIdem Q ν y.1 :=
    (homKLR_mk _).trans (by rw [diagKLR_one, mul_one])
  refine (wordIdem_mul_sumKLR y.1 z.2 _).symm.trans ?_
  erw [sumKLR_arrowsRep, sumKLR_single, h1]
  rw [mul_assoc]

/-- The element of an arrow is fixed by the idempotent of its source. -/
theorem homKLR_mul_wordIdem {y z : List I} (η : HalfHom Q y z) :
    homKLR Q ν y z η * wordIdem Q ν y = homKLR Q ν y z η := by
  have h1 : homKLR Q ν y y (Hom₂.one _ () y) = wordIdem Q ν y :=
    (homKLR_mk _).trans (by rw [diagKLR_one, mul_one])
  rw [← h1, ← homKLR_comp, Hom₂.one_comp]

/-- The arrows of the corners of a product. -/
theorem cornerArrow_mul [Fintype (WordOf ν)] (y z : WordOf ν) (r s : KLRAlgebra Q ν) :
    cornerArrow y z (r * s) =
      ∑ w, Hom₂.comp (cornerArrow y w s) (cornerArrow w z r) := by
  refine homKLR_injective y.2 z.2 ?_
  have h : ∀ w : WordOf ν, homKLR Q ν y.1 z.1 (Hom₂.comp (cornerArrow y w s) (cornerArrow w z r)) =
      wordIdem Q ν z.1 * r * wordIdem Q ν w.1 * (s * wordIdem Q ν y.1) := fun w => by
    rw [homKLR_comp, homKLR_cornerArrow, homKLR_cornerArrow]
    simp only [mul_assoc]
    rw [← mul_assoc (wordIdem Q ν w.1) (wordIdem Q ν w.1), wordIdem_mul_self]
  rw [homKLR_cornerArrow, map_sum, Finset.sum_congr rfl fun w _ => h w, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_wordIdem, mul_one]
  simp only [mul_assoc]

/-- The arrows of the corners of the unit. -/
theorem cornerArrow_one [DecidableEq (WordOf ν)] (y z : WordOf ν) :
    cornerArrow (Q := Q) y z 1 =
      if h : y = z then h ▸ Hom₂.one _ () y.1 else 0 := by
  refine homKLR_injective y.2 z.2 ?_
  rw [homKLR_cornerArrow, mul_one]
  split_ifs with h
  · subst h
    rw [wordIdem_mul_self]
    exact ((homKLR_mk _).trans (by rw [diagKLR_one, mul_one])).symm
  · rw [map_zero, wordIdem_mul_wordIdem_of_ne fun e => h (Subtype.ext e).symm]

end Arrows

variable {I : Type} (Q : I → I → MvPolynomial (Fin 2) k) (ν : Multiset I) (C : Type x₁)
  [Category.{x₂} C] [Preadditive C] [Linear k C]

/-- Images of the words with the letters of `ν` and of the arrows of `B` between them. -/
structure HalfModel where
  /-- The image of a word. -/
  obj : WordOf ν → C
  /-- The image of an arrow. -/
  map : ∀ y z : WordOf ν, HalfHom Q y.1 z.1 →ₗ[k] (obj y ⟶ obj z)
  /-- Identities are kept. -/
  map_one : ∀ y : WordOf ν, map y y (Hom₂.one _ () y.1) = 𝟙 (obj y)
  /-- Composites are kept. -/
  map_comp : ∀ {y z t : WordOf ν} (f : HalfHom Q y.1 z.1) (g : HalfHom Q z.1 t.1),
    map y t (Hom₂.comp f g) = map y z f ≫ map z t g

namespace HalfModel

variable {Q ν C} [Fintype (WordOf ν)] (M : HalfModel Q ν C)

/-- The sum of the images of the words. -/
abbrev total : Mat_ C := { ι := WordOf ν, X := M.obj }

/-- The action of `R(ν)` on the sum of the images of the words. -/
def action : KLRAlgebra Q ν →ₐ[k] End M.total :=
  letI := Classical.decEq (WordOf ν)
  AlgHom.ofLinearMap
    { toFun := fun r y z => M.map y z (cornerArrow y z r)
      map_add' := fun r s => funext₂ fun y z => by rw [map_add, map_add]; rfl
      map_smul' := fun c r => funext₂ fun y z => by rw [map_smul, map_smul]; rfl }
    (funext₂ fun y z => by
      change M.map y z (cornerArrow y z 1) = (𝟙 M.total : M.total ⟶ M.total) y z
      rw [cornerArrow_one]
      by_cases h : y = z
      · subst h
        rw [dif_pos rfl, M.map_one]
        exact (Mat_.id_apply_self M.total y).symm
      · rw [dif_neg h, map_zero]
        exact (Mat_.id_apply_of_ne M.total y z h).symm)
    fun r s => funext₂ fun y z => by
      change M.map y z (cornerArrow y z (r * s)) = _
      rw [cornerArrow_mul, map_sum]
      exact Finset.sum_congr rfl fun w _ => M.map_comp _ _

/-- An entry of the action. -/
theorem action_apply (r : KLRAlgebra Q ν) (y z : WordOf ν) :
    M.action r y z = M.map y z (cornerArrow y z r) :=
  rfl

/-- The element of an arrow has the image of the arrow as its entry. -/
theorem action_homKLR {y z : WordOf ν} (η : HalfHom Q y.1 z.1) :
    M.action (homKLR Q ν y.1 z.1 η) y z = M.map y z η := by
  rw [action_apply]
  refine congrArg (M.map y z) (homKLR_injective y.2 z.2 ?_)
  rw [homKLR_cornerArrow, wordIdem_mul_homKLR, homKLR_mul_wordIdem]

/-- The other entries of the element of an arrow are zero. -/
theorem action_homKLR_of_ne {y z y' z' : WordOf ν} (η : HalfHom Q y.1 z.1)
    (h : y ≠ y' ∨ z ≠ z') : M.action (homKLR Q ν y.1 z.1 η) y' z' = 0 := by
  rw [action_apply]
  refine (congrArg (M.map y' z') ?_).trans (map_zero _)
  refine homKLR_injective y'.2 z'.2 ?_
  rw [homKLR_cornerArrow, map_zero]
  rcases h with h | h
  · rw [← homKLR_mul_wordIdem η, mul_assoc, mul_assoc (homKLR Q ν y.1 z.1 η),
      wordIdem_mul_wordIdem_of_ne fun e => h (Subtype.ext e), mul_zero, mul_zero]
  · rw [← wordIdem_mul_homKLR η, ← mul_assoc,
      wordIdem_mul_wordIdem_of_ne fun e => h (Subtype.ext e.symm), zero_mul, zero_mul]

end HalfModel

end FoamCat
