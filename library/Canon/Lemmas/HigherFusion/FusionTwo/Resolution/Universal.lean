import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Lifting

/-!
# The standard resolution is universal

A strict functor `p : P ⟶ D` of linear Gray categories is a trivial fibration with chosen lifts when
it is fully faithful on 2-morphisms and an object is chosen over each object of `D` and a 1-morphism
over each 1-morphism between images of objects.  Exactly one strict functor over `D` from the
standard resolution to `P` respects the chosen lifts.  So the resolution is the universal cofibrant
replacement in the sense of Garner, the initial one of the trivial fibrations with chosen lifts.

## Main results

* `HigherFusion.LinearGrayCat.existsUnique_comp_eq_counit`: the universal property.

## See more

* R. Garner, *Homomorphisms of higher categories*, Adv. Math. 224 (2010).
-/

universe w u

open CategoryTheory Bicategory Quiver

namespace HigherFusion.LinearGrayCat

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {P D : LinearGrayCat.{w, u} k ι} {i j l m : ι}

section Unique

variable {G G' : D.words ⟶ P}
  (h : ∀ i j (a : D.hom i j), Functor.obj G i j (Word.of a) = Functor.obj G' i j (Word.of a))

include h

/-- Strict functors on words agree on objects when they agree on letters. -/
theorem Word.obj_eq (x : D.Word i j) : Functor.obj G i j x = Functor.obj G' i j x := by
  obtain ⟨_, q, rfl⟩ := x
  induction q with
  | nil => exact (Functor.obj_unit G i).trans (Functor.obj_unit G' i).symm
  | @cons l j q a ih =>
    have h' : (⟨_, Path.cons (V := D.Ob) q a, rfl⟩ : D.Word i j) =
        Word.append ⟨_, q, rfl⟩ (Word.of a) := Word.ext rfl
    exact (congrArg (Functor.obj G i j) h').trans ((Functor.obj_tensor G _ _).trans
      ((congrArg₂ P.tensor ih (h _ _ a)).trans ((congrArg (Functor.obj G' i j) h').trans
        (Functor.obj_tensor G' _ _)).symm))

variable (h' : ∀ i j (x y : D.Word i j) (f : x.1 ⟶ y.1),
  mapArr (Functor.fn G i j) (arr (gen f : x ⟶ y)) =
    mapArr (Functor.fn G' i j) (arr (gen f : x ⟶ y)))

include h'

/-- Strict functors on words agree on 1-morphisms when they agree on letters and generators. -/
theorem Word.mapArr_eq {x y : D.Word i m} (f : x ⟶ y) :
    mapArr (Functor.fn G i m) (arr f) = mapArr (Functor.fn G' i m) (arr f) := by
  obtain ⟨f, L, hf⟩ := f
  induction L generalizing x with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hf
    exact (mapArr_id (Functor.fn G i m) x).trans ((congrArg idArr (obj_eq h x)).trans
      (mapArr_id (Functor.fn G' i m) x).symm)
  | cons t L ih =>
    obtain ⟨rfl, f, hf, rfl⟩ := hf
    obtain ⟨j, l, v, w, a, b, p⟩ := t
    have e : (⟨_, ⟨j, l, v, w, a, b, p⟩ :: L, rfl, f, hf, rfl⟩ : Hom (v.append (a.append w)) y) =
        Hom.comp ((leftMap v _ _).obj ((rightMap w _ _).obj (gen p))) ⟨f, L, hf⟩ :=
      Hom.ext (congrArg (· :: L) (congrArg₂ (fun v w => (⟨_, _, v, w, a, b, p⟩ : D.Step i m))
        v.append_nil.symm w.nil_append.symm))
    have key (F : D.words ⟶ P) : mapArr (Functor.fn F i m) (arr
        (Hom.comp ((leftMap v _ _).obj ((rightMap w _ _).obj (gen p))) ⟨f, L, hf⟩)) =
        hcomp (leftArr P (Functor.obj F i j v) (rightArr P (Functor.obj F l m w)
          (mapArr (Functor.fn F j l) (arr (gen p : a ⟶ b)))))
            (mapArr (Functor.fn F i m) (arr (⟨f, L, hf⟩ : Hom _ _))) :=
      (congrArg (mapArr (Functor.fn F i m)) (arr_comp_eq (B := D.words.hom i m) _ _)).trans
        ((mapArr_hcomp (Functor.fn F i m) rfl).trans (congrArg (hcomp · _)
          ((mapArr_leftArr F v (rightArr D.words w (arr (gen p)))).trans
            (congrArg (leftArr P _) (mapArr_rightArr F w (arr (gen p)))))))
    refine (congrArg (fun q => mapArr (Functor.fn G i m) (arr q)) e).trans ((key G).trans ?_)
    refine Eq.trans ?_ ((congrArg (fun q => mapArr (Functor.fn G' i m) (arr q)) e).trans
      (key G')).symm
    rw [obj_eq h, obj_eq h, h', ih]

end Unique

/-- **The universal cofibrant replacement.** Let the strict functor `p : P ⟶ D` be fully faithful on
2-morphisms, and choose an object `s a` of `P` over each object `a` of `D` and a 1-morphism `t f` of
`P` over each 1-morphism `f` of `D` between the images of two objects of `P`. Then there is exactly
one strict functor over `D` from the standard resolution to `P` that takes each word with one letter
to the chosen object and each generating 1-morphism to the chosen 1-morphism. -/
theorem existsUnique_comp_eq_counit (p : P ⟶ D)
    [∀ i j x y, ((Functor.fn p i j).map x y).Full]
    [∀ i j x y, ((Functor.fn p i j).map x y).Faithful] {s : ∀ {i j}, D.hom i j → P.hom i j}
    (hs : ∀ {i j} (a : D.hom i j), Functor.obj p i j (s a) = a)
    {t : ∀ {i j} {x y : P.hom i j}, (Functor.obj p i j x ⟶ Functor.obj p i j y) → (x ⟶ y)}
    (ht : ∀ {i j} {x y : P.hom i j} (f : Functor.obj p i j x ⟶ Functor.obj p i j y),
      ((Functor.fn p i j).map x y).obj (t f) = f) :
    ∃! G : D.resolution.left ⟶ P, G ≫ p = D.counit ∧
      (∀ i j (a : D.hom i j), Functor.obj G i j (of a) = s a) ∧
      ∀ i j (x y : D.resolution.left.hom i j) (f : x.1 ⟶ y.1)
        (g : Functor.obj p i j (Functor.obj G i j x) ⟶ Functor.obj p i j (Functor.obj G i j y)),
        HEq f g → ((Functor.fn G i j).map x y).obj (gen f) = t g := by
  have hs' i j (a : D.hom i j) : Functor.obj p i j (s a) = Functor.obj D.counit i j (of a) := hs a
  let g i j (x y : D.Word i j) (f : x.1 ⟶ y.1) :
      (Word.over (fun _ _ => s) x).1 ⟶ (Word.over (fun _ _ => s) y).1 :=
    t (castArr f (Word.obj_over _ p D.counit hs' x).symm (Word.obj_over _ p D.counit hs' y).symm)
  obtain ⟨G, hG, hx, hf⟩ := Word.exists_comp_eq _ p D.counit hs' g
    fun i j x y f => (congrArg arr (ht _)).trans (arr_castArr _ _ _)
  have ht' {i j} {x y x' y' : P.hom i j} (hx : x = x') (hy : y = y')
      {f : Functor.obj p i j x ⟶ Functor.obj p i j y}
      {f' : Functor.obj p i j x' ⟶ Functor.obj p i j y'} (h : arr f = arr f') :
      arr (t f) = arr (t f') := by
    subst hx hy; rw [eq_of_arr h]
  have hc {i j} {x y x' y' : D.hom i j} (f : x ⟶ y) (hx : x = x') (hy : y = y') :
      HEq f (castArr f hx hy) := by
    subst hx hy; rfl
  have hv {G' : D.words ⟶ P} (h : G' ≫ p = D.counit) {i j} (x : D.Word i j) :
      x.1 = Functor.obj p i j (Functor.obj G' i j x) :=
    (congrArg (fun F : D.words ⟶ D => Functor.obj F i j x) h).symm
  have hx' i j (a : D.hom i j) : Functor.obj G i j (of a) = s a :=
    (hx i j (of a)).trans (composePath_toPath (C := P.Ob) (s a))
  refine ⟨G, ⟨hG, hx', fun i j x y f g hg => eq_of_arr <| (hf i j x y f).trans <|
    ht' (hx i j x).symm (hx i j y).symm <| (arr_castArr _ _ _).trans <|
      arr_eq_of_heq (hv hG x) (hv hG y) hg⟩, fun G' ⟨h, h₀, h₁⟩ => ?_⟩
  have h₀' i j (a : D.hom i j) := (h₀ i j a).trans (hx' i j a).symm
  have h₁' i j (x y : D.Word i j) (f : x.1 ⟶ y.1) : mapArr (Functor.fn G' i j)
      (arr (gen f : x ⟶ y)) = mapArr (Functor.fn G i j) (arr (gen f : x ⟶ y)) :=
    (congrArg arr (h₁ i j x y f _ (hc f (hv h x) (hv h y)))).trans <|
      (ht' ((Word.obj_eq h₀' x).trans (hx i j x)) ((Word.obj_eq h₀' y).trans (hx i j y))
        ((arr_castArr _ _ _).trans (arr_castArr _ _ _).symm)).trans (hf i j x y f).symm
  refine functor_ext_cells (fun _ _ => Word.obj_eq h₀') (fun _ _ _ _ => Word.mapArr_eq h₀' h₁')
    fun i j _ _ _ _ θ => cell_ext p (Word.mapArr_eq h₀' h₁' _) (Word.mapArr_eq h₀' h₁' _)
      (congrArg (fun F : D.words ⟶ D => mapCell (Functor.fn F i j) (cell θ)) (h.trans hG.symm))

end HigherFusion.LinearGrayCat
