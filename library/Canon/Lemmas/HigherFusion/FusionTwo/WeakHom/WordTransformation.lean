import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.WordFunctors

/-!
# The ends of words are a monoidal transformation

A strict functor `G` to the Gray monoid of words of a monoidal 2-functor `H` gives two strict
functors, to the sources and to the targets of the ends of words.  The ends themselves are a
monoidal transformation from the first to the composite of the second with `H`.

## Main results

* `CategoryTheory.Bicategory.Ends.exists_wordTransformation`: the transformation.
-/

universe w u

open CategoryTheory Bicategory HigherFusion Pseudofunctor FreeMonoidalCategory
open FurtherProofs.MultifusionClassification
open scoped CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory.Ends

variable {k : Type w} [Field k] {ι ι' : Type} {X : LinearGrayCat.{w, u} k ι}
  {Y : LinearGrayCat.{w, u} k ι'} {i : ι} {j : ι'}
  {H : MonoidalHomomorphism (X.monoidalBicategory i) (Y.monoidalBicategory j)}

section Squares

variable {v v' w w' x x' : Word (X.hom i i).Obj}

/-- Structural squares carry tensor products to tensor products of words. -/
theorem tensorHom_comp_formalHom (hx : x = v.append w) (hx' : x' = v'.append w')
    {f : wordEnd H v ⟶ wordEnd H v'} {g : wordEnd H w ⟶ wordEnd H w'}
    {t : wordEnd H x ⟶ wordEnd H x'} (ht : HEq t (box f g))
    (p : MonoidalCategoryStruct.tensorObj v.formal w.formal ⟶ x.formal)
    (p' : MonoidalCategoryStruct.tensorObj v'.formal w'.formal ⟶ x'.formal) :
    tensorHom f g ≫ formalHom p' = formalHom p ≫ t := by
  subst hx hx'
  obtain rfl := eq_of_heq ht
  obtain rfl : p' = (v'.formalAppend w').inv := Subsingleton.elim _ _
  rw [box, ← Category.assoc, formalHom_comp p _ (𝟙 _), formalHom_self]
  exact (Category.id_comp _).symm

open MonoidalCategory in
/-- Structural squares between tensor products of three ends agree. -/
theorem assocHom_formalHom {a b c d e x y : FreeMonoidalCategory (X.hom i i).Obj} (p : a ⊗ b ⟶ d)
    (q : d ⊗ c ⟶ x) (r : x ⟶ y) (s : b ⊗ c ⟶ e) (t : a ⊗ e ⟶ y) :
    tensorHom (formalHom (H := H) p) (𝟙 (formalObj H c)) ≫ formalHom q ≫ formalHom r =
      assocHom (formalObj H a) (formalObj H b) (formalObj H c) ≫
        tensorHom (𝟙 (formalObj H a)) (formalHom s) ≫ formalHom t := by
  have h₁ : tensorHom (formalHom (H := H) p) (𝟙 (formalObj H c)) = formalHom (p ▷ c) :=
    (congrArg (tensorHom _) (formalHom_self (𝟙 c)).symm).trans (tensorHom_formalHom _ _ _)
  have h₂ : tensorHom (𝟙 (formalObj H a)) (formalHom s) = formalHom (a ◁ s) :=
    (congrArg (tensorHom · _) (formalHom_self (𝟙 a)).symm).trans (tensorHom_formalHom _ _ _)
  have h₃ : assocHom (formalObj H a) (formalObj H b) (formalObj H c) =
    formalHom (α_ a b c).hom := rfl
  exact (congrArg₂ (· ≫ ·) h₁ (formalHom_comp q r (q ≫ r))).trans
    ((formalHom_comp _ _ (p ▷ c ≫ q ≫ r)).trans
      ((congrArg₂ (· ≫ ·) h₃ ((congrArg (· ≫ formalHom t) h₂).trans
        (formalHom_comp (a ◁ s) t (a ◁ s ≫ t)))).trans
          (formalHom_comp _ _ (p ▷ c ≫ q ≫ r))).symm)

/-- A square with identities as sides, with other names for them. -/
theorem exists_square {e e' : Ends H} {f : e ⟶ e'} (hf : OverEnd.thin _ f) {u : e.src ⟶ e'.src}
    {p : e.tgt ⟶ e'.tgt} (hu : arr u = idArr e.src) (hp : arr p = idArr e.tgt) :
    ∃ n, (⟨u, p, n⟩ : e ⟶ e') = f := by
  obtain ⟨u', p', n⟩ := f
  obtain rfl : u = u' := eq_of_arr (hu.trans hf.1.symm)
  obtain rfl : p = p' := eq_of_arr (hp.trans hf.2.symm)
  exact ⟨n, rfl⟩

end Squares

variable [H.toMonoidalHomomorphismData.toPseudofunctor.IsLinear k]
  {R : LinearGrayCat.{w, u} k (Fin 1)} (G : R ⟶ wordGray H)

/-- The word of an object. -/
abbrev wordAt (a : R.hom 0 0) : words H := LinearGrayCat.Functor.obj G 0 0 a

/-- The square of a 1-morphism. -/
abbrev squareAt {a b : R.hom 0 0} (f : a ⟶ b) :
    wordEnd H (wordAt G a) ⟶ wordEnd H (wordAt G b) :=
  ((LinearGrayCat.Functor.fn G 0 0).map a b).obj f

/-- Words of tensor products. -/
theorem wordAt_tensor (a b : R.hom 0 0) :
    wordAt G (R.tensor a b) = Word.append (wordAt G a) (wordAt G b) :=
  LinearGrayCat.Functor.obj_tensor G a b

/-- The square of a tensor product of 1-morphisms. -/
theorem squareAt_tensor {a b a' b' : R.hom 0 0} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (squareAt G ((R.monoidalBicategory 0).tensorHom f g))
      (box (squareAt G f) (squareAt G g)) := by
  refine (congr_arg_heq (fun F : _ ⥤ᵖ _ => F.map (f ×ₘ g))
    (LinearGrayCat.Functor.map_tensor 0 G)).symm.trans (heq_of_eq ?_)
  exact (box_comp (squareAt G f) (𝟙 _) (𝟙 _) (squareAt G g) (.inl ⟨rfl, rfl⟩)).trans
    (congrArg₂ box (Category.comp_id _) (Category.id_comp _))

/-- The square of an equality. -/
theorem squareAt_eqToHom {a b : R.hom 0 0} (h : a = b)
    (p : (wordAt G a).formal ⟶ (wordAt G b).formal) :
    squareAt G (eqToHom h) = formalHom p := by
  subst h
  rw [formalHom_self]
  exact (LinearGrayCat.Functor.fn G 0 0).map_id a

/-- The sources of the ends, as a monoidal 2-functor. -/
abbrev srcHom : MonoidalHomomorphism (R.monoidalBicategory 0) (Y.monoidalBicategory j) :=
  (LinearGrayCat.Functor.strictTensorHom 0 (G ≫ srcFunctor H)).monoidalHomomorphism

/-- The targets of the ends, as a monoidal 2-functor. -/
abbrev tgtHom : MonoidalHomomorphism (R.monoidalBicategory 0) (X.monoidalBicategory i) :=
  (LinearGrayCat.Functor.strictTensorHom 0 (G ≫ tgtFunctor H)).monoidalHomomorphism

/-- The formal tensor product of words. -/
def formalMul (a b : R.hom 0 0) : MonoidalCategoryStruct.tensorObj (wordAt G a).formal
    (wordAt G b).formal ⟶ (wordAt G (R.tensor a b)).formal :=
  (Word.formalAppend _ _).inv ≫ eqToHom (congrArg Word.formal (wordAt_tensor G a b).symm)

/-- Tensor products of words have a square whose sides are the comparisons. -/
theorem exists_mul (a b : R.hom 0 0) : ∃ n, (⟨(srcHom G).χApp a b, (tgtHom G).χApp a b, n⟩ :
    tensorObj (wordEnd H (wordAt G a)) (wordEnd H (wordAt G b)) ⟶
      wordEnd H (wordAt G (R.tensor a b))) = formalHom (formalMul G a b) :=
  exists_square (e := tensorObj (wordEnd H (wordAt G a)) (wordEnd H (wordAt G b)))
    (f := formalHom (formalMul G a b)) (thin_formalHom _)
    (LinearGrayCat.Functor.arr_χApp (G ≫ srcFunctor H) 0 a b)
    (LinearGrayCat.Functor.arr_χApp (G ≫ tgtFunctor H) 0 a b)

/-- The ends of words. -/
def wordFamily : EndFamily (srcHom G) (tgtHom G) H where
  mor a := (wordEnd H (wordAt G a)).mor
  nat f := (squareAt G f).iso
  mul a b := (exists_mul G a b).choose

/-- The squares at tensor products are structural. -/
theorem mulSq_wordFamily (a b : R.hom 0 0) :
    (wordFamily G).mulSq a b = formalHom (formalMul G a b) := (exists_mul G a b).choose_spec

/-- **The ends of words are a monoidal transformation.** -/
theorem exists_wordTransformation :
    ∃ θ : MonoidalTransformation (srcHom G) (FurtherNotions.compHomomorphism (tgtHom G) H),
      ∀ a, IsEquivalence (θ.app a) :=
  (wordFamily G).exists_monoidalTransformation
    (LinearGrayCat.Functor.isStrict_monoidalHomomorphism (G ≫ srcFunctor H) 0)
    (LinearGrayCat.Functor.isStrict_monoidalHomomorphism (G ≫ tgtFunctor H) 0)
    (fun {a b _ _} η => (((LinearGrayCat.Functor.fn G 0 0).map a b).map η).2)
    (fun a => (LinearGrayCat.Functor.fn G 0 0).map_id a)
    (fun f g => (LinearGrayCat.Functor.fn G 0 0).map_comp f g)
    (fun {a b a' b'} f g => by
      rw [mulSq_wordFamily, mulSq_wordFamily]
      exact tensorHom_comp_formalHom (wordAt_tensor G a b) (wordAt_tensor G a' b')
        (squareAt_tensor G f g) _ _)
    (fun a b c => by
      have h : (wordFamily G).sq ((R.monoidalBicategory 0).assocApp a b c) = formalHom
          (eqToHom (congrArg (fun x => (wordAt G x).formal) (R.tensor_assoc a b c))) :=
        squareAt_eqToHom G (R.tensor_assoc a b c) _
      rw [mulSq_wordFamily, mulSq_wordFamily, mulSq_wordFamily, mulSq_wordFamily, h]
      exact assocHom_formalHom _ _ _ _ _)
    (fun a => isEquivalence_formalObj _)

end CategoryTheory.Bicategory.Ends
