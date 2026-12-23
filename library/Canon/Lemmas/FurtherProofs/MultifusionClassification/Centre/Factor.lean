/-
Factors of morphisms of linear Gray categories with a central functor.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.ExtendedFunctor

/-!
# Morphisms over a braided category that factor through a dense functor

Let a morphism of linear Gray categories over `E` be a strict functor whose values generate its
target.  If the functor of another morphism factors through it, then so does the morphism, in a
unique way.

* `FurtherProofs.MultifusionClassification.factor`: the factor.
* `FurtherProofs.MultifusionClassification.hom_ext_of_comp`: it is unique.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

open Cells (mapFun tensorLeft tensorRight left right)
open ShortProofs.HigherFusion.WittBimodule

variable {k : Type w} [Field k] {ι : Type} {i j l : ι}

section

variable {D D' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D') {w : D.CentralEnd} {z : D'.CentralEnd}
  (t : ∀ i, (Φ.endMap i).obj (w.app i) ⟶ z.app i) {α : Sort*} {p : α → D.hom i j}

/-- 2-morphisms carry the images of half-braidings to half-braidings if they do at generating
objects. -/
theorem imageBraiding_comm (hp : (D.hom i j).Generates p)
    (h : ∀ a, (CentralEnd.imageBraiding Φ w (p a)).hom ≫ (D'.actLeft (Φ.obj i j (p a))).map (t j) =
      (D'.actRight (Φ.obj i j (p a))).map (t i) ≫ (z.halfBraiding (Φ.obj i j (p a))).hom)
    (x : D.hom i j) :
    (CentralEnd.imageBraiding Φ w x).hom ≫ (D'.actLeft (Φ.obj i j x)).map (t j) =
      (D'.actRight (Φ.obj i j x)).map (t i) ≫ (z.halfBraiding (Φ.obj i j x)).hom := by
  refine eq_of_isCondensate_map (Φ.fn i j) (hp x) fun a f => ?_
  have h₁ := (CentralEnd.legsComm_imageBraiding Φ w f).comp (legsComm_swapLeft D' (t j) _)
  have h₂ := (legsComm_swapRight D' (t i) (((Φ.fn i j).map x (p a)).obj f)).comp (z.natural _)
  rw [h] at h₁
  exact (cancel_mono (D'.swapLeft (z.app j) _).hom).1 (h₁.trans h₂.symm)

end

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

section

variable {D D' : LinearGrayCat.{w, u} k ι} {Φ : D ⟶ D'} {J : D.CentralFunctor E}
  {J' : D'.CentralFunctor E} {t : ∀ i, J.fn i ⋙ Φ.endMap i ≅ J'.fn i} {e : E}

/-- Isomorphisms carry half-braidings to half-braidings if they do for the images of the
half-braidings. -/
theorem compat_iff {x : D.hom i j} :
    ((Φ.fn i j).map x x).map (J.halfBraiding e x).hom ≫
          eqToHom (Functor.congr_obj (Φ.actLeft_comp_fn x) _) ≫
          (D'.actLeft (Φ.obj i j x)).map ((t j).hom.app e) =
        eqToHom (Functor.congr_obj (Φ.actRight_comp_fn x) _) ≫
          (D'.actRight (Φ.obj i j x)).map ((t i).hom.app e) ≫
          (J'.halfBraiding e (Φ.obj i j x)).hom ↔
      (CentralEnd.imageBraiding Φ (J.obj e) x).hom ≫
          (D'.actLeft (Φ.obj i j x)).map ((t j).hom.app e) =
        (D'.actRight (Φ.obj i j x)).map ((t i).hom.app e) ≫
          (J'.halfBraiding e (Φ.obj i j x)).hom := by
  rw [CentralEnd.imageBraiding, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom,
    Category.assoc, Category.assoc]
  exact (eqToHom_comp_iff _ _ _).symm

/-- The words of the half-braidings along isomorphisms that are compatible with them. -/
theorem word_compat (c : LinearGrayCat.CentralFunctor.Compat Φ J J') (e : E) (x : D.hom i j) :
    mapFun (Φ.fn i j) (Cells.cell (J.halfBraiding e x).hom) *
        tensorLeft D' (Φ.obj i j x) (Cells.cell ((c.iso j).hom.app e)) =
      tensorRight D' (Φ.obj i j x) (Cells.cell ((c.iso i).hom.app e)) *
        Cells.cell (J'.halfBraiding e (Φ.obj i j x)).hom := by
  have h := congrArg Cells.cell (c.halfBraiding e x)
  rwa [Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, Cells.cell_eqToHom,
    Cells.cell_eqToHom, one_mul, one_mul, Cells.cell_actLeft, Cells.cell_actRight] at h

end

variable {X X' Z : CentralCat.{w, u} k ι E} (η : X ⟶ X') (Ψ : X'.toGrayCat ⟶ Z.toGrayCat)
  (c : LinearGrayCat.CentralFunctor.Compat (η.functor ≫ Ψ) X.central Z.central)

/-- The isomorphisms of a factor of a morphism. -/
def factorIso (i : ι) : X'.central.fn i ⋙ Ψ.endMap i ≅ Z.central.fn i :=
  CategoryTheory.Functor.isoWhiskerRight (η.compat.iso i).symm (Ψ.endMap i) ≪≫
    CategoryTheory.Functor.associator (X.central.fn i) (η.functor.endMap i) (Ψ.endMap i) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (X.central.fn i)
      (LinearGrayCat.Functor.endMapCompIso η.functor Ψ i).symm ≪≫ c.iso i

/-- The isomorphisms of a factor are monoidal. -/
theorem factorIso_isMonoidal (i : ι) : NatTrans.IsMonoidal (factorIso η Ψ c i).hom := by
  have := η.compat.isMonoidal i
  have := c.isMonoidal i
  dsimp only [factorIso, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.isoWhiskerLeft_hom, CategoryTheory.Functor.isoWhiskerRight_hom]
  infer_instance

/-- The word of an isomorphism of a factor. -/
theorem word_factorIso (i : ι) (e : E) : Cells.cell ((factorIso η Ψ c i).hom.app e) =
    mapFun (Ψ.fn i i) (Cells.cell ((η.compat.iso i).inv.app e)) *
      Cells.cell ((c.iso i).hom.app e) := by
  simp only [factorIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    CategoryTheory.Functor.isoWhiskerLeft_hom, CategoryTheory.Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app, Category.id_comp]
  refine (Cells.cell_comp _ _).trans (congrArg₂ (· * ·) (Cells.cell_endMap Ψ _) ?_)
  refine (Cells.cell_comp _ _).trans (Eq.trans (congrArg (· * _) ?_) (one_mul _))
  rw [LinearGrayCat.Functor.endMapCompIso, eqToIso.inv, eqToHom_app]
  exact Cells.cell_eqToHom _

/-- The word of the inverse of an isomorphism is inverse. -/
theorem word_inv_mul {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    Cells.cell e.inv * Cells.cell e.hom = 1 := by
  rw [← Cells.cell_comp, Iso.inv_hom_id, Cells.cell_id]

/-- The image of the inverse of a compatibility isomorphism is inverse on the left. -/
theorem map_inv_mul_map (i : ι) (e : E) :
    mapFun (Ψ.fn i i) (Cells.cell ((η.compat.iso i).inv.app e)) *
      mapFun (Ψ.fn i i) (Cells.cell ((η.compat.iso i).hom.app e)) = 1 := by
  rw [← map_mul]
  exact (congrArg _ (word_inv_mul ((η.compat.iso i).app e))).trans (map_one _)

/-- The image of the inverse of a compatibility isomorphism is inverse on the right. -/
theorem map_mul_map_inv (i : ι) (e : E) :
    mapFun (Ψ.fn i i) (Cells.cell ((η.compat.iso i).hom.app e)) *
      mapFun (Ψ.fn i i) (Cells.cell ((η.compat.iso i).inv.app e)) = 1 := by
  rw [← map_mul]
  exact (congrArg _ (word_inv_mul ((η.compat.iso i).symm.app e))).trans (map_one _)

/-- An equation in a monoid, solved for a factor and used in another one. -/
theorem mul_eq_of_inverse {M : Type*} [Monoid M] {m g l l' r r' p q z : M} (h : m * l = r * g)
    (hr : r' * r = 1) (hl : l * l' = 1) (h' : m * p = q * z) : g * (l' * p) = r' * q * z :=
  calc g * (l' * p) = r' * (r * g) * (l' * p) := by rw [← mul_assoc r', hr, one_mul]
    _ = r' * (m * (l * l') * p) := by rw [← h]; simp only [mul_assoc]
    _ = r' * q * z := by rw [hl, mul_one, h', mul_assoc]

/-- The words of the half-braidings at values along the isomorphisms of a factor. -/
theorem word_factorIso_halfBraiding (e : E) (x : X.toGrayCat.hom i j) :
    mapFun (Ψ.fn i j) (Cells.cell (X'.central.halfBraiding e (η.functor.obj i j x)).hom) *
        tensorLeft Z.toGrayCat (Ψ.obj i j (η.functor.obj i j x))
          (Cells.cell ((factorIso η Ψ c j).hom.app e)) =
      tensorRight Z.toGrayCat (Ψ.obj i j (η.functor.obj i j x))
          (Cells.cell ((factorIso η Ψ c i).hom.app e)) *
        Cells.cell (Z.central.halfBraiding e (Ψ.obj i j (η.functor.obj i j x))).hom := by
  have h₁ := congrArg (mapFun (Ψ.fn i j)) (word_compat η.compat e x)
  have h₂ : mapFun (Ψ.fn i j) (mapFun (η.functor.fn i j)
        (Cells.cell (X.central.halfBraiding e x).hom)) *
      tensorLeft Z.toGrayCat (Ψ.obj i j (η.functor.obj i j x))
        (Cells.cell ((c.iso j).hom.app e)) = _ := word_compat c e x
  rw [map_mul, map_mul, Cells.mapFun_tensorLeft, Cells.mapFun_tensorRight] at h₁
  rw [word_factorIso, word_factorIso, map_mul, map_mul]
  exact mul_eq_of_inverse h₁ (by rw [← map_mul, map_inv_mul_map, map_one])
    (by rw [← map_mul, map_mul_map_inv, map_one]) h₂

/-- The isomorphisms of a factor carry half-braidings to half-braidings. -/
theorem factorIso_halfBraiding (hη : IsAdditivelyDense η.functor) (e : E)
    (x : X'.toGrayCat.hom i j) :
    (CentralEnd.imageBraiding Ψ (X'.central.obj e) x).hom ≫
        (Z.toGrayCat.actLeft (Ψ.obj i j x)).map ((factorIso η Ψ c j).hom.app e) =
      (Z.toGrayCat.actRight (Ψ.obj i j x)).map ((factorIso η Ψ c i).hom.app e) ≫
        (Z.central.halfBraiding e (Ψ.obj i j x)).hom := by
  refine imageBraiding_comm Ψ (w := X'.central.obj e) (z := Z.central.obj e)
    (fun i => (factorIso η Ψ c i).hom.app e) (hη.generates i j) (fun x => ?_) x
  refine Cells.cell_injective ((Cells.cell_comp _ _).trans
    (Eq.trans ?_ (Cells.cell_comp _ _).symm))
  exact (congrArg₂ (· * ·) (CentralEnd.cell_imageBraiding _ _ _) (Cells.cell_actLeft _ _ _)).trans
    ((word_factorIso_halfBraiding η Ψ c e x).trans
      (congrArg (· * _) (Cells.cell_actRight _ _ _).symm))

/-- A morphism from a functor and the compatibility of its composite with a dense functor. -/
def factor (hη : IsAdditivelyDense η.functor) : X' ⟶ Z :=
  CentralCat.Hom.mk Ψ
    { iso := factorIso η Ψ c
      isMonoidal := factorIso_isMonoidal η Ψ c
      halfBraiding := fun e {_ _} x => compat_iff.2 (factorIso_halfBraiding η Ψ c hη e x) }

/-- The word of a component of a composite morphism. -/
theorem word_comp (f : X' ⟶ Z) (i : ι) (e : E) :
    Cells.cell (((η ≫ f).compat.iso i).hom.app e) =
      mapFun (f.functor.fn i i) (Cells.cell ((η.compat.iso i).hom.app e)) *
        Cells.cell ((f.compat.iso i).hom.app e) := by
  rw [CentralCat.comp_app]
  refine (Cells.cell_comp _ _).trans ((congrArg₂ (· * ·) (Cells.cell_eqToHom _)
    ((Cells.cell_comp _ _).trans (congrArg (· * _) (Cells.cell_endMap f.functor _)))).trans
      (one_mul _))

/-- A factor of a morphism, composed with the dense functor, is the morphism. -/
theorem comp_factor (hη : IsAdditivelyDense η.functor) :
    η ≫ factor η Ψ c hη = CentralCat.Hom.mk (η.functor ≫ Ψ) c := by
  refine CentralCat.Hom.ext' rfl fun i e => heq_of_eq (Cells.cell_injective ?_)
  refine (word_comp η (factor η Ψ c hη) i e).trans ?_
  refine (congrArg (_ * ·) (word_factorIso η Ψ c i e)).trans ?_
  rw [← mul_assoc]
  exact (congrArg (· * _) (map_mul_map_inv η Ψ i e)).trans (one_mul _)

variable {η} in
/-- Morphisms with equal functors and equal composites with a morphism are equal. -/
theorem hom_ext_of_comp {f g : X' ⟶ Z} (h : f.functor = g.functor) (h' : η ≫ f = η ≫ g) :
    f = g := by
  have e (i : ι) (e : E) := congrArg (fun t : X ⟶ Z => Cells.cell ((t.compat.iso i).hom.app e)) h'
  simp only [word_comp] at e
  obtain ⟨F, c⟩ := f
  obtain ⟨G, d⟩ := g
  obtain rfl : F = G := h
  refine CentralCat.Hom.ext' rfl fun i e' => heq_of_eq (Cells.cell_injective ?_)
  have h₁ := congrArg (mapFun (F.fn i i) (Cells.cell ((η.compat.iso i).inv.app e')) * ·) (e i e')
  simp only [← mul_assoc, map_inv_mul_map, one_mul] at h₁
  exact h₁

end FurtherProofs.MultifusionClassification
