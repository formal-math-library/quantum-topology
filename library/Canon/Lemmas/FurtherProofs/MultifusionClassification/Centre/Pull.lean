/-
Central functors to the source of a weak equivalence.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.ExtendedFunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Mixing.HalfBraidings

/-!
# Central functors along weak equivalences

A central functor to the target of a weak equivalence of linear Gray categories comes from one to
its source.

## Main definitions

* `pulledCentral`: the central functor to the source.
* `pulledHom`: the weak equivalence as a morphism of linear Gray categories with central functors.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.Cells

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι}
  {z z' : D.EndUnit j} (η : z ⟶ z') {x : D.hom i j}

/-- The action on the left respects tensor products of endomorphisms of a unit. -/
theorem tensorLeft_right (y : D.EndUnit j) : tensorLeft D x (right y (cell η)) =
    right ((D.actLeft x).obj y) (tensorLeft D x (cell η)) := by
  have (c : D.hom i j) (h : D.tensor x (D.unit j) = c) : tensorLeft D x (right y (cell η)) =
      right ((castEnd h).obj (((D.left x).map _ _).obj y)) (tensorLeft D x (cell η)) := by
    subst h; exact mapFun_right (D.left x) y η
  exact this x (D.tensor_unit x)

/-- The action on the left respects tensor products of endomorphisms of a unit. -/
theorem tensorLeft_left (y : D.EndUnit j) : tensorLeft D x (left y (cell η)) =
    left ((D.actLeft x).obj y) (tensorLeft D x (cell η)) := by
  have (c : D.hom i j) (h : D.tensor x (D.unit j) = c) : tensorLeft D x (left y (cell η)) =
      left ((castEnd h).obj (((D.left x).map _ _).obj y)) (tensorLeft D x (cell η)) := by
    subst h; exact mapFun_left (D.left x) y η
  exact this x (D.tensor_unit x)

end FurtherProofs.Cells

namespace FurtherProofs.MultifusionClassification

section

open Cells (mapFun tensorLeft tensorRight left right)

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {Φ : D ⟶ D'}
  {w w' : D.CentralEnd} {z z' : D'.CentralEnd}
  {q : ∀ i, (Φ.endMap i).obj (w.app i) ≅ z.app i} {q' : ∀ i, (Φ.endMap i).obj (w'.app i) ≅ z'.app i}

/-- Products of four factors are equal if they are after changing the factors in the middle. -/
theorem mul_eq_of_middle {M : Type*} [Monoid M] {a b c d a' b' c' d' p q p' q' : M}
    (h₁ : b * c = p * q) (h₂ : b' * c' = p' * q') (h₃ : a * p = a' * p') (h₄ : q * d = q' * d') :
    a * b * (c * d) = a' * b' * (c' * d') :=
  calc a * b * (c * d) = a * (b * c) * d := by simp only [mul_assoc]
    _ = a * p * (q * d) := by rw [h₁]; simp only [mul_assoc]
    _ = a' * (p' * q') * d' := by rw [h₃, h₄]; simp only [mul_assoc]
    _ = a' * b' * (c' * d') := by rw [← h₂]; simp only [mul_assoc]

/-- Isomorphisms carry half-braidings to half-braidings if the words do. -/
theorem CentralEnd.isImage_iff : CentralEnd.IsImage Φ w z q ↔ ∀ (i j : ι) (x : D.hom i j),
    mapFun (Φ.fn i j) (Cells.cell (w.halfBraiding x).hom) *
        tensorLeft D' (Φ.obj i j x) (Cells.cell (q j).hom) =
      tensorRight D' (Φ.obj i j x) (Cells.cell (q i).hom) *
        Cells.cell (z.halfBraiding (Φ.obj i j x)).hom := by
  refine forall₂_congr fun i j => forall_congr' fun x =>
    ⟨fun h => ?_, fun h => Cells.cell_injective ?_⟩
  · have h := congrArg Cells.cell h
    rwa [Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, Cells.cell_eqToHom,
      Cells.cell_eqToHom, one_mul, one_mul, Cells.cell_actLeft, Cells.cell_actRight] at h
  · rwa [Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, Cells.cell_eqToHom,
      Cells.cell_eqToHom, one_mul, one_mul, Cells.cell_actLeft, Cells.cell_actRight]

/-- Images of composites of central endomorphisms. -/
theorem CentralEnd.isImage_comp (hq : CentralEnd.IsImage Φ w z q)
    (hq' : CentralEnd.IsImage Φ w' z' q')
    {r : ∀ i, (Φ.endMap i).obj (w.app i ≫ w'.app i) ≅ z.app i ≫ z'.app i}
    (hr : ∀ i, Cells.cell (r i).hom = right ((Φ.endMap i).obj (w'.app i)) (Cells.cell (q i).hom) *
      left (z.app i) (Cells.cell (q' i).hom)) :
    CentralEnd.IsImage Φ (CentralEnd.comp w w') (CentralEnd.comp z z') r := by
  apply CentralEnd.isImage_iff.2
  intro i j x
  have h := CentralEnd.isImage_iff.1 hq i j x
  have h' := CentralEnd.isImage_iff.1 hq' i j x
  have e₁ := congrArg right (Functor.congr_obj (Φ.actRight_comp_fn x) (w'.app i))
  have e₂ := congrArg left (Functor.congr_obj (Φ.actLeft_comp_fn x) (w.app j))
  have e₃ := congrArg right (Functor.congr_obj (Φ.actLeft_comp_fn x) (w'.app j))
  simp only [Functor.comp_obj] at e₁ e₂ e₃
  have h₁ := Cells.exchange ((D'.actLeft (Φ.obj i j x)).map (q j).hom)
    (((Φ.fn i j).map x x).map (w'.halfBraiding x).hom)
  have h₂ := Cells.exchange (z.halfBraiding (Φ.obj i j x)).hom
    ((D'.actRight (Φ.obj i j x)).map (q' i).hom)
  rw [Cells.cell_actLeft, e₃, ← e₂, e₁] at h₁
  rw [Cells.cell_actRight] at h₂
  refine (congrArg₂ (· * ·) (congrArg (mapFun _) (word_compBraiding w w' x))
    (congrArg (tensorLeft _ _) (hr j))).trans (Eq.trans ?_ (congrArg₂ (· * ·)
      (congrArg (tensorRight _ _) (hr i)) (word_compBraiding z z' _)).symm)
  rw [map_mul, map_mul, map_mul, Cells.mapFun_right, Cells.mapFun_left, Cells.tensorLeft_right,
    Cells.tensorLeft_left, Cells.tensorRight_right, Cells.tensorRight_left, e₁]
  refine mul_eq_of_middle h₁ h₂ ?_ ?_
  · have h := congrArg (right ((D'.actRight (Φ.obj i j x)).obj ((Φ.endMap i).obj (w'.app i)))) h
    rwa [map_mul, map_mul, Cells.mapFun_cell] at h
  · have h := congrArg (left ((D'.actLeft (Φ.obj i j x)).obj (z.app j))) h'
    rwa [map_mul, map_mul, Cells.mapFun_cell] at h

end

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {D : LinearGrayCat.{w, u} k ι}
  {Y : CentralCat.{w, u} k ι E} {Φ : D ⟶ Y.toGrayCat}
  (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ)

/-- A weak equivalence on the endomorphisms of a unit. -/
noncomputable def endEquivalence (i : ι) : D.EndUnit i ≌ Y.toGrayCat.EndUnit i :=
  have := isEquivalence_endMap hΦ i
  (Φ.endMap i).asEquivalence

/-- The functors to the endomorphisms of the units. -/
noncomputable abbrev pulledFn (i : ι) : E ⥤ D.EndUnit i :=
  Y.central.fn i ⋙ (endEquivalence hΦ i).inverse

/-- It is braided. -/
instance (i : ι) : (endEquivalence hΦ i).functor.Braided :=
  inferInstanceAs (Φ.endMap i).Braided

/-- Its inverse is braided. -/
noncomputable instance (i : ι) : (endEquivalence hΦ i).inverse.Braided :=
  TensorCat.inverseBraided (endEquivalence hΦ i)

/-- The images of the values are isomorphic to the given values. -/
noncomputable def pulledIso (i : ι) :
    pulledFn hΦ i ⋙ (endEquivalence hΦ i).functor ≅ Y.central.fn i :=
  CategoryTheory.Functor.associator _ _ _ ≪≫ CategoryTheory.Functor.isoWhiskerLeft
    (Y.central.fn i) (endEquivalence hΦ i).counitIso ≪≫ CategoryTheory.Functor.rightUnitor _

/-- The isomorphisms are monoidal. -/
theorem isMonoidal_pulledIso (i : ι) : NatTrans.IsMonoidal (pulledIso hΦ i).hom := by
  have : (endEquivalence hΦ i).IsMonoidal := TensorCat.isMonoidal_inverseMonoidal _
  have : NatTrans.IsMonoidal (endEquivalence hΦ i).counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (endEquivalence hΦ i).counit)
  dsimp only [pulledIso, Iso.trans_hom, CategoryTheory.Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The value at an object, as a central endomorphism. -/
noncomputable def pulledObj (e : E) : D.CentralEnd :=
  CentralEnd.pullAlong hΦ (Y.central.obj e) (w := fun i => (pulledFn hΦ i).obj e) fun i =>
    (pulledIso hΦ i).app e

/-- Its image is the given value. -/
theorem isImage_pulledObj (e : E) : CentralEnd.IsImage Φ (pulledObj hΦ e) (Y.central.obj e)
    fun i => (pulledIso hΦ i).app e :=
  CentralEnd.isImage_pullAlong hΦ (Y.central.obj e) _

/-- The central functor to the source of a weak equivalence. -/
noncomputable def pulledCentral : D.CentralFunctor E where
  fn := pulledFn hΦ
  linear i := by
    have := (Y.central.linear i).1
    have := (Y.central.linear i).2
    have : (endEquivalence hΦ i).functor.Additive := inferInstanceAs (Φ.endMap i).Additive
    have : (endEquivalence hΦ i).functor.Linear k := inferInstanceAs ((Φ.endMap i).Linear k)
    exact ⟨inferInstance, inferInstance⟩
  halfBraiding e := (pulledObj hΦ e).halfBraiding
  natural e := (pulledObj hΦ e).natural
  tensor e := (pulledObj hΦ e).tensor
  natural_hom {e e'} a i j x := by
    have := hΦ.isEquivalence
    have h (e : E) : CentralEnd.IsImage Φ (pulledObj hΦ e) (Y.central.obj e)
      fun i => (pulledIso hΦ i).app e := isImage_pulledObj hΦ e
    exact (CentralEnd.comm_iff (@h e) (@h e') (n := fun i => (pulledFn hΦ i).map a)
      (m := fun i => (Y.central.fn i).map a) (fun i => (pulledIso hΦ i).hom.naturality a) x).2
        (Y.central.natural_hom a _)
  monoidal e e' i j x := by
    have := hΦ.isEquivalence
    have h (e : E) : CentralEnd.IsImage Φ (pulledObj hΦ e) (Y.central.obj e)
      fun i => (pulledIso hΦ i).app e := isImage_pulledObj hΦ e
    let r (i : ι) : (Φ.endMap i).obj ((pulledFn hΦ i).obj e ≫ (pulledFn hΦ i).obj e') ≅
        (Y.central.fn i).obj e ≫ (Y.central.fn i).obj e' :=
      eqToIso (Φ.endMap_comp i _ _) ≪≫
        MonoidalCategory.tensorIso ((pulledIso hΦ i).app e) ((pulledIso hΦ i).app e')
    have hr : CentralEnd.IsImage Φ (CentralEnd.comp (pulledObj hΦ e) (pulledObj hΦ e'))
        (CentralEnd.comp (Y.central.obj e) (Y.central.obj e')) r := by
      refine CentralEnd.isImage_comp (@h e) (@h e') fun i => ?_
      exact ((Cells.cell_comp _ _).trans ((congrArg₂ (· * ·)
        (Cells.cell_eqToHom (Φ.endMap_comp i _ _))
        ((congrArg Cells.cell (MonoidalCategory.tensorHom_def _ _)).trans
          (Cells.cell_comp _ _))).trans (one_mul _))).trans
            (congrArg₂ (· * ·) (Cells.right_cell _ _).symm (Cells.left_cell _ _).symm)
    refine ((CentralEnd.comm_iff @hr (@h _)
      (n := fun i => Functor.LaxMonoidal.μ (pulledFn hΦ i) e e')
      (m := fun i => Functor.LaxMonoidal.μ (Y.central.fn i) e e') (fun i => ?_) x).2 ?_).trans
        (compBraiding_comp _ _ x _)
    · have h := (isMonoidal_pulledIso hΦ i).tensor e e'
      rw [Functor.LaxMonoidal.comp_μ] at h
      have h' {C : Type _} [Category C] {a b c d : C} (e : a = b) (f : a ⟶ c) (g : c ⟶ d) :
          f ≫ g = eqToHom e ≫ (eqToHom e.symm ≫ f) ≫ g := by
        subst e; simp
      exact (h' (Φ.endMap_comp i _ _) _ _).trans ((congrArg (eqToHom _ ≫ ·) h).trans
        (Category.assoc _ _ _).symm)
    · exact (Y.central.monoidal e e' _).trans
        (compBraiding_comp (Y.central.obj e) (Y.central.obj e') _ _).symm

/-- A weak equivalence, as a morphism of linear Gray categories with central functors. -/
noncomputable def pulledHom : CentralCat.mk D (pulledCentral hΦ) ⟶ Y where
  functor := Φ
  compat :=
    { iso := pulledIso hΦ
      isMonoidal := isMonoidal_pulledIso hΦ
      halfBraiding := fun e {_ _} x => isImage_pulledObj hΦ e x }

end FurtherProofs.MultifusionClassification
