/-
Central functors along functors whose values generate.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Extended

/-!
# Images of central functors along dense functors

* `FurtherProofs.MultifusionClassification.extendedCentral`: the image of a central functor along
  a strict functor whose values generate its target.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

open Cells (mapFun tensorLeft tensorRight left right)

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j l : ι}
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {Φ : D ⟶ D'}

/-- The word of the half-braiding of a composite of central endomorphisms. -/
theorem word_compBraiding (z z' : D.CentralEnd) (x : D.hom i j) :
    Cells.cell (CentralEnd.compBraiding z z' x).hom =
      right ((D.actRight x).obj (z'.app i)) (Cells.cell (z.halfBraiding x).hom) *
        left ((D.actLeft x).obj (z.app j)) (Cells.cell (z'.halfBraiding x).hom) := by
  simp only [CentralEnd.compBraiding, Iso.trans_hom, eqToIso.hom, Cells.cell_comp,
    Cells.cell_eqToHom, one_mul, mul_one, whiskerRightIso_hom, whiskerLeftIso_hom, Cells.left_cell,
    Cells.right_cell]

omit [Preadditive E] [Linear k E] [BraidedCategory E] in
/-- The word of the tensor cell of an induced functor after a monoidal functor. -/
theorem cell_comp_μ {i : ι} (F : E ⥤ D.EndUnit i) [F.LaxMonoidal] (e e' : E) :
    Cells.cell (f := (F ⋙ Φ.endMap i).obj e ≫ (F ⋙ Φ.endMap i).obj e')
      (Functor.LaxMonoidal.μ (F ⋙ Φ.endMap i) e e') = mapFun (Φ.fn i i)
        (Cells.cell (f := F.obj e ≫ F.obj e') (Functor.LaxMonoidal.μ F e e')) := by
  rw [Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ]
  refine (Cells.cell_comp _ _).trans ?_
  refine (congrArg₂ (· * ·) (Cells.cell_eqToHom _) (Cells.cell_endMap _ _)).trans (one_mul _)

/-- A central endomorphism of the target has at all values the images of the half-braidings of a
central endomorphism of the source. -/
def Carries (Φ : D ⟶ D') (w : D.CentralEnd) (z : D'.CentralEnd) : Prop :=
  ∀ (i j : ι) (x : D.hom i j), Cells.cell (z.halfBraiding (Φ.obj i j x)).hom =
    mapFun (Φ.fn i j) (Cells.cell (w.halfBraiding x).hom)

/-- The image of a central endomorphism has the images of its half-braidings. -/
theorem carries_push {w : D.CentralEnd} (h : CentralEnd.HasImage Φ w) :
    Carries Φ w (CentralEnd.push h) := fun _ _ x => by
  change Cells.cell (CentralEnd.pushBraiding h _).hom = _
  rw [CentralEnd.pushBraiding_obj, CentralEnd.cell_imageBraiding]

/-- Composites of central endomorphisms have the images of the half-braidings of composites. -/
theorem Carries.comp {w w' : D.CentralEnd} {z z' : D'.CentralEnd} (h : Carries Φ w z)
    (h' : Carries Φ w' z') (hz : ∀ i, z.app i = (Φ.endMap i).obj (w.app i))
    (hz' : ∀ i, z'.app i = (Φ.endMap i).obj (w'.app i)) :
    Carries Φ (CentralEnd.comp w w') (CentralEnd.comp z z') := fun i j x => by
  refine (word_compBraiding z z' _).trans (Eq.trans ?_
    (congrArg (mapFun (Φ.fn i j)) (word_compBraiding w w' x)).symm)
  rw [h, h', hz, hz', map_mul, Cells.mapFun_right, Cells.mapFun_left]
  exact congrArg₂ (· * ·)
    (congrArg (fun p => right p _) (Functor.congr_obj (Φ.actRight_comp_fn x) (w'.app i)).symm)
    (congrArg (fun p => left p _) (Functor.congr_obj (Φ.actLeft_comp_fn x) (w.app j)).symm)

/-- 2-morphisms that commute with half-braidings have images that commute with the images of the
half-braidings. -/
theorem Carries.comm (hΦ : ∀ i j, (D'.hom i j).Generates (Φ.obj i j)) {w w' : D.CentralEnd}
    {z z' : D'.CentralEnd}
    (hw : Carries Φ w z) (hw' : Carries Φ w' z') {n : ∀ i, w.app i ⟶ w'.app i}
    {m : ∀ i, z.app i ⟶ z'.app i}
    (hm : ∀ i, Cells.cell (m i) = mapFun (Φ.fn i i) (Cells.cell (n i)))
    (h : ∀ {i j : ι} (x : D.hom i j), (D.actRight x).map (n i) ≫ (w'.halfBraiding x).hom =
      (w.halfBraiding x).hom ≫ (D.actLeft x).map (n j)) (y : D'.hom i j) :
    (D'.actRight y).map (m i) ≫ (z'.halfBraiding y).hom =
      (z.halfBraiding y).hom ≫ (D'.actLeft y).map (m j) := by
  refine CentralEnd.comm_of_generates m (hΦ i j) (fun x => ?_) y
  have h := congrArg (fun θ => mapFun (Φ.fn i j) (Cells.cell θ)) (h x)
  simp only [Cells.cell_comp, Cells.cell_actLeft, Cells.cell_actRight, map_mul,
    Cells.mapFun_tensorLeft, Cells.mapFun_tensorRight, ← hm, ← hw _ _ x, ← hw' _ _ x] at h
  apply Cells.cell_injective
  rw [Cells.cell_comp, Cells.cell_comp, Cells.cell_actLeft, Cells.cell_actRight, h]

/-- The half-braiding of a composite of central endomorphisms followed by a 2-morphism. -/
theorem compBraiding_comp (z z' : D.CentralEnd) (x : D.hom i j) {p : x ⟶ x}
    (θ : (D.actLeft x).obj (z.app j ≫ z'.app j) ⟶ p) :
    (CentralEnd.compBraiding z z' x).hom ≫ θ = eqToHom (D.actRight_comp x _ _) ≫
      (z.halfBraiding x).hom ▷ _ ≫ _ ◁ (z'.halfBraiding x).hom ≫
        eqToHom (D.actLeft_comp x _ _).symm ≫ θ := by
  simp only [CentralEnd.compBraiding, Iso.trans_hom, eqToIso.hom, Category.assoc,
    whiskerRightIso_hom, whiskerLeftIso_hom]

/-- The image of an object under the image of a central functor. -/
noncomputable def extendedObj (J : D.CentralFunctor E) (hΦ : IsAdditivelyDense Φ) (e : E) :
    D'.CentralEnd :=
  CentralEnd.push (hΦ.hasImage (J.obj e))

/-- The image of an object has the images of its half-braidings. -/
theorem carries_extendedObj (J : D.CentralFunctor E) (hΦ : IsAdditivelyDense Φ) (e : E) :
    Carries Φ (J.obj e) (extendedObj J hΦ e) :=
  carries_push (hΦ.hasImage (J.obj e))

/-- The image of a central functor. -/
noncomputable def extendedCentral (J : D.CentralFunctor E) (hΦ : IsAdditivelyDense Φ) :
    D'.CentralFunctor E where
  fn i := J.fn i ⋙ Φ.endMap i
  linear i :=
    have := (J.linear i).1
    have := (J.linear i).2
    ⟨inferInstance, inferInstance⟩
  halfBraiding e := (extendedObj J hΦ e).halfBraiding
  natural e := (extendedObj J hΦ e).natural
  tensor e := (extendedObj J hΦ e).tensor
  natural_hom {e e'} a _ _ x := Carries.comm hΦ.generates (carries_extendedObj J hΦ e)
    (carries_extendedObj J hΦ e') (n := fun i => (J.fn i).map a)
      (m := fun i => (Φ.endMap i).map ((J.fn i).map a)) (fun i => Cells.cell_endMap Φ _)
        (fun {_ _} x => J.natural_hom a x) x
  monoidal e e' i j x := by
    refine (Carries.comm hΦ.generates ((carries_extendedObj J hΦ e).comp
      (carries_extendedObj J hΦ e') (fun _ => rfl) fun _ => rfl) (carries_extendedObj J hΦ _)
        (n := fun i => Functor.LaxMonoidal.μ (J.fn i) e e')
        (m := fun i => Functor.LaxMonoidal.μ (J.fn i ⋙ Φ.endMap i) e e')
        (fun i => cell_comp_μ (J.fn i) e e') (fun {i j} x => ?_) x).trans ?_
    · exact (J.monoidal e e' x).trans (compBraiding_comp (J.obj e) (J.obj e') x _).symm
    · exact compBraiding_comp (extendedObj J hΦ e) (extendedObj J hΦ e') x _

end FurtherProofs.MultifusionClassification
