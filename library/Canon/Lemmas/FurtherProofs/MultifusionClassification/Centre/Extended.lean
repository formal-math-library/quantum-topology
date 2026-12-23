/-
Central endomorphisms along functors whose values generate.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Dense
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dominant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.TensorBraiding
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords

/-!
# Images of central endomorphisms along dense functors

If the values of a strict functor of linear Gray categories generate its target, then the image of a
central endomorphism of the source is central in the target as soon as its half-braidings commute
with all 1-morphisms between values.

## Main definitions

* `FurtherProofs.MultifusionClassification.IsAdditivelyDense`: the condition on the functor.
* `FurtherProofs.MultifusionClassification.CentralEnd.HasImage`: the condition on the central
  endomorphism.
* `FurtherProofs.MultifusionClassification.CentralEnd.push`: the image.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

open ShortProofs.HigherFusion.WittBimodule

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j l : ι}

/-- A strict functor is *additively dense* if all 1-morphisms between values and all objects are
summands of sums of values. -/
structure IsAdditivelyDense (Φ : LinearGrayCat.Functor D D') : Prop where
  /-- The 1-morphisms between values are summands of sums of values. -/
  exists_sum {i j : ι} {x y : D.hom i j} (h : Φ.obj i j x ⟶ Φ.obj i j y) :
    ∃ (n : ℕ) (f : Fin n → (x ⟶ y)) (s : ∀ t, h ⟶ ((Φ.fn i j).map x y).obj (f t))
      (r : ∀ t, ((Φ.fn i j).map x y).obj (f t) ⟶ h), ∑ t, s t ≫ r t = 𝟙 h
  /-- The values generate. -/
  generates (i j : ι) : (D'.hom i j).Generates (Φ.obj i j)

/-- Dense embeddings are additively dense. -/
theorem IsDenseEmbedding.isAdditivelyDense {Φ : LinearGrayCat.Functor D D'}
    (hΦ : IsDenseEmbedding Φ) : IsAdditivelyDense Φ where
  exists_sum h := by
    obtain ⟨f, ⟨r⟩⟩ := hΦ.exists_retract h
    exact ⟨1, fun _ => f, fun _ => r.i, fun _ => r.r, (Fin.sum_univ_one _).trans r.retract⟩
  generates := hΦ.generates

/-- A summand of a sum of images of summands of sums is a summand of a sum of images. -/
theorem exists_sum_of_sum {A : Type u₁} [Category.{v₁} A] [Preadditive A] {C : Type u₂}
    [Category.{v₂} C] [Preadditive C] (F : A ⥤ C) [F.Additive] {α : Type*} {g : α → A} {h : C}
    {n : ℕ} {f : Fin n → A} {s : ∀ t, h ⟶ F.obj (f t)} {r : ∀ t, F.obj (f t) ⟶ h}
    (e : ∑ t, s t ≫ r t = 𝟙 h) (hf : ∀ t, ∃ (m : ℕ) (a : Fin m → α) (s : ∀ u, f t ⟶ g (a u))
      (r : ∀ u, g (a u) ⟶ f t), ∑ u, s u ≫ r u = 𝟙 (f t)) :
    ∃ (m : ℕ) (a : Fin m → α) (s : ∀ u, h ⟶ F.obj (g (a u))) (r : ∀ u, F.obj (g (a u)) ⟶ h),
      ∑ u, s u ≫ r u = 𝟙 h := by
  choose m a s' r' e' using hf
  refine ⟨_, fun z => a _ (finSigmaFinEquiv.symm z).2,
    fun z => s _ ≫ F.map (s' _ (finSigmaFinEquiv.symm z).2),
    fun z => F.map (r' _ (finSigmaFinEquiv.symm z).2) ≫ r _, ?_⟩
  rw [Equiv.sum_comp finSigmaFinEquiv.symm (fun z : Σ t, Fin (m t) =>
    (s z.1 ≫ F.map (s' z.1 z.2)) ≫ F.map (r' z.1 z.2) ≫ r z.1), Fintype.sum_sigma, ← e]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Category.assoc, ← F.map_comp_assoc]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← F.map_sum, e', F.map_id, Category.id_comp]

/-- Additively dense functors compose. -/
theorem IsAdditivelyDense.comp {D'' : LinearGrayCat.{w, u} k ι} {Φ : LinearGrayCat.Functor D D'}
    {Ψ : LinearGrayCat.Functor D' D''} (hΦ : IsAdditivelyDense Φ) (hΨ : IsAdditivelyDense Ψ) :
    IsAdditivelyDense (Φ.comp Ψ) where
  exists_sum {i j x y} h := by
    obtain ⟨n, f, s, r, e⟩ := hΨ.exists_sum h
    have := ((Ψ.fn i j).linear (Φ.obj i j x) (Φ.obj i j y)).1
    exact exists_sum_of_sum ((Ψ.fn i j).map (Φ.obj i j x) (Φ.obj i j y)) e
      fun t => hΦ.exists_sum (f t)
  generates i j := (hΨ.generates i j).trans fun y => (hΦ.generates i j y).map (Ψ.fn i j)

namespace CentralEnd

variable (Φ : D ⟶ D') (w : D.CentralEnd)

/-- The image of a half-braiding. -/
def imageBraiding (x : D.hom i j) :
    (D'.actRight (Φ.obj i j x)).obj ((Φ.endMap i).obj (w.app i)) ≅
      (D'.actLeft (Φ.obj i j x)).obj ((Φ.endMap j).obj (w.app j)) :=
  eqToIso (Functor.congr_obj (Φ.actRight_comp_fn x) (w.app i)).symm ≪≫
    ((Φ.fn i j).map x x).mapIso (w.halfBraiding x) ≪≫
      eqToIso (Functor.congr_obj (Φ.actLeft_comp_fn x) (w.app j))

/-- The word of the image of a half-braiding. -/
theorem cell_imageBraiding (x : D.hom i j) : Cells.cell (imageBraiding Φ w x).hom =
    Cells.mapFun (Φ.fn i j) (Cells.cell (w.halfBraiding x).hom) := by
  rw [imageBraiding, Iso.trans_hom, Iso.trans_hom, Cells.cell_comp, Cells.cell_comp, eqToIso.hom,
    eqToIso.hom, Cells.cell_eqToHom, Cells.cell_eqToHom, one_mul, mul_one]
  rfl

/-- The image of a half-braiding is natural. -/
theorem legsComm_imageBraiding {x y : D.hom i j} (f : x ⟶ y) :
    LegsComm (D'.swapRight _ (((Φ.fn i j).map x y).obj f))
      (D'.swapLeft _ (((Φ.fn i j).map x y).obj f)) (imageBraiding Φ w x).hom
        (imageBraiding Φ w y).hom := by
  have := congrArg (fun θ => cell (((Φ.fn i j).map x y).map θ)) (w.natural f)
  apply eq_of_cell
  simp only [CategoryTheory.Functor.map_comp, LinearTwoFun.map_whiskerRight,
      LinearTwoFun.map_whiskerLeft] at this
  simpa [imageBraiding] using this

/-- A central endomorphism of the source of a strict functor *has an image* if the values generate
the target and the images of its half-braidings commute with all 1-morphisms between values. -/
structure HasImage : Prop where
  /-- The values generate. -/
  generates (i j : ι) : (D'.hom i j).Generates (Φ.obj i j)
  /-- The images of the half-braidings are natural. -/
  natural {i j : ι} {x y : D.hom i j} (c : Φ.obj i j x ⟶ Φ.obj i j y) :
    LegsComm (D'.swapRight _ c) (D'.swapLeft _ c) (imageBraiding Φ w x).hom
      (imageBraiding Φ w y).hom

end CentralEnd

open CentralExtension

/-- All central endomorphisms have images along additively dense functors. -/
theorem IsAdditivelyDense.hasImage {Φ : D ⟶ D'} (hΦ : IsAdditivelyDense Φ) (w : D.CentralEnd) :
    CentralEnd.HasImage Φ w where
  generates := hΦ.generates
  natural c := by
    obtain ⟨n, f, s, r, hs⟩ := hΦ.exists_sum c
    exact legsComm_of_sum (fun f => D'.swapRight _ f) (fun f => D'.swapLeft _ f)
      (squareComm_swapRight _) (swapLeft_laws D' _).1 hs
        fun t => CentralEnd.legsComm_imageBraiding Φ w (f t)

namespace CentralEnd

variable {Φ : D ⟶ D'} {w : D.CentralEnd} (h : HasImage Φ w)

include h in
/-- The half-braidings of the image of a central endomorphism. -/
theorem exists_halfBraiding (i j : ι) :
    ∃ v : ∀ y : D'.hom i j, (D'.actRight y).obj ((Φ.endMap i).obj (w.app i)) ≅
        (D'.actLeft y).obj ((Φ.endMap j).obj (w.app j)),
      (∀ (x y : D'.hom i j) (f : x ⟶ y),
        LegsComm (D'.swapRight _ f) (D'.swapLeft _ f) (v x).hom (v y).hom) ∧
          ∀ x : D.hom i j, v (Φ.obj i j x) = imageBraiding Φ w x :=
  exists_extension (fun f => D'.swapRight _ f) (fun f => D'.swapLeft _ f) (squareComm_swapRight _)
    (swapLeft_laws D' _).1 (pasteNat_swapRight _) (swapLeft_laws D' _).2 (h.generates i j)
    (ν := imageBraiding Φ w) fun _ _ c => h.natural c

/-- The half-braiding of the image of a central endomorphism. -/
noncomputable def pushBraiding (y : D'.hom i j) :
    (D'.actRight y).obj ((Φ.endMap i).obj (w.app i)) ≅
      (D'.actLeft y).obj ((Φ.endMap j).obj (w.app j)) :=
  (exists_halfBraiding h i j).choose y

/-- The half-braiding of the image at a value. -/
theorem pushBraiding_obj (x : D.hom i j) :
    pushBraiding h (Φ.obj i j x) = imageBraiding Φ w x :=
  (exists_halfBraiding h i j).choose_spec.2 x

/-- The image of a central endomorphism. -/
noncomputable def push : D'.CentralEnd where
  app i := (Φ.endMap i).obj (w.app i)
  halfBraiding := pushBraiding h
  natural {i j x y} f := (exists_halfBraiding h i j).choose_spec.1 x y f
  tensor := hom_eq_tensorBraiding (pushBraiding h)
    (fun {i j x y} f => (exists_halfBraiding h i j).choose_spec.1 x y f)
    (q := fun {i j} => Φ.obj i j) h.generates fun {i j l} x y => by
      refine Cells.cell_injective ((congrArg (fun a => Cells.cell (pushBraiding h a).hom)
        (Φ.obj_tensor x y)).symm.trans ?_)
      have h' : (w.halfBraiding (D.tensor x y)).hom = tensorBraiding w.halfBraiding x y :=
        w.tensor x y
      rw [cell_tensorBraiding, pushBraiding_obj, pushBraiding_obj, pushBraiding_obj,
        cell_imageBraiding, cell_imageBraiding, cell_imageBraiding, h', cell_tensorBraiding,
        map_mul, Cells.mapFun_tensorRight, Cells.mapFun_tensorLeft]

/-- The image of a central endomorphism corresponds to it. -/
theorem isImage_push : IsImage Φ w (push h) fun i => Iso.refl ((Φ.endMap i).obj (w.app i)) :=
  fun {i j} x => by
    change _ ≫ eqToHom _ ≫ (D'.actLeft _).map (𝟙 ((Φ.endMap j).obj (w.app j))) =
      eqToHom _ ≫ (D'.actRight _).map (𝟙 ((Φ.endMap i).obj (w.app i))) ≫ (pushBraiding h _).hom
    rw [pushBraiding_obj, imageBraiding]
    simp

end CentralEnd

end FurtherProofs.MultifusionClassification
