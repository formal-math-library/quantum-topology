/-
Tensor products of 1-morphisms read in the homotopy category.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeTriangle
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.BendReading

/-!
# The tensor product of 1-morphisms is that of the homotopy category

In a symmetric monoidal complete twofold Segal space the tensor product of 1-morphisms between two
pairs of objects is read, in the symmetric monoidal homotopy category of the underlying
(∞,1)-category, as the tensor product of the morphisms, along the comparisons of the two pairs.

## Main definitions and results

* `Published2.Links.SerreTwist.IsComparison`: an isomorphism is the comparison of a pair.
* `Published2.Links.SerreTwist.IsComparison.reads_tensor`
* `Published2.Links.SerreTwist.isComparison_tensorIsoAt`: the images of a point over labels.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismProgram.Noncompact CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (hoLabels)

noncomputable section

namespace Published2.Links.SerreTwist

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}

/-- The image of a 1-morphism, between named images of its ends, has the image morphism. -/
theorem reads_labelHom {m m' : SegalGamma} (g : m ⟶ m') {x y : LabelBicat hC m}
    {a b : LabelBicat hC m'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
    {F : x ⟶ y} {A B : hoCat ((C ⋙ truncation 1 1).obj m)} {f : A ⟶ B}
    (h : Reads (hasCompleteCells hC m) F f) :
    Reads (hasCompleteCells hC m') ((labelHom hC g hx hy).obj F)
      ((hoLabels (C ⋙ truncation 1 1) g).map f) := by
  subst hx hy
  exact h.map_label hC g

/-- The point of the image of an object is the image of its point. -/
theorem mark_labelMap {m m' : SegalGamma} (g : m ⟶ m') {x : LabelBicat hC m}
    {A : hoCat ((C ⋙ truncation 1 1).obj m)} (hx : x.mark = cellPoint (X := C.obj m) A.as) :
    ((labelMap hC g).obj x).mark =
      cellPoint (X := C.obj m') ((hoLabels (C ⋙ truncation 1 1) g).obj A).as :=
  (congrArg (mapPoint (cellsMap 1 (C.map g))) hx).trans (mapPoint_cellPoint (C.map g) A.as)

/-- The 1-morphism `F` over one label has the morphism `f` of the homotopy category. -/
abbrev Reads₁ {a b : LabelBicat hC oneLabel} (F : a ⟶ b)
    {A B : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (f : A ⟶ B) : Prop :=
  Reads (hasCompleteCells hC oneLabel) F f

/-- Every morphism is that of a 1-morphism between the points of its ends. -/
theorem exists_reads₁ {A B : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (f : A ⟶ B)
    {a b : LabelBicat hC oneLabel} (ha : a.mark = cellPoint (X := C.obj (1 : ℕ)) A.as)
    (hb : b.mark = cellPoint (X := C.obj (1 : ℕ)) B.as) : ∃ F : a ⟶ b, Reads₁ F f :=
  exists_reads _ f ha hb

/-- Every 1-morphism between points of objects has a morphism between them. -/
theorem exists_morphism₁ {A B : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))}
    {a b : LabelBicat hC oneLabel} (F : a ⟶ b) (ha : a.mark = cellPoint (X := C.obj (1 : ℕ)) A.as)
    (hb : b.mark = cellPoint (X := C.obj (1 : ℕ)) B.as) : ∃ f : A ⟶ B, Reads₁ F f :=
  exists_morphism F ha hb

variable [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
  (h : InducedComparisons (C ⋙ truncation 1 1)) {a b c a' b' c' : LabelBicat hC oneLabel}
  {A B D A' B' D' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))}

/-- The isomorphism `τ` is the comparison of the tensor product with the fold at the pair `w`. -/
def IsComparison (w : TensorObj hC a b c) (τ : A ⊗ B ≅ D) : Prop :=
  ∃ (S : hoCat ((C ⋙ truncation 1 1).obj (2 : ℕ)))
    (eA : (hoLabels (C ⋙ truncation 1 1) fstLabel).obj S = A)
    (eB : (hoLabels (C ⋙ truncation 1 1) sndLabel).obj S = B)
    (eD : (hoLabels (C ⋙ truncation 1 1) gammaFold).obj S = D),
    w.pair.mark = cellPoint (X := C.obj (2 : ℕ)) S.as ∧
      τ.hom = (eqToHom eA.symm ⊗ₘ eqToHom eB.symm) ≫ h.tensorIso.hom.app S ≫ eqToHom eD

variable {h} {w : TensorObj hC a b c} {w' : TensorObj hC a' b' c'} {τ : A ⊗ B ≅ D}
  {τ' : A' ⊗ B' ≅ D'}

/-- The points of the three objects of a comparison. -/
theorem IsComparison.marks (hw : IsComparison h w τ) :
    a.mark = cellPoint (X := C.obj (1 : ℕ)) A.as ∧ b.mark = cellPoint (X := C.obj (1 : ℕ)) B.as ∧
      c.mark = cellPoint (X := C.obj (1 : ℕ)) D.as := by
  obtain ⟨S, rfl, rfl, rfl, hS, -⟩ := hw
  exact ⟨(congrArg _ w.fst_eq.symm).trans (mark_labelMap fstLabel hS),
    (congrArg _ w.snd_eq.symm).trans (mark_labelMap sndLabel hS),
    (congrArg _ w.fold_eq.symm).trans (mark_labelMap gammaFold hS)⟩

/-- **The tensor product of 1-morphisms is the tensor product of their morphisms.** -/
theorem IsComparison.reads_tensor (hw : IsComparison h w τ) (hw' : IsComparison h w' τ')
    {F : a ⟶ a'} {G : b ⟶ b'} {f : A ⟶ A'} {g : B ⟶ B'} (hF : Reads₁ F f) (hG : Reads₁ G g) :
    Reads₁ ((TensorObj.tensor w w').obj (F, G)) (τ.inv ≫ (f ⊗ₘ g) ≫ τ'.hom) := by
  obtain ⟨S, rfl, rfl, rfl, hS, hτ⟩ := hw
  obtain ⟨S', rfl, rfl, rfl, hS', hτ'⟩ := hw'
  let Φ := (TensorObj.pairFun w w').objPreimage (F, G)
  let i : (TensorObj.pairFun w w').obj Φ ≅ (F, G) :=
    (TensorObj.pairFun w w').objObjPreimageIso (F, G)
  obtain ⟨φ, hφ⟩ := exists_morphism (H := hasCompleteCells hC twoLabel) Φ hS hS'
  have h₀ := reads_labelHom fstLabel w.fst_eq w'.fst_eq hφ
  have h₁ := reads_labelHom sndLabel w.snd_eq w'.snd_eq hφ
  have h₂ := reads_labelHom gammaFold w.fold_eq w'.fold_eq hφ
  have e₀ := (hF.eq_iff h₀).2 ⟨((CategoryTheory.Prod.fst _ _).mapIso i).symm⟩
  have e₁ := (hG.eq_iff h₁).2 ⟨((CategoryTheory.Prod.snd _ _).mapIso i).symm⟩
  have e : τ.inv ≫ (f ⊗ₘ g) ≫ τ'.hom = (hoLabels (C ⋙ truncation 1 1) gammaFold).map φ := by
    rw [Iso.inv_comp_eq, hτ, hτ', e₀, e₁]
    have n : ((hoLabels (C ⋙ truncation 1 1) fstLabel).map φ ⊗ₘ
        (hoLabels (C ⋙ truncation 1 1) sndLabel).map φ) ≫ h.tensorIso.hom.app S' =
          h.tensorIso.hom.app S ≫ (hoLabels (C ⋙ truncation 1 1) gammaFold).map φ :=
      h.tensorIso.hom.naturality φ
    simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id]
    exact n
  rw [e]
  exact h₂.congr (((TensorObj.tensor w w').mapIso i.symm ≪≫ (TensorObj.pairIso w w').app Φ).symm)

/-- The images of a point over labels have the comparison of the tensor product along the map. -/
theorem isComparison_tensorIsoAt {m : SegalGamma} {P : LabelBicat hC m}
    {T : hoCat ((C ⋙ truncation 1 1).obj m)} (hT : P.mark = cellPoint (X := C.obj m) T.as)
    (φ : m ⟶ twoLabel) {p q r : m ⟶ oneLabel} (hp : φ ≫ fstLabel = p) (hq : φ ≫ sndLabel = q)
    (hr : φ ≫ gammaFold = r) (hw : (labelMap hC φ).obj P = w.pair) :
    IsComparison h w (tensorIsoAt (C ⋙ truncation 1 1) h.tensorIso φ hp hq hr T) := by
  have e : ∀ {g : twoLabel ⟶ oneLabel} {k : m ⟶ oneLabel}, φ ≫ g = k →
      (hoLabels (C ⋙ truncation 1 1) g).obj ((hoLabels (C ⋙ truncation 1 1) φ).obj T) =
        (hoLabels (C ⋙ truncation 1 1) k).obj T := by
    rintro g _ rfl
    simp only [hoLabels, Functor.map_comp, hoCat.map_comp]
    rfl
  exact ⟨(hoLabels (C ⋙ truncation 1 1) φ).obj T, e hp, e hq, e hr,
    hw ▸ mark_labelMap φ hT, by
      simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
        eqToIso.hom, eqToIso.inv, Iso.app_hom]⟩

end Published2.Links.SerreTwist
