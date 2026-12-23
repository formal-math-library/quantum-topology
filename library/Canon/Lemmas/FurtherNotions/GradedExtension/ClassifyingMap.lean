/-
The bijection between extensions and maps of classifying spaces, on extensions with a chart.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.PointedMaps
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Classification
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Transport
import Canon.Lemmas.TensorCat.Picard.Nerve.Kan
import Canon.TensorCat.Picard.ClassifyingSpace

/-!
# The map of classifying spaces of an extension

A simplicial map from the nerve of `G` to the nerve of `BrPic(C)` over whose data an extension has
a chart is built from the homogeneous components of the extension, their tensor products and the
associator.  The classification of extensions sends the extension to the homotopy class of the
realisation of each such map.

* `FurtherNotions.GradedExtension.exists_equiv_pointedHomotopyClasses`: the classification.
-/

noncomputable section

universe w t t' v' u' v'' u''

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TensorCat
  TensorCat.BimodClass TensorCat.GradedExtension

namespace FurtherNotions.GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

section Chart

variable {H : Type t} [Group H] {G : Type t'} [Group G] {E : GradedExtension C H}
  {J : Type u'} [Category.{v'} J] {deg : ∀ {a b : J}, (a ⟶ b) → H}
  {D : (brauerPicardClass k C).NerveData J}

/-- A chart of an extension, pulled back along a functor, is a chart of the extension by an
isomorphic group. -/
def chartReindex (K : E.Chart deg D) (e : H ≃* G) {I : Type u''} [Category.{v''} I] (F : I ⥤ J)
    {deg' : ∀ {a b : I}, (a ⟶ b) → G} (h : ∀ {a b : I} (f : a ⟶ b), deg' f = e (deg (F.map f))) :
    (E.reindex e).Chart deg' (D.comap F) where
  map f := K.map (F.map f)
  full f := K.full (F.map f)
  faithful f := K.faithful (F.map f)
  essImage f x := by
    refine Iff.trans ?_ (K.essImage (F.map f) x)
    change E.grading.component (e.symm (deg' f)) x ↔ _
    rw [h, e.symm_apply_apply]
  cmp _ := (K.cmp _).reindex e
  assoc_eq _ _ _ _ := K.assoc_eq _ _ _ _

end Chart

/-- The data of a simplicial map pulled back along a functor are those of the composite. -/
theorem ofMap_nerveMap {S : BimodClass.{w, w, w + 1, w + 2} k C} {I J : Type}
    [Category.{w + 2} I] [Category.{w + 2} J] (F : I ⥤ J) (φ : nerve J ⟶ S.sSet) :
    NerveData.ofMap (nerveMap F ≫ φ) = (NerveData.ofMap φ).comap F := by
  have h : ((NerveData.ofMap φ).comap F).toMap = nerveMap F ≫ φ := by
    conv_rhs => rw [← NerveData.toMap_ofMap φ]
    rfl
  rw [← h, NerveData.ofMap_toMap]

variable {G : Type (w + 2)} [Group G]

/-- An extension has a chart over the data of a simplicial map from the nerve of `G`, a loop of the
nerve standing for its inverse, since loops compose in the reverse order of multiplication. -/
abbrev IsCharted (E : GradedExtension C G) (φ : nerve (SingleObj G) ⟶ brauerPicardSSet C) :
    Prop :=
  Nonempty (E.Chart (J := SingleObj G) (fun f => (f : G)⁻¹) (NerveData.ofMap φ))

/-- Every extension has a chart over the data of a based simplicial map. -/
theorem exists_isCharted (E : GradedExtension C G) :
    ∃ φ : nerve (SingleObj G) ⟶ brauerPicardSSet C,
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (SingleObj.star G)) = brauerPicardVertex C ∧
        IsCharted E φ := by
  obtain ⟨D, hD, ⟨K⟩⟩ := E.exists_chart (J := SingleObj G) (fun f => (f : G)⁻¹)
    fun f g => mul_inv_rev (g : G) f
  exact ⟨D.toMap, hD _, ⟨(NerveData.ofMap_toMap (D := D)).symm ▸ K⟩⟩

/-- **The classification of extensions**: extensions up to equivalence are the based homotopy
classes of based maps of classifying spaces, an extension standing for the realisation of every
based simplicial map over whose data it has a chart. -/
theorem exists_equiv_pointedHomotopyClasses [IsAlgClosed k] [Finite G]
    (hC : IsFusion k C.carrier) :
    ∃ e : Quot (GradedExtension.IsEquivalent (C := C) (G := G)) ≃
        AlgebraicTopology.PointedHomotopyClasses (AlgebraicTopology.nerveClassifyingSpace G)
          (brauerPicardSpace C),
      ∀ (E : GradedExtension C G) (φ : nerve (SingleObj G) ⟶ brauerPicardSSet C)
        (f : AlgebraicTopology.nerveClassifyingSpace G ⟶ brauerPicardSpace C),
        φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (SingleObj.star G)) = brauerPicardVertex C →
          f.right = SSet.toTop.map φ → IsCharted E φ →
            e (Quot.mk _ E) = (Quotient.functor _).map f := by
  have : Simple (𝟙_ C.carrier) := hC.simple_unit
  have : SSet.KanComplex (brauerPicardSSet C) := kanComplex_brauerPicardSSet C
  obtain ⟨H, _, _, g, F, F', h₁, h₂, hdeg⟩ := exists_loop_functor G
  let i : nerve (SingleObj G) ≅ nerve (Loop H) :=
    { hom := nerveMap F
      inv := nerveMap F'
      hom_inv_id := congrArg nerveMap h₁
      inv_hom_id := congrArg nerveMap h₂ }
  obtain ⟨e₁, he₁⟩ := GradedExtension.exists_quot_equiv_basedMaps (G := H) hC
  obtain ⟨e₃, he₃⟩ := SSet.exists_quot_basedMaps_equiv i
    (b := ComposableArrows.mk₀ (SingleObj.star G))
    (b' := ComposableArrows.mk₀ (SingleObj.star (ULift.{w + 2} Hᵐᵒᵖ))) (ComposableArrows.ext₀ rfl)
    (brauerPicardVertex C : (brauerPicardSSet C).obj (op (SimplexCategory.mk 0)))
  obtain ⟨e₂, he₂⟩ := SSet.exists_quot_equiv_pointedHomotopyClasses
    (B := nerve (SingleObj G)) (X := brauerPicardSSet C)
    (ComposableArrows.mk₀ (SingleObj.star G)) (brauerPicardVertex C)
  refine ⟨((GradedExtension.quotEquivOfMulEquiv g).trans e₁).trans (e₃.symm.trans e₂),
    fun E φ f hφ hf ⟨K⟩ => ?_⟩
  have hF' : (nerveMap F').app (op ⦋0⦌)
      (ComposableArrows.mk₀ (SingleObj.star (ULift.{w + 2} Hᵐᵒᵖ))) =
        ComposableArrows.mk₀ (SingleObj.star G) := ComposableArrows.ext₀ rfl
  let ψ : BasedMap C H := ⟨nerveMap F' ≫ φ, (congrArg (φ.app _) hF').trans hφ⟩
  have key : ∀ D, D = (NerveData.ofMap φ).comap F' →
      Nonempty ((E.reindex g).Chart (J := Loop H) (fun x => Loop.degree x) D) := by
    rintro _ rfl
    exact ⟨chartReindex K g F' hdeg⟩
  have hψ : (E.reindex g).IsChartedBy ψ := key _ (ofMap_nerveMap F' φ)
  have h := e₃.symm_apply_eq.2 (he₃ ⟨φ, hφ⟩ ψ rfl).symm
  exact (congrArg e₂ ((congrArg e₃.symm (he₁ _ _ hψ)).trans h)).trans (he₂ _ _ hf)

end FurtherNotions.GradedExtension

end
