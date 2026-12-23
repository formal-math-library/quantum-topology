import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramColimits
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenParts
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.StackInvariance
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.TruncatedColimits
import Canon.Lemmas.LanglandsSpectral.LS.Chart.Proofs.ClassifyingInjective

/-!
# Bundles and connections with poles are locally almost of finite type

Maps out of the diagrams of a pole chart into the classifying stack of a smooth affine group form
Postnikov local prestacks that take filtered colimits of ordinary algebras to colimits.  For
bundles, with or without a polar part, deformations are connected in positive degrees, so these
stacks are locally almost of finite type; connections with poles are a fibre product of such
stacks over another.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.7.

## Main results

* `LanglandsSpectral.PoleChart.isLocallyAlmostOfFiniteType_bundleStack`
* `LanglandsSpectral.PoleChart.isLocallyAlmostOfFiniteType_polarStack`
* `LanglandsSpectral.PoleChart.isLocallyAlmostOfFiniteType_poleStack`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Z : Prestack k}

omit [CharZero k] in
/-- **A covered diagram**: maps out of it are locally almost of finite type when those out of the
parts and of their intersection are. -/
theorem isLocallyAlmostOfFiniteType_diagramStack_of_cover {J : Type (u + 1)} [Category.{u} J]
    (F : J ⥤ ReductionPoint X) {P Q : ObjectProperty J}
    (hPQ : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ P x → Q y) (hQP : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ Q x → P y)
    (hP : IsLocallyAlmostOfFiniteType (diagramStack (P.ι ⋙ F) Z))
    (hQ : IsLocallyAlmostOfFiniteType (diagramStack (Q.ι ⋙ F) Z))
    (hS : IsLocallyAlmostOfFiniteType (diagramStack ((P ⊓ Q).ι ⋙ F) Z)) :
    IsLocallyAlmostOfFiniteType (diagramStack F Z) := by
  let f : diagramStack (P.ι ⋙ F) Z ⟶ diagramStack ((P ⊓ Q).ι ⋙ F) Z :=
    ObjectProperty.homMk (diagramRestrict (F := P.ι ⋙ F) Z
      (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P)) (rfl : _ = (P ⊓ Q).ι ⋙ F))
  let g : diagramStack (Q.ι ⋙ F) Z ⟶ diagramStack ((P ⊓ Q).ι ⋙ F) Z :=
    ObjectProperty.homMk (diagramRestrict (F := Q.ι ⋙ F) Z
      (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) (rfl : _ = (P ⊓ Q).ι ⋙ F))
  let e : diagramStack F Z ⟶ Prestack.fibreProduct f g :=
    ObjectProperty.homMk (diagramParts F P Q Z)
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (diagramStack F Z).obj.left :=
    quasicategory_of_leftFibrations (diagramStack F Z).property
  have : SSet.Quasicategory (Prestack.fibreProduct f g).obj.left :=
    quasicategory_of_leftFibrations (Prestack.fibreProduct f g).property
  obtain ⟨e', he'⟩ := exists_inverse_of_isEquivalence e
    (IsEquivalenceOver.isEquivalence (isEquivalenceOver_diagramParts hPQ hQP))
  exact isLocallyAlmostOfFiniteType_of_isEquivalence e' he'
    (Prestack.isLocallyAlmostOfFiniteType_fibreProduct f g hP hQ hS)

variable [Algebra.Smooth k H] {η : classifyingPoints k H ⟶ Z.obj}
  (hη : IsClassifyingStack k H η)

include hη

/-- **Two starting vertices with one least common vertex**: maps out of the diagram are locally
almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_diagramStack_of_two {J : Type (u + 1)} [Category.{u} J]
    [Quiver.IsThin J] (F : J ⥤ ReductionPoint X) {a b m : J} (ha : Nonempty (a ⟶ m))
    (hb : Nonempty (b ⟶ m)) (hcov : ∀ w, Nonempty (a ⟶ w) ∨ Nonempty (b ⟶ w))
    (hm : ∀ w, Nonempty (a ⟶ w) → Nonempty (b ⟶ w) → Nonempty (m ⟶ w)) :
    IsLocallyAlmostOfFiniteType (diagramStack F Z) :=
  isLocallyAlmostOfFiniteType_of_isPostnikovLocal
    (isPostnikovLocal_diagramStack F (exists_classifyingData hη).2.1)
    (injectiveOnShift_diagramStack_of_two F ha hb hcov hm (exists_classifyingData hη).2.1
      fun n => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg n))
    fun _ hd => isWeakEquivalence_start_diagramStack_of_two F hη hd ha hb hcov hm

namespace PoleChart

variable (P : PoleChart X)

/-- **Bundles on two charts are locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_bundleStack :
    IsLocallyAlmostOfFiniteType (P.bundleStack Z) :=
  isLocallyAlmostOfFiniteType_of_isPostnikovLocal
    (isPostnikovLocal_diagramStack _ (exists_classifyingData hη).2.1)
    (P.injectiveOnShift_bundleStack (exists_classifyingData hη).2.1
      fun n => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg n))
    fun _ hd => P.isWeakEquivalence_start_bundleStack hη hd

/-- **Bundles with a polar part are locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_polarStack :
    IsLocallyAlmostOfFiniteType (P.polarStack Z) :=
  isLocallyAlmostOfFiniteType_of_isPostnikovLocal
    (isPostnikovLocal_diagramStack _ (exists_classifyingData hη).2.1)
    (P.injectiveOnShift_polarStack (exists_classifyingData hη).2.1
      fun n => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg n))
    fun _ hd => P.isWeakEquivalence_start_polarStack hη hd

/-- **Connections with poles are locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_poleStack :
    IsLocallyAlmostOfFiniteType (P.poleStack Z) := by
  let A : ObjectProperty PoleVertex.{u} := fun w =>
    Nonempty (PoleVertex.chart₀ ⟶ w) ∨ Nonempty (PoleVertex.chart₀' ⟶ w)
  let B : ObjectProperty PoleVertex.{u} := fun w =>
    Nonempty (PoleVertex.chart₁ ⟶ w) ∨ Nonempty (PoleVertex.chart₁' ⟶ w)
  have hcov : ∀ w : PoleVertex.{u}, A w ∨ B w := by
    intro w
    cases w <;>
      first
        | exact Or.inl (Or.inl ⟨by constructor⟩)
        | exact Or.inl (Or.inr ⟨by constructor⟩)
        | exact Or.inr (Or.inl ⟨by constructor⟩)
        | exact Or.inr (Or.inr ⟨by constructor⟩)
  refine isLocallyAlmostOfFiniteType_diagramStack_of_cover _ (P := A) (Q := B)
    (fun x _ f hx => ((hcov x).resolve_left hx).imp (·.map (· ≫ f)) (·.map (· ≫ f)))
    (fun x _ f hx => ((hcov x).resolve_right hx).imp (·.map (· ≫ f)) (·.map (· ≫ f)))
    (isLocallyAlmostOfFiniteType_diagramStack_of_two hη _
      (a := ⟨.chart₀, Or.inl ⟨𝟙 _⟩⟩) (b := ⟨.chart₀', Or.inr ⟨𝟙 _⟩⟩)
      (m := ⟨.dual₀, Or.inl ⟨PoleArrow.chart₀_dual₀⟩⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_dual₀⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀'_dual₀⟩)
      (fun w => w.property.imp nonempty_hom_fullSubcategory nonempty_hom_fullSubcategory)
      (fun w f g => nonempty_hom_fullSubcategory (nonempty_dual₀_hom f.some.hom g.some.hom)))
    (isLocallyAlmostOfFiniteType_diagramStack_of_two hη _
      (a := ⟨.chart₁, Or.inl ⟨𝟙 _⟩⟩) (b := ⟨.chart₁', Or.inr ⟨𝟙 _⟩⟩)
      (m := ⟨.dual₁, Or.inl ⟨PoleArrow.chart₁_dual₁⟩⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_dual₁⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁'_dual₁⟩)
      (fun w => w.property.imp nonempty_hom_fullSubcategory nonempty_hom_fullSubcategory)
      (fun w f g => nonempty_hom_fullSubcategory (nonempty_dual₁_hom f.some.hom g.some.hom)))
    (isLocallyAlmostOfFiniteType_diagramStack_of_two hη _
      (a := ⟨.overlap, Or.inl ⟨PoleArrow.chart₀_overlap⟩, Or.inl ⟨PoleArrow.chart₁_overlap⟩⟩)
      (b := ⟨.overlap', Or.inr ⟨PoleArrow.chart₀'_overlap'⟩,
        Or.inr ⟨PoleArrow.chart₁'_overlap'⟩⟩)
      (m := ⟨.dual, Or.inl ⟨PoleArrow.chart₀_dual⟩, Or.inl ⟨PoleArrow.chart₁_dual⟩⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.overlap_dual⟩)
      (nonempty_hom_fullSubcategory ⟨PoleArrow.overlap'_dual⟩) ?_ ?_)
  · rintro ⟨w, h₁, h₂⟩
    have h : w = .overlap ∨ w = .overlap' ∨ w = .dual := by
      rcases h₁ with h₁ | h₁ <;> obtain ⟨f⟩ := h₁ <;> rcases h₂ with h₂ | h₂ <;>
        obtain ⟨g⟩ := h₂ <;> change PoleArrow _ w at f g <;> cases f <;> cases g <;> simp
    rcases h with rfl | rfl | rfl
    exacts [Or.inl ⟨𝟙 _⟩, Or.inr ⟨𝟙 _⟩,
      Or.inl (nonempty_hom_fullSubcategory ⟨PoleArrow.overlap_dual⟩)]
  · rintro ⟨w, _⟩ hf hg
    obtain ⟨f⟩ := hf
    obtain ⟨g⟩ := hg
    have f' : PoleArrow PoleVertex.overlap w := f.hom
    have g' : PoleArrow PoleVertex.overlap' w := g.hom
    cases f' <;> cases g'
    exact ⟨𝟙 _⟩

end PoleChart

end LanglandsSpectral

end
