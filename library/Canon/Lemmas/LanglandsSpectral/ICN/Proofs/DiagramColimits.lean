import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramOrdinaryColimits
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDeformations
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.StartColimits

/-!
# Bundles and connections with poles over filtered colimits of algebras

Maps out of a diagram covered by two parts form the fibre product of those out of the parts over
those out of the intersection.  As every diagram of a pole chart is covered in this way by parts
with a least vertex, bundles on the two charts and bundles with a polar part take filtered
colimits of ordinary algebras to colimits of spaces.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.7.

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_diagramStack_of_cover`
* `LanglandsSpectral.PoleChart.isWeakEquivalence_start_bundleStack`
* `LanglandsSpectral.PoleChart.isWeakEquivalence_start_polarStack`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat
open SSet (pullbackFibreMap)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {I : Type (u + 1)} [Category.{u} I] [IsFiltered I]
  {G : I ⥤ CommAlgCat.{u} k} {d : Cocone G}

section

variable {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ ReductionPoint X)

omit [CharZero k] in
/-- **A covered diagram**: colimits for the two parts and their intersection give them for the
whole. -/
theorem isWeakEquivalence_start_diagramStack_of_cover {P Q : ObjectProperty J}
    (hPQ : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ P x → Q y) (hQP : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ Q x → P y)
    (hP : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramStack (P.ι ⋙ F) Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀))
    (hQ : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramStack (Q.ι ⋙ F) Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀))
    (hPQ' : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (diagramStack ((P ⊓ Q).ι ⋙ F) Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramStack F Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀) := by
  let f : diagramStack (P.ι ⋙ F) Z ⟶ diagramStack ((P ⊓ Q).ι ⋙ F) Z :=
    ObjectProperty.homMk (diagramRestrict (F := P.ι ⋙ F) Z
      (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P)) (rfl : _ = (P ⊓ Q).ι ⋙ F))
  let g : diagramStack (Q.ι ⋙ F) Z ⟶ diagramStack ((P ⊓ Q).ι ⋙ F) Z :=
    ObjectProperty.homMk (diagramRestrict (F := Q.ι ⋙ F) Z
      (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) (rfl : _ = (P ⊓ Q).ι ⋙ F))
  exact isWeakEquivalence_start_of_fibres d
    (W := Prestack.fibreProduct f g) (ObjectProperty.homMk (diagramParts F P Q Z))
    (fun s => (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (diagramStack _ Z).property
      (diagramStack _ Z).property (diagramStack _ Z).property _ _
      (diagramRestrict_parts F P Q Z) s).2
      (isHomotopyPullback_fibre_diagramRestrict F P Q Z hPQ hQP s))
    (isWeakEquivalence_start_fibreProduct f g d hP hQ hPQ')

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Quiver.IsThin J] [EssentiallySmall.{u} I] {η : classifyingPoints k H ⟶ Z.obj}
  (hη : IsClassifyingStack k H η) (hd : IsColimit d)

include hη hd

/-- A full part with a least vertex takes filtered colimits of ordinary algebras to colimits. -/
theorem isWeakEquivalence_start_diagramStack_of_least (P : ObjectProperty J) {v : J} (hv : P v)
    (h : ∀ w, P w → Nonempty (v ⟶ w)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramStack (P.ι ⋙ F) Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀) :=
  isWeakEquivalence_start_diagramStack (P.ι ⋙ F) Z (j₀ := (⟨v, hv⟩ : P.FullSubcategory))
    (IsInitial.ofUniqueHom (fun w => ObjectProperty.homMk (h w.obj w.property).some)
      fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
    hη hd

/-- Two starting vertices with one least common vertex. -/
theorem isWeakEquivalence_start_diagramStack_of_two {a b m : J} (ha : Nonempty (a ⟶ m))
    (hb : Nonempty (b ⟶ m)) (hcov : ∀ w, Nonempty (a ⟶ w) ∨ Nonempty (b ⟶ w))
    (hm : ∀ w, Nonempty (a ⟶ w) → Nonempty (b ⟶ w) → Nonempty (m ⟶ w)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramStack F Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀) :=
  isWeakEquivalence_start_diagramStack_of_cover F (P := fun w => Nonempty (a ⟶ w))
    (Q := fun w => Nonempty (b ⟶ w))
    (fun x _ f hx => ((hcov x).resolve_left hx).map (· ≫ f))
    (fun x _ f hx => ((hcov x).resolve_right hx).map (· ≫ f))
    (isWeakEquivalence_start_diagramStack_of_least F hη hd _ (v := a) ⟨𝟙 a⟩ fun _ h => h)
    (isWeakEquivalence_start_diagramStack_of_least F hη hd _ (v := b) ⟨𝟙 b⟩ fun _ h => h)
    (isWeakEquivalence_start_diagramStack_of_least F hη hd _ (v := m) ⟨ha, hb⟩
      fun w h => hm w h.1 h.2)

end

namespace PoleChart

variable (P : PoleChart X) {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [EssentiallySmall.{u} I] {η : classifyingPoints k H ⟶ Z.obj}
  (hη : IsClassifyingStack k H η) (hd : IsColimit d)

include hη hd

/-- **Bundles on the two charts take filtered colimits of ordinary algebras to colimits.** -/
theorem isWeakEquivalence_start_bundleStack :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (P.bundleStack Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀) := by
  refine isWeakEquivalence_start_diagramStack_of_two P.bundleDiagram hη hd
    (a := ⟨.chart₀, Or.inl rfl⟩) (b := ⟨.chart₁, Or.inr (Or.inl rfl)⟩)
    (m := ⟨.overlap, Or.inr (Or.inr (Or.inl rfl))⟩)
    (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_overlap⟩)
    (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_overlap⟩) ?_ ?_
  · rintro ⟨w, rfl | rfl | rfl | rfl⟩
    exacts [Or.inl ⟨𝟙 _⟩, Or.inr ⟨𝟙 _⟩,
      Or.inl (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_overlap⟩),
      Or.inl (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_polar⟩)]
  · exact fun w f g => nonempty_hom_fullSubcategory
      (nonempty_overlap_hom (isBundleVertex_le _ w.property) f.some.hom g.some.hom)

/-- **Bundles with a polar part take filtered colimits of ordinary algebras to colimits.** -/
theorem isWeakEquivalence_start_polarStack :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (P.polarStack Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀) := by
  let Q : ObjectProperty IsPolarVertex.{u}.FullSubcategory :=
    fun w => w.obj = .chart₀' ∨ w.obj = .polar
  let R : ObjectProperty IsPolarVertex.{u}.FullSubcategory := fun w => IsBundleVertex w.obj
  let e : IsPolarVertex.{u}.FullSubcategory := ⟨.polar, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hR : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (diagramStack (R.ι ⋙ P.polarDiagram) Z).proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ nerveCocone d ≫
        animatedAlgebras.ofAlgebraFunctor k)) SSet.ι₀) := by
    refine isWeakEquivalence_start_diagramStack_of_two _ hη hd
      (a := ⟨⟨.chart₀, Or.inl rfl⟩, Or.inl rfl⟩)
      (b := ⟨⟨.chart₁, Or.inr (Or.inr (Or.inl rfl))⟩, Or.inr (Or.inl rfl)⟩)
      (m := ⟨⟨.overlap, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
      (nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_overlap⟩))
      (nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_overlap⟩))
      ?_ ?_
    · rintro ⟨⟨w, hw'⟩, hw : IsBundleVertex w⟩
      rcases hw with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨𝟙 _⟩, Or.inr ⟨𝟙 _⟩,
        Or.inl (nonempty_hom_fullSubcategory
          (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_overlap⟩)),
        Or.inl (nonempty_hom_fullSubcategory
          (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_polar⟩))]
    · exact fun w f g => nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory
        (nonempty_overlap_hom w.obj.property f.some.hom.hom g.some.hom.hom))
  refine isWeakEquivalence_start_diagramStack_of_cover _ (P := R) (Q := Q) ?_ ?_ hR
    (isWeakEquivalence_start_diagramStack_of_least _ hη hd Q
      (v := ⟨.chart₀', Or.inr (Or.inl rfl)⟩) (Or.inl rfl) ?_)
    (isWeakEquivalence_start_diagramStack_of_least _ hη hd (R ⊓ Q) (v := e)
      ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr rfl⟩ ?_)
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ f h
    have f' : PoleArrow x y := f.hom
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      cases f' <;> simp_all [R, Q, IsBundleVertex]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ f h
    have f' : PoleArrow x y := f.hom
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      cases f' <;> simp_all [R, Q, IsBundleVertex]
  · rintro ⟨w, hw⟩ (rfl | rfl)
    exacts [⟨𝟙 _⟩, nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀'_polar⟩]
  · rintro ⟨w, _⟩ ⟨h₁ : IsBundleVertex w, rfl | rfl⟩
    · simp [IsBundleVertex] at h₁
    · exact ⟨𝟙 _⟩

end PoleChart

end LanglandsSpectral

end
