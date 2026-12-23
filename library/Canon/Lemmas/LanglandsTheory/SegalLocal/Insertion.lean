import Canon.Lemmas.LanglandsTheory.SegalLocal.InnerDiscs
import Canon.Lemmas.LanglandsTheory.SegalLocal.Frames
import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue

/-!
# Frames with a bundle put in on the disc around some labels

Let a frame be given on the disc punctured at labels `Q`, with a bundle on the punctured disc
around `Q` mapping to it.  A bundle on the disc around `Q` punctured at `J` to which that maps
makes with it a frame punctured at `J`, and restrictions of the bundles put in are restrictions of
the frames.

## Main definitions

* `LanglandsTheory.IsInserted`: a frame is made of a frame off some labels and a bundle near them.

## Main results

* `LanglandsTheory.exists_inserted`, `LanglandsTheory.IsInserted.restricts`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}
  {J J' Q : Set (FactorisationOperation.Label ρ)}

section Proper

variable [IsProper X.hom]
  {T : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
  {B₀ : Frame T Q}
  {M : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x (labels_subset_refl Q))))}
  (eP : MapOver (functionsTestHom X (innerHom x (labels_subset_refl Q))) M B₀.bundle)

/-- The frame restricts to the given one and to the bundle near the labels, compatibly. -/
def IsInserted {h : J ⊆ Q}
    {I : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x h)))}
    (eI : MapOver (functionsTestHom X (innerPunct x h h (labels_subset_refl Q))) M I) (F : Frame T J)
    (m₂ : MapOver (functionsTestHom X (innerHom x h)) I F.bundle) : Prop :=
  ∃ m₁ : MapOver (functionsTestHom X (labelsHom x h)) B₀.bundle F.bundle,
    B₀.toBundle.hom ≫ m₁.hom = F.toBundle.hom ∧ eP.hom ≫ m₁.hom = eI.hom ≫ m₂.hom

variable {eP}

/-- It restricts to the given frame. -/
theorem IsInserted.restricts_outer {h : J ⊆ Q}
    {I : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x h)))}
    {eI : MapOver (functionsTestHom X (innerPunct x h h (labels_subset_refl Q))) M I} {F : Frame T J}
    {m₂ : MapOver (functionsTestHom X (innerHom x h)) I F.bundle}
    (hF : IsInserted eP eI F m₂) : F.Restricts B₀ :=
  have ⟨m₁, h₁, _⟩ := hF
  ⟨h, m₁, h₁⟩

end Proper

variable [IsSmoothProjectiveCurve X.hom] [IsAlgClosed k]
  {T : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
  {B₀ : Frame T Q}
  {M : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x (labels_subset_refl Q))))}
  {eP : MapOver (functionsTestHom X (innerHom x (labels_subset_refl Q))) M B₀.bundle}

variable (eP) in
/-- **Every bundle near the labels can be put in.** -/
theorem exists_inserted [Algebra.FinitePresentation k H] {h : J ⊆ Q}
    {I : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x h)))}
    (eI : MapOver (functionsTestHom X (innerPunct x h h (labels_subset_refl Q))) M I) :
    ∃ (F : Frame T J) (m₂ : MapOver (functionsTestHom X (innerHom x h)) I F.bundle),
      IsInserted eP eI F m₂ := by
  obtain ⟨N, m₁, m₂, hw⟩ :=
    (hasGlueCharts_inner (x := x) h).canGlue (isPullback_inner (x := x) h) eP eI
  exact ⟨⟨N, B₀.toBundle.compOver m₁ (labelsHom_comp (x := x) h (Set.subset_univ Q))⟩,
    m₂, m₁, rfl, hw⟩

/-- A map out of a frame is given on the outer frame and near the labels. -/
theorem IsInserted.exists_desc {h : J ⊆ Q}
    {I : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x h)))}
    {eI : MapOver (functionsTestHom X (innerPunct x h h (labels_subset_refl Q))) M I} {F : Frame T J}
    {m₂ : MapOver (functionsTestHom X (innerHom x h)) I F.bundle}
    (hF : IsInserted eP eI F m₂) {Y₀ : Over (Spec (CommRingCat.of k))}
    {f : testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x J)) ⟶ Y₀}
    {Z : SchemeTorsor (hopfGroup k H) Y₀}
    {fU : testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Q)) ⟶ Y₀}
    {fD : testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x h)) ⟶ Y₀}
    (hU : functionsTestHom X (labelsHom x h) ≫ f = fU)
    (hD : functionsTestHom X (innerHom x h) ≫ f = fD)
    (a₀ : MapOver fU B₀.bundle Z) (b₀ : MapOver fD I Z) (w : eP.hom ≫ a₀.hom = eI.hom ≫ b₀.hom) :
    ∃ m : MapOver f F.bundle Z, F.toBundle.hom ≫ m.hom = B₀.toBundle.hom ≫ a₀.hom ∧
      m₂.hom ≫ m.hom = b₀.hom := by
  obtain ⟨m₁, h₁, h₂⟩ := hF
  obtain ⟨m, hm, hm₂⟩ := (hasGlueCharts_inner (x := x) h).exists_mapOver
    (isPullback_inner (x := x) h) eP eI m₁ m₂ h₂ hU hD a₀ b₀ w
  exact ⟨m, by rw [← h₁, Category.assoc, hm], hm₂⟩

/-- **Restrictions of the bundles put in give restrictions of the frames.** -/
theorem IsInserted.exists_restriction {hJ : J ⊆ J'} {h₀ : J ⊆ Q} {h' : J' ⊆ Q}
    {I : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x h₀)))}
    {eI : MapOver (functionsTestHom X (innerPunct x h₀ h₀ (labels_subset_refl Q))) M I} {F : Frame T J}
    {m₂ : MapOver (functionsTestHom X (innerHom x h₀)) I F.bundle}
    {I' : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x h')))}
    {eI' : MapOver (functionsTestHom X (innerPunct x h' h' (labels_subset_refl Q))) M I'} {F' : Frame T J'}
    {m₂' : MapOver (functionsTestHom X (innerHom x h')) I' F'.bundle}
    (hF : IsInserted eP eI F m₂) (hF' : IsInserted eP eI' F' m₂')
    (r : MapOver (functionsTestHom X (innerPunct x hJ h₀ h')) I' I)
    (hr : eI'.hom ≫ r.hom = eI.hom) :
    ∃ m : MapOver (functionsTestHom X (labelsHom x hJ)) F'.bundle F.bundle,
      F'.toBundle.hom ≫ m.hom = F.toBundle.hom ∧ m₂'.hom ≫ m.hom = r.hom ≫ m₂.hom := by
  obtain ⟨m₁, h₁, h₂⟩ := hF
  obtain ⟨m, hm, hm'⟩ := hF'.exists_desc (f := functionsTestHom X (labelsHom x hJ))
    (labelsHom_comp (x := x) hJ h') (innerHom_comp (x := x) hJ h₀ h').symm m₁
    (r.compOver m₂ rfl) (by
      show _ = eI'.hom ≫ r.hom ≫ m₂.hom
      rw [h₂, ← Category.assoc, hr])
  exact ⟨m, hm.trans h₁, hm'⟩

end LanglandsTheory

end
