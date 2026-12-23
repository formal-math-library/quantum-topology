import Canon.Lemmas.LanglandsSpectral.HK.RunPush.PushAgreeing

/-!
# Split runs and morphisms of chains on discs

The middle node of a split run restricts to the lift of that of the split run of a part below it,
and mapping sections along a morphism of chains commutes with restricting them to fewer labels.

## Main results

* `LanglandsTheory.middle_le_lift`
* `LanglandsTheory.sectionsRestrict_pushSections`
* `LanglandsTheory.sectionsRestrict_smul`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint

namespace LanglandsTheory

section Operation

variable {ρ ρ' : FactorisationOperation.{w}} {f : ρ ⟶ ρ'} {D₁ D₂ D₃ : RootSet ρ}
  {E₁ E₂ E₃ : RootSet ρ'}

/-- The middle node of a split run restricts to the lift of that of the runs of a part below
it. -/
theorem middle_le_lift (h₁ : RootSet.IsComap f D₁ E₁) (h₃ : RootSet.IsComap f D₃ E₃)
    (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit E₁ E₂ E₃) :
    h.middle.around D₃.labels ≤ (h'.middle.around E₃.labels).lift f := by
  have e : ((h'.middle.around E₃.labels).lift f).inputs =
      (E₃.before.lift f).inputs ∪ D₁.carrier := by
    rw [h₁]
    ext a
    constructor
    · rintro (⟨hk, x, hx | hx, hxf⟩ | ha)
      · exact Or.inl (Or.inl ⟨hk, x, hx, hxf⟩)
      · exact Or.inr ⟨hk, x, hx, hxf⟩
      · exact Or.inl (Or.inr ha)
    · rintro ((⟨hk, x, hx, hxf⟩ | ha) | ⟨hk, x, hx, hxf⟩)
      · exact Or.inl ⟨hk, x, Or.inl hx, hxf⟩
      · exact Or.inr ha
      · exact Or.inl ⟨hk, x, Or.inr hx, hxf⟩
  refine ⟨h₃.image_labels_subset, fun _ hj _ => hj.elim, fun a ha j hj hn => absurd ?_ ha⟩
  rw [e]
  exact or_congr (D₃.isBefore_before.mem_iff (h₃.isBefore_lift E₃.isBefore_before) hj
    (hn.imp fun _ hi => ⟨h₃.image_labels_subset hi.1, hi.2⟩)) Iff.rfl

/-- An input in one only of the nodes before and in the middle of a split run reaches only labels
of the earlier part. -/
theorem mem_labels_left (h : RootSet.IsSplit D₁ D₂ D₃) {a : Fin ρ.src.index.card}
    (ha : ¬ (a ∈ D₃.before.inputs ↔ a ∈ h.middle.inputs)) {j : Label ρ}
    (hj : Reaches ρ a j) : j ∈ D₁.labels :=
  ⟨a, by_contra fun h' => ha ⟨Or.inl, fun h'' => h''.resolve_right h'⟩, hj⟩

/-- An input in one only of the nodes in the middle of and after a split run reaches only labels
of the later part. -/
theorem mem_labels_right (h : RootSet.IsSplit D₁ D₂ D₃) {a : Fin ρ.src.index.card}
    (ha : ¬ (a ∈ h.middle.inputs ↔ a ∈ D₃.after.inputs)) {j : Label ρ}
    (hj : Reaches ρ a j) : j ∈ D₂.labels :=
  ⟨a, by_contra fun h' => ha ⟨fun h'' => h''.imp id fun h₁ => h.subset_left h₁,
    fun h'' => h''.imp id fun h₃ => (h.mem_or_mem h₃).resolve_right h'⟩, hj⟩

end Operation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Restriction to fewer labels is semilinear over restriction of functions. -/
theorem sectionsRestrict_smul (A : ChainPoint.{u, w} X (hopfGroup k H))
    {L L' : Set (Label A.operation)} {n n' : ChainNode A.operation} (hL : L' ⊆ L)
    (h : n.around L ≤ n'.around L') (b : PuncturedDiscData.functionsFunctor.obj (A.discOn L))
    (u : A.SectionsOn L n) :
    A.sectionsRestrict hL h (b • u) =
      (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom b •
        A.sectionsRestrict hL h u :=
  (DiscSections.pullback (A.discOnHom hL) (A.restrict h)).map_smulₛₗ b u

variable {A B : ChainPoint.{u, w} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
  {L L₁ : Set (Label A.operation)} {L' L₁' : Set (Label B.operation)} {m m₁ : ChainNode A.operation}
  {n n₁ : ChainNode B.operation}

/-- **Mapping sections along a morphism of chains commutes with restriction to fewer labels.** -/
theorem sectionsRestrict_pushSections (hsub : L₁ ⊆ L) (hsub' : L₁' ⊆ L')
    (hA : m.around L ≤ m₁.around L₁) (hB : n.around L' ≤ n₁.around L₁')
    (hb : m.around L ≤ (n.around L').lift g.operation)
    (hb₁ : m₁.around L₁ ≤ (n₁.around L₁').lift g.operation) (u : A.SectionsOn L m) :
    B.sectionsRestrict hsub' hB (pushSections g hb u) =
      pushSections g hb₁ (A.sectionsRestrict hsub hA u) := by
  have hc : m.around L ≤ (n₁.around L₁').lift g.operation := hA.trans hb₁
  refine (DiscSections.pullback_pullback (h := pushDiscHom g hc.1) (pushTorsor g hb)
    (B.restrict hB) (pushTorsor g hc) ?_ u).trans
    (DiscSections.pullback_pullback (h := pushDiscHom g hc.1) (f := A.discOnHom hsub)
      (A.restrict hA) (pushTorsor g hb₁) (pushTorsor g hc) ?_ u).symm
  · show (B.restrict hB).hom ≫ (g.torsor _).hom ≫ (A.restrict hb).hom =
      (g.torsor _).hom ≫ (A.restrict hc).hom
    rw [← Category.assoc, g.naturality, Category.assoc, A.restrict_trans]
  · show ((g.torsor _).hom ≫ (A.restrict hb₁).hom) ≫ (A.restrict hA).hom =
      (g.torsor _).hom ≫ (A.restrict hc).hom
    rw [Category.assoc, A.restrict_trans]

end LanglandsTheory
