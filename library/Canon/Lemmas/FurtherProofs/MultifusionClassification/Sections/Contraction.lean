import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contracts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Evaluation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Spread

/-!
# Coherent sections over contractible categories

The coherent sections of a diagram of equivalences over a category that is contractible by natural
transformations are determined by their value at any object
(`TwoDiagram.isEquivalence_evaluation`).
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open TwoDiagram

variable {k : Type w} [Field k] {P Q : Type u} [SmallCategory P] [SmallCategory Q]
  {D : TwoDiagram.{w, u} k P} [Finite (ConnectedComponents P)] [Finite (ConnectedComponents Q)]

namespace TwoDiagram

/-- A levelwise equivalence of diagrams is an equivalence on coherent sections. -/
theorem isEquivalence_pushFun {E : TwoDiagram.{w, u} k P} (m : Mor (𝟭 P) D E)
    (hm : ∀ p, (m.fn p).IsEquivalence) : m.pushFun.IsEquivalence :=
  isEquivalence_iff.2 ⟨fun x y => isEquivalence_pushFunctor (fun p => (hm p).1) x y,
    exists_push m (fun p => (hm p).1) fun p => (isEquivalence_iff.1 (hm p)).2⟩

theorem isEquivalence_pull_iff (hD : ∀ {p q : P} (u : p ⟶ q), (D.fn u).IsEquivalence)
    {r s : Q ⥤ P} (α : r ⟶ s) :
    (D.pull r).pushFun.IsEquivalence ↔ (D.pull s).pushFun.IsEquivalence := by
  have h : (D.along α).pushFun.IsEquivalence := isEquivalence_pushFun _ fun q => hD (α.app q)
  have n (x y : D.Section) :
      ((D.pull r).pushFunctor x y ⋙ (D.along α).pushFunctor _ _) ⋙ postcomp _ (y.shift α) ≅
        (D.pull s).pushFunctor x y ⋙ precomp _ (x.shift α) :=
    NatIso.ofComponents (fun f => Section.shiftIso α f) fun {f g} η =>
      Section.hom₂_ext fun q => η.naturality (α.app q)
  have h' : ((D.pull r).pushFun.comp (D.along α).pushFun).IsEquivalence ↔
      (D.pull s).pushFun.IsEquivalence :=
    isEquivalence_of_transformation (fun x => x.shift α)
      (fun x => Section.isEquivalence_of_app _ fun q => x.isEquivalence (α.app q)) n
  exact ⟨fun e => h'.1 (isEquivalence_comp e h), fun e => isEquivalence_of_comp (h'.2 e) h⟩

theorem isEquivalence_pull_iff_of_zigzag (hD : ∀ {p q : P} (u : p ⟶ q), (D.fn u).IsEquivalence)
    {r s : Q ⥤ P} (h : Zigzag r s) :
    (D.pull r).pushFun.IsEquivalence ↔ (D.pull s).pushFun.IsEquivalence := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    refine ih.trans ?_
    rcases h with ⟨⟨α⟩⟩ | ⟨⟨α⟩⟩
    · exact isEquivalence_pull_iff hD α
    · exact (isEquivalence_pull_iff hD α).symm

omit [Finite (ConnectedComponents P)] in
/-- A category that is contractible by natural transformations contracts to all its objects. -/
theorem zigzag_const (hP : MultifusionClassification.Contracts P) (p : P) :
    Zigzag (𝟭 P) ((Functor.const P).obj p) := by
  obtain ⟨r, h⟩ := hP
  exact h.trans (zigzag_obj_of_zigzag (Functor.const P)
    (zigzag_obj_of_zigzag ((CategoryTheory.evaluation P P).obj p) h)).symm

/-- Coherent sections of a diagram of equivalences over a contractible category are determined by
their value at any object. -/
theorem isEquivalence_evaluation (hD : ∀ {p q : P} (u : p ⟶ q), (D.fn u).IsEquivalence)
    (hP : MultifusionClassification.Contracts P) (p : P) : (D.evaluation p).IsEquivalence := by
  let s := (Functor.const P).obj p
  have h₁ : (D.pull (𝟭 P)).pushFun.IsEquivalence := isEquivalence_pushFun _ fun q =>
    isEquivalence_id (D.cat q)
  have h₂ := (isEquivalence_pull_iff_of_zigzag hD (zigzag_const hP p)).1 h₁
  let V (x y : D.Section) : (x ⟶ y) ⥤ (x.obj p ⟶ y.obj p) := (D.evaluation p).map x y
  have n (x y : D.Section) : (V x y ⋙ (D.coneAlong (𝟙 s)).constFunctor _ _) ⋙
      postcomp _ (y.spread (𝟙 s)) ≅ (D.pull s).pushFunctor x y ⋙ precomp _ (x.spread (𝟙 s)) :=
    NatIso.ofComponents (fun f => Section.spreadIso (𝟙 s) f) fun {f g} η =>
      Section.hom₂_ext fun q => η.naturality (𝟙 p)
  have h₃ : ((D.evaluation p).comp (D.coneAlong (𝟙 s)).constFun).IsEquivalence :=
    (isEquivalence_of_transformation (fun x => Section.spread x (𝟙 s))
      (fun x => Section.isEquivalence_of_app _ fun q => Section.isEquivalence x (𝟙 p)) n).2 h₂
  exact isEquivalence_first (Θ := (D.restrict s).evaluation p) h₃ (hD (𝟙 p))

end TwoDiagram

end FurtherProofs.CoherentSections
