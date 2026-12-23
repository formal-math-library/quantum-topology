import Canon.Lemmas.InfinityCat.CommutativeModules.ClassExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.InertEdges
import Canon.Lemmas.InfinityCat.CommutativeModules.InitialFamily

/-!
# Admissible extensions exist

A family on the semi-inert maps that is coCartesian on inert arrows at one position extends to
an admissible map on the labelled ones, and likewise for a family on the initial part (compare
Lurie, *Higher algebra*, proof of Theorem 3.4.4.3).

## Main results

* `InfinityCat.LabelledSemiInert.exists_isAdmissible`
* `InfinityCat.LabelledSemiInert.exists_initialExtension`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {I : LabelledSemiInert σ → Prop} [IsSymmetricMonoidal q]

/-- A family on the pure maps of a class extends to the class, coCartesian on inert arrows that
keep the labels. -/
theorem exists_extension_on
    (hlev : ∀ {p y : LabelledSemiInert σ}, SemiInertOver.lev p.base = SemiInertOver.lev y.base →
      (SemiInertOver.IsNull y.base → SemiInertOver.IsNull p.base) → I y → I p)
    (hnull : ∀ p : LabelledSemiInert σ, SemiInertOver.IsNull p.base → I p)
    (H : nerve (PureClass I) ⟶ C)
    (hHq : H ≫ q = nerveMap (ObjectProperty.ι _) ≫ SemiInertOver.target σ)
    (hH : ∀ (a b : PureClass I) (g : a ⟶ b), SemiInertOver.lev a.obj = SemiInertOver.lev b.obj →
      FinPtd.IsInert g.hom.hom.right → IsCoCartesianEdge q (H.app _ (nerve.edgeMk g).edge)) :
    ∃ F : nerve (ObjectProperty.FullSubcategory I) ⟶ C,
      F ≫ q = nerveMap (ObjectProperty.ι I) ≫ target σ ∧
      (∀ (a b : ObjectProperty.FullSubcategory I) (g : a ⟶ b), IsInertHom g.hom →
        IsCoCartesianEdge q (F.app _ (nerve.edgeMk g).edge)) ∧
      nerveMap (ObjectProperty.lift I (ObjectProperty.ι _ ⋙ ofSemiInert σ) fun s ↦ s.property) ≫
          F = H := by
  obtain ⟨F, hFq, hFH, hpure, hbasic⟩ := exists_class_extension hlev hnull H hHq hH
  exact ⟨F, hFq, fun _ _ g hg ↦ isCoCartesianEdge_of_isInertHom hlev hnull hFq hpure hbasic g hg,
    hFH⟩

/-- **Admissible extensions exist.** -/
theorem exists_isAdmissible {G : nerve (SemiInertOver σ) ⟶ C}
    (hG : SemiInertOver.IsInertPreserving σ q G) :
    ∃ F, IsAdmissible q F ∧ nerveMap (ofSemiInert σ) ≫ F = G := by
  let I : LabelledSemiInert σ → Prop := fun _ ↦ True
  obtain ⟨F, hFq, hF, hFG⟩ := exists_extension_on (I := I) (fun _ _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (nerveMap (ObjectProperty.ι _) ≫ G)
    (by rw [Category.assoc, hG.1]) fun a b g hl hi ↦ by
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hG.2 _ _ g.hom hl hi)
      exact congrArg (G.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  let j : LabelledSemiInert σ ⥤ ObjectProperty.FullSubcategory I :=
    ObjectProperty.lift I (𝟭 _) fun _ ↦ trivial
  refine ⟨nerveMap j ≫ F, ⟨by rw [Category.assoc, hFq]; rfl, fun a b g hg ↦ ?_⟩, ?_⟩
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hF _ _ (j.map g) hg)
    exact congrArg (F.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · exact congrArg (nerveMap (ObjectProperty.lift (fun s ↦ I ((ofSemiInert σ).obj s)) (𝟭 _)
      fun _ ↦ trivial) ≫ ·) hFG

/-- A family on the initial part of the semi-inert maps extends to that of the labelled ones. -/
theorem exists_initialExtension (H : nerve (SemiInertOver.InitialPart σ) ⟶ C)
    (hHq : H ≫ q = nerveMap (ObjectProperty.ι _) ≫ SemiInertOver.target σ)
    (hH : ∀ (a b : SemiInertOver.InitialPart σ) (g : a ⟶ b),
      SemiInertOver.lev a.obj = SemiInertOver.lev b.obj → FinPtd.IsInert g.hom.hom.right →
        IsCoCartesianEdge q (H.app _ (nerve.edgeMk g).edge)) :
    ∃ F₀ : nerve (ObjectProperty.FullSubcategory (IsInitialPart (σ := σ))) ⟶ C,
      F₀ ≫ q = nerveMap (ObjectProperty.ι _) ≫ target σ ∧
        (∀ (a b : ObjectProperty.FullSubcategory (IsInitialPart (σ := σ))) (g : a ⟶ b),
          IsInertHom g.hom → IsCoCartesianEdge q (F₀.app _ (nerve.edgeMk g).edge)) ∧
        nerveMap (ObjectProperty.lift (IsInitialPart (σ := σ))
          (ObjectProperty.ι _ ⋙ ofSemiInert σ) fun s ↦ s.property) ≫ F₀ = H :=
  exists_extension_on (fun hl hn hy ↦ hy.imp hl.trans hn) (fun _ ↦ Or.inr) H hHq hH

end InfinityCat.LabelledSemiInert
