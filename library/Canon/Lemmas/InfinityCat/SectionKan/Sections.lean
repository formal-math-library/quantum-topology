import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.SectionKan.Stage

/-!
# Sections over the stage of a subcategory of the base

Sections are restricted along maps for any base.  Let `p : X ⟶ N(D)` be an inner fibration,
`G : B ⥤ D` a functor and `A` the subcategory of `B` given by the objects `O` and the morphisms
`W`; sections are then taken over `N(G)`.  The sections of `p` over `A`, over `B` and over the stage of the pair are
cut out by conditions `P₀`, `P₁` on vertices.

## Main definitions and results

* `InfinityCat.SectionKan.restrict`: restriction of sections along a map.
* `InfinityCat.SectionKan.stageSections`: the sections over the stage.
* `InfinityCat.SectionKan.restrictBottom`: restriction of these to time `0`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

variable {X K K' S : SSet.{u}} {q : X ⟶ S} {v : K' ⟶ S} {u : K ⟶ S} {P : Set (((ihom K').obj X) _⦋0⦌)} {Q : Set (((ihom K).obj X) _⦋0⦌)}

/-- The map of a family of restricted sections. -/
theorem uncurry_pre {T : SSet.{u}} (g : T ⟶ (ihom K').obj X) (a : K ⟶ K') :
    MonoidalClosed.uncurry (g ≫ (MonoidalClosed.pre a).app X) =
      a ▷ T ≫ MonoidalClosed.uncurry g := by
  rw [← MonoidalClosed.uncurry_pre_app]

/-- Restricted sections are sections over the restricted map. -/
theorem range_pre_le (a : K ⟶ K') (h : a ≫ v = u)
    (hPQ : ∀ s ∈ P, (sections q v).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre a).app X).app _ s ∈ Q) :
    Subcomplex.range ((fullSections q v P).ι ≫ (MonoidalClosed.pre a).app X) ≤
      fullSections q u Q := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y ↦ ?_)
  · rw [Category.assoc, ← (MonoidalClosed.pre a).naturality q, ← Category.assoc,
      show (fullSections q v P).ι ≫ (ihom K').map q = SSet.const (homVertexEquiv K' _ v) by
        rw [← Subcomplex.homOfLE_ι (inf_le_left : fullSections q v P ≤ sections q v),
          Category.assoc, fibre_ι_comp, comp_const],
      const_comp]
    exact congrArg SSet.const ((homVertexEquiv K S).symm.injective
      ((homVertexEquiv_symm_pre_app a _).trans (by simp [h])))
  · exact hPQ y.1 ((vertex_mem_fullSubcomplex_iff _).1 y.2.2) y.2.1

/-- Restriction of sections along a map. -/
noncomputable def restrict (a : K ⟶ K') (h : a ≫ v = u)
    (hPQ : ∀ s ∈ P, (sections q v).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre a).app X).app _ s ∈ Q) :
    (fullSections q v P : SSet.{u}) ⟶ (fullSections q u Q : SSet.{u}) :=
  Subcomplex.lift ((fullSections q v P).ι ≫ (MonoidalClosed.pre a).app X) (range_pre_le a h hPQ)

theorem restrict_ι (a : K ⟶ K') (h : a ≫ v = u) (hPQ) :
    restrict (q := q) (P := P) (Q := Q) a h hPQ ≫ (fullSections q u Q).ι =
      (fullSections q v P).ι ≫ (MonoidalClosed.pre a).app X :=
  Subcomplex.lift_ι _ _

/-- Sections of an inner fibration form a quasicategory. -/
theorem quasicategory_fullSections (q : X ⟶ S) [InnerFibration q] (u : K ⟶ S)
    (P : Set (((ihom K).obj X) _⦋0⦌)) : Quasicategory (fullSections q u P : SSet.{u}) :=
  haveI : Quasicategory (sections q u : SSet.{u}) := quasicategory_fibre _ _
  quasicategory_inf_fullSubcomplex _ _

variable {D : Type u} [Category.{0} D] {B : Type u} [Category.{0} B] {O : B → Prop} {W : MorphismProperty B}
  [W.IsMultiplicative] (p : X ⟶ nerve D) (G : B ⥤ D)
  (P₀ : Set (((ihom (nerve (Stage.Bottom O W))).obj X) _⦋0⦌))
  (P₁ : Set (((ihom (nerve B)).obj X) _⦋0⦌))

/-- The conditions on sections over the stage: those of its two ends. -/
def stageCondition : Set (((ihom (nerve (Stage O W))).obj X) _⦋0⦌) :=
  {s | ((MonoidalClosed.pre (nerveMap (Stage.bottom O W))).app X).app _ s ∈ P₀ ∧
    ((MonoidalClosed.pre (nerveMap (Stage.top O W))).app X).app _ s ∈ P₁}

/-- The sections over the stage. -/
noncomputable abbrev stageSections : ((ihom (nerve (Stage O W))).obj X).Subcomplex :=
  fullSections p (nerveMap (Stage.proj O W ⋙ G)) (stageCondition P₀ P₁)

/-- Restriction to the subcategory at time `0`. -/
noncomputable abbrev restrictBottom : (stageSections p G P₀ P₁ : SSet.{u}) ⟶
    (fullSections p (nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G)) P₀ : SSet.{u}) :=
  restrict (nerveMap (Stage.bottom O W)) rfl fun _ h _ ↦ h.1

end InfinityCat.SectionKan
