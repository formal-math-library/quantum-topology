import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Classes of an adjunction over a base on a fibre

For the adjunction between fibres of an adjunction over a base, the components of the unit and
counit are those of the adjunction itself, and a map that has an invertible transpose in the
homotopy category of the fibre has one in that of the total infinity-category.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.5.

## Main results

* `InfinityCat.Adjunction.component_edge_of_comp_ι`
* `InfinityCat.Adjunction.isIso_unit_comp_of_fibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.Adjunction

variable {B : SSet.{u}}

/-- The component at an object of a fibre of the restriction of a homotopy is that of the
homotopy. -/
theorem component_edge_of_comp_ι {M N : SSet.{u}} {m : M ⟶ B} {n : N ⟶ B} {b b' : B _⦋0⦌}
    {H : M ⊗ Δ[1] ⟶ N} {H₀ : (fibre m b : SSet.{u}) ⊗ Δ[1] ⟶ (fibre n b' : SSet.{u})}
    (h : H₀ ≫ (fibre n b').ι = (fibre m b).ι ▷ Δ[1] ≫ H) (x : (fibre m b : SSet.{u}) _⦋0⦌) :
    (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H₀)).1 =
      SSet.yonedaEquiv (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ H) := by
  rw [show SSet.const x.1 = SSet.const x ≫ (fibre m b).ι by rw [const_comp]; rfl,
    ← lift_whiskerRight_assoc, ← h, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

variable {M N : SSet.QCat.{u}} {m : M.obj ⟶ B} {n : N.obj ⟶ B} [InnerFibration m]
  [InnerFibration n] {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G}
  (hadj : adj.IsOver m n) {b : B _⦋0⦌}

/-- An invertible transpose in the homotopy category of a fibre is one in that of the total
infinity-category. -/
theorem isIso_unit_comp_of_fibre
    (a : InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap F.hom hadj.1 b) :
        (⟨_, quasicategory_fibre m b⟩ : SSet.QCat.{u}) ⟶ ⟨_, quasicategory_fibre n b⟩)
      (ObjectProperty.homMk (fibreMap G.hom hadj.2.1 b)))
    (ha : a.unit ≫ (fibre m b).ι = (fibre m b).ι ▷ Δ[1] ≫ adj.unit)
    {x : (fibre m b : SSet.{u}) _⦋0⦌} {c₁ c : (fibre n b : SSet.{u}) _⦋0⦌}
    (e₁ : Edge ((fibreMap F.hom hadj.1 b).app _ x) c₁) (e₂ : Edge c₁ c)
    {c₁' c' : N.obj _⦋0⦌} (f₁ : Edge (F.hom.app _ x.1) c₁') (f₂ : Edge c₁' c')
    (h₁ : f₁.edge = e₁.edge.1) (h₂ : f₂.edge = e₂.edge.1)
    (H : IsIso (a.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk x)
      (HomotopyCategory.mk c)
      (HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk e₂.toTruncated))) :
    IsIso (HomotopyCategory.homMk
        (MapEdge.component adj.unit adj.ι₀_unit adj.ι₁_unit x.1).toTruncated ≫
      HomotopyCategory.homMk (f₁.map G.hom).toTruncated ≫
      HomotopyCategory.homMk (f₂.map G.hom).toTruncated) := by
  obtain rfl : c₁' = c₁.1 :=
    f₁.tgt_eq.symm.trans ((congrArg _ h₁).trans (congrArg Subtype.val e₁.tgt_eq))
  obtain rfl : c' = c.1 :=
    f₂.tgt_eq.symm.trans ((congrArg _ h₂).trans (congrArg Subtype.val e₂.tgt_eq))
  let ι := Truncated.mapHomotopyCategory ((truncation 2).map (fibre m b).ι)
  rw [CategoryTheory.Adjunction.homEquiv_unit] at H
  let G₀ := HoCat.functor (ObjectProperty.homMk (fibreMap G.hom hadj.2.1 b) :
    (⟨_, quasicategory_fibre n b⟩ : SSet.QCat.{u}) ⟶ ⟨_, quasicategory_fibre m b⟩)
  let η := a.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk x)
  have H' := (congrArg (fun φ => IsIso (η ≫ φ))
    (G₀.map_comp (HomotopyCategory.homMk e₁.toTruncated)
      (HomotopyCategory.homMk e₂.toTruncated))).mp H
  have hI := @Functor.map_isIso _ _ _ _ _ _ ι (η ≫
    G₀.map (HomotopyCategory.homMk e₁.toTruncated) ≫
      G₀.map (HomotopyCategory.homMk e₂.toTruncated)) H'
  have e := (ι.map_comp η _).trans (congrArg (ι.map η ≫ ·)
    (ι.map_comp (G₀.map (HomotopyCategory.homMk e₁.toTruncated))
      (G₀.map (HomotopyCategory.homMk e₂.toTruncated))))
  refine (congrArg (fun φ => IsIso φ) ?_).mpr ((congrArg (fun φ => IsIso φ) e).mp hI)
  refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_)
  · exact congrArg (fun e => HomotopyCategory.homMk e)
      (Truncated.Edge.ext (component_edge_of_comp_ι ha x).symm)
  · exact congrArg (fun e => HomotopyCategory.homMk e)
      (Truncated.Edge.ext (congrArg (G.hom.app _) h₁))
  · exact congrArg (fun e => HomotopyCategory.homMk e)
      (Truncated.Edge.ext (congrArg (G.hom.app _) h₂))

end InfinityCat.Adjunction
