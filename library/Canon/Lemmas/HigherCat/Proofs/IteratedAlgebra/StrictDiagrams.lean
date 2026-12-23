import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Model.Setting
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.DiagramInvariance
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Monoids
import Canon.Lemmas.InfinityCat.LocalizationDescent

/-!
# Monoid diagrams in a model of (∞,k)-categories

Diagrams of complete k-fold Segal spaces indexed by `n` simplices give diagrams in a model of
(∞,k)-categories. These are monoids in each direction exactly when the strict diagrams are.

## Main definition and result

* `HigherCat.nerveDiagram F`: a strict diagram as a map of nerves.
* `HigherCat.isMonoidDiagram_nerveDiagram_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat

namespace HigherCat

variable {n k : ℕ} {D : SSet.{u + 1}}

/-- A diagram of complete k-fold Segal spaces indexed by `n` simplices, as a map of nerves. -/
def nerveDiagram (F : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k) :
    NDelta.{u + 1} n ⟶ nerve (InftyNCat.{u} k) where
  app _ := ↾fun s => s ⋙
    Functor.op { obj := DeltaN.shape, map := fun f => f : DeltaN.{u + 1} n ⥤ _ } ⋙ F
  naturality _ _ _ := rfl

/-- Products in the homotopy category of an ∞-category with finite products are products. -/
theorem isProductCone_fan_iff_bijective [Quasicategory D]
    (hD : ∀ (m : ℕ) (a : Fin m → D _⦋0⦌),
      ∃ (v : D _⦋0⦌) (g : ∀ i, hoObj v ⟶ hoObj (a i)), IsProductCone (Fan.mk (hoObj v) g))
    {ι : Type} [Finite ι] {x : D _⦋0⦌} {a : ι → D _⦋0⦌} (f : ∀ i, hoObj x ⟶ hoObj (a i)) :
    IsProductCone (Fan.mk (hoObj x) f) ↔
      ∀ z : hoFunctor.obj D, Function.Bijective fun (g : z ⟶ hoObj x) i => g ≫ f i := by
  refine ⟨fun h z => ComplementaryLemmas.CartesianStructure.bijective_of_isProductCone h z, fun h => ?_⟩
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨v, g, hg⟩ := hD m fun i => a (σ.symm i)
  let t (i : ι) : hoObj (a (σ.symm (σ i))) ≅ hoObj (a i) :=
    eqToIso (congrArg (fun j => hoObj (a j)) (σ.symm_apply_apply i))
  have hg' : IsProductCone (Fan.mk (hoObj v) fun i => g (σ i) ≫ (t i).hom) :=
    ComplementaryLemmas.CartesianStructure.isProductCone_of_iso
      (c := Fan.mk (hoObj v) fun i => g (σ i) ≫ (t i).hom) (c' := Fan.mk (hoObj v) g) σ
      (Iso.refl _) t (fun i => (Category.id_comp _).symm) hg
  have hb := ComplementaryLemmas.CartesianStructure.bijective_of_isProductCone hg'
  obtain ⟨w, hw⟩ := (hb (hoObj x)).2 f
  have hw' (i : ι) : w ≫ g (σ i) ≫ (t i).hom = f i := congrFun hw i
  have : IsIso w := CobordismGeneral.Models.isIso_of_bijective_comp w
    (fun i => g (σ i) ≫ (t i).hom) hb fun z => by
      have e : (fun (q : z ⟶ hoObj x) i => q ≫ w ≫ g (σ i) ≫ (t i).hom) = fun q i => q ≫ f i :=
        funext fun q => funext fun i => congrArg (q ≫ ·) (hw' i)
      exact e ▸ h z
  exact ComplementaryLemmas.CartesianStructure.isProductCone_fan_of_iso (asIso w) (fun i => Iso.refl _)
    (fun i => (hw' i).symm.trans (congrArg (w ≫ ·) (Category.comp_id _).symm)) hg'

/-- Families of equal arrows out of an object are the projections of products together. -/
theorem forall_bijective_comp_iff_of_arrow_eq {E : Type*} [Category E] {ι : Type*} {x x' : E}
    {y y' : ι → E} (hx : x = x') (hy : y = y') (f : ∀ i, x ⟶ y i) (f' : ∀ i, x' ⟶ y' i)
    (h : ∀ i, Arrow.mk (f i) = Arrow.mk (f' i)) :
    (∀ z, Function.Bijective fun (g : z ⟶ x) i => g ≫ f i) ↔
      ∀ z, Function.Bijective fun (g : z ⟶ x') i => g ≫ f' i := by
  subst hx hy
  obtain rfl : f = f' := funext fun i => Arrow.mk_injective _ _ (h i)
  rfl

/-- **Strict monoid diagrams.** A diagram of complete k-fold Segal spaces gives a monoid diagram in
a model exactly when it is an iterated monoid. -/
theorem isMonoidDiagram_nerveDiagram_iff [Quasicategory D] {L : nerve (InftyNCat.{u} k) ⟶ D}
    (hL : IsLocalizationAt
      (fun t => levelwiseWeakEquivalences k (t : ComposableArrows (InftyNCat.{u} k) 1).hom) L)
    (hD : ∀ (m : ℕ) (a : Fin m → D _⦋0⦌),
      ∃ (v : D _⦋0⦌) (g : ∀ i, hoObj v ⟶ hoObj (a i)), IsProductCone (Fan.mk (hoObj v) g))
    (F : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k) :
    IsMonoidDiagram (nerveDiagram F ≫ L) ↔
      IsIteratedMonoid n ((joinLevels n k).obj (F ⋙ ObjectProperty.ι _)) := by
  let G := nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map L)
  have : G.IsLocalization (levelwiseWeakEquivalences k) := isLocalization_nerveToHo_comp hL
  rw [isIteratedMonoid_joinLevels_iff F G]
  refine forall_congr' fun a => (isProductCone_fan_iff_bijective hD _).trans ?_
  have hv (b : Fin n → SimplexCategory) : (nerveDiagram F ≫ L).app _ (NDelta.pt b) =
      L.app (op ⦋0⦌) (nerveEquiv.symm (F.obj (op b))) :=
    congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  refine forall_bijective_comp_iff_of_arrow_eq (congrArg hoObj (hv a))
    (funext fun _ => congrArg hoObj (hv _)) _ _ fun c => ?_
  exact Truncated.HomotopyCategory.congr_arrowMk_homMk
    ((NDelta.cellEdge a c).map (nerveDiagram F ≫ L)).toTruncated
    ((nerve.edgeMk (F.map (gridCell a c).op)).map L).toTruncated
    (congrArg (L.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))

end HigherCat
