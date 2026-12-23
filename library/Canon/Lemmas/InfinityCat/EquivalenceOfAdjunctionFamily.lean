import Canon.Lemmas.CategoryTheory.EquivalenceOfAdjunctionFamily
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.ProductColimits
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# An infinity-category that splits along a family of adjunctions

Let the quasicategory `D` be cocomplete and let functors from `D` to `C` preserve colimits and
jointly detect invertible edges, and let them have left adjoints on homotopy categories with
invertible units whose images are killed by the functors of the other indices.  Then they are
jointly an equivalence of `D` with the product of copies of `C`.

## Main results

* `InfinityCat.isEquivalence_pi_lift_of_adjunctions`
-/

universe w u

open CategoryTheory Limits Simplicial SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {I : Type} {C D : SSet.QCat.{u}}

/-- **A cocomplete infinity-category splits along orthogonal adjunctions** of homotopy
categories. -/
theorem isEquivalence_pi_lift_of_adjunctions [UnivLE.{w, u}] {r : I → (D ⟶ C)}
    {l : I → ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj D.obj).HomotopyCategory}
    (adj : ∀ i, l i ⊣ HoCat.functor (r i)) (hD : SSet.IsCocomplete.{w} D.obj)
    (hr : ∀ i (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → PreservesColimitsOfShape K (r i).hom)
    (hunit : ∀ i c, IsIso ((adj i).unit.app c))
    (hzero : ∀ i j, i ≠ j → ∀ c, Nonempty (Limits.IsInitial ((HoCat.functor (r j)).obj
      ((l i).obj c))))
    (hcons : ∀ {x y : D.obj _⦋0⦌} (e : Edge x y),
      (∀ i, IsInvertibleEdge (e.map (r i).hom)) → IsInvertibleEdge e) :
    IsEquivalence (Pi.lift fun i => (r i).hom) := by
  have := D.property
  have := C.property
  have hsmall : ∀ (n : ℕ) d, Small.{w} ((∂Δ[n + 1] : SSet.{u}).obj d) := fun n d => inferInstance
  have := DiscreteDiagram.hasCoproducts hD
  have : HasCoproductsOfShape I ((truncation 2).obj D.obj).HomotopyCategory :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{w})
  have : ∀ i, Limits.PreservesColimitsOfShape (Discrete I) (HoCat.functor (r i)) := fun i =>
    have := DiscreteDiagram.preservesCoproducts (r i).hom hD
      (fun S hS => hr i _ fun _ => hS) (ULift.{w} I)
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{w}) _
  have : Quasicategory (∏ᶜ fun _ : I => C.obj) := inferInstance
  refine isEquivalence_of_homotopyCategory
    (ObjectProperty.homMk (Pi.lift fun i => (r i).hom) :
      D ⟶ ⟨∏ᶜ fun _ : I => C.obj, inferInstance⟩)
    (fun n p => by
      obtain ⟨c, hc⟩ := hD _ (hsmall n) p
      exact ⟨SSet.coconeCylinder c, SSet.coconeApex c, SSet.ι₀_coconeCylinder c,
        isColimitCocone_of_sset hc⟩)
    (fun n => preservesColimitsOfShape_pi_lift _ fun i => hr i _ (hsmall n))
    (isEquivalence_mapHomotopyCategory_pi_lift _ ?_)
  refine Functor.isEquivalence_pi'_of_adjunctions l (fun i => HoCat.functor (r i)) adj hunit hzero
    fun {x y} f hf => ?_
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  exact (isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 (hcons e
    fun i => (isInvertibleEdge_iff_edge _).2 ((isInvertibleEdge_iff_isIso_homMk _).2 (hf i))))

end InfinityCat
