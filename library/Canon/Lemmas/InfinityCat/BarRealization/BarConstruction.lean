import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.TStructure
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits
import Canon.Lemmas.InfinityCat.BarRealization.CocontinuousEdges
import Canon.Lemmas.InfinityCat.MultilinearCurrying

/-!
# The two-sided bar construction

Let `M` and `N` be infinity-categories tensored over `A` from the right and from the left. Their bar
construction in a class `Q` of infinity-categories with small colimits is a simplicial object `B`
with `B_n = M ⊗ Aⁿ ⊗ N`, the tensor product being that of infinity-categories in `Q`: functors out
of it that preserve small colimits are functors on `M × Aⁿ × N` that do so in each variable.

## Main definitions

* `InfinityCat.BarRealization.IsCocompleteCategory` and
  `InfinityCat.BarRealization.cocompleteCategories`: infinity-categories with small colimits.
* `InfinityCat.BarRealization.PreservesColimitsInEachEntry`: functors on `M × Aⁿ × N` that preserve
  colimits separately in each variable.
* `InfinityCat.BarRealization.IsBarConstruction`: the bar construction.
-/

universe w u

open CategoryTheory Simplicial SSet Limits
open FurtherTheory.StableRelativeTensor

namespace InfinityCat.BarRealization

variable {A M N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A)

/-- A functor on `M × Aⁿ × N`, the fibre of the two-sided bar construction over `[n]`, *preserves
colimits separately in each variable*: it does so along every family whose entries are all constant
but one, which preserves colimits. -/
def PreservesColimitsInEachEntry (n : ℕ) {E : SSet.{u}}
    (F : (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ E) : Prop :=
  ∀ (K : SSet.{u}) (j : K ⟶ fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
    (R : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
    (c : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p))
    (L : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l),
    IsAssociatedFunctor (r ≫ p) (vertexEdge n 0) R →
    (∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c i)) →
    IsAssociatedFunctor (l ≫ p) (vertexEdge n (Fin.last n)) L →
    (SSet.PreservesSmallColimits.{w} (j ≫ rightPart p r l n ≫ R) ∧
        (∀ i, IsEssentiallyConstant (j ≫ middlePart p r l n ≫ c i)) ∧
          IsEssentiallyConstant (j ≫ leftPart p r l n ≫ L) ∨
      IsEssentiallyConstant (j ≫ rightPart p r l n ≫ R) ∧
        ((∃ i, SSet.PreservesSmallColimits.{w} (j ≫ middlePart p r l n ≫ c i) ∧
            (∀ k, k ≠ i → IsEssentiallyConstant (j ≫ middlePart p r l n ≫ c k)) ∧
              IsEssentiallyConstant (j ≫ leftPart p r l n ≫ L)) ∨
          (∀ i, IsEssentiallyConstant (j ≫ middlePart p r l n ≫ c i)) ∧
            SSet.PreservesSmallColimits.{w} (j ≫ leftPart p r l n ≫ L))) →
    SSet.PreservesSmallColimits.{w} (j ≫ F)

/-- The infinity-categories with small colimits. -/
def IsCocompleteCategory (C : SSet.{u}) : Prop :=
  ∃ _ : C.Quasicategory, HasSmallColimits.{w} C

/-- The infinity-category `Cat_∞(𝒦)`, for the collection `𝒦` of the small simplicial sets: the
subcategory of the infinity-category of infinity-categories on those with small colimits and on the
functors that preserve them.

See more: Lurie, *Higher Algebra*, Definition 4.8.1.1 and Section 4.8.4. -/
noncomputable def cocompleteCategories : CatInfty.{u}.Subcomplex :=
  edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} IsCocompleteCategory.{w})

/-- Let `Q` be a class of infinity-categories with small colimits. A simplicial object `B` of
infinity-categories in `Q` and functors that preserve small colimits is the *two-sided bar
construction* `M ⊗ Aⁿ ⊗ N`, by a functor `θ` over `N(Δᵒᵖ)` from the fibre product `M ×_A N` to the
elements of `B`, if `θ` preserves coCartesian edges and, for every `n` and every `E` in `Q`,
composition with `θ` is an equivalence from the functors `B_n ⟶ E` that preserve small colimits to
the functors `M × Aⁿ × N ⟶ E` that do so separately in each variable.

See more: Lurie, *Higher Algebra*, Section 4.8.4, property (∗). -/
structure IsBarConstruction (Q : SSet.{u} → Prop)
    (B : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u})
    (θ : pullback r l ⟶ catElements B) : Prop where
  /-- The values lie in `Q` and the functors preserve small colimits. -/
  range_le : Subcomplex.range B ≤ edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)
  /-- The functor lies over `N(Δᵒᵖ)`. -/
  comp_proj : θ ≫ catElements.proj _ = barToBase p r l
  /-- The functor preserves coCartesian edges. -/
  isCoCartesianEdge_app : ∀ e, IsCoCartesianEdge (barToBase p r l) e →
    IsCoCartesianEdge (catElements.proj B) (θ.app _ e)
  /-- Over every `[n]` it is universal among functors that preserve colimits in each variable. -/
  universal : ∀ (n : ℕ) (E : SSet.{u}), Q E → IsEquivalenceBetween
    ((MonoidalClosed.pre (fibreMap θ comp_proj (NDelta.pt fun _ : Fin 1 => ⦋n⦌))).app E)
    (cocontinuousMaps.{w} (fibre (catElements.proj B)
      (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) E)
    {F | PreservesColimitsInEachEntry.{w} p r l n (homOfVertex F)}

variable {p r l} {E : SSet.{u}} [Quasicategory E]

/-- Functors naturally equivalent to one that preserves colimits separately in each variable. -/
theorem PreservesColimitsInEachEntry.congr {n : ℕ}
    {F F' : (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ E}
    (h : PreservesColimitsInEachEntry.{w} p r l n F) (e : AreNaturallyEquivalent F F') :
    PreservesColimitsInEachEntry.{w} p r l n F' := fun K j R c L hR hc hL hj =>
  (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent (e.comp_left j)).1
    (h K j R c L hR hc hL hj)

end InfinityCat.BarRealization
