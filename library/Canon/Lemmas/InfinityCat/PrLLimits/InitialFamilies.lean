import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.PresentableGenerators.Filtered
import Canon.Lemmas.InfinityCat.PrLLimits.InitialBoxes
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall

/-!
# Presentability from cocontinuous projections with initial vertices

Let maps `f i : P ⟶ X i` to presentable quasicategories preserve small colimits and be jointly
conservative, and over every object of `X i` let there be a vertex initial over `f i`, the value
of a left adjoint of `f i`.  These vertices over generators of the `X i` are compact and detect
invertible edges, so a cocomplete `P` with small fillers is presentable.

## Main results

* `InfinityCat.DetectsInvertible.of_isInitialOver`
* `InfinityCat.exists_compact_detecting_of_isInitialOver`
* `InfinityCat.isPresentable_of_isInitialOver`, `InfinityCat.isPresentable_of_isInitialOver₂`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {P : SSet.{u}}

/-- Vertices initial over jointly conservative maps detect invertible edges when their images
do. -/
theorem DetectsInvertible.of_isInitialOver {ι : Type*} {X : ι → SSet.{u}} (f : ∀ i, P ⟶ X i)
    {G : ∀ i, Set ((X i) _⦋0⦌)} (hG : ∀ i, DetectsInvertible (G i)) {S : Set (P _⦋0⦌)}
    (hS : ∀ i, ∀ g ∈ G i, ∃ v ∈ S, (f i).app _ v = g ∧ IsInitialOver (f i) v)
    (hcons : ∀ ⦃x y : P _⦋0⦌⦄ (e : Edge x y), (∀ i, IsInvertibleEdge (e.map (f i))) →
      IsInvertibleEdge e) : DetectsInvertible S := fun _ _ e he =>
  hcons e fun i => hG i (e.map (f i)) fun g hg => by
    obtain ⟨v, hv, rfl, hvf⟩ := hS i g hg
    exact hvf.solvesBoxes_map e (he v hv)

variable [Quasicategory P] {ι : Type w} {X : ι → SSet.{u}} [∀ i, Quasicategory (X i)]

omit [Quasicategory P] in
/-- Jointly conservative cocontinuous maps to presentable quasicategories with initial vertices
over every object give a small set of compact objects that detects invertible edges. -/
theorem exists_compact_detecting_of_isInitialOver (hX : ∀ i, IsPresentable.{w} (X i))
    (f : ∀ i, P ⟶ X i) (hf : ∀ i, SSet.PreservesSmallColimits.{w} (f i))
    (hfree : ∀ i x, ∃ v, (f i).app _ v = x ∧ IsInitialOver (f i) v)
    (hcons : ∀ ⦃x y : P _⦋0⦌⦄ (e : Edge x y), (∀ i, IsInvertibleEdge (e.map (f i))) →
      IsInvertibleEdge e) (κ₀ : Cardinal.{w}) :
    ∃ (κ : Cardinal.{w}) (S : Set (P _⦋0⦌)), κ.IsRegular ∧ κ₀ ≤ κ ∧ Small.{w} S ∧
      (∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s) ∧ DetectsInvertible S := by
  choose κ G hκ hG hGc hdet using fun i => IsPresentable.exists_detecting (hX i).sset
  choose v hv hvf using hfree
  let b := max Cardinal.aleph0 (max κ₀ (⨆ i, κ i))
  have hb : ∀ i, κ i ≤ Order.succ b := fun i =>
    (le_ciSup Cardinal.bddAbove_of_small i).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (Order.le_succ b)))
  have := fun i => small_range.{w} fun g : G i => v i g.1
  refine ⟨Order.succ b, ⋃ i, Set.range fun g : G i => v i g.1,
    Cardinal.isRegular_succ (le_max_left _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (Order.le_succ b), small_iUnion.{w} _,
    fun s hs => ?_, DetectsInvertible.of_isInitialOver f hdet (fun i g hg =>
      ⟨v i g, Set.mem_iUnion.2 ⟨i, ⟨g, hg⟩, rfl⟩, hv i g, hvf i g⟩) hcons⟩
  obtain ⟨i, ⟨g, hg⟩, rfl⟩ := Set.mem_iUnion.1 hs
  exact (hvf i g).isCardinalCompact (fun K hK p c _ hc => hf i K hK p c hc)
    ((hv i g).symm ▸ isCardinalCompact_of_le (hb i) (hGc i g hg))

/-- **Cocontinuous projections with initial vertices give presentability.** -/
theorem isPresentable_of_isInitialOver (hP : SSet.IsCocomplete.{w} P)
    (hfill : HasSmallFillers.{w} P) (hX : ∀ i, IsPresentable.{w} (X i))
    (f : ∀ i, P ⟶ X i) (hf : ∀ i, SSet.PreservesSmallColimits.{w} (f i))
    (hfree : ∀ i x, ∃ v, (f i).app _ v = x ∧ IsInitialOver (f i) v)
    (hcons : ∀ ⦃x y : P _⦋0⦌⦄ (e : Edge x y), (∀ i, IsInvertibleEdge (e.map (f i))) →
      IsInvertibleEdge e) : IsPresentable.{w} P := by
  obtain ⟨κ, S, hκ, -, hS, hSc, hdet⟩ :=
    exists_compact_detecting_of_isInitialOver hX f hf hfree hcons 0
  exact isPresentable_of_detectsInvertible hP hfill.locallySmall hκ S hSc hdet

/-- **Two cocontinuous projections with initial vertices give presentability.** -/
theorem isPresentable_of_isInitialOver₂ {M C : SSet.{u}} [Quasicategory M] [Quasicategory C]
    (hP : SSet.IsCocomplete.{w} P) (hfill : HasSmallFillers.{w} P)
    (hM : IsPresentable.{w} M) (hC : IsPresentable.{w} C) {a : P ⟶ M} {b : P ⟶ C}
    (ha : SSet.PreservesSmallColimits.{w} a) (hb : SSet.PreservesSmallColimits.{w} b)
    (hfreea : ∀ x, ∃ v, a.app _ v = x ∧ IsInitialOver a v)
    (hfreeb : ∀ x, ∃ v, b.app _ v = x ∧ IsInitialOver b v)
    (hcons : ∀ ⦃x y : P _⦋0⦌⦄ (e : Edge x y), IsInvertibleEdge (e.map a) →
      IsInvertibleEdge (e.map b) → IsInvertibleEdge e) : IsPresentable.{w} P := by
  let X : ULift.{w} Bool → SSet.{u} := fun i => bif i.down then M else C
  let f : ∀ i, P ⟶ X i := fun i => match i with
    | ⟨true⟩ => a
    | ⟨false⟩ => b
  have : ∀ i, Quasicategory (X i) := by
    rintro ⟨_ | _⟩
    exacts [‹Quasicategory C›, ‹Quasicategory M›]
  refine isPresentable_of_isInitialOver (X := X) hP hfill ?_ f ?_ ?_ fun x y e he =>
    hcons e (he ⟨true⟩) (he ⟨false⟩)
  · rintro ⟨_ | _⟩
    exacts [hC, hM]
  · rintro ⟨_ | _⟩
    exacts [hb, ha]
  · rintro ⟨_ | _⟩
    exacts [hfreeb, hfreea]

end InfinityCat
