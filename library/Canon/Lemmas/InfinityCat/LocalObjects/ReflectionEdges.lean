import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.LocalObjects.InvertedEdges
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# Reflection edges in the homotopy category

For a set `P` of objects of a quasicategory, an edge `f : x ⟶ y` is a reflection edge if
precomposition with it is a bijection on the morphisms of the homotopy category to the objects in
`P`.  Edges orthogonal to the slices over `P` and universal arrows to the full subcategory on `P`
are reflection edges, lifting to a larger universe keeps them, and two of them out of one object
into `P` differ by an invertible edge.

## Main definitions and results

* `InfinityCat.IsReflectionEdge`: the property.
* `InfinityCat.IsUniversalArrow.isReflectionEdge`, `InfinityCat.IsReflectionEdge.edgeUp`.
* `InfinityCat.IsReflectionEdge.exists_comparison`: uniqueness.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {P : Set (C _⦋0⦌)} {x y y' : C _⦋0⦌}

/-- Precomposition with the edge `f` is a bijection of the morphisms of the homotopy category to
every object in `P`. -/
def IsReflectionEdge (P : Set (C _⦋0⦌)) (f : Edge x y) : Prop :=
  ∀ z ∈ P, Function.Bijective fun k : HomotopyCategory.mk (V := (truncation 2).obj C) y ⟶
    HomotopyCategory.mk z => HomotopyCategory.homMk f.toTruncated ≫ k

/-- An edge orthogonal to the fat slices over `P` is a reflection edge. -/
theorem isReflectionEdge_of_isOrth (f : Edge x y)
    (h : ∀ z ∈ P, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm f.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsReflectionEdge P f :=
  fun z hz => IsOrth.bijective_homMk_comp f (h z hz)

/-- A universal arrow to a full subcategory is a reflection edge. -/
theorem IsUniversalArrow.isReflectionEdge {d : (fullSubcomplex C P : SSet.{u}) _⦋0⦌}
    {e : Edge x ((fullSubcomplex C P).ι.app _ d)}
    (he : IsUniversalArrow (fullSubcomplex C P).ι e) : IsReflectionEdge P e := by
  intro z hz
  let z' : (fullSubcomplex C P : SSet.{u}) _⦋0⦌ := ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
  have := quasicategory_fullSubcomplex P
  have hlift : ∀ k : HomotopyCategory.mk (V := (truncation 2).obj C)
      ((fullSubcomplex C P).ι.app _ d) ⟶ HomotopyCategory.mk z, ∃ g : Edge d z',
      HomotopyCategory.homMk (g.map (fullSubcomplex C P).ι).toTruncated = k := fun k => by
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq k
    exact ⟨Edge.mk ⟨f.edge, mem_fullSubcomplex_of_edge f
      ((vertex_mem_fullSubcomplex_iff _).1 d.2) hz⟩ (Subtype.ext f.src_eq)
      (Subtype.ext f.tgt_eq), rfl⟩
  refine ⟨fun k₁ k₂ h => ?_, fun a => ?_⟩
  · obtain ⟨g₁, rfl⟩ := hlift k₁
    obtain ⟨g₂, rfl⟩ := hlift k₂
    obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk (g₁.map (fullSubcomplex C P).ι).toTruncated)
    have hg := he.homotopic (y := z') (f := f)
      ((TwoCells.nonempty_compStruct_iff e _ f).2 hf.symm)
      ((TwoCells.nonempty_compStruct_iff e _ f).2 (h.symm.trans hf.symm))
    exact congrArg (SSet.Truncated.mapHomotopyCategory
      ((truncation 2).map (fullSubcomplex C P).ι)).map hg
  · obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq a
    obtain ⟨g, hg⟩ := he.exists_compStruct (y := z') f
    exact ⟨_, (TwoCells.nonempty_compStruct_iff e _ f).1 hg⟩

/-- A reflection edge between objects in `P` is invertible. -/
theorem IsReflectionEdge.isInvertibleEdge {f : Edge x y} (h : IsReflectionEdge P f) (hx : x ∈ P)
    (hy : y ∈ P) : C.IsInvertibleEdge f.edge := by
  rw [isInvertibleEdge_iff_isIso_homMk]
  obtain ⟨g, hg : _ ≫ g = _⟩ := (h x hx).surjective (𝟙 _)
  refine ⟨g, hg, (h y hy).injective ?_⟩
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

/-- Two reflection edges out of one object into `P` differ by an invertible edge. -/
theorem IsReflectionEdge.exists_comparison {f : Edge x y} {f' : Edge x y'}
    (h : IsReflectionEdge P f) (h' : IsReflectionEdge P f') (hy : y ∈ P) (hy' : y' ∈ P) :
    ∃ g : Edge y y', C.IsInvertibleEdge g.edge ∧ Nonempty (Edge.CompStruct f g f') := by
  obtain ⟨k, hk⟩ := (h y' hy').surjective (HomotopyCategory.homMk f'.toTruncated)
  obtain ⟨l, hl⟩ := (h' y hy).surjective (HomotopyCategory.homMk f.toTruncated)
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq k
  dsimp only at hk hl
  refine ⟨g, ?_, (TwoCells.nonempty_compStruct_iff _ _ _).2 hk⟩
  rw [isInvertibleEdge_iff_isIso_homMk]
  refine ⟨l, (h y hy).injective ?_, (h' y' hy').injective ?_⟩
  · rw [← Category.assoc, hk, hl, Category.comp_id]
  · rw [← Category.assoc, hl, hk, Category.comp_id]

/-- Lifting to a larger universe keeps reflection edges. -/
theorem IsReflectionEdge.edgeUp {f : Edge x y} (h : IsReflectionEdge P f) :
    IsReflectionEdge (ULift.down ⁻¹' P) (SSet.Ulift.edgeUp.{v} f) := by
  rintro ⟨z⟩ (hz : z ∈ P)
  let down : ∀ {a b : C _⦋0⦌}, Edge (X := uliftFunctor.{v}.obj C) (ULift.up a) (ULift.up b) →
      Edge a b := fun g =>
    Edge.mk g.edge.down (congrArg ULift.down g.src_eq) (congrArg ULift.down g.tgt_eq)
  have iff : ∀ {a b c : C _⦋0⦌} (p : Edge (X := uliftFunctor.{v}.obj C) (ULift.up a) (ULift.up b))
      (q : Edge (X := uliftFunctor.{v}.obj C) (ULift.up b) (ULift.up c))
      (r : Edge (X := uliftFunctor.{v}.obj C) (ULift.up a) (ULift.up c)),
      HomotopyCategory.homMk p.toTruncated ≫ HomotopyCategory.homMk q.toTruncated =
          HomotopyCategory.homMk r.toTruncated ↔
        HomotopyCategory.homMk (down p).toTruncated ≫ HomotopyCategory.homMk (down q).toTruncated =
          HomotopyCategory.homMk (down r).toTruncated := fun p q r => by
    refine (TwoCells.nonempty_compStruct_iff p q r).symm.trans
      (Iff.trans ?_ (TwoCells.nonempty_compStruct_iff (down p) (down q) (down r)))
    exact ⟨fun ⟨s⟩ => ⟨Edge.CompStruct.mk s.simplex.down (congrArg ULift.down s.d₂)
        (congrArg ULift.down s.d₀) (congrArg ULift.down s.d₁)⟩,
      fun ⟨s⟩ => ⟨Edge.CompStruct.mk (ULift.up s.simplex) (congrArg ULift.up s.d₂)
        (congrArg ULift.up s.d₀) (congrArg ULift.up s.d₁)⟩⟩
  have inj : ∀ g₁ g₂ : Edge (X := uliftFunctor.{v}.obj C) (ULift.up y) (ULift.up z),
      HomotopyCategory.homMk (SSet.Ulift.edgeUp f).toTruncated ≫
          HomotopyCategory.homMk g₁.toTruncated =
        HomotopyCategory.homMk (SSet.Ulift.edgeUp f).toTruncated ≫
          HomotopyCategory.homMk g₂.toTruncated →
      HomotopyCategory.homMk g₁.toTruncated = HomotopyCategory.homMk g₂.toTruncated := by
    intro g₁ g₂ hk
    obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq (E := uliftFunctor.{v}.obj C) (x := ULift.up x)
      (y := ULift.up z) (HomotopyCategory.homMk (SSet.Ulift.edgeUp f).toTruncated ≫
        HomotopyCategory.homMk g₁.toTruncated)
    have e := (h z hz).injective (((iff _ g₁ r).1 hr.symm).trans
      ((iff _ g₂ r).1 (hk.symm.trans hr.symm)).symm)
    have e' := (iff g₁ (Edge.id _) g₂).2 ((congrArg (_ ≫ ·)
      (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans e))
    exact ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).symm).trans e'
  refine ⟨fun k₁ k₂ hk => ?_, fun a => ?_⟩
  · obtain ⟨g₁, rfl⟩ := TwoCells.exists_homMk_eq k₁
    obtain ⟨g₂, rfl⟩ := TwoCells.exists_homMk_eq k₂
    exact inj g₁ g₂ hk
  · obtain ⟨r, rfl⟩ := TwoCells.exists_homMk_eq a
    obtain ⟨k, hk⟩ := (h z hz).surjective (HomotopyCategory.homMk (down r).toTruncated)
    obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq k
    exact ⟨HomotopyCategory.homMk (SSet.Ulift.edgeUp g).toTruncated,
      (iff _ (SSet.Ulift.edgeUp g) r).2 hk⟩

end InfinityCat
