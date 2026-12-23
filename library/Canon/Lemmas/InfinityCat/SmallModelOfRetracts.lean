import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement
import Canon.Lemmas.InfinityCat.PresentableAlgebras.SmallRetract

/-!
# Small models of full subcategories

In a locally small infinity-category a full subcategory whose objects are retracts of the objects of
a small set is equivalent to a small infinity-category: a retract is determined up to isomorphism by
its idempotent.

## Main results

* `InfinityCat.HasSmallFillers.exists_isEquivalence_of_retract`: the small model.

See more: Lurie, *Higher topos theory*, Proposition 5.4.1.2.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- A locally small infinity-category with a small set of objects up to isomorphism is equivalent to
a small one. -/
theorem HasSmallFillers.exists_isEquivalence_of_vertices (hC : HasSmallFillers.{w} C)
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ x, ∃ s ∈ S, C.VertexIso s x) :
    ∃ (A : SSet.{u}) (_ : ∀ n, Small.{w} (A.obj n)) (φ : A ⟶ C), IsEquivalence φ := by
  have : Small.{w} ((InfinityCat.fullSubcomplex C S : SSet.{u}) _⦋0⦌) := small_of_injective
    (f := fun x : (InfinityCat.fullSubcomplex C S : SSet.{u}) _⦋0⦌ =>
      (⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ : S))
    fun x y h => Subtype.ext (congrArg (fun z : S => z.1) h)
  obtain ⟨A, hA, j, r, H, hjr, H₀, H₁, -, hH⟩ := (hC.fullSubcomplex S).exists_smallRetract
  have := quasicategory_of_retract j r hjr
  have hj : IsEquivalence j := ⟨inferInstance, inferInstance, r,
    hjr ▸ areNaturallyEquivalent_refl _, AreNaturallyEquivalent.symm ⟨H, H₀, H₁, hH⟩⟩
  refine ⟨A, hA, j ≫ (InfinityCat.fullSubcomplex C S).ι,
    hj.comp (isEquivalence_fullSubcomplex_ι fun x => ?_)⟩
  obtain ⟨s, hs, ⟨e⟩⟩ := hS x
  exact ⟨s, hs, exists_isInvertibleEdge_of_iso e⟩

/-- Two retracts of an object with the same idempotent are isomorphic. -/
theorem nonempty_iso_of_idempotent_eq {D : Type*} [Category* D] {x y z : D} (r : Retract x z)
    (s : Retract y z) (h : r.r ≫ r.i = s.r ≫ s.i) : Nonempty (x ≅ y) := by
  refine ⟨⟨r.i ≫ s.r, s.i ≫ r.r, ?_, ?_⟩⟩
  · rw [Category.assoc, ← Category.assoc s.r, ← h, Category.assoc, r.retract_assoc, r.retract]
  · rw [Category.assoc, ← Category.assoc r.r, h, Category.assoc, s.retract_assoc, s.retract]

/-- **A full subcategory on retracts of a small set of objects has a small model.** -/
theorem HasSmallFillers.exists_isEquivalence_of_retract (hC : HasSmallFillers.{w} C)
    {P : Set (C _⦋0⦌)} (S : Set (C _⦋0⦌)) [Small.{w} S] (hP : ∀ x ∈ P, ∃ s ∈ S, Nonempty
      (Retract (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x)
        (Truncated.HomotopyCategory.mk s))) :
    ∃ (A : SSet.{u}) (_ : ∀ n, Small.{w} (A.obj n))
      (φ : A ⟶ (InfinityCat.fullSubcomplex C P : SSet.{u})), IsEquivalence φ := by
  let H : C _⦋0⦌ → ((truncation 2).obj C).HomotopyCategory := fun x =>
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x
  have : ∀ s : S, Small.{w} (H s.1 ⟶ H s.1) := fun s => hC.small_hom _ _
  let R : Set (Σ s : S, H s.1 ⟶ H s.1) :=
    {e | ∃ x ∈ P, ∃ r : Retract (H x) (H e.1.1), r.r ≫ r.i = e.2}
  choose v hv r hr using fun e : R => e.2
  let T : Set ((InfinityCat.fullSubcomplex C P : SSet.{u}) _⦋0⦌) :=
    Set.range fun e : R => ⟨v e, (vertex_mem_fullSubcomplex_iff _).2 (hv e)⟩
  have : Small.{w} T := small_range _
  refine (hC.fullSubcomplex P).exists_isEquivalence_of_vertices T fun x => ?_
  obtain ⟨s, hs, ⟨t⟩⟩ := hP x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)
  let e : R := ⟨⟨⟨s, hs⟩, t.r ≫ t.i⟩, x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2, t, rfl⟩
  exact ⟨_, ⟨e, rfl⟩, vertexIso_fullSubcomplex (nonempty_iso_of_idempotent_eq (r e) t (hr e))⟩

end InfinityCat
