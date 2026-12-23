import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.MarkedDescent.Union

/-!
# Descent to a union of sets of vertices through finitely many of them

If coCartesian sections descend to the full simplicial subsets on the unions of the members of a
family of sets of vertices over all finite sets of indices containing a given one, they descend
to the full simplicial subset on the union of the whole family.

## Main results

* `InfinityCat.MarkedPair.descends_fullSubcomplex_iUnion`.
-/

universe u w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.MarkedPair

variable {X S K : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- **Descent to a union of sets of vertices from descent to the finite partial unions.** -/
theorem descends_fullSubcomplex_iUnion (hq : IsCoCartesianFibration q) (v : K ⟶ S) {ι : Type w}
    (V : ι → Set (K _⦋0⦌)) (F₀ : Finset ι)
    (h : ∀ F, F₀ ⊆ F → Descends q v (InfinityCat.fullSubcomplex K (⋃ i ∈ F, V i)).ι) :
    Descends q v (InfinityCat.fullSubcomplex K (⋃ i, V i)).ι := by
  classical
  let Q : Finset ι → K.Subcomplex := fun F =>
    InfinityCat.fullSubcomplex K (⋃ i ∈ F ∪ F₀, V i)
  have hmono : Monotone Q := fun F G hFG Δ x hx e => by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hx e)
    exact Set.mem_iUnion₂.2 ⟨i, Finset.union_subset_union hFG le_rfl hi, hx⟩
  have hrange : ∀ (W : K.Subcomplex), Subcomplex.range W.ι = W := fun W => Subfunctor.range_ι _
  have hd : ∀ F, Descends q v (Q F).ι := fun F => h _ Finset.subset_union_right
  have hP : ∀ F, Extends q v (Q ∅) (Q F) := fun F => by
    have hle : Q ∅ ≤ Q F := hmono (Finset.empty_subset F)
    have h' : Descends q ((Q F).ι ≫ v) (Subcomplex.homOfLE hle) :=
      (hd F).of_comp_left (hd ∅)
    have hmono' : Mono (Subcomplex.homOfLE hle) := mono_of_mono_fac (Subcomplex.homOfLE_ι hle)
    refine Extends.image (Q F).ι (Q' := ⊤) ?_ ?_ ?_ ?_ ((descends_iff_extends hq).1 h')
    · rw [Subcomplex.image_top, hrange]
      exact (sup_eq_right.2 hle).symm
    · rintro Δ y ⟨-, hy⟩
      exact ⟨⟨y.1, hy⟩, rfl⟩
    · rintro Δ _ ⟨y, rfl⟩
      exact y.2
    · exact fun Δ x y _ _ hxy _ => Subtype.ext hxy
  have hsup : InfinityCat.fullSubcomplex K (⋃ i, V i) = ⨆ F, Q F := by
    refine le_antisymm (fun Δ x hx => ?_) (iSup_le fun F Δ x hx e => ?_)
    · choose i hi using fun e : ⦋0⦌ ⟶ Δ.unop => Set.mem_iUnion.1 (hx e)
      have : Finite (⦋0⦌ ⟶ Δ.unop) := inferInstance
      rw [Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨(Set.finite_range i).toFinset, fun e => Set.mem_iUnion₂.2
        ⟨i e, Finset.mem_union_left _ ((Set.finite_range i).mem_toFinset.2 ⟨e, rfl⟩), hi e⟩⟩
    · obtain ⟨i, -, hx⟩ := Set.mem_iUnion₂.1 (hx e)
      exact Set.mem_iUnion.2 ⟨i, hx⟩
  have h₁ : Extends q v (Q ∅) (⨆ F, Q F) := Extends.iSup_finset hq Q hmono hP
  have h₂ := (descends_iff_extends hq).1 (hd ∅)
  rw [hrange] at h₂
  rw [descends_iff_extends hq, hrange, hsup]
  exact Extends.cancel hq h₁ h₂ le_top

end InfinityCat.MarkedPair
