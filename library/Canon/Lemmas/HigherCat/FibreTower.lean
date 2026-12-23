import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Towers of maps with equivalent homotopy fibres

Let `r : T ⟶ D` and `q : E ⟶ B` be two maps of Kan complexes and `i : T ⟶ E` a weak homotopy
equivalence.  If the bases `D` and `B` map by weak homotopy equivalences to a common one, compatibly
with `i`, the homotopy fibres of `r` and `q` over corresponding points are equivalent.  Such a
comparison of bases is inherited by the homotopy fibre products of `r` and of `q` with themselves.

## Main definitions and results

* `HigherCat.BaseComparison r q i`: the comparison of bases.
* `HigherCat.BaseComparison.exists_next`: the comparison of the fibre products.
* `HigherCat.BaseComparison.exists_fibre_map`: the equivalence of homotopy fibres.
-/

universe u

open CategoryTheory Simplicial Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace HigherCat

variable {T D D' E B T' E' B' : SSet.{u}}

/-- Two maps `r : T ⟶ D` and `q : E ⟶ B` have equivalent bases, compatibly with `i : T ⟶ E`, when
`D` and `B` map to a Kan complex by weak homotopy equivalences with which `r` and `i ≫ q` agree. -/
def BaseComparison (r : T ⟶ D) (q : E ⟶ B) (i : T ⟶ E) : Prop :=
  ∃ (Q : SSet.{u}) (d : D ⟶ Q) (b : B ⟶ Q), SSet.KanComplex Q ∧ IsWeakEquivalence d ∧
    IsWeakEquivalence b ∧ r ≫ d = i ≫ q ≫ b

variable {r : T ⟶ D} {q : E ⟶ B} {i : T ⟶ E}

/-- The first base may be replaced by a weakly equivalent one. -/
theorem BaseComparison.of_comp (c : BaseComparison r q i) {r' : T ⟶ D'} {e : D' ⟶ D}
    (he : IsWeakEquivalence e) (hr : r' ≫ e = r) : BaseComparison r' q i := by
  obtain ⟨Q, d, b, hQ, hd, hb, w⟩ := c
  exact ⟨Q, e ≫ d, b, hQ, he.comp hd, hb, by rw [← Category.assoc, hr, w]⟩

variable [SSet.KanComplex T] [SSet.KanComplex D] [SSet.KanComplex E] [SSet.KanComplex B]

/-- A comparison of the bases of `r` and `q` gives one of their homotopy fibre products with
themselves, the second of which may be replaced by the fibre product when `q` is a fibration. -/
theorem BaseComparison.exists_next (c : BaseComparison r q i) (hi : IsWeakEquivalence i)
    [Fibration q] {s t : T' ⟶ T} (hst : s ≫ r = t ≫ r) {s' t' : B' ⟶ E}
    (sq : IsPullback s' t' q q) {q' : E' ⟶ B'} {i' : T' ⟶ E'} (hs : s ≫ i = i' ≫ q' ≫ s')
    (ht : t ≫ i = i' ≫ q' ≫ t') : BaseComparison (hoPullback.lift hst) q' i' := by
  obtain ⟨Q, d, b, _, hd, hb, w⟩ := c
  let b' := hoPullback.map (f := q) (g := q) (f' := q ≫ b) (g' := q ≫ b) (𝟙 E) (𝟙 E) b
    (Category.id_comp _).symm (Category.id_comp _).symm
  have hw : r ≫ d = i ≫ (q ≫ b) := w
  have hb' : IsWeakEquivalence b' := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) hb _ _
  refine ⟨hoPullback (q ≫ b) (q ≫ b), hoPullback.map i i d hw hw, hoPullback.lift sq.w ≫ b',
    kanComplex_hoPullback _ _, isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hi hi hd _ _,
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).comp hb', ?_⟩
  rw [hoPullback.lift_map, hoPullback.lift_map, hoPullback.comp_lift, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ ?_
  · simpa using hs
  · simpa using ht

/-- Maps with equivalent bases have equivalent homotopy fibres over corresponding points, over the
sources up to homotopy. -/
theorem BaseComparison.exists_fibre_map (c : BaseComparison r q i) (hi : IsWeakEquivalence i)
    (x : Δ[0] ⟶ T) :
    ∃ e : hoPullback q (x ≫ i ≫ q) ⟶ hoPullback r (x ≫ r), IsWeakEquivalence e ∧
      HomotopyClass.mk (e ≫ hoPullback.fst _ _ ≫ i) = HomotopyClass.mk (hoPullback.fst _ _) := by
  obtain ⟨Q, d, b, _, hd, hb, w⟩ := c
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hw : r ≫ d = i ≫ (q ≫ b) := w
  let f := hoPullback.map (f := r) (g := x ≫ r) (f' := q ≫ b) (g' := x ≫ i ≫ q ≫ b) i (𝟙 _) d hw
    (by rw [Category.id_comp, Category.assoc, w])
  let g := hoPullback.map (f := q) (g := x ≫ i ≫ q) (f' := q ≫ b) (g' := x ≫ i ≫ q ≫ b)
    (𝟙 _) (𝟙 _) b (Category.id_comp _).symm (by simp)
  have hf : IsWeakEquivalence f := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hi
    (isWeakEquivalence_id _) hd _ _
  have hg : IsWeakEquivalence g := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) hb _ _
  have := kanComplex_hoPullback r (x ≫ r)
  have := kanComplex_hoPullback (q ≫ b) (x ≫ i ≫ q ≫ b)
  obtain ⟨j, h₁, h₂⟩ := hf.exists_homotopyInverse
  have hj : IsWeakEquivalence j := isWeakEquivalence_of_homotopyInverse j f h₂ h₁
  refine ⟨g ≫ j, hg.comp hj, ?_⟩
  have e : (g ≫ j) ≫ hoPullback.fst r (x ≫ r) ≫ i = g ≫ (j ≫ f) ≫ hoPullback.fst _ _ := by
    simp only [Category.assoc]
    rw [hoPullback.map_fst]
  rw [e]
  refine (HomotopyClass.mk_comp_congr_right g (HomotopyClass.mk_comp_congr_left h₂ _)).trans ?_
  rw [Category.id_comp, hoPullback.map_fst, Category.comp_id]

end HigherCat
