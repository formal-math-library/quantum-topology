/-
Changing what a drawn diagram has inside a disc.
-/
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Mathlib.Analysis.Convex.Extreme

/-!
# Inserting a tangle into an exterior

Let two diagrams agree outside a strictly convex disc.  If a third diagram is like the first
inside the disc, then there is a diagram like the second inside it and like the third outside:
the tangle of the second fits wherever that of the first does, provided that it touches the rim
only where it leaves the disc.

* `FoamCat.AgreeOutside.symm`, `FoamCat.AgreeOutside.trans`: agreeing outside a disc.
* `FoamCat.TouchesRimAtEnds`: the segments in the disc reach the rim only where they leave it.
* `FoamCat.exists_insertion`: the tangle of the second diagram fits into the outside of the third.
-/

namespace FoamCat

open GlFoam

variable {D D' D'' E : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- Agreeing outside a disc is symmetric. -/
theorem AgreeOutside.symm (h : AgreeOutside D D' U m) : AgreeOutside D' D U m := by
  obtain ⟨hU, hc, hne, hu, hu', hf, hf', hseg, hx⟩ := h
  refine ⟨hU, hc, hne, hu', hu, hf', hf, hseg.symm, fun c c' he hlt => ?_⟩
  obtain ⟨a, b, x, y⟩ := hx c' c he.symm (he ▸ hlt)
  exact ⟨a.symm, b.symm, x.symm, y.symm⟩

/-- Agreeing outside a disc is transitive. -/
theorem AgreeOutside.trans (h : AgreeOutside D D' U m) (h' : AgreeOutside D' D'' U m) :
    AgreeOutside D D'' U m := by
  obtain ⟨hU, hc, hne, hu, -, hf, hf', hseg, hx⟩ := h
  obtain ⟨-, -, -, -, hu'', -, hf'', hseg', hx'⟩ := h'
  refine ⟨hU, hc, hne, hu, hu'', hf, hf'', hseg.trans hseg', fun c c'' he hlt => ?_⟩
  obtain ⟨a, b, x, y⟩ := hx c ⟨c, hlt.trans_le hf'.1⟩ rfl hlt
  obtain ⟨a', b', x', y'⟩ := hx' ⟨c, hlt.trans_le hf'.1⟩ c'' he hlt
  exact ⟨a.trans a', b.trans b', x.trans x', y.trans y'⟩

/-- A segment outside of one of two diagrams that agree outside is in the other. -/
theorem AgreeOutside.exists_not_inDisc (h : AgreeOutside D D' U m) {e : Fin D.numEdges}
    (he : ¬InDisc D U e) :
    ∃ e', ¬InDisc D' U e' ∧ D.tail e = D'.tail e' ∧ D.head e = D'.head e' := by
  have hmem : (D.tail e, D.head e) ∈
      {x | ∃ e, ¬InDisc D U e ∧ x = (D.tail e, D.head e)} := ⟨e, he, rfl⟩
  rw [h.2.2.2.2.2.2.2.1] at hmem
  obtain ⟨e', hn, he'⟩ := hmem
  exact ⟨e', hn, Prod.mk.inj he'⟩

/-- The segments of the diagram in the set end in its interior or where a segment outside goes
on. -/
def TouchesRimAtEnds (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ e, InDisc D U e →
    (D.tail e ∈ interior U ∨ ∃ e', ¬InDisc D U e' ∧ D.head e' = D.tail e) ∧
    (D.head e ∈ interior U ∨ ∃ e', ¬InDisc D U e' ∧ D.tail e' = D.head e)

/-- The hull of some points of a strictly convex set reaches the rim only at those points. -/
theorem mem_of_mem_convexHull_of_notMem_interior (hU : StrictConvex ℝ U) {S : Set (ℝ × ℝ)}
    (hS : S ⊆ U) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) (hx' : x ∉ interior U) : x ∈ S := by
  have hsub := convexHull_min hS hU.convex
  refine extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨hx, hsub hx, fun a ha b hb hab => ?_⟩)
  by_contra hne
  refine hx' (hU.openSegment_subset ha hb (fun h => hne ?_) hab)
  rw [← h, openSegment_same] at hab
  exact hab.symm

/-- A segment outside meets the disc at its rim. -/
theorem notMem_interior_of_not_inDisc (hE : FitsDisc E U m') {e : Fin E.numEdges}
    (he : ¬InDisc E U e) {x : ℝ × ℝ} (hx : x ∈ segment ℝ (E.tail e) (E.head e)) :
    x ∉ interior U := fun h =>
  Set.eq_empty_iff_forall_notMem.1 ((hE.2.1 e).resolve_left he) x ⟨hx, h⟩

/-- The ends of a segment lie on it. -/
theorem segment_pair_subset {a b x : ℝ × ℝ} (hx : x ∈ ({a, b} : Set (ℝ × ℝ))) :
    x ∈ segment ℝ a b := by
  rcases hx with rfl | rfl
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

section Seam

variable (h : AgreeOutside D D' U m) (hin : SameInside D E U m m') (hrim : TouchesRimAtEnds D' U)
include h hin

include hrim in
/-- A start on the rim of the new tangle is a start of the old one. -/
theorem exists_tail_of_rim {f : Fin D'.numEdges} (hf : InDisc D' U f)
    (hx : D'.tail f ∉ interior U) : ∃ g, InDisc E U g ∧ E.tail g = D'.tail f := by
  obtain ⟨e', he', hee⟩ := ((hrim f hf).1).resolve_left hx
  obtain ⟨e, -, -, he⟩ := h.symm.exists_not_inDisc he'
  obtain ⟨g, hg⟩ := (D.existsUnique_next e).exists
  have hgin : InDisc D U g := by
    by_contra hout
    obtain ⟨g', hg', ht, -⟩ := h.exists_not_inDisc hout
    exact hg' (D'.tail_injective (show D'.tail g' = D'.tail f by rw [← ht, hg, ← he, hee]) ▸ hf)
  obtain ⟨g', hg', ht, -⟩ := exists_inDisc_of_sameInside hin hgin
  exact ⟨g', hg', by rw [← ht, hg, ← he, hee]⟩

include hrim in
/-- An end on the rim of the new tangle is an end of the old one. -/
theorem exists_head_of_rim {f : Fin D'.numEdges} (hf : InDisc D' U f)
    (hx : D'.head f ∉ interior U) : ∃ g, InDisc E U g ∧ E.head g = D'.head f := by
  obtain ⟨e', he', hee⟩ := ((hrim f hf).2).resolve_left hx
  obtain ⟨e, -, he, -⟩ := h.symm.exists_not_inDisc he'
  obtain ⟨g, hg⟩ := (D.existsUnique_prev e).exists
  have hgin : InDisc D U g := by
    by_contra hout
    obtain ⟨g', hg', -, ht⟩ := h.exists_not_inDisc hout
    exact hg' (D'.head_injective (show D'.head g' = D'.head f by rw [← ht, hg, ← he, hee]) ▸ hf)
  obtain ⟨g', hg', -, ht⟩ := exists_inDisc_of_sameInside hin hgin
  exact ⟨g', hg', by rw [← ht, hg, ← he, hee]⟩

include hrim in
/-- The points on the rim of the new tangle are ends of segments of the old one. -/
theorem exists_end_of_rim {f : Fin D'.numEdges} (hf : InDisc D' U f) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D'.tail f) (D'.head f)) (hx' : x ∉ interior U) :
    x ∈ ({D'.tail f, D'.head f} : Set (ℝ × ℝ)) ∧
      ∃ g, InDisc E U g ∧ x ∈ ({E.tail g, E.head g} : Set (ℝ × ℝ)) := by
  rw [← convexHull_pair] at hx
  have hmem := mem_of_mem_convexHull_of_notMem_interior h.1
    (Set.insert_subset hf.1 (Set.singleton_subset_iff.2 hf.2)) hx hx'
  refine ⟨hmem, ?_⟩
  rcases hmem with rfl | hxe
  · obtain ⟨g, hg, hge⟩ := exists_tail_of_rim h hin hrim hf hx'
    exact ⟨g, hg, .inl hge.symm⟩
  · rw [Set.mem_singleton_iff] at hxe
    subst hxe
    obtain ⟨g, hg, hge⟩ := exists_head_of_rim h hin hrim hf hx'
    exact ⟨g, hg, .inr hge.symm⟩

/-- Where the old tangle starts, the new one does. -/
theorem exists_new_tail {e : Fin E.numEdges} (he : ¬InDisc E U e) {g : Fin E.numEdges}
    (hg : InDisc E U g) (hge : E.tail g = E.head e) :
    ∃ f, InDisc D' U f ∧ D'.tail f = E.head e := by
  obtain ⟨g₀, hg₀, ht, -⟩ := exists_inDisc_of_sameInside (sameInside_symm hin) hg
  obtain ⟨k, hk⟩ := (D.existsUnique_prev g₀).exists
  have hkout : ¬InDisc D U k := fun hkin => by
    obtain ⟨k', hk', -, hh⟩ := exists_inDisc_of_sameInside hin hkin
    exact he (E.head_injective (show E.head k' = E.head e by rw [← hh, hk, ← ht, hge]) ▸ hk')
  obtain ⟨k', -, -, hkk⟩ := h.exists_not_inDisc hkout
  obtain ⟨f, hf⟩ := (D'.existsUnique_next k').exists
  refine ⟨f, by_contra fun hout => ?_, by rw [hf, ← hkk, hk, ← ht, hge]⟩
  obtain ⟨f', hf', hft, -⟩ := h.symm.exists_not_inDisc hout
  exact hf' (D.tail_injective (show D.tail f' = D.tail g₀ by rw [← hft, hf, ← hkk, hk]) ▸ hg₀)

/-- Where the old tangle ends, the new one does. -/
theorem exists_new_head {e : Fin E.numEdges} (he : ¬InDisc E U e) {g : Fin E.numEdges}
    (hg : InDisc E U g) (hge : E.head g = E.tail e) :
    ∃ f, InDisc D' U f ∧ D'.head f = E.tail e := by
  obtain ⟨g₀, hg₀, -, ht⟩ := exists_inDisc_of_sameInside (sameInside_symm hin) hg
  obtain ⟨k, hk⟩ := (D.existsUnique_next g₀).exists
  have hkout : ¬InDisc D U k := fun hkin => by
    obtain ⟨k', hk', hh, -⟩ := exists_inDisc_of_sameInside hin hkin
    exact he (E.tail_injective (show E.tail k' = E.tail e by rw [← hh, hk, ← ht, hge]) ▸ hk')
  obtain ⟨k', -, hkk, -⟩ := h.exists_not_inDisc hkout
  obtain ⟨f, hf⟩ := (D'.existsUnique_prev k').exists
  refine ⟨f, by_contra fun hout => ?_, by rw [hf, ← hkk, hk, ← ht, hge]⟩
  obtain ⟨f', hf', -, hft⟩ := h.symm.exists_not_inDisc hout
  exact hf' (D.head_injective (show D.head f' = D.head g₀ by rw [← hft, hf, ← hkk, hk]) ▸ hg₀)

include hrim in
/-- Outside of the third diagram and inside of the second, every segment has one successor. -/
theorem existsUnique_next_insertion (hE : FitsDisc E U m')
    (x : {e // ¬InDisc E U e} ⊕ {f // InDisc D' U f}) :
    ∃! y : {e // ¬InDisc E U e} ⊕ {f // InDisc D' U f},
      Sum.elim (fun e => E.tail e.1) (fun f => D'.tail f.1) y =
        Sum.elim (fun e => E.head e.1) (fun f => D'.head f.1) x := by
  rcases x with ⟨e, he⟩ | ⟨f, hf⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · obtain ⟨g, hg, hguniq⟩ := E.existsUnique_next e
    by_cases hgin : InDisc E U g
    · obtain ⟨f, hf, hfe⟩ := exists_new_tail h hin he hgin hg
      refine ⟨.inr ⟨f, hf⟩, hfe, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f', hf'⟩) hy
      · exact absurd (hguniq e' hy ▸ hgin) he'
      · exact congrArg Sum.inr (Subtype.ext (D'.tail_injective (hy.trans hfe.symm)))
    · refine ⟨.inl ⟨g, hgin⟩, hg, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f', hf'⟩) hy
      · exact congrArg Sum.inl (Subtype.ext (hguniq e' hy))
      · obtain ⟨g', hg', hg'e⟩ := exists_tail_of_rim h hin hrim hf' (by
          rw [show D'.tail f' = E.head e from hy]
          exact notMem_interior_of_not_inDisc hE he (right_mem_segment ℝ _ _))
        exact absurd (hguniq g' (hg'e.trans hy) ▸ hg') hgin
  · obtain ⟨f', hff, hfuniq⟩ := D'.existsUnique_next f
    by_cases hf' : InDisc D' U f'
    · refine ⟨.inr ⟨f', hf'⟩, hff, ?_⟩
      rintro (⟨e, he⟩ | ⟨f'', hf''⟩) hy
      · obtain ⟨g, hg, hge⟩ := exists_tail_of_rim h hin hrim hf' (by
          rw [hff, ← show E.tail e = D'.head f from hy]
          exact notMem_interior_of_not_inDisc hE he (left_mem_segment ℝ _ _))
        exact absurd ((show g = e from E.tail_injective (hge.trans (hff.trans hy.symm))) ▸ hg) he
      · exact congrArg Sum.inr (Subtype.ext (hfuniq f'' hy))
    · obtain ⟨g, hg, hge⟩ := exists_head_of_rim h hin hrim hf (by
        rw [← hff]
        exact notMem_interior_of_not_inDisc h.2.2.2.2.2.2.1 hf' (left_mem_segment ℝ _ _))
      obtain ⟨e, he⟩ := (E.existsUnique_next g).exists
      have heout : ¬InDisc E U e := fun hein => by
        obtain ⟨e₀, he₀, het, -⟩ := exists_inDisc_of_sameInside (sameInside_symm hin) hein
        obtain ⟨k, hk, hkt, -⟩ := h.symm.exists_not_inDisc hf'
        exact hk (D.tail_injective
          (show D.tail k = D.tail e₀ by rw [← hkt, hff, ← hge, ← he, het]) ▸ he₀)
      refine ⟨.inl ⟨e, heout⟩, he.trans hge, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f'', hf''⟩) hy
      · exact congrArg Sum.inl (Subtype.ext (E.tail_injective (hy.trans (he.trans hge).symm)))
      · exact absurd (hfuniq f'' hy ▸ hf'') hf'

include hrim in
/-- Outside of the third diagram and inside of the second, every segment has one predecessor. -/
theorem existsUnique_prev_insertion (hE : FitsDisc E U m')
    (x : {e // ¬InDisc E U e} ⊕ {f // InDisc D' U f}) :
    ∃! y : {e // ¬InDisc E U e} ⊕ {f // InDisc D' U f},
      Sum.elim (fun e => E.head e.1) (fun f => D'.head f.1) y =
        Sum.elim (fun e => E.tail e.1) (fun f => D'.tail f.1) x := by
  rcases x with ⟨e, he⟩ | ⟨f, hf⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · obtain ⟨g, hg, hguniq⟩ := E.existsUnique_prev e
    by_cases hgin : InDisc E U g
    · obtain ⟨f, hf, hfe⟩ := exists_new_head h hin he hgin hg
      refine ⟨.inr ⟨f, hf⟩, hfe, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f', hf'⟩) hy
      · exact absurd (hguniq e' hy ▸ hgin) he'
      · exact congrArg Sum.inr (Subtype.ext (D'.head_injective (hy.trans hfe.symm)))
    · refine ⟨.inl ⟨g, hgin⟩, hg, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f', hf'⟩) hy
      · exact congrArg Sum.inl (Subtype.ext (hguniq e' hy))
      · obtain ⟨g', hg', hg'e⟩ := exists_head_of_rim h hin hrim hf' (by
          rw [show D'.head f' = E.tail e from hy]
          exact notMem_interior_of_not_inDisc hE he (left_mem_segment ℝ _ _))
        exact absurd (hguniq g' (hg'e.trans hy) ▸ hg') hgin
  · obtain ⟨f', hff, hfuniq⟩ := D'.existsUnique_prev f
    by_cases hf' : InDisc D' U f'
    · refine ⟨.inr ⟨f', hf'⟩, hff, ?_⟩
      rintro (⟨e, he⟩ | ⟨f'', hf''⟩) hy
      · obtain ⟨g, hg, hge⟩ := exists_head_of_rim h hin hrim hf' (by
          rw [hff, ← show E.head e = D'.tail f from hy]
          exact notMem_interior_of_not_inDisc hE he (right_mem_segment ℝ _ _))
        exact absurd ((show g = e from E.head_injective (hge.trans (hff.trans hy.symm))) ▸ hg) he
      · exact congrArg Sum.inr (Subtype.ext (hfuniq f'' hy))
    · obtain ⟨g, hg, hge⟩ := exists_tail_of_rim h hin hrim hf (by
        rw [← hff]
        exact notMem_interior_of_not_inDisc h.2.2.2.2.2.2.1 hf' (right_mem_segment ℝ _ _))
      obtain ⟨e, he⟩ := (E.existsUnique_prev g).exists
      have heout : ¬InDisc E U e := fun hein => by
        obtain ⟨e₀, he₀, -, het⟩ := exists_inDisc_of_sameInside (sameInside_symm hin) hein
        obtain ⟨k, hk, -, hkt⟩ := h.symm.exists_not_inDisc hf'
        exact hk (D.head_injective
          (show D.head k = D.head e₀ by rw [← hkt, hff, ← hge, ← he, het]) ▸ he₀)
      refine ⟨.inl ⟨e, heout⟩, he.trans hge, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f'', hf''⟩) hy
      · exact congrArg Sum.inl (Subtype.ext (E.head_injective (hy.trans (he.trans hge).symm)))
      · exact absurd (hfuniq f'' hy ▸ hf'') hf'

omit hin in
/-- A crossing has no segment outside and one inside. -/
theorem not_crossing_pair (hint : (interior U).Nonempty) (hE : FitsDisc E U m')
    {e g : Fin E.numEdges} (he : ¬InDisc E U e) (hg : InDisc E U g) (c : Fin E.numCrossings) :
    ¬(E.overEdge c = e ∧ E.underEdge c = g) ∧ ¬(E.overEdge c = g ∧ E.underEdge c = e) := by
  by_cases hc : (c : ℕ) < m'
  · obtain ⟨ho, hu⟩ := not_inDisc_of_outer h.1.convex hint hE hc
    exact ⟨fun q => hu (q.2 ▸ hg), fun q => ho (q.1 ▸ hg)⟩
  · obtain ⟨ho, hu⟩ := hE.2.2.2 c (not_lt.1 hc)
    exact ⟨fun q => he (q.1 ▸ ho), fun q => he (q.2 ▸ hu)⟩

/-- **A tangle fits wherever the one it agrees with does.** -/
theorem exists_insertion (hrim : TouchesRimAtEnds D' U) (hEu : E.IsUncoloured)
    (hE : FitsDisc E U m') :
    ∃ E', AgreeOutside E E' U m' ∧ SameInside D' E' U m m' := by
  classical
  obtain ⟨hU, hcpt, hint, -, hD'u, -, hD', -, -⟩ := id h
  set k := D'.numCrossings - m with hk
  have hk' : m + k = D'.numCrossings := by have := hD'.1; omega
  let X := {e // ¬InDisc E U e} ⊕ {f // InDisc D' U f}
  let ε : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let tl : X → ℝ × ℝ := Sum.elim (fun e => E.tail e.1) (fun f => D'.tail f.1)
  let hd : X → ℝ × ℝ := Sum.elim (fun e => E.head e.1) (fun f => D'.head f.1)
  let ca : Fin m' → Fin E.numCrossings := fun a => ⟨a, a.isLt.trans_le hE.1⟩
  let cb : Fin k → Fin D'.numCrossings := fun b => ⟨m + b, by have := b.isLt; omega⟩
  have hca : ∀ a, ¬InDisc E U (E.overEdge (ca a)) ∧ ¬InDisc E U (E.underEdge (ca a)) :=
    fun a => not_inDisc_of_outer hU.convex hint hE a.isLt
  have hcb : ∀ b, InDisc D' U (D'.overEdge (cb b)) ∧ InDisc D' U (D'.underEdge (cb b)) :=
    fun b => hD'.2.2.2 (cb b) (Nat.le_add_right _ _)
  let ov : Fin (m' + k) → X := Fin.addCases (fun a => .inl ⟨_, (hca a).1⟩)
    (fun b => .inr ⟨_, (hcb b).1⟩)
  let un : Fin (m' + k) → X := Fin.addCases (fun a => .inl ⟨_, (hca a).2⟩)
    (fun b => .inr ⟨_, (hcb b).2⟩)
  have hrimEnd : ∀ {f}, InDisc D' U f → ∀ {x}, x ∈ segment ℝ (D'.tail f) (D'.head f) →
      x ∉ interior U → x ∈ ({D'.tail f, D'.head f} : Set (ℝ × ℝ)) ∧
        ∃ g, InDisc E U g ∧ x ∈ ({E.tail g, E.head g} : Set (ℝ × ℝ)) :=
    fun {f} hf {x} => exists_end_of_rim h hin hrim hf
  have hout : ∀ {e}, ¬InDisc E U e → ∀ {x}, x ∈ segment ℝ (E.tail e) (E.head e) →
      x ∉ interior U := fun {e} he {x} => notMem_interior_of_not_inDisc hE he
  have hsub : ∀ b, ({D'.tail (D'.overEdge (cb b)), D'.head (D'.overEdge (cb b)),
      D'.tail (D'.underEdge (cb b)), D'.head (D'.underEdge (cb b))} : Set (ℝ × ℝ)) ⊆ U := by
    intro b
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hcb b
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have hcorner : ∀ b x, x ∈ convexHull ℝ (corners D' (cb b)) → x ∉ interior U →
      x ∈ corners D' (cb b) ∧ ∃ g, InDisc E U g ∧ x ∈ ({E.tail g, E.head g} : Set (ℝ × ℝ)) := by
    intro b x hx hx'
    have hmem := mem_of_mem_convexHull_of_notMem_interior hU (hsub b) hx hx'
    refine ⟨hmem, ?_⟩
    rcases hmem with hx | hx | hx | hx
    exacts [(hrimEnd (hcb b).1 (hx ▸ left_mem_segment ℝ _ _) hx').2,
      (hrimEnd (hcb b).1 (hx ▸ right_mem_segment ℝ _ _) hx').2,
      (hrimEnd (hcb b).2 (hx ▸ left_mem_segment ℝ _ _) hx').2,
      (hrimEnd (hcb b).2 (hx ▸ right_mem_segment ℝ _ _) hx').2]
  have hquadOut : ∀ a x, x ∈ convexHull ℝ (corners E (ca a)) → x ∉ interior U := fun a x hx hi =>
    Set.eq_empty_iff_forall_notMem.1 (hE.2.2.1 (ca a) a.isLt) x ⟨hx, hi⟩
  let E' : DrawnDiagram :=
    { numEdges := Fintype.card X
      tail := fun i => tl (ε.symm i)
      head := fun i => hd (ε.symm i)
      colour := fun _ => 1
      colour_pos := fun _ => one_pos
      tail_ne_head := by
        intro i
        generalize ε.symm i = y
        rcases y with ⟨e, -⟩ | ⟨f, -⟩
        exacts [E.tail_ne_head e, D'.tail_ne_head f]
      existsUnique_next := by
        intro i
        obtain ⟨y, hy, hu⟩ := existsUnique_next_insertion h hin hrim hE (ε.symm i)
        exact ⟨ε y, by simpa [tl, hd] using hy,
          fun j hj => by rw [← hu (ε.symm j) hj, Equiv.apply_symm_apply]⟩
      existsUnique_prev := by
        intro i
        obtain ⟨y, hy, hu⟩ := existsUnique_prev_insertion h hin hrim hE (ε.symm i)
        exact ⟨ε y, by simpa [tl, hd] using hy,
          fun j hj => by rw [← hu (ε.symm j) hj, Equiv.apply_symm_apply]⟩
      colour_next := fun _ _ _ => rfl
      numCrossings := m' + k
      overEdge := fun c => ε (ov c)
      underEdge := fun c => ε (un c)
      crossing_injective := by
        intro s t hst
        rcases s with c | c <;> rcases t with d | d <;>
          induction c using Fin.addCases <;> induction d using Fin.addCases <;>
          simp only [ov, un, Sum.elim_inl, Sum.elim_inr, EmbeddingLike.apply_eq_iff_eq,
            Fin.addCases_left, Fin.addCases_right, reduceCtorEq] at hst
        all_goals first
          | exact absurd hst Sum.inl_ne_inr
          | exact absurd hst Sum.inr_ne_inl
          | replace hst := congrArg Subtype.val (Sum.inl_injective hst)
          | replace hst := congrArg Subtype.val (Sum.inr_injective hst)
        all_goals first
          | (have := @E.crossing_injective (.inl _) (.inl _) hst; simp [ca, Fin.ext_iff] at this ⊢
             omega)
          | (have := @E.crossing_injective (.inl _) (.inr _) hst; simp at this)
          | (have := @E.crossing_injective (.inr _) (.inl _) hst; simp at this)
          | (have := @E.crossing_injective (.inr _) (.inr _) hst; simp [ca, Fin.ext_iff] at this ⊢
             omega)
          | (have := @D'.crossing_injective (.inl _) (.inl _) hst; simp [cb, Fin.ext_iff] at this ⊢
             omega)
          | (have := @D'.crossing_injective (.inl _) (.inr _) hst; simp at this)
          | (have := @D'.crossing_injective (.inr _) (.inl _) hst; simp at this)
          | (have := @D'.crossing_injective (.inr _) (.inr _) hst; simp [cb, Fin.ext_iff] at this ⊢
             omega)
      crosses := by
        intro c
        induction c using Fin.addCases with
        | left a => simpa [ov, un, tl, hd] using E.crosses (ca a)
        | right b => simpa [ov, un, tl, hd] using D'.crosses (cb b)
      meet := by
        intro i j hij hc
        obtain ⟨y, rfl⟩ := ε.surjective i
        obtain ⟨z, rfl⟩ := ε.surjective j
        simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hc ⊢
        rcases y with ⟨e, he⟩ | ⟨f, hf⟩ <;> rcases z with ⟨e', he'⟩ | ⟨f', hf'⟩ <;>
          simp only [tl, hd, Sum.elim_inl, Sum.elim_inr]
        · refine E.meet e e' (fun q => hij (by subst q; rfl)) fun c => ?_
          by_cases hlt : (c : ℕ) < m'
          · have h₁ := hc (Fin.castAdd k ⟨c, hlt⟩)
            simp only [ov, un, Fin.addCases_left] at h₁
            exact ⟨fun q => h₁.1 ⟨congrArg Sum.inl (Subtype.ext q.1),
                congrArg Sum.inl (Subtype.ext q.2)⟩,
              fun q => h₁.2 ⟨congrArg Sum.inl (Subtype.ext q.1),
                congrArg Sum.inl (Subtype.ext q.2)⟩⟩
          · obtain ⟨ho, hu⟩ := hE.2.2.2 c (not_lt.1 hlt)
            exact ⟨fun q => he (q.1 ▸ ho), fun q => he' (q.1 ▸ ho)⟩
        · rintro x ⟨hx, hx'⟩
          obtain ⟨hend, g, hg, hxg⟩ := hrimEnd hf' hx' (hout he hx)
          refine ⟨?_, hend⟩
          exact (E.meet e g (fun q => he (q ▸ hg))
            (not_crossing_pair h hint hE he hg) ⟨hx, segment_pair_subset hxg⟩).1
        · rintro x ⟨hx', hx⟩
          obtain ⟨hend, g, hg, hxg⟩ := hrimEnd hf hx' (hout he' hx)
          refine ⟨hend, ?_⟩
          exact (E.meet e' g (fun q => he' (q ▸ hg))
            (not_crossing_pair h hint hE he' hg) ⟨hx, segment_pair_subset hxg⟩).1
        · refine D'.meet f f' (fun q => hij (by subst q; rfl)) fun c => ?_
          by_cases hlt : (c : ℕ) < m
          · obtain ⟨ho, hu⟩ := not_inDisc_of_outer hU.convex hint hD' hlt
            exact ⟨fun q => ho (q.1 ▸ hf), fun q => ho (q.1 ▸ hf')⟩
          · obtain ⟨b, hb⟩ : ∃ b : Fin k, cb b = c :=
              ⟨⟨c - m, by have := c.isLt; omega⟩, Fin.ext (by simp [cb]; omega)⟩
            have h₁ := hc (Fin.natAdd m' b)
            simp only [ov, un, Fin.addCases_right] at h₁
            exact ⟨fun q => h₁.1 ⟨congrArg Sum.inr (Subtype.ext (hb ▸ q.1)),
                congrArg Sum.inr (Subtype.ext (hb ▸ q.2))⟩,
              fun q => h₁.2 ⟨congrArg Sum.inr (Subtype.ext (hb ▸ q.1)),
                congrArg Sum.inr (Subtype.ext (hb ▸ q.2))⟩⟩
      quad_edge := by
        intro c i ho hu
        obtain ⟨z, rfl⟩ := ε.surjective i
        simp only [Equiv.symm_apply_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq] at ho hu ⊢
        induction c using Fin.addCases with
        | left a =>
          rcases z with ⟨e, he⟩ | ⟨f, hf⟩ <;>
            simp only [ov, un, tl, hd, Fin.addCases_left, Sum.elim_inl, Sum.elim_inr] at ho hu ⊢
          · exact E.quad_edge (ca a) e (fun q => ho (by subst q; rfl))
              (fun q => hu (by subst q; rfl))
          · rintro x ⟨hx, hx'⟩
            obtain ⟨hend, g, hg, hxg⟩ := hrimEnd hf hx' (hquadOut a x hx)
            exact ⟨(E.quad_edge (ca a) g (fun q => (hca a).1 (q ▸ hg))
              (fun q => (hca a).2 (q ▸ hg)) ⟨hx, segment_pair_subset hxg⟩).1, hend⟩
        | right b =>
          rcases z with ⟨e, he⟩ | ⟨f, hf⟩ <;>
            simp only [ov, un, tl, hd, Fin.addCases_right, Sum.elim_inl, Sum.elim_inr] at ho hu ⊢
          · rintro x ⟨hx, hx'⟩
            obtain ⟨hmem, g, hg, hxg⟩ := hcorner b x hx (hout he hx')
            exact ⟨hmem, (E.meet e g (fun q => he (q ▸ hg))
              (not_crossing_pair h hint hE he hg) ⟨hx', segment_pair_subset hxg⟩).1⟩
          · exact D'.quad_edge (cb b) f (fun q => ho (by subst q; rfl))
              (fun q => hu (by subst q; rfl))
      quad_quad := by
        intro c c' hne
        induction c using Fin.addCases with
        | left a =>
          induction c' using Fin.addCases with
          | left a' =>
            simpa [ov, un, tl, hd] using E.quad_quad (ca a) (ca a')
              fun q => hne (by rw [Fin.ext (Fin.mk.inj_iff.1 q) (a := a) (b := a')])
          | right b =>
            simp only [ov, un, tl, hd, Fin.addCases_left, Fin.addCases_right,
              Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
            rintro x ⟨hx, hx'⟩
            obtain ⟨hmem, g, hg, hxg⟩ := hcorner b x hx' (hquadOut a x hx)
            exact ⟨(E.quad_edge (ca a) g (fun q => (hca a).1 (q ▸ hg))
              (fun q => (hca a).2 (q ▸ hg)) ⟨hx, segment_pair_subset hxg⟩).1, hmem⟩
        | right b =>
          induction c' using Fin.addCases with
          | left a =>
            simp only [ov, un, tl, hd, Fin.addCases_left, Fin.addCases_right,
              Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
            rintro x ⟨hx', hx⟩
            obtain ⟨hmem, g, hg, hxg⟩ := hcorner b x hx' (hquadOut a x hx)
            exact ⟨hmem, (E.quad_edge (ca a) g (fun q => (hca a).1 (q ▸ hg))
              (fun q => (hca a).2 (q ▸ hg)) ⟨hx, segment_pair_subset hxg⟩).1⟩
          | right b' =>
            simpa [ov, un, tl, hd] using D'.quad_quad (cb b) (cb b')
              fun q => hne (by
                have := Fin.mk.inj_iff.1 q
                rw [Fin.ext (show (b : ℕ) = b' by omega)]) }
  have hInl : ∀ e he, E'.tail (ε (.inl ⟨e, he⟩)) = E.tail e ∧
      E'.head (ε (.inl ⟨e, he⟩)) = E.head e := fun e he => by simp [E', tl, hd]
  have hInr : ∀ f hf, E'.tail (ε (.inr ⟨f, hf⟩)) = D'.tail f ∧
      E'.head (ε (.inr ⟨f, hf⟩)) = D'.head f := fun f hf => by simp [E', tl, hd]
  have hdisc : ∀ y : X, InDisc E' U (ε y) ↔ y.isRight := by
    rintro (⟨e, he⟩ | ⟨f, hf⟩)
    · exact iff_of_false
        (fun hi => he ⟨(hInl e he).1 ▸ hi.1, (hInl e he).2 ▸ hi.2⟩) (by simp)
    · exact iff_of_true ⟨(hInr f hf).1.symm ▸ hf.1, (hInr f hf).2.symm ▸ hf.2⟩ rfl
  refine ⟨E', ⟨hU, hcpt, hint, hEu, fun _ => rfl, hE, ⟨Nat.le_add_right _ _, ?_, ?_, ?_⟩, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro i
    obtain ⟨y, rfl⟩ := ε.surjective i
    rcases y with ⟨e, he⟩ | ⟨f, hf⟩
    · rw [(hInl e he).1, (hInl e he).2]
      exact .inr ((hE.2.1 e).resolve_left he)
    · exact .inl ((hdisc _).2 rfl)
  · intro c hc
    obtain ⟨a, rfl⟩ : ∃ a : Fin m', Fin.castAdd k a = c := ⟨⟨c, hc⟩, rfl⟩
    simpa [corners, E', ov, un, tl, hd] using hE.2.2.1 (ca a) a.isLt
  · intro c hc
    obtain ⟨b, rfl⟩ : ∃ b : Fin k, Fin.natAdd m' b = c :=
      ⟨⟨c - m', by have : (c : ℕ) < m' + k := c.isLt; omega⟩, Fin.ext (by simp; omega)⟩
    constructor <;> simp [E', ov, un, hdisc]
  · ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨ε (.inl ⟨e, he⟩), by simp [hdisc], Prod.ext (hInl e he).1.symm (hInl e he).2.symm⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨y, rfl⟩ := ε.surjective i
      rcases y with ⟨e, he⟩ | ⟨f, hf⟩
      · exact ⟨e, he, Prod.ext (hInl e he).1 (hInl e he).2⟩
      · exact absurd ((hdisc _).2 rfl) hi
  · intro c c' he hlt
    obtain ⟨a, rfl⟩ : ∃ a : Fin m', Fin.castAdd k a = c' := ⟨⟨c', he ▸ hlt⟩, rfl⟩
    obtain rfl : c = ca a := Fin.ext he
    simp [E', ov, un, tl, hd]
  · ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨ε (.inr ⟨f, hf⟩), (hdisc _).2 rfl, Prod.ext (hInr f hf).1.symm (hInr f hf).2.symm⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨y, rfl⟩ := ε.surjective i
      rcases y with ⟨e, he⟩ | ⟨f, hf⟩
      · simp [hdisc] at hi
      · exact ⟨f, hf, Prod.ext (hInr f hf).1 (hInr f hf).2⟩
  · show D'.numCrossings + m' = m' + k + m
    omega
  · intro c c' hc he
    obtain ⟨b, rfl⟩ : ∃ b : Fin k, Fin.natAdd m' b = c' := by
      have : (c' : ℕ) < m' + k := c'.isLt
      exact ⟨⟨c' - m', by omega⟩, Fin.ext (by simp; omega)⟩
    obtain rfl : c = cb b := Fin.ext (by simp [cb] at he ⊢; omega)
    simp [E', ov, un, tl, hd]

end Seam

end FoamCat
