/-
The birth of a circle in a tangle diagram, in its surroundings.
-/
import Canon.Lemmas.BarNatan.Assembly.StepNames
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownAssembly
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownNames

/-!
# One more circle in a tangle diagram and in its surroundings

At the birth of a circle the record of a tangle diagram gets one more circle.  So does the record of
the link diagram that its surroundings make of it.

## Main definitions and results

* `FurtherNotions.exists_grown_of_birth`: the tangle diagram gets one more circle.
* `FurtherNotions.fillAssembly`: a tangle diagram, put together with its surroundings.
* `FurtherNotions.exists_grown_fill`: the link diagram gets one more circle.
* `FurtherNotions.eq_region_of_sides`: two circles side by side.
-/

open BarNatan

namespace FurtherNotions

variable {s : List Bool} {b : Bool} {X X' : OrientedTangleDiagram s}

/-- At the birth of a circle the record of a tangle diagram gets one more circle. -/
theorem exists_grown_of_birth {t : TangleStep X X'}
    (ht : t.interaction = some ⟨[], _, _, .birth b⟩) :
    ∃ (r : Fin X.regions) (G : Grown b X X' r),
      ∀ v v', t.Keeps v v' ↔ G.strand (X.curve v) = X'.curve v' := by
  obtain ⟨d, ss, D, T, m, J, ν, hJ, m', J', ν', hJ', h⟩ := exists_act t ht
  cases h
  obtain ⟨r, G, hG, -⟩ := exists_grown (D.compositeAssembly _ J ν hJ)
    (D.compositeAssembly _ J' ν' hJ')
  exact ⟨r, G, fun v v' =>
    (TangleStep.keeps_act_iff D (.birth b) T J ν hJ J' ν' hJ' v v').trans (hG _ _)⟩

/-- A tangle diagram, put together with its surroundings. -/
noncomputable def fillAssembly (E : TangleContext s []) (X : OrientedTangleDiagram s) :
    E.arcs.Assembly (withActive X E.piece) (E.fill X) :=
  E.arcs.compositeAssembly (withActive X E.piece) (E.region X) (E.seam X) (E.isRegionGluing X)

variable (E : TangleContext s []) {R : X.arcs.Mark → X'.arcs.Mark → Prop}

/-- In its surroundings, too, the tangle diagram gets one more circle, and the curves that stay are
the others. -/
theorem exists_grown_fill {r : Fin X.regions} (G₀ : Grown b X X' r)
    (hR : ∀ v v', R v v' ↔ G₀.strand (X.curve v) = X'.curve v') :
    ∃ G : Grown b (E.fill X) (E.fill X') ((fillAssembly E X).innerRegion ⟨0, r⟩),
      (∀ a, G.region ((fillAssembly E X).innerRegion ⟨0, a⟩) =
        (fillAssembly E X').innerRegion ⟨0, G₀.region a⟩) ∧
      ∀ u u', E.arcs.Share (E.seam X) (E.seam X') (Fin.cases R fun _ => Eq) u u' ↔
        G.strand ((E.fill X).curve u) = (E.fill X').curve u' := by
  obtain ⟨G, h1, h2, -⟩ := exists_grown_of_grown (fillAssembly E X) (fillAssembly E X') G₀
  refine ⟨G, h2, fun u u' => Iff.trans ?_ (h1 ((E.fill X).curve u) ((E.fill X').curve u'))⟩
  refine E.arcs.share_iff (E.region X) (E.seam X) (E.isRegionGluing X) (E.region X') (E.seam X')
    (E.isRegionGluing X') (fun i => ?_) u u'
  refine Fin.cases (fun x x' => ⟨fun h => ?_, fun ⟨v, v', h, hx, hx'⟩ => ?_⟩)
    (fun j => (E.piece j).eq_iff_marks) i
  · obtain ⟨v, rfl⟩ := X.curve_surjective x
    obtain ⟨v', rfl⟩ := X'.curve_surjective x'
    exact ⟨v, v', (hR v v').2 h, rfl, rfl⟩
  · exact hx ▸ hx' ▸ (hR v v').1 h

/-- The common parts of curves before and after, read backwards. -/
theorem share_swap {R' : X'.arcs.Mark → X.arcs.Mark → Prop} (h : ∀ v v', R' v' v ↔ R v v') (u u') :
    E.arcs.Share (E.seam X') (E.seam X) (Fin.cases R' fun _ => Eq) u' u ↔
      E.arcs.Share (E.seam X) (E.seam X') (Fin.cases R fun _ => Eq) u u' :=
  E.arcs.share_swap (Fin.cases h fun _ _ _ => eq_comm) u u'

/-- Two circles with the same region around them are born side by side. -/
theorem eq_region_of_sides {s : List Bool} {X X₁ X₂ : OrientedTangleDiagram s} {r₀ : Fin X.regions}
    (G : Grown true X X₁ r₀) {r₁ : Fin X₁.regions} (H : Grown true X₁ X₂ r₁)
    (h : ∃ r, ∀ l, X₂.left l ≠ r ∧ X₂.sides l = s(X₂.left l, r)) : r₁ = G.region r₀ := by
  obtain ⟨r, h⟩ := h
  have h1 : H.region r₁ = r := by
    have h2 := (h (H.loop (.inl 0))).2
    rw [H.sides_new, H.left_new, if_pos rfl, Sym2.eq_swap, Sym2.congr_right] at h2
    exact h2
  have h3 : H.region (G.region r₀) = r := by
    have h2 := (h (H.loop (.inr (G.loop (.inl 0))))).2
    rw [H.sides, H.left, G.sides_new, G.left_new, if_pos rfl, Sym2.eq_swap, Sym2.map_mk,
      Sym2.congr_right] at h2
    exact h2
  exact H.injective (h1.trans h3.symm)

end FurtherNotions
