/-
Movies of tangle diagrams that present isotopic cobordisms in a can.
-/
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Can
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.EndRest
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.LargerDisc
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Over

/-!
# Movies of cobordisms between tangles in a can

Two movies of tangle diagrams present isotopic cobordisms between tangles if and only if, in all
surroundings, they are movies of isotopic surfaces in a can `D × ℝ × [0, 1]`.  What a link cobordism
has outside the can plays no part.

## Main definitions

* `FurtherNotions.Can.HasMovie`: movies of a cobordism between tangles in a can.

## Main results

* `FurtherNotions.presentIsotopic_iff_cans`: the comparison.
* `FurtherNotions.IsotopicOver.of_isPartOf`: isotopies over a disc depend on the surfaces in the can
  alone.
-/

open BarNatan Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-- A movie of link diagrams is a **movie of a cobordism between tangles in a can** over `D`: it is
a movie of a link cobordism with this part over `D`, which rests elsewhere.  The disc `D` contains
the crossings in `P` of the first diagram, the crossings in `Q` of the last one, and no others.  The
frames show the plane diagrams of the movie, with their regions. -/
def Can.HasMovie {X Y : OrientedTangleDiagram []} {F₀ : Frame X.toCode} {F₁ : Frame Y.toCode}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (C : Can D F₀.link F₁.link) (P : Set (Fin X.numCrossings))
    (Q : Set (Fin Y.numCrossings)) (m : TangleMovie X Y) : Prop :=
  IsDiscAround F₀ P D ∧ IsDiscAround F₁ Q D ∧ X.IsPlaneRecord F₀ ∧ Y.IsPlaneRecord F₁ ∧
    ∃ (M : BarNatan.Movie X Y) (S : LinkCobordism F₀.link F₁.link)
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)),
      M.toTangle = m ∧ IsMovieOf M.toKnot F₀ J F₁ S ∧ M.HasPlaneFrames J ∧ C.IsPartOf S

/-- **The surroundings play no part.**  If two link cobordisms are isotopic over a disc, then so
are, over every larger disc, all link cobordisms with the same parts there, which rest elsewhere. -/
theorem IsotopicOver.of_isPartOf {n₀ n₁ m₀ m₁ k₀ k₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {N₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
    {N₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
    {T₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k₀}
    {T₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k₁}
    {K D : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKD : K ⊆ interior D)
    {C C' : Can D L₀ L₁} {S S' : LinkCobordism N₀ N₁} {T T' : LinkCobordism T₀ T₁}
    (h : IsotopicOver K S S') (hS : C.IsPartOf S) (hS' : C'.IsPartOf S') (hT : C.IsPartOf T)
    (hT' : C'.IsPartOf T') : IsotopicOver D T T' := by
  obtain ⟨δ, hδ, ψ, hψ, h0, hfix, himg, hor⟩ := h.exists_restingNearEnds
  exact (Can.isIsotopic_of_rest hK hKD hδ hS hS' hψ h0 hfix himg hor).isotopicOver hT hT'

/-- Movies of link cobordisms that are isotopic over one disc are the movies of isotopic surfaces in
a can. -/
theorem areIsotopicOver_iff_cans {X Y : OrientedTangleDiagram []} {P : Set (Fin X.numCrossings)}
    {Q : Set (Fin Y.numCrossings)} {m m' : TangleMovie X Y} :
    AreIsotopicOver P Q m m' ↔ ∃ (D : Set (EuclideanSpace ℝ (Fin 2))) (F₀ : Frame X.toCode)
      (F₁ : Frame Y.toCode) (C C' : Can D F₀.link F₁.link),
      C.HasMovie P Q m ∧ C'.HasMovie P Q m' ∧ C.IsIsotopic C' := by
  constructor
  · rintro ⟨M, M', D, F₀, F₁, S, S', J, J', hM, hM', h₀, h₁, hX, hY, hS, hJ, hS', hJ', h⟩
    obtain ⟨D', hDD', h₀', h₁', hends⟩ := exists_larger_disc h₀ h₁ F₀.link
    have hK : IsCompact D := by
      obtain ⟨⟨g, rfl⟩, -⟩ := h₀
      exact (isCompact_closedBall _ _).image g.continuous
    have hD' : IsClosed D' := by
      obtain ⟨⟨g, rfl⟩, -⟩ := h₀'
      exact ((isCompact_closedBall _ _).image g.continuous).isClosed
    obtain ⟨C, hC⟩ := exists_isPartOf hK hDD' hD' S h.1 hends
    obtain ⟨C', hC'⟩ := exists_isPartOf hK hDD' hD' S' (fun x hx t => h.mem_iff hx t) hends
    obtain ⟨δ, hδ, ψ, hψ, h0, hfix, himg, hor⟩ := h.exists_restingNearEnds
    exact ⟨D', F₀, F₁, C, C', ⟨h₀', h₁', hX, hY, M, S, J, hM, hS, hJ, hC⟩,
      ⟨h₀', h₁', hX, hY, M', S', J', hM', hS', hJ', hC'⟩,
      Can.isIsotopic_of_rest hK hDD' hδ hC hC' hψ h0 hfix himg hor⟩
  · rintro ⟨D, F₀, F₁, C, C', ⟨h₀, h₁, hX, hY, M, S, J, hM, hS, hJ, hC⟩,
      ⟨-, -, -, -, M', S', J', hM', hS', hJ', hC'⟩, h⟩
    exact ⟨M, M', D, F₀, F₁, S, S', J, J', hM, hM', h₀, h₁, hX, hY, hS, hJ, hS', hJ',
      h.isotopicOver hC hC'⟩

/-- **Isotopic cobordisms in cans.**  Two movies of tangle diagrams present isotopic cobordisms
between tangles if and only if, placed into any surroundings, they are movies of isotopic surfaces
in a can over a disc that contains the crossings of the tangle diagrams and no others.  The
surroundings only say which movies a surface has. -/
theorem presentIsotopic_iff_cans {s : List Bool} {X Y : OrientedTangleDiagram s}
    {m m' : TangleMovie X Y} :
    PresentIsotopic m m' ↔ ∀ (E : TangleContext s []) (M M' : TangleMovie (E.fill X) (E.fill Y)),
      E.IsPlaced m M → E.IsPlaced m' M' → ∃ (D : Set (EuclideanSpace ℝ (Fin 2)))
        (F₀ : Frame (E.fill X).toCode) (F₁ : Frame (E.fill Y).toCode)
        (C C' : Can D F₀.link F₁.link),
        C.HasMovie (innerCrossings E X) (innerCrossings E Y) M ∧
          C'.HasMovie (innerCrossings E X) (innerCrossings E Y) M' ∧ C.IsIsotopic C' := by
  simp only [PresentIsotopic, areIsotopicOver_iff_cans]

end FurtherNotions
