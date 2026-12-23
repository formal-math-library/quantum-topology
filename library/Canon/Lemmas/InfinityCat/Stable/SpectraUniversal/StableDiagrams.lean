import Canon.Lemmas.InfinityCat.Stable.RightExactStable
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.StableValue

/-!
# Spectrum diagrams in stable ∞-categories

In a stable ∞-category a spectrum diagram is determined by its value at `((0, 0), 1)`, so it
exists with any such value, and the term `k + 1` is the
suspension of the term `k`.  A property of objects that holds for the zero objects and passes to
suspensions holds for all values of a spectrum diagram as soon as it holds at `((0, 0), 1)`.

See more: Lurie, *Higher algebra*, Proposition 1.4.2.21.

## Main results

* `InfinityFoundations.exists_spectrumDiagram_of_stable`: spectrum diagrams with a given value.
* `InfinityFoundations.spectrumDiagrams.value_mem`: properties of all the values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityFoundations

variable {Y : SSet.{u}}

/-- **Every object of a stable ∞-category is the value at `((0, 0), 1)` of a spectrum diagram.** -/
theorem exists_spectrumDiagram_of_stable (hY : IsStableCategory Y) (y : Y _⦋0⦌) :
    ∃ G : ((ihom (nerve InfinityCat.Band.{u} ⊗ Δ[1])).obj Y) _⦋0⦌,
      G ∈ (spectrumDiagrams Y).obj (op ⦋0⦌) ∧
        (homOfVertex G).app _ ((ι₁ : nerve InfinityCat.Band.{u} ⟶ _).app _
          (staircaseToBand.app _ (staircaseVertex 0))) = y := by
  obtain ⟨s, hs, -⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary _
    (hasLiftingProperty_spectrumDiagrams_of_stable hY)
  refine ⟨(s.app _ y).1, (s.app _ y).2, ?_⟩
  rw [← evalAt_app_eq_homOfVertex_app]
  exact congrArg (fun φ : Y ⟶ Y => φ.app _ y) hs

/-- **A property of zero objects that passes to suspensions and holds at `((0, 0), 1)` holds at
every value of a spectrum diagram.** -/
theorem spectrumDiagrams.value_mem (hY : IsStableCategory Y)
    {G : ((ihom (nerve InfinityCat.Band.{u} ⊗ Δ[1])).obj Y) _⦋0⦌}
    (hG : G ∈ (spectrumDiagrams Y).obj (op ⦋0⦌)) (P : Set (Y _⦋0⦌))
    (hzero : ∀ z, IsZeroVertex Y z → z ∈ P)
    (hsusp : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y, IsZeroVertex Y (w.app _ (unitSquareVertex 0 1)) →
      IsZeroVertex Y (w.app _ (unitSquareVertex 1 0)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
      w.app _ (unitSquareVertex 0 0) ∈ P → w.app _ (unitSquareVertex 1 1) ∈ P)
    (h₀ : (homOfVertex G).app _ ((ι₁ : nerve InfinityCat.Band.{u} ⟶ _).app _
      (staircaseToBand.app _ (staircaseVertex 0))) ∈ P)
    (b : (nerve InfinityCat.Band.{u} ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    (homOfVertex G).app _ b ∈ P := by
  obtain ⟨hterm, hsq⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hG
  have hz : ∀ {y}, IsHomTerminal Y y → y ∈ P := fun h =>
    hzero _ (isZeroVertex_of_isHomTerminal hY h)
  have hvertex : ∀ k i j, (bandSquare k ≫ homOfVertex G).app _ (unitSquareVertex i j) =
      (homOfVertex G).app _ ((ι₁ : nerve InfinityCat.Band.{u} ⟶ _).app _
        (staircaseToBand.app _ ((staircaseSquare k).app _ (unitSquareVertex i j)))) :=
    fun k i j => rfl
  have hnext : ∀ k, (staircaseSquare.{u} (k + 1)).app _ (unitSquareVertex 0 0) =
      (staircaseSquare k).app _ (unitSquareVertex 1 1) := fun k =>
    staircase.ext (fun _ => rfl) (fun _ => rfl)
  have hfirst : (staircaseSquare.{u} 0).app _ (unitSquareVertex 0 0) = staircaseVertex 0 :=
    staircase.ext (fun _ => rfl) (fun _ => rfl)
  have hstep : ∀ k, (bandSquare k ≫ homOfVertex G).app _ (unitSquareVertex 0 0) ∈ P →
      (bandSquare k ≫ homOfVertex G).app _ (unitSquareVertex 1 1) ∈ P := fun k h => by
    obtain ⟨h₀₁, h₁₀, hpb⟩ := hsq k
    have hz₀₁ := isZeroVertex_of_isHomTerminal hY h₀₁
    exact hsusp _ hz₀₁ (isZeroVertex_of_isHomTerminal hY h₁₀)
      ((InfinityCat.isPullbackSquare_iff_isPushoutSquare hY _ hz₀₁).1 hpb) h
  have hfst : ∀ k, (bandSquare k ≫ homOfVertex G).app _ (unitSquareVertex 0 0) ∈ P := by
    intro k
    induction k with
    | zero => rwa [hvertex, hfirst]
    | succ k ih =>
      rw [hvertex, hnext, ← hvertex]
      exact hstep k ih
  obtain ⟨p, t⟩ := b
  obtain ⟨i, rfl⟩ : ∃ i, stdSimplex.obj₀Equiv.symm i = t :=
    ⟨_, stdSimplex.obj₀Equiv.symm_apply_apply t⟩
  fin_cases i
  · exact hz (hterm p)
  obtain ⟨s, rfl⟩ := exists_staircaseToBand_eq p
  obtain ⟨k, v, rfl⟩ := staircase.exists_square s
  obtain ⟨i, j, rfl⟩ : ∃ i j, unitSquareVertex i j = v :=
    ⟨stdSimplex.asOrderHom v.1 0, stdSimplex.asOrderHom v.2 0, Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by rw [Subsingleton.elim (α := Fin 1) l 0]; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by rw [Subsingleton.elim (α := Fin 1) l 0]; rfl)⟩
  have key : (homOfVertex G).app _ ((ι₁ : nerve InfinityCat.Band.{u} ⟶ _).app _
      (staircaseToBand.app _ ((staircaseSquare k).app _ (unitSquareVertex i j)))) ∈ P := by
    rw [← hvertex]
    fin_cases i <;> fin_cases j
    exacts [hfst k, hz (hsq k).1, hz (hsq k).2.1, hstep k (hfst k)]
  exact key

end InfinityFoundations
