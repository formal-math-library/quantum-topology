/-
Common refinements of two splittings of a knot: the algebra of the induction over surgeries.
-/
import Canon.Lemmas.Knot.PrimeUnique
import Canon.Lemmas.Knot.ConnectedSumAssoc
import Canon.Lemmas.Knot.ConnectedSumExistence

/-!
# Common refinements of two splittings

Two splittings `K = A # B = X # Y` of a knot have a *common refinement* when there are four knots
`W₁₁`, `W₁₂`, `W₂₁`, `W₂₂` with `A = W₁₁ # W₁₂`, `B = W₂₁ # W₂₂`, `X = W₁₁ # W₂₁` and
`Y = W₁₂ # W₂₂`.  The refinement property of a knot (`Knot.HasSplittingRefinement`) says that any
two of its splittings have one.

This file contains the part of the proof of the refinement property that only uses the laws of
the connected sum: the case in which one piece of a splitting is a summand of a piece of the
other, the step that passes from two finer splittings `(C', C'' # Y)` and `(C'', C' # Y)` to the
splitting `(C' # C'', Y)`, and the induction over a measure of complexity that combines them.

## Main definitions

* `Knot.HasCommonRefinement A B X Y`: the splittings `(A, B)` and `(X, Y)` have a common
  refinement.

## Main statements

* `Knot.HasCommonRefinement.of_left_summand`: the case `A = X # M`, `Y = M # B`.
* `Knot.HasCommonRefinement.of_summands`: the step from `(C', R')` and `(C'', R'')` to `(X, Y)`
  when `X = C' # C''`, `R' = C'' # Y`, `R'' = C' # Y`.
* `Knot.hasCommonRefinement_of_forall_step`: the induction.
-/

open scoped Manifold

namespace Knot

variable {A B X Y K M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The splittings `(A, B)` and `(X, Y)` have a *common refinement*: four knots `W₁₁`, `W₁₂`,
`W₂₁`, `W₂₂` with `A = W₁₁ # W₁₂`, `B = W₂₁ # W₂₂`, `X = W₁₁ # W₂₁` and `Y = W₁₂ # W₂₂`. -/
def HasCommonRefinement (A B X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ W₁₁ W₁₂ W₂₁ W₂₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    IsConnectedSum W₁₁ W₁₂ A ∧ IsConnectedSum W₂₁ W₂₂ B ∧ IsConnectedSum W₁₁ W₂₁ X ∧
      IsConnectedSum W₁₂ W₂₂ Y

/-- Having a common refinement only depends on the isotopy classes of the four knots. -/
theorem HasCommonRefinement.congr {A' B' X' Y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : HasCommonRefinement A B X Y) (hA : A.IsotopicB A') (hB : B.IsotopicB B')
    (hX : X.IsotopicB X') (hY : Y.IsotopicB Y') : HasCommonRefinement A' B' X' Y' := by
  obtain ⟨W₁₁, W₁₂, W₂₁, W₂₂, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨W₁₁, W₁₂, W₂₁, W₂₂, h₁.congr (.refl _) (.refl _) hA, h₂.congr (.refl _) (.refl _) hB,
    h₃.congr (.refl _) (.refl _) hX, h₄.congr (.refl _) (.refl _) hY⟩

/-- The two pieces of the second splitting may be exchanged. -/
theorem HasCommonRefinement.symm (h : HasCommonRefinement A B X Y) :
    HasCommonRefinement A B Y X := by
  obtain ⟨W₁₁, W₁₂, W₂₁, W₂₂, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨W₁₂, W₁₁, W₂₂, W₂₁, h₁.comm, h₂.comm, h₄, h₃⟩

/-- The two splittings may be exchanged. -/
theorem HasCommonRefinement.transpose (h : HasCommonRefinement A B X Y) :
    HasCommonRefinement X Y A B := by
  obtain ⟨W₁₁, W₁₂, W₂₁, W₂₂, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨W₁₁, W₂₁, W₁₂, W₂₂, h₃, h₄, h₁, h₂⟩

/-- If `A = X # M` and `Y = M # B`, the splittings `(A, B)` and `(X, Y)` have the common
refinement `X`, `M`, trivial, `B`. -/
theorem HasCommonRefinement.of_left_summand (hA : IsConnectedSum X M A)
    (hY : IsConnectedSum M B Y) : HasCommonRefinement A B X Y :=
  ⟨X, M, unknot, B, hA, isConnectedSum_unknot_left B, isConnectedSum_unknot_right X, hY⟩

/-- A connected sum `K₁ # (K₂ # K₃)` is a connected sum of `K₃` with any connected sum of `K₁`
and `K₂`. -/
theorem IsConnectedSum.of_assoc_right {K₁ K₂ K₃ D S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsConnectedSum K₂ K₃ D) (h₂ : IsConnectedSum K₁ D K) (hS : IsConnectedSum K₁ K₂ S) :
    IsConnectedSum S K₃ K := by
  obtain ⟨S', hS', hK⟩ := h₁.assoc_symm h₂
  exact hK.congr (hS'.isotopic hS) (.refl _) (.refl _)

/-- A connected sum `(K₁ # K₂) # (K₃ # K₄)` is a connected sum of any connected sum of `K₁` and
`K₃` with any connected sum of `K₂` and `K₄`. -/
theorem IsConnectedSum.interchange
    {K₁ K₂ K₃ K₄ C D S T : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hC : IsConnectedSum K₁ K₂ C) (hD : IsConnectedSum K₃ K₄ D) (hK : IsConnectedSum C D K)
    (hS : IsConnectedSum K₁ K₃ S) (hT : IsConnectedSum K₂ K₄ T) : IsConnectedSum S T K := by
  have h4 : IsIteratedConnectedSum ([K₁, K₂] ++ [K₃, K₄]) K :=
    isIteratedConnectedSum_append.2
      ⟨C, D, isIteratedConnectedSum_pair.2 hC, isIteratedConnectedSum_pair.2 hD, hK⟩
  have hp : ([K₁, K₂] ++ [K₃, K₄]).Perm ([K₁, K₃] ++ [K₂, K₄]) := by
    simp only [List.cons_append, List.nil_append]
    exact List.Perm.cons _ (List.Perm.swap _ _ _)
  obtain ⟨S', T', hS', hT', hK'⟩ := isIteratedConnectedSum_append.1 (h4.perm hp)
  exact hK'.congr ((isIteratedConnectedSum_pair.1 hS').isotopic hS)
    ((isIteratedConnectedSum_pair.1 hT').isotopic hT) (.refl _)

/-- **The step of the induction over surgeries.**  Let `X = C' # C''`, `R' = C'' # Y` and
`R'' = C' # Y`, so that `(C', R')`, `(C'', R'')` and `(X, Y)` are three splittings of the same
knot `K = C' # C'' # Y`.  If `(A, B)` has a common refinement with `(C', R')` and with
`(C'', R'')`, and the knots of smaller genus than `K` have the refinement property, then `(A, B)`
has a common refinement with `(X, Y)`. -/
theorem HasCommonRefinement.of_summands {C' C'' R' R'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hX : IsConnectedSum C' C'' X) (hR' : IsConnectedSum C'' Y R')
    (hR'' : IsConnectedSum C' Y R'') (hK : IsConnectedSum C' R' K)
    (h₁ : HasCommonRefinement A B C' R') (h₂ : HasCommonRefinement A B C'' R'')
    (hgen : ∀ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, genus M < genus K →
      HasSplittingRefinement M) : HasCommonRefinement A B X Y := by
  by_cases hC' : C'.IsotopicB unknot
  · -- `C'` is trivial: `(C'', R'')` is `(X, Y)` up to isotopy
    have hX' : C''.IsotopicB X :=
      isConnectedSum_unknot_left_iff.1 (hX.congr hC' (.refl _) (.refl _))
    have hY' : Y.IsotopicB R'' :=
      isConnectedSum_unknot_left_iff.1 (hR''.congr hC' (.refl _) (.refl _))
    exact h₂.congr (.refl _) (.refl _) hX' hY'.symm
  · -- `C'` is not trivial: `R'` has smaller genus than `K`
    obtain ⟨U₁₁, U₁₂, U₂₁, U₂₂, hA, hB, hC, hR⟩ := h₁
    obtain ⟨N₁₁, N₁₂, N₂₁, N₂₂, hU₁₂, hU₂₂, hC'', hY⟩ :=
      hgen R' (hK.genus_lt_of_left hC') U₁₂ U₂₂ C'' Y hR hR'
    obtain ⟨W₁₁, hW₁₁⟩ := exists_isConnectedSum U₁₁ N₁₁
    obtain ⟨W₂₁, hW₂₁⟩ := exists_isConnectedSum U₂₁ N₂₁
    exact ⟨W₁₁, N₁₂, W₂₁, N₂₂, hU₁₂.of_assoc_right hA hW₁₁, hU₂₂.of_assoc_right hB hW₂₁,
      hC.interchange hC'' hX hW₁₁ hW₂₁, hY⟩

/-- **The induction over surgeries.**  Let `cut i X Y` say that a configuration `i` cuts the knot
`K` into pieces of types `X` and `Y`, and let `count i` measure its complexity.  Assume that for
every configuration one of the following holds: the splittings `(A, B)` and `(X, Y)` have a
common refinement; or a simpler configuration cuts `K` into the same two types; or two simpler
configurations cut `K` into `(C', R')` and `(C'', R'')` with `X = C' # C''`, `R' = C'' # Y`,
`R'' = C' # Y`; or the same with the roles of `X` and `Y` exchanged.  If moreover the knots of
smaller genus than `K` have the refinement property, then `(A, B)` has a common refinement with
the splitting given by any configuration. -/
theorem hasCommonRefinement_of_forall_step {ι : Type*} (count : ι → ℕ)
    (cut : ι → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 →
      Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → Prop)
    (hgen : ∀ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, genus M < genus K →
      HasSplittingRefinement M)
    (hcut : ∀ i X Y, cut i X Y → IsConnectedSum X Y K)
    (hstep : ∀ i X Y, cut i X Y →
      HasCommonRefinement A B X Y ∨ (∃ i', count i' < count i ∧ cut i' X Y) ∨
      (∃ (i₁ i₂ : ι) (C' C'' R' R'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        count i₁ < count i ∧ count i₂ < count i ∧ cut i₁ C' R' ∧ cut i₂ C'' R'' ∧
          IsConnectedSum C' C'' X ∧ IsConnectedSum C'' Y R' ∧ IsConnectedSum C' Y R'') ∨
      ∃ (i₁ i₂ : ι) (C' C'' R' R'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        count i₁ < count i ∧ count i₂ < count i ∧ cut i₁ C' R' ∧ cut i₂ C'' R'' ∧
          IsConnectedSum C' C'' Y ∧ IsConnectedSum C'' X R' ∧ IsConnectedSum C' X R'')
    (i : ι) {X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : cut i X Y) :
    HasCommonRefinement A B X Y := by
  induction hn : count i using Nat.strong_induction_on generalizing i X Y with
  | _ n ih =>
    subst hn
    rcases hstep i X Y h with h0 | ⟨i', hlt, h'⟩ | ⟨i₁, i₂, C', C'', R', R'', hlt₁, hlt₂, hc₁,
      hc₂, hX, hR', hR''⟩ | ⟨i₁, i₂, C', C'', R', R'', hlt₁, hlt₂, hc₁, hc₂, hY, hR', hR''⟩
    · exact h0
    · exact ih _ hlt i' h' rfl
    · exact HasCommonRefinement.of_summands hX hR' hR'' (hcut i₁ C' R' hc₁)
        (ih _ hlt₁ i₁ hc₁ rfl) (ih _ hlt₂ i₂ hc₂ rfl) hgen
    · exact (HasCommonRefinement.of_summands hY hR' hR'' (hcut i₁ C' R' hc₁)
        (ih _ hlt₁ i₁ hc₁ rfl) (ih _ hlt₂ i₂ hc₂ rfl) hgen).symm

end Knot
