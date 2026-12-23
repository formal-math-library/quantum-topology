import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Data
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Data
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.OtherSnake

/-!
# Cohomology with signs of two graded submanifolds

Regular pairs that are connected have the same cohomology with signs.  So braids and snakes do not
change the cohomology of two graded submanifolds.

## Main results

* `SeidelSmith.exists_orientations`: data with coherent orientations exist.
* `SeidelSmith.sameFloer_of_carries`: both submanifolds may be moved by one braid.
* `SeidelSmith.sameFloer_snake`, `SeidelSmith.sameFloer_snake_symm`: small arcs cancel.
-/

open Set EmbeddedKahler SymplecticKhovanov Braid
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius
open HeegaardFloer (CoherentOrientation)

namespace SeidelSmith

variable {n n' : ℕ} {A B : GradedSubmanifold n} {A' B' : GradedSubmanifold n'}
  {f : (Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ) → Fin (2 * n') → Matrix (Fin 2) (Fin 2) ℂ} {s : ℤ}

/-- If the regular pairs are connected, all data have coherent orientations, their differentials are
differentials, and their cohomology is the same. -/
theorem SameMarked.sameSigned (h : SameMarked A B A' B' f s) (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hf : ContDiff ℝ ∞ f) (hS : MapsTo f (singularTuples _) (singularTuples _)) (𝕜 : Type)
    [Field 𝕜] (D : A.Data B) (D' : A'.Data B') :
    (Nonempty (CoherentOrientation {D'.J} D'.firstSet D'.secondSet) ∧ ∀ o, D'.differentialOver 𝕜 o
      ∘ₗ D'.differentialOver 𝕜 o = 0) ∧
      ∀ (o' : CoherentOrientation {D'.J} D'.firstSet D'.secondSet)
        (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (k : ℤ),
        Nonempty (D'.cohomologyOver 𝕜 o' (k + s) ≃ₗ[𝕜] D.cohomologyOver 𝕜 o k) := by
  obtain ⟨P, hP⟩ := A.exists_isRegular hn B fun q =>
    f (rootValue (fun k => (symmetricPoints n k : ℂ)) q)
  obtain ⟨P', hP'⟩ := A'.exists_isRegular hn' B' (rootValue fun k => (symmetricPoints n' k : ℂ))
  exact (h P P' hP hP').sameSigned_floerData
    (isRegularFibre_fibre hn' (injective_symmetricPoints n')) (contDiff_const.rootValue contDiff_id)
    (fun y hy => rootValue_mem (injective_symmetricPoints n') hy) hP'
    (isRegularFibre_fibre hn (injective_symmetricPoints n))
    (hf.comp (contDiff_const.rootValue contDiff_id))
    (fun y hy => hS (rootValue_mem (injective_symmetricPoints n) hy)) hP D' D 𝕜

theorem SameMarked.sameFloer (h : SameMarked A B A' B' f s) (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hf : ContDiff ℝ ∞ f) (hS : MapsTo f (singularTuples _) (singularTuples _)) (𝕜 : Type)
    [Field 𝕜] : SameFloer 𝕜 A B A' B' s := fun D D' o o' k =>
  ((h.sameSigned hn hn' hf hS 𝕜 D D').2 o' o k).map LinearEquiv.symm

/-- **Both submanifolds may be moved** by one braid. -/
theorem sameFloer_of_carries (𝕜 : Type) [Field 𝕜] (hn : 1 ≤ n) {β : BraidGroup (2 * n)}
    {A' B' : GradedSubmanifold n} (h : Carries β A A') (h' : Carries β B B') :
    SameFloer 𝕜 A B A' B' 0 :=
  (sameMarked_of_carries hn h h').sameFloer hn hn (contDiff_comp_perm _) (mapsTo_comp_perm _) 𝕜

/-- All data of two graded submanifolds have coherent orientations, and their differentials are
differentials. -/
theorem GradedSubmanifold.nonempty_orientations (hn : 1 ≤ n) (D : A.Data B) (𝕜 : Type) [Field 𝕜] :
    Nonempty (CoherentOrientation {D.J} D.firstSet D.secondSet) ∧ ∀ o,
      D.differentialOver 𝕜 o ∘ₗ D.differentialOver 𝕜 o = 0 :=
  ((sameMarked_of_carries hn (carries_one A) (carries_one B)).sameSigned hn hn
    (contDiff_comp_perm _) (mapsTo_comp_perm _) 𝕜 D D).1

/-- **Data with coherent orientations exist.** -/
theorem exists_orientations (hn : 1 ≤ n) (A B : GradedSubmanifold n) :
    ∃ D : A.Data B, Nonempty (CoherentOrientation {D.J} D.firstSet D.secondSet) :=
  let ⟨D⟩ := GradedSubmanifold.nonempty_data hn A B
  ⟨D, (GradedSubmanifold.nonempty_orientations hn D ℚ).1⟩

variable {L M : GradedSubmanifold (n + 1)} {i : ℕ}

/-- **The snake.**  A small arc on the right of a point and one on its left cancel. -/
theorem sameFloer_snake (𝕜 : Type) [Field 𝕜] (hi : i < 2 * n) (h : IsArc (i + 1) A L)
    (h' : IsArc i B M) : SameFloer 𝕜 A B L M 1 :=
  (sameMarked_snake hi h h').sameFloer (by omega) (by omega) (contDiff_snakeValue _)
    (fun _ => snakeValue_mem) 𝕜

/-- **The other snake.** -/
theorem sameFloer_snake_symm (𝕜 : Type) [Field 𝕜] (hi : i < 2 * n) (h : IsArc i A L)
    (h' : IsArc (i + 1) B M) : SameFloer 𝕜 A B L M 1 :=
  (sameMarked_snake_symm hi h h').sameFloer (by omega) (by omega) (contDiff_snakeValue _)
    (fun _ => snakeValue_mem) 𝕜

end SeidelSmith
