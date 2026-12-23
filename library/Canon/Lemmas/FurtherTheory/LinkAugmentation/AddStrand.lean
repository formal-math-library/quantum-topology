import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Gauge
import Canon.Lemmas.KnotContact.Bordered

/-!
# A braid word on one more strand

On the old cords and in the old rows and columns nothing changes.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact Equiv

variable {K : Type*} [Field K] {n : ℕ}

/-- A letter read on one more strand. -/
abbrev inclLetter (g : Fin (n - 1) × Bool) : Fin (n + 1 - 1) × Bool := (⟨g.1.val, by omega⟩, g.2)

/-- The values of the cords between the old strands. -/
def oldCords (a : {q : Fin (n + 1) × Fin (n + 1) // q.1 ≠ q.2} → K)
    (q : {q : Fin n × Fin n // q.1 ≠ q.2}) : K :=
  a ⟨(q.1.1.castSucc, q.1.2.castSucc), (Fin.castSucc_injective n).ne q.2⟩

theorem addStrand_blockMatrix (k l : Fin n) (x y z w : K) :
    addStrand (blockMatrix k l x y z w) = blockMatrix k.castSucc l.castSucc x y z w := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [blockMatrix, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']

theorem leftVal_letter (μ : Fin n → Kˣ) (a : {q : Fin n × Fin n // q.1 ≠ q.2} → K)
    (g : Fin (n - 1) × Bool) :
    leftVal [g] μ a = (homologyLetterLeft K n g).map (values μ a) ∧
      rightVal [g] μ a = (homologyLetterRight K n g).map (values μ a) := by
  simp [leftVal, rightVal, homologyLeftMatrix, homologyRightMatrix, Matrix.map_one]

variable (μ : Fin (n + 1) → Kˣ) (a : {q : Fin (n + 1) × Fin (n + 1) // q.1 ≠ q.2} → K)

theorem values_castSucc (i j : Fin n) :
    values μ a (homologyCord K i.castSucc j.castSucc) =
      values (μ ∘ Fin.castSucc) (oldCords a) (homologyCord K i j) := by
  by_cases h : i = j
  · simp [h]
  · rw [values, values, homologyLift_cord _ _ _ h,
      homologyLift_cord _ _ _ ((Fin.castSucc_injective n).ne h), oldCords]

theorem inclLetter_values (g : Fin (n - 1) × Bool) :
    oldCords (moved [inclLetter g] μ a) = moved [g] (μ ∘ Fin.castSucc) (oldCords a) ∧
      leftVal [inclLetter g] μ a = addStrand (leftVal [g] (μ ∘ Fin.castSucc) (oldCords a)) ∧
      rightVal [inclLetter g] μ a = addStrand (rightVal [g] (μ ∘ Fin.castSucc) (oldCords a)) := by
  obtain ⟨k, b⟩ := g
  have e : letterFst (inclLetter (k, b)).1 = (letterFst k).castSucc ∧
      letterSnd (inclLetter (k, b)).1 = (letterSnd k).castSucc := ⟨rfl, rfl⟩
  have h := values_castSucc μ a
  refine ⟨funext fun ⟨⟨i, j⟩, hij⟩ => ?_, ?_, ?_⟩
  · simp only [oldCords, moved, homologyBraidAction, AlgHom.comp_apply, AlgHom.id_apply,
      homologyLetterAction, homologyLift_cord _ _ _ hij,
      homologyLift_cord _ _ _ ((Fin.castSucc_injective n).ne hij), e.1, e.2]
    cases b <;>
      simp [homologyCrossingImage, homologyInverseCrossingImage, apply_ite (values _ _), h,
        Fin.castSucc_inj]
  · rw [(leftVal_letter _ _ _).1, (leftVal_letter _ _ _).1]
    cases b <;>
      simp [homologyLetterLeft, blockMatrix_map, addStrand_blockMatrix, h, e]
  · rw [(leftVal_letter _ _ _).2, (leftVal_letter _ _ _).2]
    cases b <;>
      simp [homologyLetterRight, blockMatrix_map, addStrand_blockMatrix, h, e]

theorem wordPerm_inclWord (w : List (Fin (n - 1) × Bool)) :
    (∀ i : Fin n, wordPerm (w.map inclLetter) i.castSucc = (wordPerm w i).castSucc) ∧
      wordPerm (w.map inclLetter) (Fin.last n) = Fin.last n := by
  have h : wordPerm (w.map inclLetter) = Braid.BraidGroup.toPerm (n + 1)
      (Braid.BraidGroup.inclSucc n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
    rw [Braid.BraidGroup.inclSucc_mk_mk]
  rw [h]
  exact ⟨Braid.BraidGroup.toPerm_inclSucc_castSucc n _, Braid.BraidGroup.toPerm_inclSucc_last n _⟩

theorem inclWord_values (w : List (Fin (n - 1) × Bool)) :
    leftVal (w.map inclLetter) μ a = addStrand (leftVal w (μ ∘ Fin.castSucc) (oldCords a)) ∧
      rightVal (w.map inclLetter) μ a =
        addStrand (rightVal w (μ ∘ Fin.castSucc) (oldCords a)) := by
  induction w generalizing μ a with
  | nil =>
    have h : addStrand (1 : Matrix (Fin n) (Fin n) K) = 1 := by
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [Matrix.one_apply, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne,
          (Fin.castSucc_lt_last _).ne']
    simp [leftVal, rightVal, homologyLeftMatrix, homologyRightMatrix, Matrix.map_one, h]
  | cons g w ih =>
    obtain ⟨h₁, h₂, h₃⟩ := inclLetter_values μ a g
    obtain ⟨i₁, i₂⟩ := ih (μ ∘ wordPerm [inclLetter g]) (moved [inclLetter g] μ a)
    have hμ : (μ ∘ wordPerm [inclLetter g]) ∘ Fin.castSucc =
        (μ ∘ Fin.castSucc) ∘ wordPerm [g] :=
      funext fun i => congrArg μ ((wordPerm_inclWord [g]).1 i)
    rw [List.map_cons, show inclLetter g :: w.map inclLetter = [inclLetter g] ++ w.map inclLetter
      from rfl, show g :: w = [g] ++ w from rfl, leftVal_append, rightVal_append, leftVal_append,
      rightVal_append, i₁, i₂, h₁, h₂, h₃, hμ, addStrand_mul, addStrand_mul]
    exact ⟨rfl, rfl⟩

end FurtherTheory.LinkAugmentation
