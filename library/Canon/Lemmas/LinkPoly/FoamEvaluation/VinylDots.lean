/-
Multiplication by a variable, on the values of a word and on its foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EdgeDots
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylMatrices

/-!
# Variables as dots

A variable multiplies the values of a word by a coordinate of the first or of the lowest level,
and below a prefix by a coordinate of the level under the prefix.  In the drawn closure of a
braid word whose thick edges read the word, that level is one of the levels of the drawing, so the
variable is a dot on a segment.

* `GlFoam.Vinyl.wordEval_variable_smul`, `GlFoam.Vinyl.wordEval_consMap_mul`: the values.
* `GlFoam.BraidDrawing.exists_level_prefix`: the level under a prefix.
* `GlFoam.BraidDrawing.exists_variableDot`: the dot of a variable under a prefix.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open MvPolynomial

namespace Vinyl

variable {k : ℕ} {K : Type*}

/-- The factor of the variable `x` under the prefix `u` of `u ++ v`: a coordinate of the level
under `u`, or of the lowest level. -/
def variableFactor (u v : List ℕ) (x : Fin k ⊕ Fin k) (y : Fin k → K) (bs : List Bool) : K :=
  Sum.elim (bottomLevel u y bs) (bottomLevel (u ++ v) y bs) x

/-- One more letter in front moves the factor down by its choice. -/
theorem variableFactor_cons (a : ℕ) (u v : List ℕ) (x : Fin k ⊕ Fin k) (y : Fin k → K)
    (bs : List Bool) :
    variableFactor (a :: u) v x y bs =
      variableFactor u v x (crossLevel a (bs.headD false) y) bs.tail := by
  cases x <;> rfl

variable [CommRing K] [Algebra ℚ K]

/-- A variable multiplies the values by its factor. -/
theorem wordEval_variable_smul (v : List ℕ) (x : Fin k ⊕ Fin k) (y : Fin k → K) (bs : List Bool)
    (m : bottSamelson k v) :
    wordEval v y bs ((X x : Sides k) • m) = variableFactor [] v x y bs * wordEval v y bs m := by
  rw [isPointEval_wordEval v y bs, aeval_X]
  cases x <;> rfl

/-- A map that multiplies values does so below one more letter, at the level under it. -/
theorem wordEval_consMap_mul {a : ℕ} (h : a + 1 < k) {v : List ℕ}
    {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v}
    {c : (Fin k → K) → List Bool → K}
    (hf : ∀ y bs m, wordEval v y bs (f m) = c y bs * wordEval v y bs m)
    (y : Fin k → K) (bs : List Bool) (m : bottSamelson k (a :: v)) :
    wordEval (a :: v) y bs (consMap h f m) =
      c (crossLevel a (bs.headD false) y) bs.tail * wordEval (a :: v) y bs m := by
  rw [wordEval_consMap, wordEval_cons v h, thickEval_apply, thickEval_apply]
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hf]
  ring

/-- The level under a prefix of the present letters. -/
theorem exists_level_prefix : ∀ {n : ℕ} (pos : Fin n → ℕ) (wd : Fin n → Bool),
    (∀ c, pos c + 1 < k) → ∀ u v, presentLetters pos wd = u ++ v →
    ∃ l : Fin (n + 1), ∀ {C : Type} [DecidableEq C] (a : Fin (n + 1) → Fin k → C),
      (∀ c, IsStep pos wd c (a c.castSucc) (a c.succ)) →
        bottomLevel u (a 0) (choicesOf wd a) = a l
  | _, _, _, _, [], _, _ => ⟨0, fun _ _ => rfl⟩
  | 0, pos, wd, _, b :: u, v, h => by simp [presentLetters] at h
  | n + 1, pos, wd, hp, b :: u, v, h => by
    rw [presentLetters_succ] at h
    cases hw : wd 0
    · simp only [hw, Bool.false_eq_true, if_false] at h
      obtain ⟨l, hl⟩ := exists_level_prefix (fun c => pos c.succ) (fun c => wd c.succ)
        (fun c => hp c.succ) (b :: u) v h
      refine ⟨l.succ, fun a ha => ?_⟩
      have h0 := ha 0
      simp [IsStep, hw] at h0
      rw [choicesOf_succ, if_neg (by simp [hw]), ← h0]
      simpa only [Fin.succ_zero_eq_one] using hl (fun i => a i.succ) fun c => ha c.succ
    · simp only [hw, if_true, List.cons_append, List.cons.injEq] at h
      obtain ⟨l, hl⟩ := exists_level_prefix (fun c => pos c.succ) (fun c => wd c.succ)
        (fun c => hp c.succ) u v h.2
      refine ⟨l.succ, fun a ha => ?_⟩
      have h0 := ha 0
      rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
      have e := h0.eq_crossLevel (hp 0) hw
      rw [choicesOf_succ, if_pos hw, ← h.1, bottomLevel, List.headD_cons, List.tail_cons, ← e]
      simpa only [Fin.succ_zero_eq_one] using hl (fun i => a i.succ) fun c => ha c.succ

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (N : ℕ) (r : (diagram w).State)

/-- **A variable is a dot.**  Under the prefix `u` of the thick edges `u ++ v` a variable is a dot
of degree two, which multiplies the entry of a colouring by the factor of the variable at its
choices. -/
theorem exists_variableDot {u v : List ℕ} (h : wideWord w r = u ++ v) (x : Fin m ⊕ Fin m) :
    ∃ e, IsMatrixOfDegree 2 (dotMatrix (Γ := (diagram w).resolution r) N e) ∧
      ∀ (g : ColouringFunction N ((diagram w).resolution r)) (a : LevelColouring w N r),
        Matrix.vecMul g (dotMatrix N e) (levelColouringEquiv w N r a) =
          g (levelColouringEquiv w N r a) *
            variableFactor u v x
              (fun p => algebraMap (MvPolynomial (Fin N) ℚ) _ (X (a.1 0 p)))
              (toChoice w N r a).1.2 := by
  obtain ⟨l, hl⟩ := exists_level_prefix (fun c => (w.get c).1.1) (wide w r) (letter_lt w) u v h
  obtain ⟨e, he, hval⟩ := exists_levelDot w N r (Sum.elim (fun _ => l) (fun _ => 0) x)
    (Sum.elim id id x)
  refine ⟨e, he, fun g a => ?_⟩
  rw [hval]
  congr 1
  show _ = variableFactor u v x ((fun i => algebraMap (MvPolynomial (Fin N) ℚ)
    (FractionRing (MvPolynomial (Fin N) ℚ)) (X i)) ∘ a.1 0) _
  have hc : bottomLevel (u ++ v) (a.1 0) (toChoice w N r a).1.2 = a.1 0 :=
    (congrArg (fun W => bottomLevel W (a.1 0) (toChoice w N r a).1.2) h).symm.trans
      (toChoice w N r a).2.2.1
  rcases x with p | p
  · simp only [variableFactor, Sum.elim_inl, comp_bottomLevel, Function.comp_apply]
    rw [show bottomLevel u (a.1 0) (toChoice w N r a).1.2 = a.1 l from
      hl a.1 fun c => (isStep_iff w N r c _ _).2 (a.2.2 c)]
    rfl
  · simp only [variableFactor, Sum.elim_inr, comp_bottomLevel, Function.comp_apply]
    rw [show bottomLevel (u ++ v) (a.1 0) (toChoice w N r a).1.2 = a.1 0 from hc]
    rfl

end BraidDrawing

end GlFoam
