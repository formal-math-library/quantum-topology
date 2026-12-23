/-
Drawn webs and the words of the 2-category of all enhanced sl2 webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Drawing
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Stacking

/-!
# Drawn webs are 1-morphisms

The 1-morphisms of `FoamCat.Sl2.AllWebs` are words of changes of heights. Rows of heights that are
constant far below and above are given by such a word, so every planar web between two sequences of
labels is one.

* `FoamCat.Sl2.exists_rows`: rows of heights are given by a word.
* `FoamCat.Sl2.ladderWord`, `FoamCat.Sl2.exists_level_ladderWord`: the strands of a sequence of
  labels.
* `FoamCat.Sl2.exists_word`: **every planar web is given by a word.**
-/

open Skein PresentedBicategory FoamCat.Sl2.AllWebs Function

namespace FoamCat.Sl2

variable {W : ℤ → ℤ → ℤ} {h h₁ : Level} {m : ℕ}

/-- **Rows of heights are given by a word**, whose letters are the changes from one row to the next
one below it. -/
theorem exists_rows (hW : ∀ N, IsClose (W N) (W (N + 1))) (hh : ∀ N, 0 ≤ N → W N = h)
    (hh₁ : ∃ R : ℤ, ∀ N ≤ R, W N = h₁) : ∃ (u : List Row) (n : ℤ),
      wordAct Row.act u (some h) = some h₁ ∧ ∀ N i, W N i = height h u (i, N + n) := by
  have key (n : ℕ) : ∃ u : List Row, wordAct Row.act u (some h) = some (W (-n)) ∧
      ∀ N ≥ -(n : ℤ), ∀ i, W N i = height h u (i, N + n) := by
    induction n with
    | zero =>
      refine ⟨[], congrArg some (hh _ (by simp)).symm, fun N hN i => ?_⟩
      rw [hh N (by simpa using hN)]
      simp [height]
    | succ n ih =>
      obtain ⟨u, hu, hu'⟩ := ih
      have hn : IsClose (W (-(n + 1 : ℕ))) (W (-n)) := by
        have := hW (-(n + 1 : ℕ))
        rwa [show -((n + 1 : ℕ) : ℤ) + 1 = -n by push_cast; ring] at this
      let r : Row := .ofSupportFinite (fun i => W (-(n + 1 : ℕ)) i - W (-n) i)
        (hn.finite.subset fun i hi => sub_ne_zero.1 hi)
      have hr (i : ℤ) : W (-n) i + r i = W (-(n + 1 : ℕ)) i := add_sub_cancel _ _
      refine ⟨r :: u, ?_, fun N hN i => ?_⟩
      · rw [wordAct_cons, hu, Row.act, if_pos, funext hr]
        intro i
        rw [hr, hr, hr]
        refine ⟨(hn.natAbs_le i).1, (hn.natAbs_le i).2.1, ?_⟩
        simpa using (hn.natAbs_le (i + 1)).2.2
      · obtain rfl | hN : N = -(n + 1 : ℕ) ∨ -(n : ℤ) ≤ N := by omega
        · have := hu' (-n) le_rfl i
          rw [← hr, this]
          simp [height]
          ring
        · rw [hu' N hN i, height, height]
          simp only
          rw [show (N + (n + 1 : ℕ)).toNat = (N + n).toNat + 1 by omega, List.drop_succ_cons]
  obtain ⟨R, hR⟩ := hh₁
  obtain ⟨u, hu, hu'⟩ := key R.natAbs
  have hR' : W (-R.natAbs) = h₁ := hR _ (by omega)
  refine ⟨u, R.natAbs, hR' ▸ hu, fun N i => ?_⟩
  rcases le_total (-(R.natAbs : ℤ)) N with hN | hN
  · exact hu' N hN i
  · rw [hR N (by omega), ← hR', hu' _ le_rfl i, height, height]
    simp only
    rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonpos (by omega)]

/-- The strands of a sequence of labels: there is none at an upright labelled `0`. -/
def ladderWord (ℓ : Labels m) : List webSignature.Colour :=
  (List.ofFn ℓ).filterMap fun c : Fin 3 => if h : c = 0 then none else
    some ⟨(c : ℕ), Nat.cast_ne_zero.2 fun h' => h (Fin.ext h'), by
      rw [Nat.abs_cast]
      have := c.2
      omega⟩

/-- The labels of the strands of a sequence of labels. -/
theorem wordLabels_ladderWord (ℓ : Labels m) :
    wordLabels (ladderWord ℓ) = (List.ofFn fun s => ((ℓ s : ℕ) : ℤ)).filter (· ≠ 0) := by
  rw [show (fun s => ((ℓ s : ℕ) : ℤ)) = (fun c : Fin 3 => ((c : ℕ) : ℤ)) ∘ ℓ from rfl,
    ← List.map_ofFn, ladderWord]
  induction List.ofFn ℓ with
  | nil => rfl
  | cons c l ih =>
    by_cases hc : c = 0
    · simpa [hc] using ih
    · rw [List.filterMap_cons_some (dif_neg hc), List.map_cons, List.filter_cons_of_pos (by simpa),
        ← ih]
      rfl

/-- Strands labelled `0` may be left out. -/
theorem exists_level_filter (t : List ℤ) {X : ℤ → ℤ} (hX : StrictMono X) :
    ∃ Y, StrictMono Y ∧ X 0 ≤ Y 0 ∧ level Y (t.filter (· ≠ 0)) = level X t := by
  induction t generalizing X with
  | nil => exact ⟨X, hX, le_rfl, rfl⟩
  | cons c t ih =>
    have h₁ : X 0 < X (0 + 1) := hX (by omega)
    obtain ⟨Y, hY, h, e⟩ := ih (X := fun k => X (k + 1)) fun _ _ h => hX (by omega)
    by_cases hc : c = 0
    · refine ⟨Y, hY, h₁.le.trans h, ?_⟩
      funext i
      simp [hc, level_cons, ← e]
    · refine ⟨fun k => if k ≤ 0 then X k else Y (k - 1), ?_, by simp, ?_⟩
      · refine strictMono_int_of_lt_succ fun k => ?_
        split_ifs
        · exact hX (by omega)
        · obtain rfl : k = 0 := by omega
          exact h₁.trans_le h
        · omega
        · exact hY (by omega)
      · funext i
        rw [List.filter_cons_of_pos (by simpa using hc), level_cons, level_cons, ← e]
        refine congrArg₂ _ (by simp) (level_congr fun k _ => ?_)
        rw [if_neg (by omega), add_sub_cancel_right]

/-- The heights are sums of the labels on the left. -/
theorem level_ofFn (f : Fin m → ℤ) (X : ℤ → ℤ) (i : ℤ) :
    level X (List.ofFn f) i = ∑ s : Fin m with X s.1 ≤ i, f s := by
  rw [Finset.sum_filter]
  induction m generalizing X with
  | zero => simp
  | succ m ih => simp [List.ofFn_succ, level_cons, ih, Fin.sum_univ_succ]

/-- **The heights of a sequence of labels** are those of its strands. -/
theorem exists_level_ladderWord (ℓ : Labels m) :
    ∃ X, StrictMono X ∧ level X (wordLabels (ladderWord ℓ)) = labelLevel ℓ := by
  obtain ⟨X, hX, -, h⟩ := exists_level_filter (List.ofFn fun s => ((ℓ s : ℕ) : ℤ))
    (X := fun k => k + 1) fun _ _ h => by simpa using h
  refine ⟨X, hX, ?_⟩
  rw [wordLabels_ladderWord, h]
  funext i
  rw [level_ofFn, labelLevel, labelSum]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun _ _ => rfl
  omega

/-- **Every planar web is given by a word.** The ends below are at the positions `Y`, those above at
the positions `X`. -/
theorem exists_word {s t : List webSignature.Colour} (d : webSignature.Web s t) {Y X : ℤ → ℤ}
    {η θ : ℝ ≃o ℝ} (hY : StrictMono Y) (hX : StrictMono X) (hη : ∀ k : ℤ, η (Y k) = k)
    (hθ : ∀ k : ℤ, θ (X k) = k) : ∃ (u : List Row) (n : ℤ) (φ : ℂ ≃ₜ ℂ),
      wordAct Row.act u (some (level X (wordLabels t))) = some (level Y (wordLabels s)) ∧
        IsDrawnBy s t d.1 Y X η θ (fun N i => height (level X (wordLabels t)) u (i, N + n)) φ := by
  obtain ⟨W, φ, h⟩ := exists_isDrawnBy d hY hX hη hθ
  obtain ⟨u, n, hu, e⟩ := exists_rows h.isClose h.top h.bottom
  refine ⟨u, n, φ, hu, ?_⟩
  convert h using 1
  funext N i
  exact (e N i).symm

end FoamCat.Sl2
