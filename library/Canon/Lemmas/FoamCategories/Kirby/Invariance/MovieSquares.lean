/-
Movies whose ways correspond around a region commute with region maps.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.PassSquares
import Canon.Lemmas.FoamCategories.Kirby.Invariance.Passes

/-!
# Movies around a region

Two movies of local moves go along two ways that correspond around a region, segment by segment
outside it and run by run inside.  The moves outside pass the region maps between corresponding
states, the runs are passes, so the movies agree up to a unit where neither vanishes.

## Main definitions

* `FoamCat.pieceStart`: where a piece begins in a way.

## Main results

* `FoamCat.eqUpToUnit_movie`: corresponding movies.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

/-- The number of segments before the piece number `n`. -/
def pieceStart {α : Type*} (ls : List (List α)) (n : ℕ) : ℕ := (ls.take n).flatten.length

variable {α : Type*} {ls : List (List α)}

/-- The next piece begins after this one. -/
theorem pieceStart_succ (n : ℕ) :
    pieceStart ls (n + 1) = pieceStart ls n + (ls[n]?.elim 0 List.length) := by
  rw [pieceStart, List.take_add_one, List.flatten_append, List.length_append, ← pieceStart]
  cases ls[n]? <;> simp

/-- The segments of a piece in the whole way. -/
theorem getElem?_piece {n t : ℕ} {x : List α} (hn : ls[n]? = some x) (ht : t < x.length) :
    ls.flatten[pieceStart ls n + t]? = x[t]? := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hn
  have e : ls = ls.take n ++ ls[n] :: ls.drop (n + 1) := by
    rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have e₁ : ls.flatten = (ls.take n).flatten ++ (ls[n] ++ (ls.drop (n + 1)).flatten) := by
    rw [← List.flatten_cons, ← List.flatten_append, ← e]
  rw [e₁, List.getElem?_append_right (by simp [pieceStart]), pieceStart, Nat.add_sub_cancel_left,
    List.getElem?_append_left ht]

/-- The pieces end within the way. -/
theorem pieceStart_le (n : ℕ) : pieceStart ls n ≤ ls.flatten.length := by
  conv_rhs => rw [← List.take_append_drop n ls, List.flatten_append, List.length_append]
  exact Nat.le_add_right _ _

variable {k : Type} [Field k] {n₀ b₀ b d d' : ℕ}

/-- A local move with a spanned window, an isomorphism where `Q` holds. -/
def IsMovieStep {S S' : List TowerStage} {hS : towerAfter n₀ S = b₀}
    {hS' : towerAfter n₀ S' = b₀} (pos : ℕ) (Q : Prop)
    (f : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S' hS') : Prop :=
  HasSpannedWindow pos f ∧
    ∃ (x y z x' y' z' : TowerStage) (m c : ℕ) (hB : towerAfter m [x, y, z] = c)
      (hB' : towerAfter m [x', y', z'] = c)
      (g : towerArrow k m [x, y, z] hB ⟶ towerArrow k m [x', y', z'] hB'),
      IsLift pos g f ∧ (Q → IsIso g)

/-- The window of a region in a tower. -/
theorem exists_window {lo d : ℕ} {S : List TowerStage} (h : lo + d ≤ S.length) :
    ∃ P W R, S = P ++ (W ++ R) ∧ P.length = lo ∧ W.length = d :=
  ⟨S.take lo, (S.drop lo).take d, (S.drop lo).drop d, by simp [List.take_append_drop],
    by simp; omega, by simp; omega⟩

variable {S S' : ℕ → List TowerStage} {hS : ∀ t, towerAfter n₀ (S t) = b₀}
  {hS' : ∀ t, towerAfter n₀ (S' t) = b₀}
  {f : ∀ t, towerArrow k n₀ (S t) (hS t) ⟶ towerArrow k n₀ (S (t + 1)) (hS (t + 1))}
  {f' : ∀ t, towerArrow k n₀ (S' t) (hS' t) ⟶ towerArrow k n₀ (S' (t + 1)) (hS' (t + 1))}

/-- **Movies along corresponding ways agree up to a unit**, if neither vanishes and the windows
of the passes are spanned on the second side. -/
theorem eqUpToUnit_movie {ps : List (List (ℕ × ℕ) × List (ℕ × ℕ))} {Q Q' : ℕ → Prop}
    (hd : 0 < d) (hd' : 0 < d')
    (hcorr : ∀ p ∈ ps, Corresponds b d d' p.1 p.2)
    (hmove : ∀ t s, (ps.map Prod.fst).flatten[t]? = some s → IsMovieStep (2 * s.1) (Q t) (f t))
    (hmove' : ∀ t s, (ps.map Prod.snd).flatten[t]? = some s → IsMovieStep (2 * s.1) (Q' t) (f' t))
    (hhead : ∀ t, (S (t + 1)).head? = (S t).head?)
    (hhead' : ∀ t, (S' (t + 1)).head? = (S' t).head?)
    (hlen : ∀ j, j < ps.length →
      2 * (b + d) + 1 ≤ (S (pieceStart (ps.map Prod.fst) j)).length ∧
      2 * (b + d') + 1 ≤ (S' (pieceStart (ps.map Prod.snd) j)).length)
    {E : ∀ j, towerArrow k n₀ (S (pieceStart (ps.map Prod.fst) j)) (hS _) ⟶
      towerArrow k n₀ (S' (pieceStart (ps.map Prod.snd) j)) (hS' _)}
    (hE : ∀ j ≤ ps.length, IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) (E j))
    (hspan : ∀ j (x y : List (ℕ × ℕ)), ps[j]? = some (x, y) →
      (∀ s ∈ y, b ≤ s.1 ∧ s.1 < b + d') → y ≠ [] →
      ∀ (P W W₂ R : List TowerStage) (l e : ℕ) (_ : towerAfter n₀ P = l)
        (hW : towerAfter l W = e) (hW₂ : towerAfter l W₂ = e)
        (g : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂),
        S' (pieceStart (ps.map Prod.snd) j) = P ++ (W ++ R) →
        S' (pieceStart (ps.map Prod.snd) j + y.length) = P ++ (W₂ ++ R) →
        P.length = 2 * b → W.length = 2 * d' + 1 → W₂.length = 2 * d' + 1 →
        ((∀ t < y.length, Q' (pieceStart (ps.map Prod.snd) j + t)) → IsIso g) →
        ∃ D : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂, ∀ u, ∃ a : k, u = a • D)
    (hne : seqComp (X := fun t => towerArrow k n₀ (S t) (hS t)) f
      (pieceStart (ps.map Prod.fst) ps.length) ≠ 0)
    (hne' : seqComp (X := fun t => towerArrow k n₀ (S' t) (hS' t)) f'
      (pieceStart (ps.map Prod.snd) ps.length) ≠ 0) :
    EqUpToUnit k
      (seqComp (X := fun t => towerArrow k n₀ (S t) (hS t)) f
        (pieceStart (ps.map Prod.fst) ps.length) ≫ E ps.length)
      (E 0 ≫ seqComp (X := fun t => towerArrow k n₀ (S' t) (hS' t)) f'
        (pieceStart (ps.map Prod.snd) ps.length)) := by
  have key := eqUpToUnit_pieces (k := k) (X := fun t => towerArrow k n₀ (S t) (hS t))
    (X' := fun t => towerArrow k n₀ (S' t) (hS' t)) f f' E
    (fun j => (ps.map Prod.fst)[j]?.elim 0 List.length)
    (fun j => (ps.map Prod.snd)[j]?.elim 0 List.length)
    pieceStart_succ pieceStart_succ rfl rfl ps.length hne hne' ?_
  · refine key.trans (.of_eq ?_)
    show 𝟙 _ ≫ E 0 ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    exact congrArg (E 0 ≫ ·) (Category.id_comp _)
  intro j hj hnz hnz'
  obtain ⟨x, y, hxy⟩ : ∃ x y, ps[j]? = some (x, y) := ⟨_, _, List.getElem?_eq_getElem hj⟩
  have hx : (ps.map Prod.fst)[j]? = some x := by simp [hxy]
  have hy : (ps.map Prod.snd)[j]? = some y := by simp [hxy]
  have hE₀ := hE j hj.le
  have hE₁ := hE (j + 1) hj
  rcases hcorr _ (List.mem_of_getElem? hxy) with ⟨s, hs, rfl, rfl⟩ | ⟨hx₀, hy₀, hin, hin'⟩
  · -- one move outside
    have m₀ := hmove _ s (by simpa using getElem?_piece hx (t := 0) (by simp))
    have m₀' := hmove' _ (moveLevel b d d' s) (by simpa using getElem?_piece hy (t := 0) (by simp))
    have hlen₁ : pieceStart (ps.map Prod.fst) (j + 1) = pieceStart (ps.map Prod.fst) j + 1 := by
      simp [pieceStart_succ, hxy]
    have hlen₁' : pieceStart (ps.map Prod.snd) (j + 1) = pieceStart (ps.map Prod.snd) j + 1 := by
      simp [pieceStart_succ, hxy]
    have one : ∀ {T : ℕ → List TowerStage} {hT : ∀ t, towerAfter n₀ (T t) = b₀}
        (F : ∀ t, towerArrow k n₀ (T t) (hT t) ⟶ towerArrow k n₀ (T (t + 1)) (hT (t + 1)))
        (q q₁ L : ℕ) (_ : L = 1) (e : q₁ = q + L) (e' : q₁ = q + 1),
        seqComp (X := fun t => towerArrow k n₀ (T (q + t)) (hT (q + t))) (fun t => F (q + t)) L ≫
            eqToHom (congrArg (fun t => towerArrow k n₀ (T t) (hT t)) e.symm) =
          F q ≫ eqToHom (congrArg (fun t => towerArrow k n₀ (T t) (hT t)) e'.symm) := by
      intro T hT F q q₁ L hL e e'
      subst hL e
      exact congrArg (· ≫ _) (Category.id_comp _)
    rw [← Category.assoc]
    erw [one f _ _ _ (by simp [hxy]) (pieceStart_succ j) hlen₁,
      one f' _ _ _ (by simp [hxy]) (pieceStart_succ j) hlen₁']
    revert hE₁
    generalize E (j + 1) = G
    revert G
    generalize pieceStart (ps.map Prod.fst) (j + 1) = q₁ at hlen₁
    generalize pieceStart (ps.map Prod.snd) (j + 1) = q₁' at hlen₁'
    subst hlen₁ hlen₁'
    intro G hG
    simp only [eqToHom_refl, Category.comp_id]
    refine hE₀.eqUpToUnit_move hG m₀.1 m₀'.1 (hhead _) (hhead' _) ?_
    simp only [moveLevel]
    rcases hs with hs | hs
    · exact Or.inl ⟨by omega, by rw [if_pos hs]⟩
    · exact Or.inr ⟨by omega, by rw [if_neg (by omega)]; omega⟩
  · -- a pass
    have hlen₁ : pieceStart (ps.map Prod.fst) (j + 1) =
        pieceStart (ps.map Prod.fst) j + x.length := by simp [pieceStart_succ, hxy]
    have hlen₁' : pieceStart (ps.map Prod.snd) (j + 1) =
        pieceStart (ps.map Prod.snd) j + y.length := by simp [pieceStart_succ, hxy]
    have pass : ∀ {T : ℕ → List TowerStage} {hT : ∀ t, towerAfter n₀ (T t) = b₀}
        (F : ∀ t, towerArrow k n₀ (T t) (hT t) ⟶ towerArrow k n₀ (T (t + 1)) (hT (t + 1)))
        {R : ℕ → Prop} {sel : List (List (ℕ × ℕ))} {e z : ℕ} {w : List (ℕ × ℕ)},
        sel[j]? = some w →
        (∀ t s, sel.flatten[t]? = some s → IsMovieStep (2 * s.1) (R t) (F t)) →
        (∀ s ∈ w, b ≤ s.1 ∧ s.1 < b + e) → 2 * (b + e) + 1 ≤ (T (pieceStart sel j)).length →
        z = w.length →
        ∃ (P W W₂ Q : List TowerStage) (l c : ℕ) (_ : towerAfter n₀ P = l)
          (hW : towerAfter l W = c) (hW₂ : towerAfter l W₂ = c)
          (g : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂),
          T (pieceStart sel j) = P ++ (W ++ Q) ∧ T (pieceStart sel j + z) = P ++ (W₂ ++ Q) ∧
          P.length = 2 * b ∧ W.length = 2 * e + 1 ∧ W₂.length = 2 * e + 1 ∧
          IsLift (2 * b) g (seqComp (X := fun t => towerArrow k n₀ (T (pieceStart sel j + t))
            (hT _)) (fun t => F (pieceStart sel j + t)) z) ∧
          ((∀ t < w.length, R (pieceStart sel j + t)) → IsIso g) := by
      intro T hT F R sel e z w hw hF hin hl hz
      subst hz
      obtain ⟨P, W, Q, eT, hP, hWl⟩ := exists_window (lo := 2 * b) (d := 2 * e + 1)
        (S := T (pieceStart sel j)) (by omega)
      obtain ⟨W₂, hW₂, g, hl₂, eT₂, hg, hiso⟩ := exists_passWindow (k := k)
        (S := fun t => T (pieceStart sel j + t)) (hS := fun t => hT _)
        (f := fun t => F (pieceStart sel j + t)) (Q := fun t => R (pieceStart sel j + t))
        (pos := fun t => (w[t]?).elim 0 fun s => 2 * s.1) eT rfl rfl w.length fun t ht => by
          obtain ⟨-, a₁, a₂, a₃, a₁', a₂', a₃', m, c, hB, hB', g, hg, hQ⟩ :=
            hF _ w[t] ((getElem?_piece hw ht).trans (List.getElem?_eq_getElem ht))
          have := hin _ (List.getElem_mem ht)
          simp only [List.getElem?_eq_getElem ht, Option.elim_some]
          exact ⟨by omega, by omega, a₁, a₂, a₃, a₁', a₂', a₃', m, c, hB, hB', g, hg, hQ⟩
      rw [hP] at hg
      exact ⟨P, W, W₂, Q, _, _, rfl, rfl, hW₂, g, eT, eT₂, hP, hWl, hl₂.trans hWl, hg, hiso⟩
    obtain ⟨P, W, W₂, Q₁, l, c, hP, hW, hW₂, g, eW, eW₂, hlP, hlW, hlW₂, hg, hiso⟩ :=
      pass f (z := (ps.map Prod.fst)[j]?.elim 0 List.length) hx hmove hin (hlen j hj).1
        (by simp [hxy])
    obtain ⟨P', W', W₂', Q₂, l', c', hP', hW', hW₂', g', eW', eW₂', hlP', hlW', hlW₂', hg', hiso'⟩ :=
      pass f' (z := (ps.map Prod.snd)[j]?.elim 0 List.length) hy hmove' hin' (hlen j hj).2
        (by simp [hxy])
    have hs := hspan j x y hxy hin' hy₀ P' W' W₂' Q₂ l' c' hP' hW' hW₂' g' eW'
      (by simpa [hxy] using eW₂') hlP' hlW' hlW₂' hiso'
    revert hE₁
    generalize E (j + 1) = G
    revert G
    generalize hp₁ : pieceStart_succ (ls := ps.map Prod.fst) j = u₁
    generalize hp₁' : pieceStart_succ (ls := ps.map Prod.snd) j = u₁'
    clear hp₁ hp₁'
    generalize pieceStart (ps.map Prod.fst) (j + 1) = q₁ at u₁ hlen₁
    generalize pieceStart (ps.map Prod.snd) (j + 1) = q₁' at u₁' hlen₁'
    subst u₁ u₁'
    intro G hG
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hE₀.eqUpToUnit_pass hG hg hg' (by omega) (by omega) (by omega) (by omega) hnz hnz' hs

end FoamCat

end
