/-
The webs of cups and caps between strands.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.ThickWebs
import Canon.Lemmas.FoamCategories.Comparison.DiagramWords
import Canon.Lemmas.FoamCategories.Comparison.StageStepUnit
import Canon.Lemmas.FoamCategories.Invariance.FarTurns

/-!
# The webs of cups and caps between strands

A foamation sends the product of divided powers of a cup to one web: the label `n` passes each
strand behind the cup by a merge and a split, and then splits into the two labels of the cup.  A
cap merges its two labels to `n`, which passes the strands behind it in the same way.

* `FurtherTheory.ThickWebs.leadsTo_and_nonempty_iso`: words that lead through labels at most `n`.
* `FurtherTheory.ThickWebs.nonempty_cup_iso`, `FurtherTheory.ThickWebs.nonempty_cap_iso`: the webs
  of cups and caps.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat Diagram.Layered

namespace FurtherTheory.ThickWebs

variable {n : ℕ}

/-- A label `n` passes leftwards by a merge and a split for each strand. -/
theorem stageWord_passLeft : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n)))
    (τ : StageStates (passLeft pre q post)),
    stageWord (passLeft pre q post) τ = (q.zipIdx pre.length).flatMap fun z =>
      [.merge z.2, .split (z.2 + 1) z.1.reverse.label]
  | [], _, _, _ => rfl
  | z :: q, pre, post, τ => by
    rw [List.zipIdx_cons, List.flatMap_cons]
    refine (stageWord_append (passLeft (pre ++ [some z]) q post) _ τ).trans ?_
    rw [stageWord_passLeft q (pre ++ [some z]) post]
    simp [stageWord, TokenLayer.word, Piece.cup, Piece.cap]

/-- A label `n` passes rightwards by a merge and a split for each strand. -/
theorem stageWord_passRight : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n)))
    (τ : StageStates (passRight pre q post)),
    stageWord (passRight pre q post) τ = (q.zipIdx pre.length).reverse.flatMap fun z =>
      [.merge (z.2 + 1), .split z.2 z.1.label]
  | [], _, _, _ => rfl
  | z :: q, pre, post, τ => by
    rw [List.zipIdx_cons, List.reverse_cons, List.flatMap_append]
    refine (stageWord_append [_, _] (passRight (pre ++ [some z]) q post) τ).trans ?_
    rw [stageWord_passRight q (pre ++ [some z]) post]
    simp [stageWord, TokenLayer.word, Piece.cup, Piece.cap]

section Labels

variable {m : ℕ} {k : Type u} [CommRing k] {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- **A word that leads through labels at most `n` has the web of its thick rungs as image**, and
this web leads from the one object to the other. -/
theorem leadsTo_and_nonempty_iso (hΦ : IsFoamation n Φ) {w : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ}
    (hl : l.length = m) (hle : ∀ c ∈ l, c ≤ n) (h : wordLabels n w l = some l')
    {lam mu : Fin m → ℤ} (hlam : labelsWeight m l = lam)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) (nodeWord m w) = mu) :
    LeadsTo (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (thickWord (nodeWord m w) lam) ∧
      Nonempty ((completedFunctor Φ lam mu).obj (glDividedPower (k := k) _ lam mu hw) ≅
        (Idempotents.toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))
          (thickWord (nodeWord m w) lam) 0)) := by
  subst hlam
  obtain ⟨hb, -⟩ := wordBounded_nodeWord (M := n) le_rfl hl hle h
  refine ⟨?_, nonempty_dividedPower_iso hΦ _ _ _ hw hb⟩
  obtain ⟨ι, hι⟩ := hΦ.exists_isCoherent
  have e := (HasRetractOfDeg.thickWord_spec (FoamBaseChange.respectsRelations k) (nodeWord m w)
    (labelsWeight m l) hb).2
  rw [wordAct_plainWord, hw] at e
  have ht : IsBounded n mu := by
    have := hb.target
    rwa [wordAct_plainWord, hw] at this
  refine ⟨?_, ?_⟩
  · rw [hι.eraseObject_obj, hι.eraseObject_obj, e]
  · rw [hι.eraseObject_obj, weightLabels, if_pos ht]
    exact Option.some_ne_none _

end Labels

variable {k : Type u} [CommRing k] {s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The object of a word of strands that fits the stage is not zero: the empty web leads from it to
itself. -/
theorem leadsTo_nil (hΦ : IsFoamation n Φ) (u : List (Strand n)) (he : Even u.length)
    (hu : u.length ≤ 2 * s) :
    LeadsTo (Φ.obj (glWeight k (stageWeight s u))) (Φ.obj (glWeight k (stageWeight s u))) [] :=
  (leadsTo_and_nonempty_iso hΦ (w := []) (length_stageObject he hu)
    (fun _ => le_of_mem_stageObject _) rfl (lam := stageWeight s u) rfl
    (by simp [nodeWord, QuantumGroup.Udot.wtDiv])).1

/-- The thick rungs of a cup: the label `n` passes the strands behind the cup and splits. -/
theorem thickWord_cup (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 2 ≤ 2 * s) :
    thickWord (nodeWord (2 * s) (cupWord s p x q)) (stageWeight s (p ++ q)) =
      .split p.length x.label :: (q.zipIdx p.length).flatMap fun z =>
        [.merge z.2, .split (z.2 + 1) z.1.reverse.label] := by
  have hn : 0 < n := by have := x.colour_lt; omega
  refine (thickWord_cupWord hn s p x q (by omega)
    (length_stageObject (by simpa using he) (by simp; omega))
    (layerStateEquiv s (p, Piece.cup x, q) ())).trans ?_
  refine (stageWord_append (passLeft (p.map some) q _) [_] _).trans ?_
  rw [stageWord_passLeft]
  simp [stageWord, TokenLayer.word, Piece.cup]

/-- The thick rungs of a cap: the labels merge to `n`, which passes the strands behind the cap. -/
theorem thickWord_cap (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 2 ≤ 2 * s) :
    thickWord (nodeWord (2 * s) (capWord s p x q)) (stageWeight s (p ++ [x.reverse, x] ++ q)) =
      ((q.zipIdx p.length).reverse.flatMap fun z =>
        [.merge (z.2 + 1), .split z.2 z.1.label]) ++ [.merge p.length] := by
  have hn : 0 < n := by have := x.colour_lt; omega
  refine (thickWord_capWord hn s p x q (by omega)
    (length_stageObject (by simp; grind) (by simp; omega))
    (layerStateEquiv s (p, Piece.cap x, q) ())).trans ?_
  refine (stageWord_append [_] (passRight (p.map some) q _) _).trans ?_
  rw [stageWord_passRight]
  simp [stageWord, TokenLayer.word, Piece.cap]

/-- **The web of a cup**: the label `n` passes the strands behind the cup and splits. -/
theorem nonempty_cup_iso (hΦ : IsFoamation n Φ) (p : List (Strand n)) (x : Strand n)
    (q : List (Strand n)) (he : Even (p.length + q.length))
    (hs : p.length + q.length + 2 ≤ 2 * s) {lam mu : Fin (2 * s) → ℤ}
    (hlam : stageWeight s (p ++ q) = lam)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (cupWord s p x q)) =
      mu) :
    let a := Φ.obj (glWeight k lam)
    let b := Φ.obj (glWeight k mu)
    let W := .split p.length x.label :: (q.zipIdx p.length).flatMap fun z =>
      [.merge z.2, .split (z.2 + 1) z.1.reverse.label]
    LeadsTo a b W ∧
      Nonempty ((completedFunctor Φ lam mu).obj (glDividedPower (k := k) _ lam mu hw) ≅
        (Idempotents.toKaroubi _).obj (webSum a b W 0)) := by
  subst hlam
  intro a b W
  rw [show W = _ from (thickWord_cup p x q he hs).symm]
  exact leadsTo_and_nonempty_iso hΦ (length_stageObject (by simpa using he) (by simp; omega))
    (fun c => le_of_mem_stageObject _) (wordLabels_cupWord s p x q (by omega)) rfl hw

/-- **The web of a cap**: the labels merge to `n`, which passes the strands behind the cap. -/
theorem nonempty_cap_iso (hΦ : IsFoamation n Φ) (p : List (Strand n)) (x : Strand n)
    (q : List (Strand n)) (he : Even (p.length + q.length))
    (hs : p.length + q.length + 2 ≤ 2 * s) {lam mu : Fin (2 * s) → ℤ}
    (hlam : stageWeight s (p ++ [x.reverse, x] ++ q) = lam)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (capWord s p x q)) =
      mu) :
    let a := Φ.obj (glWeight k lam)
    let b := Φ.obj (glWeight k mu)
    let W := ((q.zipIdx p.length).reverse.flatMap fun z =>
      [.merge (z.2 + 1), .split z.2 z.1.label]) ++ [.merge p.length]
    LeadsTo a b W ∧
      Nonempty ((completedFunctor Φ lam mu).obj (glDividedPower (k := k) _ lam mu hw) ≅
        (Idempotents.toKaroubi _).obj (webSum a b W 0)) := by
  subst hlam
  intro a b W
  rw [show W = _ from (thickWord_cap p x q he hs).symm]
  exact leadsTo_and_nonempty_iso hΦ
    (length_stageObject (by simp; grind) (by simp; omega))
    (fun c => le_of_mem_stageObject _) (wordLabels_capWord s p x q (by omega)) rfl hw

/-- **The web of a circle**: a label `n` splits and merges again. -/
theorem nonempty_circle_iso (hΦ : IsFoamation n Φ) (x : Strand n) (hs : 1 ≤ s)
    (hw : stageWeight s ([] : List (Strand n)) + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) (capWord s [] x.reverse []) ++ nodeWord (2 * s) (cupWord s [] x [])) =
        stageWeight s ([] : List (Strand n))) :
    let a := Φ.obj (glWeight k (stageWeight s ([] : List (Strand n))))
    LeadsTo a a [.merge 0, .split 0 x.label] ∧
      Nonempty ((completedFunctor Φ _ _).obj (glDividedPower (k := k) _ _ _ hw) ≅
        (Idempotents.toKaroubi _).obj (webSum a a [.merge 0, .split 0 x.label] 0)) := by
  intro a
  have h₁ : wordLabels n (cupWord s [] x []) (stageObject s ([] : List (Strand n))) =
      some (stageObject s [x, x.reverse]) := wordLabels_cupWord s [] x [] (by simp; omega)
  have h₂ : wordLabels n (capWord s [] x.reverse []) (stageObject s [x, x.reverse]) =
      some (stageObject s ([] : List (Strand n))) := by
    simpa using wordLabels_capWord s [] x.reverse [] (by simp; omega)
  have h : wordLabels n (capWord s [] x.reverse [] ++ cupWord s [] x [])
      (stageObject s ([] : List (Strand n))) = some (stageObject s ([] : List (Strand n))) := by
    rw [wordLabels_append, h₁, Option.bind_some, h₂]
  have hc : wordAct (act (glRoot (2 * s))) (plainWord (nodeWord (2 * s) (cupWord s [] x [])))
      (stageWeight s ([] : List (Strand n))) = stageWeight s [x, x.reverse] :=
    (wordAct_plainWord _ _ _).trans (stageWeight_cup [] x [] (by simp) (by simp; omega))
  have e : thickWord (nodeWord (2 * s) (capWord s [] x.reverse []) ++
      nodeWord (2 * s) (cupWord s [] x [])) (stageWeight s ([] : List (Strand n))) =
      [.merge 0, .split 0 x.label] := by
    rw [thickWord_append, hc]
    have h₃ := thickWord_cup (s := s) [] x [] (by simp) (by simp; omega)
    have h₄ := thickWord_cap (s := s) [] x.reverse [] (by simp) (by simp; omega)
    simp at h₃ h₄
    rw [h₃, h₄]
    rfl
  rw [← e]
  revert hw
  rw [← nodeWord_append]
  intro hw
  exact leadsTo_and_nonempty_iso hΦ (length_stageObject (by simp) (by simp))
    (fun c => le_of_mem_stageObject _) h rfl hw

end FurtherTheory.ThickWebs

end
