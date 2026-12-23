/-
The value at the hump without framing.
-/
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.Rationality.Final
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.PlatAssociator
import Canon.Lemmas.StrandChord.PlatHump

/-!
# The value at the hump without framing

The chords of the hump lie on its one move of brackets, `Φ^{1,2,3}` on four columns that are
joined by caps above and by cups below.  Without framing its closure is the closure of the zigzag.

## Main results

* `Kontsevich.ParenthesizedDiagram.toReduced_humpValue`: the unframed value at the hump is the plat
  closure of the braid of the hump.
* `Kontsevich.ParenthesizedDiagram.toReduced_humpValue_eq`: it does not depend on the associator.
* `Kontsevich.ParenthesizedDiagram.toReduced_humpValue_eq_integral_hump`: over `ℂ` it is the
Kontsevich
  integral of the hump.
-/

open StrandChord StrandChord.CompletedChordAlgebra
open ChordDiagram (Space)

namespace Kontsevich.ParenthesizedDiagram

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The column of a point of a cut of the hump: the first three cuts count from the left, the two
points of the last one are the outer columns. -/
private def column (x : ℕ × ℕ) : Fin 4 :=
  if x = (4, 1) then 3 else ⟨x.2 % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The strand through the point `i` of the cut above the move of brackets of the hump. -/
private def onMove (i : Fin 4) : hump.Strand :=
  ⟨(2, (i : ℕ)), by revert i; decide⟩

/-- The points of the hump joined into the columns, from the top downwards. -/
private theorem glue_composite_hump (Φ : CompletedChordAlgebra R (Fin 3)) :
    glue R (fun s : hump.Strand => (column s.1, 10 - s.1.1)) (fun _ => false)
        (List.ofFn (hump.levelValue Φ)).prod =
      pull R ![none, some 0, some 1, some 2] Φ := by
  have e : List.ofFn (hump.levelValue Φ) =
      [hump.levelValue Φ ⟨0, by decide⟩, hump.levelValue Φ ⟨1, by decide⟩,
        hump.levelValue Φ ⟨2, by decide⟩, hump.levelValue Φ ⟨3, by decide⟩,
        hump.levelValue Φ ⟨4, by decide⟩] := rfl
  have e1 : ∀ (j : Fin hump.levels.length), Level.Shape.value Φ hump.levels[j] = 1 →
      hump.levelValue Φ j = 1 := fun j hj => by rw [levelValue, hj, map_one]
  rw [e, e1 ⟨0, _⟩ rfl, e1 ⟨1, _⟩ rfl, e1 ⟨3, _⟩ rfl, e1 ⟨4, _⟩ rfl]
  simp only [List.prod_cons, List.prod_nil, one_mul, mul_one]
  have hp : Function.Injective fun s : hump.Strand => (column s.1, 10 - s.1.1) := by
    unfold Function.Injective column; decide
  have hc : (Level.Shape.cabling 1 1 1 1 : Fin 4 → Option (Fin 3)) =
      ![none, some 0, some 1, some 2] := funext (by decide)
  have h2 : hump.levelValue Φ ⟨2, by decide⟩ =
      pull R (fun s : hump.Strand => if h : s.1.1 = 2 ∧ s.1.2 < 4 then
        some (⟨s.1.2, h.2⟩ : Fin 4) else none) (pull R ![none, some 0, some 1, some 2] Φ) := by
    rw [← hc]
    rfl
  rw [h2, glue_pull_of_injective (e := onMove) (by unfold onMove; decide) hp]
  have hq : ∀ i : Fin 4, ((column (onMove i).1, 10 - (onMove i).1.1) : Fin 4 × ℕ) = (i, 8) := by
    unfold onMove column; decide
  simp only [hq]
  rw [glue_self]

/-- **The unframed value at the hump is the closure of the zigzag.** -/
theorem toReduced_humpValue_eq_zigzag (Φ : CompletedChordAlgebra R (Fin 3)) :
    Space.Completed.toReduced R 1 (humpValue Φ) =
      Space.Completed.toReduced R 1 (circleClosure R (zigzag R Φ)) := by
  funext d
  apply Subtype.ext
  rw [Space.Completed.toReduced_apply, Space.Completed.toReduced_apply, circleClosure_apply]
  show Space.toReduced R 1 (ChordAlgebra.closures R _ _ _) = _
  rw [composite, component_glue]
  set Y := GradedCompletion.component (ChordAlgebra.degreePart R hump.Strand) d
    (List.ofFn (hump.levelValue Φ)).prod with hY
  -- to the four columns
  let o : Fin 1 → List (Fin 4) := fun _ => [1, 2, 3, 0]
  let r : Fin 4 → Bool := ![true, false, true, false]
  have ho : ∀ s i, s ∈ o i ↔ (fun _ : Fin 4 => (0 : Fin 1)) s = i := fun s i =>
    ⟨fun _ => Subsingleton.elim _ _, fun _ => by fin_cases s <;> simp [o]⟩
  have hnd : ∀ i, (o i).Nodup := fun i => by decide
  have hp : Function.Injective fun s : hump.Strand => (column s.1, 10 - s.1.1) := by
    unfold Function.Injective column; decide
  have hq : Function.Injective fun s : hump.Strand =>
      (column s.1, if hump.isUp s.1 then s.1.1 else 10 - s.1.1) := by
    unfold Function.Injective column; decide
  have hcol : ChordAlgebra.closures R hump.componentOf hump.strandsAlong
      (ChordAlgebra.glue R (fun s => (s, 0)) (fun s => hump.isUp s.1) Y) =
      ChordAlgebra.closures R (fun _ : Fin 4 => (0 : Fin 1)) o
        (ChordAlgebra.glue R (fun s => (s, 0)) r
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) d
            (pull R ![none, some 0, some 1, some 2] Φ))) := by
    rw [← glue_composite_hump Φ, component_glue, ← hY,
      ChordAlgebra.glue_glue R hp (fun a b h => (Prod.mk.inj h).1) (fun _ => false) r hq
        (t := fun s => hump.isUp s.1) (fun _ => rfl) (by unfold column; decide)
        (by unfold column; decide)]
    refine (ChordAlgebra.closures_glue R (comp' := fun _ : Fin 4 => (0 : Fin 1))
      (fun s => ?_) (fun s => (ho s _).mpr rfl) hq _ (fun _ => Subsingleton.elim _ _) ?_ Y).symm
    · rw [Subsingleton.elim (hump.componentOf s) 0]
      revert s; decide
    · intro a b _
      rw [Subsingleton.elim (hump.componentOf a) 0]
      revert a b; unfold column; decide
  rw [hcol, component_pull]
  refine (congrArg (Space.toReduced R 1)
    (ChordAlgebra.closures_glue_pull_eq_closure_zigzag R (o := o) ⟨3, rfl⟩ rfl rfl rfl _)).trans ?_
  unfold zigzag
  rw [component_glue]

/-- **The unframed value at the hump is the plat closure of the braid of the hump.** -/
theorem toReduced_humpValue (hΦ : IsAssociator R Φ) :
    Space.Completed.toReduced R 1 (humpValue Φ) =
      Plat.comb hΦ Plat.humpWord (![0] : Fin 1 → Fin 2) :=
  (toReduced_humpValue_eq_zigzag Φ).trans (Plat.comb_humpWord hΦ).symm

/-- The unframed value at the hump does not depend on the associator. -/
theorem toReduced_humpValue_eq {Φ' : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ)
    (hΦ' : IsAssociator R Φ') :
    Space.Completed.toReduced R 1 (humpValue Φ') = Space.Completed.toReduced R 1 (humpValue Φ) := by
  rw [toReduced_humpValue hΦ', toReduced_humpValue hΦ, Plat.comb_eq hΦ hΦ']

/-- Over `ℂ` the unframed value at the hump is, for every associator, the Kontsevich integral of
the hump. -/
theorem toReduced_humpValue_eq_integral_hump {Ψ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΨ : IsAssociator ℂ Ψ) :
    Space.Completed.toReduced ℂ 1 (humpValue Ψ) = integral Kontsevich.hump := by
  rw [toReduced_humpValue_eq kzAssociator_isAssociator hΨ, toReduced_humpValue
    kzAssociator_isAssociator,
    integral_hump_eq_comb kzAssociator_isAssociator]
  rfl

end Kontsevich.ParenthesizedDiagram
