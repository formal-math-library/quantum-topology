/-
Ways through solutions with one insertion on the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LetterCycle
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetMatrices

/-!
# Ways between the critical points on the neck of genus two

If the term on the neck is the same everywhere, then four solutions in a row start at all critical
points whose first two signs are the same.  So there is a way from each of them to each other one,
in both directions.

## Main results

* `FurtherProofs.PropertyP.exists_start_eq`
* `FurtherProofs.PropertyP.exists_isWayOut_of_forall_start`
-/

namespace FurtherProofs.PropertyP

variable {C : Type*} {start stop : C → Fin 3 → ℤˣ} {p q : Fin 3 → ℤˣ}
  (hC : ∀ c, start c 1 = start c 0 ∧ stop c = nextSigns 1 1 (start c))

include hC

/-- **Four solutions in a row** start at all critical points whose first two signs are the same. -/
theorem exists_start_eq {w : List C} (hw : IsWalk start stop p w q) (hn : 4 ≤ w.length)
    {r : Fin 3 → ℤˣ} (hr : r 1 = r 0) : ∃ c ∈ w, start c = r := by
  obtain ⟨z, rfl⟩ := exists_cyclePoint_eq hr
  refine hw.exists_start_eq injective_cyclePoint (fun c => ?_) hn z
  obtain ⟨z, hz⟩ := exists_cyclePoint_eq (hC c).1
  exact ⟨z, hz.symm, by rw [(hC c).2, ← hz, nextSigns_cyclePoint]⟩

/-- **There is a way outwards** between any two critical points whose first two signs are the same,
if solutions start at all of them. -/
theorem exists_isWayOut_of_forall_start (h : ∀ r : Fin 3 → ℤˣ, r 1 = r 0 → ∃ c, start c = r)
    (hp : p 1 = p 0) (hq : q 1 = q 0) (b : Bool) : ∃ w, IsWayOut start stop b p w q := by
  obtain ⟨z, rfl⟩ := exists_cyclePoint_eq hp
  obtain ⟨z', rfl⟩ := exists_cyclePoint_eq hq
  let M : Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ := fun p q =>
    if p 1 = p 0 ∧ q = nextSigns 1 1 p then 1 else 0
  have hM : ∀ z, M (cyclePoint z) (cyclePoint (z + 1)) = 1 := fun z =>
    if_pos ⟨by revert z; decide, (nextSigns_cyclePoint z).symm⟩
  obtain ⟨w, -, hw⟩ := exists_isWayOut (K := fun _ => True) (M := M) (pt := cyclePoint)
    (start := start) (stop := stop) (b := b) (z := z) (n := ((z' - z) * bif b then -1 else 1).val)
    (fun p q h1 => by
      obtain ⟨h2, rfl⟩ := (ite_ne_right_iff.1 h1).1
      obtain ⟨c, rfl⟩ := h p h2
      exact ⟨c, trivial, rfl, (hC c).2⟩) (by simp [outProduct, hM])
  refine ⟨w, ?_⟩
  rw [ZMod.natCast_zmod_val, mul_assoc] at hw
  cases b <;> simpa using hw

end FurtherProofs.PropertyP
