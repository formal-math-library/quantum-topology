/-
The signs of the edges of a cube are unique up to a sign attached to each state.
-/
import Canon.Lemmas.Khovanov.BigonCube
import Canon.Lemmas.Khovanov.CubeCommutes
import Canon.Lemmas.Khovanov.CubeRelabel
import Mathlib.Tactic.LinearCombination

/-!
# Signs of a cube up to gauge

The differential of a cube of circles needs a sign on every edge of the cube, such that the two
ways around every square have opposite signs.  Any two such sign assignments differ by a gauge:
there is a sign `η s` for every state `s` such that the two signs of the edge from `s` to `s'`
differ by the factor `η s * η s'`.

## Main results

* `KhovanovB.CubeGauge.exists_potential`: a sign on every edge of the cube whose two products
  around every square agree is of the form `η s * η s'`.
* `KhovanovB.CubeGauge.exists_gauge`: signs whose two products around every square are opposite
  differ from the standard signs `KhovanovB.CubeCommutes.edgeSign` by a gauge.
* `KhovanovB.CubeGauge.exists_gauge_face`: the standard signs of a larger cube, restricted to a
  face, differ from the standard signs of the face by a gauge.
-/

namespace KhovanovB

namespace CubeGauge

open Function CubeCommutes ReidemeisterII

section Potential

variable {n : ℕ}

/-- A sign on every edge of the cube, whose two products around every square agree, is the
product of a sign at the two ends of the edge, for the edges in the first `k` directions. -/
theorem exists_potential_of_le (ρ : (Fin n → Bool) → Fin n → ℤ) (h1 : ∀ s c, ρ s c * ρ s c = 1)
    (hcomm : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ρ s c * ρ (update s c true) c' = ρ s c' * ρ (update s c' true) c) (k : ℕ) (hk : k ≤ n) :
    ∃ η : (Fin n → Bool) → ℤ, (∀ s, η s * η s = 1) ∧
      ∀ s (c : Fin n), c.val < k → s c = false → ρ s c = η s * η (update s c true) := by
  induction k with
  | zero => exact ⟨fun _ => 1, fun _ => one_mul 1, fun s c hc => absurd hc (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨η, hη, hρ⟩ := ih (Nat.le_of_succ_le hk)
    -- the sign of the edges after the gauge `η`: trivial in the first `k` directions
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : (Fin n → Bool) → Fin n → ℤ,
        ∀ s c, ρ' s c = η s * ρ s c * η (update s c true) := ⟨_, fun _ _ => rfl⟩
    have hρ'1 : ∀ s (c : Fin n), c.val < k → s c = false → ρ' s c = 1 := by
      intro s c hc hs
      rw [hρ', hρ s c hc hs]
      linear_combination (η (update s c true) * η (update s c true)) * hη s +
        hη (update s c true)
    have hρ'sq : ∀ s c, ρ' s c * ρ' s c = 1 := by
      intro s c
      rw [hρ']
      linear_combination (ρ s c * ρ s c * η (update s c true) * η (update s c true)) * hη s +
        (ρ s c * ρ s c) * hη (update s c true) + h1 s c
    have hρ'comm : ∀ s c c', c ≠ c' → s c = false → s c' = false →
        ρ' s c * ρ' (update s c true) c' = ρ' s c' * ρ' (update s c' true) c := by
      intro s c c' hne hc hc'
      have hE : update (update s c' true) c true = update (update s c true) c' true :=
        (update_comm hne true true s).symm
      rw [hρ', hρ', hρ', hρ', hE]
      linear_combination
        (η s * η (update (update s c true) c' true) * ρ s c * ρ (update s c true) c') *
            hη (update s c true) -
          (η s * η (update (update s c true) c' true) * ρ s c' * ρ (update s c' true) c) *
            hη (update s c' true) +
          (η s * η (update (update s c true) c' true)) * hcomm s c c' hne hc hc'
    -- the gauge in the direction `k`
    obtain ⟨d, hd⟩ : ∃ d : Fin n, d.val = k := ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨η', hη'⟩ : ∃ η' : (Fin n → Bool) → ℤ,
        ∀ s, η' s = if s d = true then ρ' (update s d false) d else 1 := ⟨_, fun _ => rfl⟩
    have hη'sq : ∀ s, η' s * η' s = 1 := by
      intro s
      rw [hη']
      split_ifs
      · exact hρ'sq _ _
      · exact one_mul 1
    have key : ∀ s (c : Fin n), c.val < k + 1 → s c = false →
        ρ' s c = η' s * η' (update s c true) := by
      intro s c hc hs
      by_cases hcd : c = d
      · subst hcd
        rw [hη', hη', if_neg (by rw [hs]; exact Bool.false_ne_true), if_pos (update_self ..),
          update_idem, update_eq_self_iff.2 hs.symm, one_mul]
      · have hck : c.val < k := by
          have : c.val ≠ k := fun h => hcd (Fin.ext (h.trans hd.symm))
          omega
        rw [hρ'1 s c hck hs, hη', hη', update_of_ne (Ne.symm hcd)]
        by_cases hsd : s d = true
        · rw [if_pos hsd, if_pos hsd, update_comm hcd true false s]
          have htc : update s d false c = false := by rw [update_of_ne hcd, hs]
          have htd : update s d false d = false := update_self ..
          have h2 := hρ'comm (update s d false) c d hcd htc htd
          have hsd' : update s d true = s := (update_eq_self_iff (f := s) (a := d)).2 hsd.symm
          rw [hρ'1 _ c hck htc, update_idem, hsd', hρ'1 s c hck hs, one_mul, mul_one] at h2
          rw [h2]
          exact (hρ'sq _ _).symm
        · rw [if_neg hsd, if_neg hsd, one_mul]
    refine ⟨fun s => η s * η' s, fun s => ?_, fun s c hc hs => ?_⟩
    · show η s * η' s * (η s * η' s) = 1
      linear_combination (η' s * η' s) * hη s + hη'sq s
    · have h3 := key s c hc hs
      rw [hρ'] at h3
      show ρ s c = η s * η' s * (η (update s c true) * η' (update s c true))
      linear_combination (η s * η (update s c true)) * h3 - ρ s c * hη s -
        (ρ s c * η s * η s) * hη (update s c true)

/-- **A closed sign on the edges of a cube is exact.**  Let `ρ` attach a sign to every edge of the
cube, the edge at the state `s` in the direction `c`, such that the two products around every
square agree.  Then there are signs `η s` of the states such that the sign of every edge is the
product of the signs of its two ends. -/
theorem exists_potential (ρ : (Fin n → Bool) → Fin n → ℤ) (h1 : ∀ s c, ρ s c * ρ s c = 1)
    (hcomm : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ρ s c * ρ (update s c true) c' = ρ s c' * ρ (update s c' true) c) :
    ∃ η : (Fin n → Bool) → ℤ, (∀ s, η s * η s = 1) ∧
      ∀ s c, s c = false → ρ s c = η s * η (update s c true) := by
  obtain ⟨η, hη, h⟩ := exists_potential_of_le ρ h1 hcomm n le_rfl
  exact ⟨η, hη, fun s c hs => h s c c.isLt hs⟩

/-- **Signs of a cube are unique up to gauge.**  Signs on the edges of the cube whose two
products around every square are opposite differ from the standard signs
`KhovanovB.CubeCommutes.edgeSign` by the signs `η` of the states at the two ends of every edge. -/
theorem exists_gauge (sgn : (Fin n → Bool) → Fin n → ℤ) (h1 : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c)) :
    ∃ η : (Fin n → Bool) → ℤ, (∀ s, η s * η s = 1) ∧
      ∀ s c, s c = false → sgn s c = η s * edgeSign s c * η (update s c true) := by
  have hE : ∀ (s : Fin n → Bool) (c : Fin n), edgeSign s c * edgeSign s c = 1 :=
    CubeRelabel.edgeSign_mul_self
  obtain ⟨η, hη, h⟩ := exists_potential (fun s c => sgn s c * edgeSign s c)
    (fun s c => by linear_combination (edgeSign s c * edgeSign s c) * h1 s c + hE s c)
    (fun s c c' hne hc hc' => by
      linear_combination (edgeSign s c * edgeSign (update s c true) c') * hanti s c c' hne hc hc' -
        (sgn s c' * sgn (update s c' true) c) * edgeSign_antisymm s hne hc hc')
  refine ⟨η, hη, fun s c hs => ?_⟩
  have h2 := h s c hs
  linear_combination edgeSign s c * h2 - sgn s c * hE s c

/-- **The signs of a face.**  Let the crossing `c` of a small cube be the crossing `j c` of a
larger cube and the state `s` of the small cube the state `ext s` of the larger one.  Then the
standard signs of the edges of the larger cube between states of the face differ from the
standard signs of the small cube by a gauge. -/
theorem exists_gauge_face {n' : ℕ} (j : Fin n → Fin n') (hj : Injective j)
    (ext : (Fin n → Bool) → Fin n' → Bool)
    (hupd : ∀ s c b, ext (update s c b) = update (ext s) (j c) b)
    (happ : ∀ s c, ext s (j c) = s c) :
    ∃ η : (Fin n → Bool) → ℤ, (∀ s, η s * η s = 1) ∧
      ∀ s c, s c = false →
        edgeSign (ext s) (j c) = η s * edgeSign s c * η (update s c true) := by
  refine exists_gauge (fun s c => edgeSign (ext s) (j c))
    (fun s c => CubeRelabel.edgeSign_mul_self _ _) fun s c c' hne hc hc' => ?_
  rw [hupd, hupd]
  exact edgeSign_antisymm (ext s) (fun h => hne (hj h)) ((happ s c).trans hc)
    ((happ s c').trans hc')

end Potential

end CubeGauge

end KhovanovB
