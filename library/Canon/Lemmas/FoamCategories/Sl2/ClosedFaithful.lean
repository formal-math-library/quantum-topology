/-
Foams between closed ladders are decided on the foams of the empty web.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderSplitting

/-!
# Evaluations that are faithful on closed webs

Let a property of combinations of foams between ladders be kept by composition with any foams,
such as being killed by an evaluation that respects the relations.  If over an increasing
sequence of zeros and twos it forces a foam from the empty ladder to itself to vanish, it forces
every foam between closed ladders to vanish.

## Main results

* `FoamCat.Sl2.mem_foamIdeal_of_closed`: a foam between closed ladders that vanishes after
  composition with all foams from and to the empty ladder vanishes.
* `FoamCat.Sl2.mem_foamIdeal_of_killed`: the same for a property kept by composition.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x : Option (Labels m)}

/-- A foam between ladders that factor through the empty one vanishes when all its composites
from the empty ladder to the empty ladder do. -/
theorem mem_foamIdeal_of_factors {u v : List (Rung m)} (hu : Factors {[]} x u)
    (hv : Factors {[]} x v) {c : Cell m} (hc : c ∈ foamCells x u v)
    (h : ∀ α β, α ∈ foamCells x [] u → β ∈ foamCells x v [] →
      α * c * β ∈ foamIdeal x [] []) : c ∈ foamIdeal x u v := by
  obtain ⟨s, hs, i, hi, hsum⟩ := Submodule.mem_sup.1 hu
  obtain ⟨s', hs', i', hi', hsum'⟩ := Submodule.mem_sup.1 hv
  have e : c = s * c * (s' + i') + i * c * 1 := by
    have h1 : c = (s + i) * c * (s' + i') := by rw [hsum, hsum', one_mul, mul_one]
    conv_lhs => rw [h1]
    rw [add_mul, add_mul, hsum', mul_one]
  rw [e]
  refine add_mem ?_ (by rw [mul_one]; exact mul_mem_ideal_of_mem_cells hi hc)
  rw [mul_add]
  have hsc : s ∈ foamCells x u u := by
    rw [← sub_eq_iff_eq_add.2 hsum.symm]
    exact sub_mem (one_mem_cells _ _) (ideal_le_cells _ _ _ hi)
  refine add_mem ?_ (mul_mem_ideal_of_mem_cells' (mul_mem_cells hsc hc) hi')
  clear hsum hsum' e hsc
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨w, hw, α, β, hα, hβ, rfl⟩ := hs
    obtain rfl := Set.mem_singleton_iff.1 hw
    induction hs' using Submodule.span_induction with
    | mem s' hs' =>
      obtain ⟨w', hw', α', β', hα', hβ', rfl⟩ := hs'
      obtain rfl := Set.mem_singleton_iff.1 hw'
      rw [show α * β * c * (α' * β') = α * (β * c * α') * β' by simp only [mul_assoc]]
      exact mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα (h β α' hβ hα')) hβ'
    | zero => simp
    | add t t' _ _ ih ih' =>
      rw [mul_add]
      exact add_mem ih ih'
    | smul r t _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ih
  | zero => simp
  | add t t' _ _ ih ih' =>
    rw [add_mul, add_mul]
    exact add_mem ih ih'
  | smul r t _ ih =>
    rw [smul_mul_assoc, smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

variable {ℓ : Labels m}

/-- A foam between closed ladders over an increasing sequence of zeros and twos vanishes when all
its composites from the empty ladder to the empty ladder do. -/
theorem mem_foamIdeal_of_closed (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hmono : Monotone ℓ)
    {u v : List (Rung m)} (hu : wordAct Rung.act u (some ℓ) = some ℓ)
    (hv : wordAct Rung.act v (some ℓ) = some ℓ) {c : Cell m}
    (hc : c ∈ foamCells (some ℓ) u v)
    (h : ∀ α β, α ∈ foamCells (some ℓ) [] u → β ∈ foamCells (some ℓ) v [] →
      α * c * β ∈ foamIdeal (some ℓ) [] []) : c ∈ foamIdeal (some ℓ) u v :=
  mem_foamIdeal_of_factors (factors_empty_of_closed h02 hmono hu)
    (factors_empty_of_closed h02 hmono hv) hc h

/-- A property of foams that is kept by composition and holds only of vanishing foams of the
empty ladder holds only of vanishing foams between closed ladders. -/
theorem mem_foamIdeal_of_killed (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hmono : Monotone ℓ)
    {Killed : List (Rung m) → List (Rung m) → Cell m → Prop}
    (hcomp : ∀ u' u v v' α c β, α ∈ foamCells (some ℓ) u' u → c ∈ foamCells (some ℓ) u v →
      β ∈ foamCells (some ℓ) v v' → Killed u v c → Killed u' v' (α * c * β))
    (hend : ∀ c ∈ foamCells (some ℓ) [] [], Killed [] [] c → c ∈ foamIdeal (some ℓ) [] [])
    {u v : List (Rung m)} (hu : wordAct Rung.act u (some ℓ) = some ℓ)
    (hv : wordAct Rung.act v (some ℓ) = some ℓ) {c : Cell m}
    (hc : c ∈ foamCells (some ℓ) u v) (hk : Killed u v c) : c ∈ foamIdeal (some ℓ) u v :=
  mem_foamIdeal_of_closed h02 hmono hu hv hc fun α β hα hβ =>
    hend _ (mul_mem_cells (mul_mem_cells hα hc) hβ) (hcomp _ _ _ _ α c β hα hc hβ hk)

end FoamCat.Sl2
