/-
Orientations of a gluing of tetrahedra and of its barycentric subdivisions.
-/
import Canon.Lemmas.Links2.GluingFlag.SecondSingular
import Canon.Published2.GluingFlag.FlagSign
import Canon.Published2.GluingOrientation
import Canon.Published2.OrderedSimplex

/-!
# Orientations of the barycentric subdivisions of a gluing

## Main results

* `Published2.GluingFlag.isOrientation_flagSign_iff`: signs orient a gluing exactly when the signs
  of the flags orient its barycentric subdivision.
* `Published2.GluingFlag.secondFlagEquiv`: the tetrahedra of the second barycentric subdivision as
  ordered simplices.
-/

noncomputable section

namespace Published2.GluingFlag

universe u

open Equiv GluingOrientation

variable {τ : Type u} {g : TetrahedralGluing τ} {s : τ → ℤˣ}

/-- In an oriented gluing the involutions change the signs of the flags. -/
theorem flagSign_adjacent (hs : IsOrientation g s) (j : Fin 4) (F : Flag τ) :
    flagSign s (adjacent g j F) = -flagSign s F := by
  by_cases h3 : j = 3
  · subst h3
    simp only [flagSign, adjacent_three, map_mul, hs (F.1, F.2 3)]
    rw [mul_neg, mul_mul_mul_comm, Int.units_mul_self, one_mul]
  · have : ∀ j : Fin 4, j ≠ 3 → Perm.sign (swap j (j + 1)) = -1 := by decide
    simp [flagSign, adjacent_of_ne h3, this j h3]

/-- **Signs orient a gluing exactly when the signs of the flags orient its barycentric
subdivision.** -/
theorem isOrientation_flagSign_iff :
    IsOrientation (barycentricSubdivision g) (flagSign s) ↔ IsOrientation g s := by
  constructor
  · rintro h ⟨t, a⟩
    have h1 : flagSign s (adjacent g 3 (t, swap 3 a)) = -(1 * flagSign s (t, swap 3 a)) :=
      h ((t, swap 3 a), 3)
    rw [adjacent_three, show (t, swap 3 a).2 3 = a from swap_apply_left 3 a] at h1
    simp only [flagSign, map_mul] at h1
    have : ∀ x y p q : ℤˣ, x * y * p = -(1 * (y * q)) → p = -(x * q) := by decide
    exact this _ _ _ _ h1
  · intro hs f
    change flagSign s (adjacent g f.2 f.1) = _
    rw [flagSign_adjacent hs]
    simp [barycentricSubdivision]

/-- Signs of the flags that every involution changes come from an orientation of the gluing. -/
theorem exists_eq_flagSign {ε : Flag τ → ℤˣ} (h : ∀ j F, ε (adjacent g j F) = -ε F) :
    ∃ s, IsOrientation g s ∧ flagSign s = ε := by
  have key : ∀ t (σ π : Perm (Fin 4)), ε (t, σ * π) = Perm.sign π * ε (t, σ) := fun t σ π => by
    induction π using perm_induction with
    | one => simp
    | swap π j hj _ ih =>
      have : ∀ j : Fin 4, j ≠ 3 → Perm.sign (swap j (j + 1)) = -1 := by decide
      rw [← mul_assoc, map_mul, this j hj] at ih
      have h1 := h j (t, σ * π)
      rw [adjacent_of_ne hj, ih] at h1
      rw [← neg_eq_iff_eq_neg.2 h1]
      simp
  have hε : flagSign (fun t => ε (t, 1)) = ε := funext fun ⟨t, σ⟩ => by
    simpa [flagSign] using (key t 1 σ).symm
  refine ⟨fun t => ε (t, 1), isOrientation_flagSign_iff.1 fun f => ?_, hε⟩
  rw [hε]
  exact (h f.2 f.1).trans (by simp [barycentricSubdivision])

/-- The vertices of a tetrahedron of the second subdivision determine the flag. -/
theorem secondVertex_injective : Function.Injective (secondVertex g) := fun _ _ h =>
  eq_of_mk_eq (g := barycentricSubdivision g) (J := ∅) (f := id) (fun _ h => h.elim)
    (mk_eq_of_secondVertex_eq (by simp) fun i _ => congrFun h i)

variable (g) in
/-- **The tetrahedra of the second barycentric subdivision**, as ordered simplices, correspond to
the flags of the first one. -/
def secondFlagEquiv : Flag (Flag τ) ≃ (secondComplex g).OrderedSimplex 3 :=
  Equiv.ofBijective (fun Φ => ⟨secondVertex g Φ, fun _ _ h => strictMono_secondVertex Φ h,
    _, secondTetrahedron_mem Φ, fun _ => secondVertex_mem.2 rfl⟩)
    ⟨fun _ _ h => secondVertex_injective (congrArg Subtype.val h), by
      rintro ⟨v, hv, c, hc, hvc⟩
      obtain ⟨Φ, J, -, rfl⟩ := mem_secondComplex_iff.1 hc
      choose k hk hk' using fun i => Finset.mem_map.1 (hvc i)
      have hmono : StrictMono k := fun i j h => (strictMono_secondVertex Φ).lt_iff_lt.1
        ((hk' i).trans_lt ((hv i j h).trans_eq (hk' j).symm))
      exact ⟨Φ, Subtype.ext (funext fun i =>
        (congrArg (secondVertex g Φ) (congrFun hmono.eq_id i).symm).trans (hk' i))⟩⟩

end Published2.GluingFlag
