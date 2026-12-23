import Canon.Lemmas.Khovanov.CubeGauge

/-!
# Scalars on the edges of a cube up to gauge

A function on the edges of a cube with values in a commutative group, whose two products around
every square agree, is the quotient of a function on the vertices.  Hence nonzero scalars on the
edges of a cube, whose two products around every square are opposite, differ from the standard
signs by a rescaling of the vertices.

## Main results

* `KhovanovB.CubeGauge.exists_potential_group_on`: the quotient form on the face of a cube, with
  any set of directions, spanned by finitely many directions.
* `KhovanovB.CubeGauge.exists_potential_group`: the quotient form on the cube with directions
  `Fin n`.
* `KhovanovB.CubeGauge.exists_gauge_field`: nonzero scalars with opposite products around every
  square are the standard signs `KhovanovB.CubeCommutes.edgeSign` up to a rescaling.
-/

namespace KhovanovB

namespace CubeGauge

open Function CubeCommutes

/-- A function on the edges of a cube with values in a commutative group, whose two products
around every square agree, is the quotient of the values of a function on the vertices at the two
ends of the edge, for the edges in the directions of a finite set `S` between the vertices whose
coordinates vanish outside `S`. -/
theorem exists_potential_group_on {ι : Type*} [DecidableEq ι] {G : Type*} [CommGroup G]
    (ρ : (ι → Bool) → ι → G)
    (hcomm : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ρ s c * ρ (update s c true) c' = ρ s c' * ρ (update s c' true) c) (S : Finset ι) :
    ∃ η : (ι → Bool) → G, ∀ s : ι → Bool, (∀ c, s c = true → c ∈ S) → ∀ c ∈ S, s c = false →
      ρ s c = (η s)⁻¹ * η (update s c true) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun s _ c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert d S hd ih =>
    obtain ⟨η, hη⟩ := ih
    -- the new direction `d` is gauged from the face on which its coordinate vanishes
    refine ⟨fun s => if s d = true then η (update s d false) * ρ (update s d false) d else η s,
      fun s hs c hc hsc => ?_⟩
    by_cases hcd : c = d
    · subst hcd
      have h1 : update (update s c true) c false = s := by
        rw [update_idem, ← hsc, update_eq_self]
      simp only [update_self, if_true, h1, hsc, Bool.false_eq_true, if_false]
      rw [inv_mul_cancel_left]
    · have hcS : c ∈ S := (Finset.mem_insert.mp hc).resolve_left hcd
      have h2 : update s c true d = s d := update_of_ne (Ne.symm hcd) _ _
      by_cases hsd : s d = true
      · have hs' : ∀ j, update s d false j = true → j ∈ S := by
          intro j hj
          by_cases hjd : j = d
          · subst hjd
            simp at hj
          · rw [update_of_ne hjd] at hj
            exact (Finset.mem_insert.mp (hs j hj)).resolve_left hjd
        have hsc' : update s d false c = false := by
          rw [update_of_ne hcd]
          exact hsc
        have h3 := hη _ hs' c hcS hsc'
        have h4 := hcomm _ c d hcd hsc' (update_self _ _ _)
        have h5 : update (update s d false) d true = s := by
          rw [update_idem, ← hsd, update_eq_self]
        have h6 : update (update s c true) d false = update (update s d false) c true :=
          update_comm hcd _ _ _
        have h7 : η (update (update s d false) c true)
            = η (update s d false) * ρ (update s d false) c := by
          rw [h3, mul_inv_cancel_left]
        rw [h5] at h4
        simp only [h2, hsd, if_true, h6]
        rw [eq_inv_mul_iff_mul_eq, h7, mul_assoc, mul_assoc, h4]
      · have hsd' : s d = false := by simpa using hsd
        have hs' : ∀ j, s j = true → j ∈ S := by
          intro j hj
          refine (Finset.mem_insert.mp (hs j hj)).resolve_left ?_
          rintro rfl
          rw [hsd'] at hj
          exact Bool.false_ne_true hj
        simp only [h2, hsd', Bool.false_eq_true, if_false]
        exact hη s hs' c hcS hsc

variable {n : ℕ}

/-- A function on the edges of the cube with values in a commutative group, whose two products
around every square agree, is the quotient of the values of a function on the vertices at the two
ends of the edge. -/
theorem exists_potential_group {G : Type*} [CommGroup G] (ρ : (Fin n → Bool) → Fin n → G)
    (hcomm : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ρ s c * ρ (update s c true) c' = ρ s c' * ρ (update s c' true) c) :
    ∃ η : (Fin n → Bool) → G, ∀ s c, s c = false → ρ s c = (η s)⁻¹ * η (update s c true) := by
  obtain ⟨η, hη⟩ := exists_potential_group_on ρ hcomm Finset.univ
  exact ⟨η, fun s c hsc => hη s (fun j _ => Finset.mem_univ j) c (Finset.mem_univ c) hsc⟩

/-- Nonzero scalars on the edges of the cube, whose two products around every square are
opposite, differ from the standard signs by a rescaling of the vertices. -/
theorem exists_gauge_field {K : Type*} [Field K] (a : (Fin n → Bool) → Fin n → K)
    (ha : ∀ s c, s c = false → a s c ≠ 0)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      a s c * a (update s c true) c' = -(a s c' * a (update s c' true) c)) :
    ∃ η : (Fin n → Bool) → K, (∀ s, η s ≠ 0) ∧
      ∀ s c, s c = false → a s c * η s = (edgeSign s c : K) * η (update s c true) := by
  have hE : ∀ (s : Fin n → Bool) (c : Fin n), (edgeSign s c : K) * (edgeSign s c : K) = 1 := by
    intro s c
    rw [← Int.cast_mul, CubeRelabel.edgeSign_mul_self, Int.cast_one]
  have hE0 : ∀ (s : Fin n → Bool) (c : Fin n), (edgeSign s c : K) ≠ 0 := fun s c h0 => by
    have h1 := hE s c
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  -- the scalars divided by the standard signs, as units on the edges
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin n → Bool) → Fin n → Kˣ,
      ∀ s c, s c = false → (ρ s c : K) = a s c * (edgeSign s c : K) :=
    ⟨fun s c => if h : s c = false then Units.mk0 (a s c * (edgeSign s c : K))
      (mul_ne_zero (ha s c h) (hE0 s c)) else 1, fun s c h => by
        dsimp only
        rw [dif_pos h, Units.val_mk0]⟩
  obtain ⟨η, hη⟩ := exists_potential_group ρ fun s c c' hne hc hc' => by
    have hc1 : update s c true c' = false := by rw [update_of_ne (Ne.symm hne)]; exact hc'
    have hc2 : update s c' true c = false := by rw [update_of_ne hne]; exact hc
    have hS : (edgeSign s c : K) * (edgeSign (update s c true) c' : K)
        = -((edgeSign s c' : K) * (edgeSign (update s c' true) c : K)) := by
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_neg, edgeSign_antisymm s hne hc hc']
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hρ s c hc, hρ _ c' hc1, hρ s c' hc', hρ _ c hc2]
    linear_combination ((edgeSign s c : K) * (edgeSign (update s c true) c' : K))
        * hanti s c c' hne hc hc'
      - (a s c' * a (update s c' true) c) * hS
  refine ⟨fun s => (η s : K), fun s => (η s).ne_zero, fun s c hc => ?_⟩
  have h1 : (ρ s c : K) * (η s : K) = (η (update s c true) : K) := by
    rw [hη s c hc, Units.val_mul, mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hρ s c hc] at h1
  linear_combination (edgeSign s c : K) * h1 - a s c * (η s : K) * hE s c

end CubeGauge

end KhovanovB
