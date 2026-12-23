import Canon.Diagram.Adequate
import Canon.Lemmas.ColoredJones.Tail.BandNetwork
import Canon.Lemmas.ColoredJones.Tail.NahmStates
import Canon.Lemmas.ColoredJones.Tail.Stability
import Canon.Topology.ThreeManifold.TuraevViro.ColourWeight

/-!
# The data of the coloured vertex sum

The proof that the coloured Jones polynomials of an alternating link have stable coefficients sums
over the states of a diagram code.  Its kinds of crossings are their signs, its value of a circle is
the weight of a colour, its adequate permutations are those of the `A`-adequate alternating codes,
and its `k`-stable sequences are those of the definition.

## Main results

* `Published3.Links.VertexSum.crossingKind_eq`: the kind of a crossing tells its sign.
* `Published3.Links.VertexSum.map_loopWeight_eq_colourWeight`: the value of a circle.
* `Published3.Links.VertexSum.isAdequate_centredSucc_iff`: adequate alternating codes.
* `Published3.Links.VertexSum.isKStable_iff`: `k`-stable sequences.
-/

open Diagram Diagram.PD Finset

open scoped LaurentSeries

namespace Published3.Links.VertexSum

/-! ### The kind of a crossing -/

/-- The kind of a crossing, whether the over strand leaves a quarter turn counterclockwise after the
under strand, is `true` exactly at the crossings of sign `-1`. -/
theorem crossingKind_eq (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.crossingKind o c = decide (D.sign o c = -1) := by
  have e0 : D.isOver (c, 0) = !D.oddOver c := by
    rw [D.isOver_eq]; cases D.oddOver c <;> decide
  unfold crossingKind outOver outUnder outDart sign rot opp
  rw [e0]
  cases hb : D.oddOver c <;> cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
    simp [h0, h1] <;> decide

/-! ### The value of a circle -/

/-- The value of a circle times `q - q⁻¹` is `q ^ (N + 1) - q ^ (-(N + 1))`, for `q = η ^ 4`. -/
theorem sub_mul_loopWeight {R : Type*} [CommRing R] (η : Rˣ) (N : ℕ) :
    (((η ^ (4 : ℤ) : Rˣ) : R) - ((η ^ (-4 : ℤ) : Rˣ) : R)) * loopWeight η N =
      ((η ^ (4 * ((N : ℤ) + 1)) : Rˣ) : R) - ((η ^ (4 * (-((N : ℤ) + 1))) : Rˣ) : R) := by
  set g : ℕ → R := fun j => ((η ^ (4 * (2 * (j : ℤ) - N - 1)) : Rˣ) : R) with hg
  have h : ∀ j : ℕ, (((η ^ (4 : ℤ) : Rˣ) : R) - ((η ^ (-4 : ℤ) : Rˣ) : R)) *
      ((η ^ (4 * (2 * (j : ℤ) - N)) : Rˣ) : R) = g (j + 1) - g j := fun j => by
    rw [sub_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    simp only [hg]
    congr 3 <;> push_cast <;> ring
  rw [loopWeight, mul_sum, sum_congr rfl fun j _ => h j, sum_range_sub]
  simp only [hg]
  congr 3 <;> push_cast <;> ring

/-- The value of a circle of colour `N` is the weight of the colour `N` at `q = -η ^ 4`, under every
ring homomorphism `f` to the complex numbers with `q ≠ q⁻¹`, that is, `f η ^ 8 ≠ 1`.  In the vertex
sum `-η ^ 4` is the square of the variable `A`. -/
theorem map_loopWeight_eq_colourWeight {R : Type*} [CommRing R] (f : R →+* ℂ) (η : Rˣ)
    (hη : f η ^ 8 ≠ 1) (N : ℕ) :
    f (loopWeight η N) = TuraevViro.colourWeight (-f η ^ 4) N := by
  have hpow : ∀ k : ℤ, f ((η ^ (4 * k) : Rˣ) : R) = (f η ^ 4) ^ k := fun k => by
    have h : f ((η ^ (4 * k) : Rˣ) : R) = ((Units.map (f : R →* ℂ) η ^ (4 * k) : ℂˣ) : ℂ) :=
      congrArg Units.val (map_zpow (Units.map (f : R →* ℂ)) η (4 * k))
    rw [h, Units.val_zpow_eq_zpow_val, zpow_mul]
    rfl
  have h := congrArg f (sub_mul_loopWeight η N)
  rw [map_mul, map_sub, map_sub, hpow, hpow, show (4 : ℤ) = 4 * 1 by ring, hpow,
    show (-(4 * 1) : ℤ) = 4 * (-1) by ring, hpow, zpow_one, zpow_neg_one, zpow_neg] at h
  have h0 : f η ≠ 0 := (η.isUnit.map f).ne_zero
  have hq0 : f η ^ 4 ≠ 0 := pow_ne_zero 4 h0
  have hsub : f η ^ 4 - (f η ^ 4)⁻¹ ≠ 0 := fun h => hη (by
    field_simp at h
    linear_combination h)
  generalize f η ^ 4 = q at h hq0 hsub
  have hs : -q - (-q)⁻¹ = -(q - q⁻¹) := by rw [inv_neg]; ring
  have h1 : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  have hz : q ^ ((N : ℤ) + 1) = q ^ (N + 1) := by exact_mod_cast zpow_natCast q (N + 1)
  rw [TuraevViro.colourWeight, hs, inv_neg, neg_pow q, neg_pow q⁻¹, ← mul_right_inj' hsub, h, hz,
    inv_pow, pow_succ (-1 : ℂ) N, ← mul_div_assoc, mul_div_assoc', eq_div_iff (neg_ne_zero.2 hsub)]
  linear_combination (q ^ (N + 1) - (q ^ (N + 1))⁻¹) * (q - q⁻¹) * h1

/-! ### Adequate codes -/

/-- No circle of the step along the all-`A` state of an alternating code passes twice through one
crossing exactly when the code is `A`-adequate. -/
theorem isAdequate_centredSucc_iff {D : PD} (h : D.IsAlternating) :
    ColoredJones.Tail.Centred.IsAdequate (centredSucc h) ↔ D.IsAAdequate := by
  refine ⟨fun hs => D.isAAdequate_iff_dartCircle_ne.2 fun c hc => hs c ?_, isAdequate_centredSucc h⟩
  have hover : ∀ e, D.isOver (D.edge (D.underEnd e)) = true := fun e => by
    rw [h, isOver_underEnd]; rfl
  refine (CombinatorialMapB.sameCycle_map_iff edge_underEnd_injective
    (fun e => nextCorner_edge_underEnd h e)).1 (h.sameCycle_of_dartCircle_eq (hover _) (hover _) ?_)
  rw [dartCircle_edge_self, dartCircle_edge_self,
    show ((c, 1) : D.Crossing × Fin 2) = ColoredJones.Tail.Centred.other (c, 0) from rfl,
    underEnd_other]
  have hp := D.sym2_dartCircle_opp (fun _ => false) c (D.underEnd (c, 0)).2
  rw [← hc] at hp
  rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm

/-! ### Stable sequences -/

/-- The two forms of `k`-stability of a sequence of Laurent series agree. -/
theorem isKStable_iff (f : ℕ → ℤ⸨X⸩) (k : ℕ) :
    ColoredJones.Tail.IsKStable k f ↔ QSeries.IsKStable f k :=
  (ColoredJones.Tail.isKStable_iff k).symm

end Published3.Links.VertexSum
