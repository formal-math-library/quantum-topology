/-
The twists of the lantern relation in the two versions of Wajnryb's presentation.
-/
import Canon.Lemmas.Links2.Proofs.Wajnryb.Relations

/-!
# The twists of the lantern relation

Both versions of Wajnryb's presentation name three conjugates of `x 0` for the twists about curves
of a lantern. On elements with the relations two of them agree; the third ones are conjugate by `x
0`, so the two lantern relations are the same relation with the twists inside the lantern in another
order.

## Main result

* `Published2.Links.Wajnryb.lanternTwist_eq`
-/

open FreeGroup (of lift)
open Surface.Wajnryb Published2.Wajnryb

namespace Published2.Links.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G} {g : ℕ}

/-- The twist about the curve round the second and third holes is the same in both versions. -/
private theorem lanternTwist_one (hx : HasPattern (pattern 6) x)
    (hc : (x 1 * x 2 * x 3) ^ 4 = x 0 * otherWord x) : lanternTwist x 1 = lanternWord x 0 := by
  let y : ℕ → FreeGroup ℕ := of
  let a := y 2 * y 1 * y 3 * y 2
  let c := a * (y 0 * otherWord y * ((y 1 * y 2 * y 3) ^ 4)⁻¹) * a⁻¹
  have h := hx.lift_eq (k := 200) (w := lanternTwist y 1) (w' := c * lanternWord y 0 * c⁻¹)
    (by decide +kernel)
  have e : lift x ∘ y = x := lift_comp_of x
  simpa only [c, map_mul, map_inv, map_pow, map_lanternWord, map_otherWord, map_lanternTwist, e,
    show ∀ i, lift x (y i) = x i from congrFun e, hc, mul_inv_cancel, mul_one, inv_one,
    one_mul] using h

/-- **The twists of the lantern relation in the two versions** on elements with Wajnryb's relations:
those about the curve round the second and third holes and about the outer boundary circle are the
same, and those about the remaining curve are conjugate by `x 0`. -/
theorem lanternTwist_eq (R : Surface.Wajnryb.Relations g x) :
    lanternTwist x 1 = lanternWord x 0 ∧ lanternTwist x 2 = lanternWord x 2 ∧
      lanternTwist x 0 = x 0 * lanternWord x 1 * (x 0)⁻¹ := by
  have hg := R.three_le
  have hx : HasPattern (pattern 6) x := hasPattern_iff_chain.2
    ⟨fun i hi h => R.braid i hi (by omega), fun i j hi hij h => R.comm i j hi hij (by omega),
      fun _ => R.braid_zero, fun i hi hi4 h => R.comm_zero i hi hi4 (by omega)⟩
  have h₁ := lanternTwist_one hx R.chain
  have h₂ := lanternTwist_mul hx
  have hk (i : ℕ) (h : vanishes (pattern 6) 100
      (lanternWord of 0 * of i * (of i * lanternWord of 0)⁻¹).toWord = true) :
      Commute (lanternWord x 0) (x i) := by
    have := hx.lift_eq h
    simp only [map_mul, lift_lanternWord, FreeGroup.lift_apply_of] at this
    exact this
  have hw : Commute (lanternWord x 0) (x 0 * lanternWord x 1 * lanternWord x 0) := by
    rw [R.lantern]
    exact (((hk 1 (by decide +kernel)).mul_right (hk 3 (by decide +kernel))).mul_right
      (hk 5 (by decide +kernel))).mul_right (commute_lanternWord fun a ha =>
        commute_wide hx le_rfl R.lantern (by omega) (by omega)).1.symm
  refine ⟨h₁, ?_, ?_⟩
  · have h := (lantern_iff hx R.chain).2 R.lantern
    rw [h₂, R.lantern] at h
    exact mul_left_cancel h
  · rw [h₁, mul_assoc] at h₂
    rw [eq_mul_inv_iff_mul_eq]
    refine mul_left_cancel (a := lanternWord x 0) (h₂.trans ?_)
    refine mul_right_cancel (b := lanternWord x 0) ?_
    rw [hw.symm.eq]
    simp only [mul_assoc]

end Published2.Links.Wajnryb
