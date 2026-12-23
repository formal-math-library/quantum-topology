/-
Lemmas only: a class of disks between the falling and the returning longitude.
-/
import Canon.Lemmas.HeegaardFloer.WhitneyPath
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Generators

/-!
# The lens between the falling and the returning longitude

Over a generator of the lower circles and the cores, the longitude wound forth and back has two
generators after the same turns.  In the band of the meridian the radius at their angle and the
longitude between their heights bound a lens, a Whitney disk from the first to the second.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.nonempty_whitneyClass_fall_return`: the class of the lens.
-/

open scoped Real
open Set Function HeegaardFloer

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- **A Whitney disk from the falling to the returning longitude**: the lens between the longitude
and a radius of the lower circles. -/
theorem WindingFrame.nonempty_whitneyClass_fall_return {n k : ℕ} {σ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n) :
    Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n)))
      (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
      (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n σ k j))) := by
  have hmem := fun τ h => (⟨mk_mem_torus_iff.2 (F.isCrossingTuple_wound_iff.2
    (Or.inl ⟨σ, k, hσ, hk, h⟩)), mk_mem_torus _ τ⟩ : _ ∈ torus _ ∩ torus _)
  obtain ⟨p, hp⟩ := hσ
  obtain ⟨ha, hva⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
  obtain ⟨hb, hvb⟩ := returnHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
  let h : unitInterval → ℝ := fun t =>
    (1 - t) * fallHeight n (F.turnsAt (σ F.μ) k) + t * returnHeight n (F.turnsAt (σ F.μ) k)
  have hh : ∀ t, |h t| < 1 := fun t => abs_lt.2 (by
    constructor <;> nlinarith [t.2.1, t.2.2, ha.1, ha.2, hb.1, hb.2])
  -- the angle moves from that of the longitude to that of the radius
  let q : unitInterval × unitInterval → Fin d → S := fun z =>
    update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ
      (F.s₀ + ((1 - z.2) * bumpShift n (h z.1) - z.2 * (2 * π * F.turnsAt (σ F.μ) k)), h z.1))
  have hq : Continuous q := by
    have := (isShift_bumpShift n).contDiff.continuous
    exact continuous_const.update _ ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop))
  have key : ∀ t s : unitInterval, s = 0 ∨ bumpTurns n (h t) = F.turnsAt (σ F.μ) k →
      q (t, s) = fun j => F.wound (bumpShift n) j (update σ F.μ (Circle.exp (h t)) j) := by
    refine fun t s e => funext fun j => ?_
    rcases eq_or_ne j F.μ with rfl | hj
    · have : (1 - s) * bumpShift n (h t) - s * (2 * π * F.turnsAt (σ F.μ) k) =
          bumpShift n (h t) := by
        rcases e with rfl | e
        · simp
        · rw [bumpShift, e]
          ring
      simp only [q, update_self, this, F.wound_self_exp _ (hh t)]
    · simp only [q, update_of_ne hj]
  let G : C(unitInterval × unitInterval, SymmetricProductSpace S d) :=
    ⟨fun z => SymmetricProductSpace.mk (q z),
      SymmetricProductSpace.isQuotientMap_mk.continuous.comp hq⟩
  have h0 : h 0 = fallHeight n (F.turnsAt (σ F.μ) k) := by simp [h]
  have h1 : h 1 = returnHeight n (F.turnsAt (σ F.μ) k) := by simp [h]
  refine ⟨Quot.mk _ (WhitneyPath.toDisk (hx := hmem _ (Or.inl rfl)) (hy := hmem _ (Or.inr rfl))
    { toFun := fun t => ⟨G.curry t, ?_, ?_⟩
      continuous_toFun := Continuous.subtype_mk G.curry.continuous _
      source' := Subtype.ext (ContinuousMap.ext fun s => congrArg SymmetricProductSpace.mk
        ((key 0 s (Or.inr (by rw [h0, hva]))).trans (by rw [h0]; rfl)))
      target' := Subtype.ext (ContinuousMap.ext fun s => congrArg SymmetricProductSpace.mk
        ((key 1 s (Or.inr (by rw [h1, hvb]))).trans (by rw [h1]; rfl))) })⟩
  · exact mem_of_eq_of_mem (congrArg SymmetricProductSpace.mk (key t 0 (Or.inl rfl)))
      (mk_mem_torus _ _)
  · refine (mk_mem_torus_iff (c := fun j _ => q (t, 1) j) (σ := σ)).2 ⟨p, fun j => ?_⟩
    rcases eq_or_ne j F.μ with rfl | hj
    · have := (F.level_add_mul (-k)).2 (F.core_self_mem_iff.1 (hp F.μ))
      rw [Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg, ← F.sub_turnsAt,
        ← (F.isRadial F.μ).mem_iff (p F.μ) (_, h t) (hh t)] at this
      simpa [q, ← sub_eq_add_neg] using this
    · simp only [q, update_of_ne hj]
      exact (F.wound_mem_iff _ hj).2 (hp j)

end FloerAnalysis.Surgery
