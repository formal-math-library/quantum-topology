/-
The classes of a winding diagram with many turns.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingLevels
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.CutPotential

/-!
# The classes of a wide winding diagram

For a frame whose cores meet the lower circles in an odd number of generators, every winding
diagram with enough turns has a label that discs keep, with odd classes.  For each level `t` of the
knot's diagram one of them lies over the generators of the knot's diagram.

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_wide_classes`
-/

open scoped Manifold ContDiff Real
open Set Function HeegaardFloer

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

open FloerAnalysis FloerAnalysis.Surgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {Hb H : Fin d → ℝ → ℝ}

/-- **The classes of a wide winding diagram.**  All levels of the knot's diagram are in `[-B, B]`,
and some winding diagram with at least `N` turns has a label that discs keep, with odd classes,
such that for each `t` in `[-B, B]` one class lies over the generators of the knot's diagram with
`k = a + t` plus their turns full turns. -/
theorem exists_wide_classes
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))) (N : ℕ) :
    ∃ B a b : ℕ, N ≤ a + b + 1 ∧
      (∀ v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)), |F.coreGrading Hb v.1| ≤ B) ∧
      ∃ lab : (F.tripleW a b).Generator 0 1 → ZMod (a + b + 1),
        (∀ x y, Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
          x.1 y.1) → lab y = lab x) ∧
        (∀ l, Odd (Nat.card {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))})) ∧
        ∀ t : ℤ, |t| ≤ B → ∃ (r : ZMod (a + b + 1))
          (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
            {x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))}),
          ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
            v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
            t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
            (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
              (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j) := by
  classical
  have : T2Space S := F.isOfType.t2Space
  obtain ⟨C, hC⟩ := hW.exists_label WindingFrame.isMiddle (by norm_num)
  have hbound : ∀ {c : Fin d → Circle → S} (f : (Fin d → Circle) → ℤ),
      (∀ j, {u | ∃ i, c j u ∈ range (F.lower i)}.Finite) →
      ∃ B : ℕ, ∀ σ, IsCrossingTuple (range ∘ F.lower) c σ → |f σ| ≤ B := fun {c} f hfin => by
    obtain ⟨B, hB⟩ := (((Set.Finite.pi hfin).subset
      fun σ (hσ : IsCrossingTuple (range ∘ F.lower) c σ) j _ =>
        ⟨hσ.choose j, hσ.choose_spec j⟩).image fun σ => (f σ).natAbs).bddAbove
    exact ⟨B, fun σ hσ => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hB (mem_image_of_mem _ hσ)⟩
  obtain ⟨B₁, hB₁⟩ := hbound (baseTurns F.s₀ F.μ Hb) (finite_core_lower F)
  obtain ⟨B₂, hB₂⟩ := hbound (longTurns H) (finite_longFamily_lower F)
  set a := C.natAbs + 2 * (B₁ + B₂) + N + 1
  obtain ⟨Hw, hHw, h0⟩ := exists_windingLift_init hW.isRadius hW.isBand a a WindingFrame.isMiddle
    (by norm_num) (hW.isLift F.μ)
  obtain ⟨hband, hout⟩ := hC a a hHw h0
  have hclass : ∀ t : ℤ, |t| ≤ B₁ → ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
      {y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a a)) //
        surgeryLabel (a + a + 1) (F.winding a a) (update H F.μ Hw) y =
          ((C - a - t : ℤ) : ZMod (a + a + 1))},
      ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
        v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + a ∧
        t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
        (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a a j
          (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a a F.s₀ σ k j) := fun t ht => by
    have hCa := Int.abs_eq_natAbs C
    have ht' := abs_le.1 ht
    obtain ⟨E, hE⟩ := hW.exists_classEquiv (B := (B₁ : ℤ) + B₂) WindingFrame.isMiddle (by norm_num)
      F.isCurveFamily_core (F.isCurveFamily_winding a a) hband hout
      (fun σ hσ => (hB₁ σ hσ).trans (by omega)) (fun τ hτ => (hB₂ τ hτ).trans (by omega))
      (t := t) (by omega) (by omega)
    refine ⟨E, fun v => ⟨torusParam F.core v.1,
      ((a : ℤ) + baseTurns F.s₀ F.μ Hb (torusParam F.core v.1) + t).toNat, ?_, ?_⟩⟩
    · exact (generatorEquiv F.isCurveFamily_core _ v).2
    · obtain ⟨h₁, h₂⟩ : -(B₁ : ℤ) ≤ baseTurns F.s₀ F.μ Hb (torusParam F.core v.1) ∧
          baseTurns F.s₀ F.μ Hb (torusParam F.core v.1) ≤ B₁ :=
        abs_le.1 (hB₁ _ (generatorEquiv F.isCurveFamily_core (range ∘ F.lower) v).2)
      refine ⟨(mk_torusParam v.2.2).symm, by omega, by omega, ?_⟩
      rw [← hE v]
      exact (mk_torusParam (E v).1.2.2).symm
  refine ⟨B₁, a, a, by omega, fun v => ?_,
    fun x => surgeryLabel (a + a + 1) (F.winding a a) (update H F.μ Hw) x.1, ?_⟩
  · have h := hB₁ (torusParam F.core v.1) (generatorEquiv F.isCurveFamily_core _ v).2
    rwa [WindingFrame.coreGrading, abs_neg]
  -- the degrees
  have hHmG : ∀ s, Circle.exp (Hb F.μ s) = F.map (F.band F.μ (s, 0)) := fun s => by
    rw [hW.isLift_meridian.2, hW.meridian]
  obtain ⟨-, hdeg⟩ := hW.isRadius.windingLift_outside hW.isBand WindingFrame.isMiddle (by norm_num)
    hW.isLift_meridian.1 hHmG hW.degree_meridian (hW.isLift F.μ) hHw h0 (n := 0)
    (fun θ => by simp [hW.degree_zero F.μ θ])
  let deg : Fin d → ℤ := fun j => if j = F.μ then 0 - (a + a + 1 : ℤ) else 0
  have hH : ∀ j, IsCircleLift F.map (F.winding a a j) (update H F.μ Hw j) := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simpa [WindingFrame.winding, windingFamily] using hHw
    · simpa [WindingFrame.winding, windingFamily, hj] using hW.isLift j
  have hdj : ∀ j θ, update H F.μ Hw j (θ + 2 * π) = update H F.μ Hw j θ + deg j * (2 * π) :=
    fun j θ => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simpa [deg] using hdeg θ
    · simpa [deg, hj] using hW.degree_zero j θ
  have hN : ∀ j, (deg j : ZMod (a + a + 1)) = 0 := fun j => by
    simp only [deg]
    split_ifs
    · rw [zero_sub, Int.cast_neg, neg_eq_zero]
      exact_mod_cast ZMod.natCast_self (a + a + 1)
    · exact Int.cast_zero
  obtain ⟨Φ, R, m, hΦ, hμ, hw⟩ := exists_cutPotential F
  obtain ⟨E, -⟩ := hclass 0 (by simp)
  refine ⟨fun x y ⟨ψ⟩ => surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower
      (F.isCurveFamily_winding a a) hW.apply_one hH hdj hN ψ,
    fun l => odd_card_surgeryLabel hΦ hW.apply_one hW.disjoint (F.isCurveFamily_winding a a)
      (hw a a) hH hdj hN (finite_winding_lower F a a) (F.isCurveFamily_core.continuous F.μ) hμ
      hW.isLift_meridian hW.degree_meridian (finite_core_lower F F.μ)
      (r₀ := ((C - a - (0 : ℤ) : ℤ) : ZMod (a + a + 1))) (Nat.card_congr E ▸ hodd) l,
    fun t ht => ⟨_, hclass t ht⟩⟩

end FurtherProofs.LensSpaceIntegral
