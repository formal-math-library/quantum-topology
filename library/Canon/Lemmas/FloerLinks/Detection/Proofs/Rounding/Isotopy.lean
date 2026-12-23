/-
An isotopy that follows a regular family of sides with transversal signs.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.KeptSigns
import Canon.Bridge.Proofs.Waldhausen.Sweep.SliceMotion
import Canon.Other.Proofs.Lemmas.Manifold.KeepingFlow

/-!
# A regular family of sides is followed by an isotopy

Along a family of functions let the zeros stay regular inside a compact set and let a second family
stay transversal to them.  An isotopy supported in any given neighbourhood of that set carries the
sides of time zero to those of every time and keeps, on the edge, the three signs of the second
function.

## Main results

* `FloerLinks.Detection.exists_isotopy_of_family`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Along a family of sides with zeros in a compact set, regular and with transversal signs, an
isotopy supported near this set follows the sides and the signs on their edges. -/
theorem exists_isotopy_of_family {H S : ℝ → N → ℝ} {L W : Set N}
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → x ∈ L)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H t) x ≠ 0)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H t y, S t y)) x)) :
    ∃ e : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), Continuous (fun p : ℝ × N => e p.1 p.2) ∧
      (∀ x, e 0 x = x) ∧ (∀ t, ∀ x ∉ W, e t x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
        (0 < H t (e t x) ↔ 0 < H 0 x) ∧ (H t (e t x) = 0 ↔ H 0 x = 0) ∧
        (H 0 x = 0 →
          (0 < S t (e t x) ↔ 0 < S 0 x) ∧ (S t (e t x) = 0 ↔ S 0 x = 0)) := by
  have hat : ∀ t : ℝ, ContMDiff (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) ∞ fun y : N => ((t, y) : ℝ × N) :=
    fun t => contMDiff_const.prodMk contMDiff_id
  have hHs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H t) := fun t => hH.comp (hat t)
  have hSs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S t) := fun t => hS.comp (hat t)
  obtain ⟨e, hec, -, he0, heoff, heZ⟩ := Canon.exists_motion_of_family (M := N) (ι := Fin 2)
    (σ := ![fun p => H p.1 p.2, fun p => S p.1 p.2])
    (Z := ![{p | H p.1 p.2 = 0}, {p | H p.1 p.2 = 0 ∧ S p.1 p.2 = 0}]) (L := L) (W := W)
    (fun i => by fin_cases i <;> [exact hH; exact hS])
    (fun i => by
      fin_cases i
      · exact isClosed_eq hH.continuous continuous_const
      · exact (isClosed_eq hH.continuous continuous_const).inter
          (isClosed_eq hS.continuous continuous_const))
    hL hW hLW
    (fun i p hp hp1 => by fin_cases i <;> [exact hzero _ hp1 _ hp; exact hzero _ hp1 _ hp.1])
    (fun i p hp _ => by fin_cases i <;> [exact hp; exact hp.2])
    (fun r hr x _ v => by
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (H r) x := (hHs r x).mdifferentiableAt (by simp)
      by_cases hx : H r x = 0 ∧ S r x = 0
      · obtain ⟨w, hw0, hw1⟩ := (Canon.surjective_mfderiv_pair_iff hd
          ((hSs r x).mdifferentiableAt (by simp))).1 (htr r hr x hx.1 hx.2) (v 0) (v 1)
        exact ⟨w, fun i _ => by fin_cases i <;> [exact hw0; exact hw1]⟩
      by_cases hx0 : H r x = 0
      · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H r) x
        obtain ⟨w, hw⟩ := LinearMap.surjective (f := D.toLinearMap) (fun e =>
          hreg r hr x hx0 (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)) (v 0)
        exact ⟨w, fun i hi => by fin_cases i <;> [exact hw; exact absurd hi hx]⟩
      · exact ⟨0, fun i hi => by fin_cases i <;> [exact absurd hi hx0; exact absurd hi hx]⟩)
    (fun i p hp _ => Filter.Eventually.of_forall fun q hq => by
      fin_cases i
      · exact hq 0 hp
      · exact ⟨hq 0 hp.1, hq 1 hp⟩)
  refine ⟨e, hec, he0, heoff, fun t ht x => ?_⟩
  have hcurve : ∀ t', Continuous fun r : ℝ => (r * t', e (r * t') x) := fun t' =>
    (continuous_id.mul continuous_const).prodMk
      (hec.comp ((continuous_id.mul continuous_const).prodMk continuous_const))
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, r * t ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨mul_nonneg hr.1 ht.1, mul_le_one₀ hr.2 ht.1 ht.2⟩
  have hz : ∀ r ∈ Icc (0 : ℝ) 1, H r (e r x) = 0 ↔ H 0 x = 0 := fun r hr => heZ r hr 0 x
  have hz' : ∀ r ∈ Icc (0 : ℝ) 1,
      (H r (e r x) = 0 ∧ S r (e r x) = 0) ↔ (H 0 x = 0 ∧ S 0 x = 0) := fun r hr => heZ r hr 1 x
  have hsz : H 0 x = 0 → ∀ r ∈ Icc (0 : ℝ) 1, S r (e r x) = 0 ↔ S 0 x = 0 := fun h0 r hr => by
    simpa [(hz r hr).2 h0, h0] using hz' r hr
  refine ⟨?_, hz t ht, fun h0 => ⟨?_, hsz h0 t ht⟩⟩
  · have := Canon.Sutured.pos_iff_of_zero_iff (g := fun r => H (r * t) (e (r * t) x))
      (hH.continuous.comp (hcurve t)).continuousOn fun r hr => by
        simp [hz _ (hmem r hr), he0]
    simpa [he0] using this
  · have := Canon.Sutured.pos_iff_of_zero_iff (g := fun r => S (r * t) (e (r * t) x))
      (hS.continuous.comp (hcurve t)).continuousOn fun r hr => by
        simp [hsz h0 _ (hmem r hr), he0]
    simpa [he0] using this

end FloerLinks.Detection
