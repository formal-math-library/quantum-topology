/-
Diffeomorphisms follow a family of sides and signs.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.KeptSigns
import Canon.Bridge.Proofs.Waldhausen.Sweep.SliceMotion

/-!
# Motions of sides and signs

A side of a closed three-manifold moves in a family, and so does a function that is transverse to
its edge, the sign.  Then diffeomorphisms carry the side and the signs on the edge at the beginning
to those at every later time.

## Main results

* `FurtherProofs.PropertyP.exists_motion_of_sides`
-/

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {H S : ℝ → N → ℝ}

/-- **Motions of sides and signs.**  If the sides `0 ≤ H t` are regular and the signs `S t` are
transverse to their edges, diffeomorphisms carry the side and the signs on the edge at the time `0`
to those at each time of the unit interval. -/
theorem exists_motion_of_sides
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, Chartwise.IsCompactSide (H t))
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H t y, S t y)) x)) :
    ∃ e : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Continuous (fun p : ℝ × N => e p.1 p.2) ∧ (∀ x, e 0 x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (0 ≤ H t (e t x) ↔ 0 ≤ H 0 x) ∧ (H t (e t x) = 0 ↔ H 0 x = 0) ∧
        (H 0 x = 0 → (0 < S t (e t x) ↔ 0 < S 0 x) ∧ (S t (e t x) = 0 ↔ S 0 x = 0)) := by
  have hHs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H t) := fun t =>
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hSs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S t) := fun t =>
    hS.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨e, hec, -, he0, -, heZ⟩ := exists_motion_of_family (M := N) (ι := Fin 2)
    (σ := ![fun p => H p.1 p.2, fun p => S p.1 p.2])
    (Z := ![{p | H p.1 p.2 = 0}, {p | H p.1 p.2 = 0 ∧ S p.1 p.2 = 0}]) (L := univ) (W := univ)
    (fun i => by fin_cases i <;> [exact hH; exact hS])
    (fun i => by
      fin_cases i
      · exact isClosed_eq hH.continuous continuous_const
      · exact (isClosed_eq hH.continuous continuous_const).inter
          (isClosed_eq hS.continuous continuous_const))
    isCompact_univ isOpen_univ subset_rfl (fun i p _ _ => mem_univ _)
    (fun i p hp _ => by fin_cases i <;> [exact hp; exact hp.2])
    (fun r hr x _ v => by
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (H r) x := (hHs r x).mdifferentiableAt (by simp)
      by_cases hx : H r x = 0 ∧ S r x = 0
      · obtain ⟨w, hw0, hw1⟩ := (surjective_mfderiv_pair_iff hd
          ((hSs r x).mdifferentiableAt (by simp))).1 (ht r hr x hx.1 hx.2) (v 0) (v 1)
        exact ⟨w, fun i _ => by fin_cases i <;> [exact hw0; exact hw1]⟩
      by_cases hx0 : H r x = 0
      · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H r) x
        obtain ⟨w, hw⟩ := LinearMap.surjective (f := D.toLinearMap) (fun e =>
          (hc r hr).regular x hx0 (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)) (v 0)
        exact ⟨w, fun i hi => by fin_cases i <;> [exact hw; exact absurd hi hx]⟩
      · exact ⟨0, fun i hi => by fin_cases i <;> [exact absurd hi hx0; exact absurd hi hx]⟩)
    (fun i p hp _ => Eventually.of_forall fun q hq => by
      fin_cases i
      · exact hq 0 hp
      · exact ⟨hq 0 hp.1, hq 1 hp⟩)
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t (e t x) = 0 ↔ H 0 x = 0 := fun t ht x => heZ t ht 0 x
  have hz' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H 0 x = 0 → (S t (e t x) = 0 ↔ S 0 x = 0) :=
    fun t ht x hx => by
      have h : (H t (e t x) = 0 ∧ S t (e t x) = 0) ↔ (H 0 x = 0 ∧ S 0 x = 0) := heZ t ht 1 x
      simpa [hx, (hz t ht x).2 hx] using h
  -- signs along the curves of the motion
  have hpos : ∀ {g : ℝ × N → ℝ}, Continuous g → ∀ {x}, (∀ t ∈ Icc (0 : ℝ) 1,
      g (t, e t x) = 0 ↔ g (0, x) = 0) → ∀ t ∈ Icc (0 : ℝ) 1, (0 < g (t, e t x) ↔ 0 < g (0, x)) :=
    fun {g} hg {x} h t ht => by
      have h1 := pos_iff_of_zero_iff (g := fun r => g (r * t, e (r * t) x))
        (Continuous.continuousOn (by
          refine hg.comp (Continuous.prodMk (by fun_prop) ?_)
          exact hec.comp (Continuous.prodMk (by fun_prop) continuous_const))) fun r hr => by
          simpa [he0] using h (r * t) ⟨mul_nonneg hr.1 ht.1, mul_le_one₀ hr.2 ht.1 ht.2⟩
      simpa [he0] using h1
  refine ⟨e, hec, he0, fun t ht x => ⟨?_, hz t ht x, fun hx =>
    ⟨hpos hS.continuous (fun r hr => hz' r hr x hx) t ht, hz' t ht x hx⟩⟩⟩
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, hz t ht x, eq_comm (a := H 0 x)]
  exact or_congr_left (hpos hH.continuous (fun r hr => hz r hr x) t ht)

end FurtherProofs.PropertyP
