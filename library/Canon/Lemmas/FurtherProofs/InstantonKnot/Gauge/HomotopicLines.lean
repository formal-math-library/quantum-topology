/-
Complex lines which are pulled back by homotopic maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line

/-!
# Homotopic maps and complex lines

The lines which are pulled back to a compact manifold by homotopic maps are isomorphic.  The
manifold may have a boundary.

## Main result

* `FurtherProofs.InstantonKnot.IsLineField.exists_mapsLine_of_homotopy`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] {P : M → Matrix (Fin m) (Fin m) ℂ}

/-- Isometries between lines compose. -/
theorem MapsLine.mul {P₁ P₂ P₃ R S : Matrix (Fin m) (Fin m) ℂ} (h : MapsLine R P₁ P₂)
    (h' : MapsLine S P₂ P₃) : MapsLine (S * R) P₁ P₃ := by
  obtain ⟨s, s', hs, hs', hR⟩ := h
  obtain ⟨t, t', ht, ht', hS⟩ := h'
  obtain ⟨c, hc⟩ := ht.exists_eq_mul hs'
  refine ⟨s, _, hs, ht'.circle_mul c, fun a b => ?_⟩
  have h1 (d : Fin m) : S a d * R d b = c * t' a * conj (s b) * (t d * conj (t d)) := by
    rw [hS, hR, hc]
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun d _ => h1 d, ← Finset.mul_sum, ht.sum_eq, mul_one]

/-- **Lines which are pulled back by homotopic maps are isomorphic.** -/
theorem IsLineField.exists_mapsLine_of_homotopy [CompactSpace N] (h : IsLineField I P)
    {G : unitInterval × N → M} (hG : Continuous G) (hG' : ∀ t, ContMDiff J I ∞ fun y => G (t, y)) :
    ∃ R : N → Matrix (Fin m) (Fin m) ℂ, (∀ a b, ContMDiff J 𝓘(ℝ, ℂ) ∞ fun y => R y a b) ∧
      ∀ y, MapsLine (R y) (P (G (0, y))) (P (G (1, y))) := by
  let r (s t : unitInterval) : Prop := ∃ R : N → Matrix (Fin m) (Fin m) ℂ,
    (∀ a b, ContMDiff J 𝓘(ℝ, ℂ) ∞ fun y => R y a b) ∧
      ∀ y, MapsLine (R y) (P (G (s, y))) (P (G (t, y)))
  have hPG : Continuous fun q : unitInterval × N => P (G q) :=
    continuous_matrix fun a b => (h.contMDiff a b).continuous.comp hG
  refine PreconnectedSpace.induction₂' r (fun s => ?_) ⟨fun s t u h1 h2 => ?_⟩ 0 1
  · have hne (y : N) : P (G (s, y)) * 1 * P (G (s, y)) ≠ 0 := by
      obtain ⟨v, hv⟩ := h.exists_projectsOnto (G (s, y))
      exact hv.mul_one_mul_ne_zero
    have h1 : ∀ᶠ t in 𝓝 s, ∀ y ∈ (univ : Set N), P (G (t, y)) * 1 * P (G (s, y)) ≠ 0 ∧
        P (G (s, y)) * 1 * P (G (t, y)) ≠ 0 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have h2 : Continuous fun q : unitInterval × N => P (G (s, q.2)) :=
        hPG.comp (continuous_const.prodMk continuous_snd)
      exact (((hPG.mul continuous_const).mul h2).continuousAt.eventually_ne (hne y)).and
        (((h2.mul continuous_const).mul hPG).continuousAt.eventually_ne (hne y))
    have h3 (t u : unitInterval) (h4 : ∀ y, P (G (u, y)) * 1 * P (G (t, y)) ≠ 0) : r t u :=
      ⟨fun y => compression 1 (P (G (t, y))) (P (G (u, y))), fun a b y =>
        contMDiffAt_compression (fun a b => ((h.contMDiff a b).comp (hG' t)).contMDiffAt)
          (fun a b => ((h.contMDiff a b).comp (hG' u)).contMDiffAt) (h4 y) a b, fun y => by
        obtain ⟨v, hv⟩ := h.exists_projectsOnto (G (t, y))
        obtain ⟨w, hw⟩ := h.exists_projectsOnto (G (u, y))
        exact hv.mapsLine_compression hw (h4 y)⟩
    filter_upwards [h1] with t ht
    exact ⟨h3 s t fun y => (ht y trivial).1, h3 t s fun y => (ht y trivial).2⟩
  · obtain ⟨R, hR, hR'⟩ := h1
    obtain ⟨S, hS, hS'⟩ := h2
    exact ⟨fun y => S y * R y, fun a b y => contMDiffAt_matrix_mul (fun a b => hS a b y)
      (fun a b => hR a b y) a b, fun y => (hR' y).mul (hS' y)⟩

end FurtherProofs.InstantonKnot
