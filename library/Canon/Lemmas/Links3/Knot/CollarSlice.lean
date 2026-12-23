/-
Charts of link cobordisms along their collars, and levels that are no links.
-/
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.TrackOrientation

/-!
# Levels of link cobordisms

## Main results

* `Knot.IsCollarOn.exists_isPositiveChart`: where a surface in `ℝ³ × ℝ` is a collar over a link,
  every point of it lies in a positive parametrization whose first partial derivative there is the
  velocity of the link and whose second one points to later times.
* `Knot.Link.not_forall_mem_carrier_iff_eq`: no link consists of a single point.
* `Knot.mem_capCobordism_half_iff`: the level of the cap at the time `1 / 2` is a single point.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Where a surface in `ℝ³ × ℝ` is a collar over a link, every point of it lies in a positive
parametrization whose first partial derivative there is the velocity of the link and whose second
one points to later times. -/
theorem IsCollarOn.exists_isPositiveChart {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    {I : Set ℝ} (h : IsCollarOn C c I L) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) (i : Fin n) (s : ℝ) :
    ∃ V φ, IsPositiveChart C c V φ ∧ ∃ q ∈ V, φ q = (L i s, t) ∧
      fderiv ℝ φ q (1, 0) = (deriv (L i) s, 0) ∧ 0 < (fderiv ℝ φ q (0, 1)).2 := by
  have hch : IsPositiveChart {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ L.carrier} c
      (Set.Ioo (s - Real.pi) (s + Real.pi) ×ˢ I) (fun q : ℝ × ℝ => (L i q.1, q.2)) := by
    refine isPositiveChart_cylinderMap L c i hI s le_rfl fun τ hτ r => ?_
    rw [(h τ hτ).2 i r]
    exact wedge_collarCoframe_pos (L.deriv_ne_zero i r)
  have hfam : ContDiff ℝ ∞ fun p : ℝ × ℝ => (fun _ : ℝ => L) p.1 i p.2 :=
    (L.contDiff i).comp contDiff_snd
  refine ⟨_, _, hch.of_inter_eq (U₀ := {p | p.2 ∈ I}) (hI.preimage continuous_snd) ?_
    (fun q hq => hq.2) (fun _ _ => rfl), (s, t),
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ht⟩, rfl,
    Link.fderiv_traceMap_fst (fun _ => L) hfam (s, t), ?_⟩
  · ext q
    exact ⟨fun hq => ⟨((h q.2 hq.2).1 q.1).2 hq.1, hq.2⟩,
      fun hq => ⟨((h q.2 hq.2).1 q.1).1 hq.1, hq.2⟩⟩
  · rw [Link.fderiv_traceMap_snd (fun _ => L) hfam (s, t)]
    exact one_pos

/-- No link consists of a single point. -/
theorem Link.not_forall_mem_carrier_iff_eq (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ¬ ∀ x, x ∈ L.carrier ↔ x = x₀ := by
  intro h
  obtain ⟨i, s, hs⟩ := Link.mem_carrier.1 ((h x₀).2 rfl)
  obtain ⟨-, k, hk⟩ := L.injective (((h _).1 (L.apply_mem_carrier i Real.pi)).trans
    ((h _).1 (L.apply_mem_carrier i 0)).symm)
  have hpi := Real.pi_pos
  have h2 : (1 : ℝ) = k * 2 := by nlinarith
  have h3 : (1 : ℤ) = k * 2 := by exact_mod_cast h2
  omega

/-- The level of the cap at the time `1 / 2` is a single point. -/
theorem mem_capCobordism_half_iff (x : EuclideanSpace ℝ (Fin 3)) :
    (x, (1 / 2 : ℝ)) ∈ capCobordism.carrier ↔ x = 0 := by
  change (x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 / 2)) ↔ _
  rw [capProfile_of_le (by norm_num), sub_self, mul_zero]
  refine ⟨fun ⟨h2, h01⟩ => ?_, fun hx => by simp [hx]⟩
  have hx0 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i
  fin_cases i
  · exact pow_eq_zero_iff two_ne_zero |>.1 hx0
  · exact pow_eq_zero_iff two_ne_zero |>.1 hx1
  · exact h2

end Knot
