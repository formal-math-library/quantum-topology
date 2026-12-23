/-
Limits of rigid discs with two positive ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ChainDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeadedLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.StarSides

/-!
# Limits of rigid discs with two positive ends

Rigid discs with two positive ends, at whose second one the boundary changes from one part of the
conical Lagrangian to another one, have limits that do not break: those of a link, and those of a
cobordism.

## Main results

* `KnotContact.Compactness.IsSetting.exists_starLimit_of_sides`: discs of a link.
* `KnotContact.Compactness.IsSetting.exists_starLimit_of_levels`: discs of a cobordism.
-/

open Set

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {c : ι} {deg : ι → ℤ} {A : Set ι}

/-- A cluster with its two positive ends above and the degrees equal has a limit disc with free
punctures. -/
theorem IsSidedLevelDegree.exists_isFree_of_pos {κ : Type} [Fintype κ] {x ρ : ℕ → ℝ}
    {p r : ℕ → κ → ℝ} {e : κ → ι} {i₀ : κ} (hdeg : IsSidedLevelDegree 𝒯 L R V L₀ L₁ deg A)
    (h : IsSetting 𝒯 L R V) (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)
    (hB : IsBuilding 𝒯 L R V T u x ρ c p r e) (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀)
    (hA : ∀ i, e i ∈ A ↔ i = i₀) (hc : 0 < V.action c) (hN : deg c ≤ ∑ i, deg (e i)) :
    ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, ∀ a ∈ D.points, D.IsFree e a := by
  classical
  obtain ⟨i, hi', hi''⟩ | ⟨D, hD, hpos⟩ := hB.hasOneEnd_or
  · exact absurd (hi'' ▸ (hi' i₀ ▸ hi.action_neg)) hc.not_gt
  have hpart := hdeg.sum_deg_part_le h hL₀ hL₁ D hi hA hD hpos
  obtain ⟨-, h1⟩ | ⟨-, h1, h2⟩ := hdeg.end_or_middle h hL₀ hL₁ D hi hD hpos
  · rw [sum_eq_sum_parts D.mem_points] at hN
    exact absurd (hN.trans (Finset.sum_le_sum hpart)) h1.not_ge
  refine ⟨D, fun a ha => ?_⟩
  have h3 := LimitDisc.deg_chord_le (N := 0) hpart (by linarith) ha
  rw [add_zero] at h3
  by_cases ha' : a = D.point i₀
  · subst ha'
    have hi₀ := hi.part D hD hL₀ hL₁
    have hA₀ := forall_mem_part_iff D hA
    have hc₀ : V.action (D.chord (D.point i₀)) < 0 :=
      (h.action_ne_zero _).lt_or_gt.resolve_right fun h4 => h3.not_gt <|
        (hdeg.sum_deg_le h hL₀ hL₁ (hD _ ha) hi₀ hA₀).2 (fun h5 => ((h1 _ ha).1 h5).not_gt h4) h4
    exact hdeg.hasOneEnd_of_le h hL₀ hL₁ (hD _ ha) hi₀ hA₀ ((h1 _ ha).2 hc₀) hc₀ h3
  · have h4 := hi.action_chord_pos D hpos ha ha'
    exact ((hD a ha).hasOneEnd_or_lt h hdeg.isLevelDegree.isDegree
      (fun h5 => ((h1 _ ha).1 h5).not_gt h4) h4 (hi.action_pos_part D ha')).resolve_right h3.not_gt

variable {k : ℕ} {a : ℕ → Fin k → ℝ} {e : Fin k → ι} {i₀ : Fin k}

namespace StarLimit

variable (s : StarLimit 𝒯 L R V T a u c e) (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)
  (hs : ∀ n, HasSides V L₀ L₁ (a n) e i₀ (u n)) (h : IsSetting 𝒯 L R V)

include hL₀ hL₁ hs h

/-- Limits of rigid discs of a link with two positive ends do not break. -/
theorem broken_eq_empty_of_sides (hdeg : IsSidedDegree 𝒯 L R V L₀ L₁ deg)
    (hr : deg c ≤ ∑ i, deg (e i) + 1) : s.broken = ∅ := by
  obtain h1 | ⟨i, hi, h1, h2⟩ := s.broken_eq_empty_or_of_sides hL₀ hL₁ hs h hdeg (by omega)
  · exact h1
  · have h3 : ∀ l ∈ s.broken, ∑ j with s.source j = l, deg (e j) < deg (s.chord l) := by
      rw [hi]
      rintro l rfl
      omega
    have h4 := Finset.sum_lt_sum (fun l _ => s.sum_le_of_lt h3 l)
      ⟨i, Finset.mem_univ i, h3 i (hi ▸ rfl)⟩
    rw [Finset.sum_fiberwise] at h4
    omega

/-- Limits of rigid discs of a cobordism with two positive ends do not break. -/
theorem broken_eq_empty_of_levels (hdeg : IsSidedLevelDegree 𝒯 L R V L₀ L₁ deg A)
    (hr : deg c ≤ ∑ i, deg (e i)) : s.broken = ∅ := by
  have h1 := hdeg _ s.mem_target _ _ _ _ _ s.isEndDisc (s.pos_or_hasSides hL₀ hL₁ hs h) s.action_lt
  have h2 (i) (hi : i ∈ s.broken) :
      ∑ j with s.source j = i, deg (e j) < deg (s.chord i) ∨
        (s.chord i ∈ A ↔ 0 < V.action (s.chord i)) ∧
          ∑ j with s.source j = i, deg (e j) ≤ deg (s.chord i) := by
    obtain ⟨m, σ, hw, hm, hσ⟩ := s.exists_equiv hi
    rw [← hσ deg]
    exact (hdeg _ (s.isEndDisc_lower i hi).1 _ _ _ _ _ hw
      ((s.pos_or_hasSides_lower hL₀ hL₁ hs h hi).imp (fun h => ⟨h.1, fun j => h.2 _⟩)
        fun ⟨j, hj⟩ => ⟨_, hj.comp_equiv σ⟩) hm).imp And.right fun h => ⟨h.1, h.2.2⟩
  have h3 (i) : ∑ j with s.source j = i, deg (e j) ≤ deg (s.chord i) := by
    by_cases hi : i ∈ s.broken
    · exact (h2 i hi).elim le_of_lt And.right
    · exact (s.sum_eq_of_notMem deg hi).le
  have h4 : ∑ i, deg (s.chord i) ≤ deg c := h1.elim (fun h => h.2.le) fun h => h.2.2
  have h5 : ∑ i, ∑ j with s.source j = i, deg (e j) = ∑ i, deg (e i) := Finset.sum_fiberwise _ _ _
  refine eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨-, h1⟩ | ⟨-, h1, -⟩ := h1
  · linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i]
  obtain h6 | ⟨h6, -⟩ := h2 i hi
  · linarith [Finset.sum_lt_sum (fun i _ => h3 i) ⟨i, Finset.mem_univ i, h6⟩]
  · exact (h.action_ne_zero (s.chord i)).lt_or_gt.elim (fun h7 => h7.not_gt (h6.1 ((h1 i).2 h7)))
      fun h7 => h7.not_gt ((h1 i).1 (h6.2 h7))

end StarLimit

namespace IsSetting

variable (h : IsSetting 𝒯 L R V) (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)
  (hL : Disjoint L₀ L₁) (ha : ∀ n, StrictMono (a n))
  (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n)) (hc : 0 < V.action c)
  (hs : ∀ n, HasSides V L₀ L₁ (a n) e i₀ (u n))

include h hL₀ hL₁ hL ha hu hc hs

/-- **Rigid discs of a link with two positive ends** have limits that do not break. -/
theorem exists_starLimit_of_sides (hdeg : IsSidedDegree 𝒯 L R V L₀ L₁ deg)
    (hr : deg c ≤ ∑ i, deg (e i) + 1) : ∃ s : StarLimit 𝒯 L R V T a u c e, s.broken = ∅ := by
  obtain ⟨s⟩ := h.nonempty_starLimit_of_sides hL₀ hL₁ hL hdeg ha hu hc hs (by omega)
  exact ⟨s, s.broken_eq_empty_of_sides hL₀ hL₁ hs h hdeg hr⟩

/-- **Rigid discs of a cobordism with two positive ends** have limits that do not break. -/
theorem exists_starLimit_of_levels (hdeg : IsSidedLevelDegree 𝒯 L R V L₀ L₁ deg A)
    (heA : ∀ i, e i ∈ A ↔ i = i₀) (hr : deg c ≤ ∑ i, deg (e i)) :
    ∃ s : StarLimit 𝒯 L R V T a u c e, s.broken = ∅ := by
  obtain ⟨φ, ρ, r, hφ, hB, hi₀⟩ := h.exists_isBuilding_of_sides hL₀ hL₁ hL ha hu hs
  obtain ⟨D, hD⟩ := hdeg.exists_isFree_of_pos h hL₀ hL₁ hB hi₀ heA hc hr
  obtain ⟨s⟩ := D.nonempty_starLimit h ha hu hφ fun a ha => .inl (hD a ha)
  exact ⟨s, s.broken_eq_empty_of_levels hL₀ hL₁ hs h hdeg hr⟩

end IsSetting

end KnotContact.Compactness

end
