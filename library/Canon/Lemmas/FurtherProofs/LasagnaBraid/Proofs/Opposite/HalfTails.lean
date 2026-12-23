/-
Braids with the tails of the outer halves.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Tails
import Canon.Lemmas.Lasagna.CableBraid.Reduction.TwistSigns

/-!
# Braids with half tails

Beside strands that move, the two tails run at half the speed over the radii from `1/2` stay on
the first and the last piece of the arc of the further pair.  If the strands keep off these two
pieces, the tails retract, so the class is that of the strands with the further pair at rest.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.Opposite.halfTails`: the paths.
* `FurtherProofs.LasagnaBraid.Opposite.mk_halfTails`: the retraction.
-/

open scoped ContDiff Topology
open Metric Set
open Lasagna Lasagna.Cup

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : Strand k)

/-- With both ends at rest the extended paths are the paths with the pair at rest. -/
theorem extendPaths_eq_addRestingPair (v : Strand k → ℝ → ℂ) {μ μ' : ℝ → ℂ}
    (hμ : ∀ r, μ r = strandPoint P 0) (hμ' : ∀ r, μ' r = strandPoint P Real.pi)
    (b : Strand (addPair k P.1)) (r : ℝ) :
    extendPaths P v μ μ' b r = addRestingPair P.1 (fun c => v c r) b := by
  obtain ⟨e1, e2⟩ := strandPoint_ends P
  obtain ⟨s0, s1, s2⟩ := extendPaths_spec P v μ μ'
  rcases Strand.old_or_born b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [s0, addRestingPair_old]
  · rw [addRestingPair_born]
    rcases Strand.old_or_new k P.1 (Strand.born k P.1 c) with ⟨a, e⟩ | h
    · exact absurd e (Strand.old_ne_born a c)
    rcases (ends_new P _).2 h with e | e <;> rw [e]
    · rw [s1, hμ, e1]
    · rw [s2, hμ', e2]

/-- The strands with the tails at half speed, at the stage `τ` of their retraction. -/
def halfTails (β δ τ : ℝ) (v : Strand k → ℝ → ℂ) : Strand (addPair k P.1) → ℝ → ℂ :=
  extendPaths P v (fun ρ => tailAt P δ τ (startSlope β) 0 (ρ / 2))
    fun ρ => tailAt P δ τ 1 Real.pi (ρ / 2)

/-- The strands keep off the two pieces of the arc that the tails use. -/
def IsOffTails (δ : ℝ) (v : Strand k → ℝ → ℂ) : Prop :=
  ∀ a, a.1 = P.1 → ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ θ : ℝ,
    θ ∈ Icc 0 (2 * δ) ∨ θ ∈ Icc (Real.pi - 2 * δ) Real.pi → v a ρ ≠ strandPoint P θ

variable {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hδβ : δ ≤ β / 4)
include hδ hβ hδβ

omit hδβ in
/-- The angles of the two tails. -/
theorem halfTail_angles {τ ρ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) :
    (∃ θ ∈ Icc 0 (2 * δ), tailAt P δ τ (startSlope β) 0 (ρ / 2) = strandPoint P θ) ∧
      ∃ θ ∈ Icc (Real.pi - 2 * δ) Real.pi, tailAt P δ τ 1 Real.pi (ρ / 2) = strandPoint P θ := by
  obtain ⟨hK, -⟩ := startSlope_neg hβ
  have hs : 6 * Real.pi * (ρ / 2 - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hρ.2])
  obtain ⟨⟨a1, a2⟩, -, a3⟩ :=
    excursion_mem hδ (6 * Real.pi * (ρ / 2 - 1 / 2) / startSlope β)
  obtain ⟨⟨b1, b2⟩, b3, -⟩ := excursion_mem hδ (6 * Real.pi * (ρ / 2 - 1 / 2) / 1)
  have a4 := a3 (div_nonneg_of_nonpos hs hK.le)
  have b4 := b3 (by rwa [div_one])
  exact ⟨⟨_, ⟨by nlinarith [hτ.1], by nlinarith [hτ.1, hτ.2]⟩, rfl⟩,
    ⟨_, ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1]⟩, rfl⟩⟩

/-- The retracted half tails make a braid. -/
theorem isBraidPath_halfTails {v : Strand k → ℝ → ℂ} (hv : IsBraidPath (1 : CablePerm k) v)
    (hoff : IsOffTails P δ v) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsBraidPath (1 : CablePerm (addPair k P.1)) (halfTails P β δ τ v) := by
  obtain ⟨e1, e2⟩ := strandPoint_ends P
  obtain ⟨s0, s1, s2⟩ := extendPaths_spec P v (fun ρ => tailAt P δ τ (startSlope β) 0 (ρ / 2))
    fun ρ => tailAt P δ τ 1 Real.pi (ρ / 2)
  obtain ⟨hK, hK1⟩ := startSlope_neg hβ
  have hπ := Real.pi_gt_three
  have hne : ∀ x θ : ℝ, x ∈ Icc 0 (2 * δ) → θ ∈ Icc (Real.pi - 2 * δ) Real.pi →
      strandPoint P x ≠ strandPoint P θ := fun x θ hx hθ e => by
    have := Cup.point_injective (startRadius_mem P) (endRadius_mem P) P.direction_eq
      (s := x) (t := θ) ⟨by linarith [hx.1], by linarith [hx.2, hβ.2]⟩
      ⟨by linarith [hθ.1, hβ.2], by linarith [hθ.2]⟩ e
    linarith [hx.2, hθ.1, hβ.2]
  refine isBraidPath_of_mem (fun b => ?_) (fun b => ?_) fun r hr => ?_
  · rw [halfTails]
    rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | hb
    · rw [s0]; exact hv.1 a
    · rcases (ends_new P b).2 hb with rfl | rfl
      · rw [s1]; exact (contDiff_tailAt P _ _ _ _).comp (contDiff_id.div_const 2)
      · rw [s2]; exact (contDiff_tailAt P _ _ _ _).comp (contDiff_id.div_const 2)
  · rw [CablePerm.onStrands_one, halfTails]
    have z : ∀ a, a = startSlope β ∨ a = 1 →
        excursion δ (6 * Real.pi * ((1 : ℝ) / 2 / 2 - 1 / 2) / a) = 0 ∧
          excursion δ (6 * Real.pi * ((1 : ℝ) / 2 - 1 / 2) / a) = 0 := fun a ha => by
      refine ⟨excursion_of_le_abs hδ ?_, by
        rw [sub_self, mul_zero, zero_div]; exact excursion_of_abs_le hδ (by simpa using hδ.le)⟩
      have hb := hβ.1
      have habs : |a| ≤ Real.pi / β := by
        rcases ha with rfl | rfl
        · rw [abs_of_neg hK, startSlope]
          linarith [div_pos Real.pi_pos hb]
        · rw [abs_one, le_div_iff₀ hb]
          linarith [hβ.2]
      have h0 : a ≠ 0 := by rcases ha with rfl | rfl <;> [exact hK.ne; exact one_ne_zero]
      rw [abs_div, le_div_iff₀ (abs_pos.2 h0),
        show 6 * Real.pi * ((1 : ℝ) / 2 / 2 - 1 / 2) = -(3 * Real.pi / 2) by ring, abs_neg,
        abs_of_pos (show (0 : ℝ) < 3 * Real.pi / 2 by linarith)]
      calc 2 * δ * |a| ≤ 2 * δ * (Real.pi / β) := mul_le_mul_of_nonneg_left habs (by linarith)
        _ ≤ 3 * Real.pi / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hb]
          nlinarith [Real.pi_pos]
    rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | hb
    · rw [s0, (hv.2.1 a).1, (hv.2.1 a).2, CablePerm.onStrands_one, (Strand.old_spec k _ a).2.1]
      exact ⟨rfl, rfl⟩
    · rcases (ends_new P b).2 hb with rfl | rfl
      · obtain ⟨g0, g1⟩ := z _ (.inl rfl)
        rw [s1]
        simp only [tailAt, g0, g1, mul_zero, add_zero, e1, and_self]
      · obtain ⟨g0, g1⟩ := z _ (.inr rfl)
        rw [s2]
        simp only [tailAt, g0, g1, mul_zero, add_zero, e2, and_self]
  · obtain ⟨⟨x, hx, ex⟩, θ, hθ, eθ⟩ := halfTail_angles P hδ hβ hτ hr
    have hlast : ∀ (b : Strand (addPair k P.1)), b = Strand.newPos k P.1 ∨ b = Strand.newNeg k P.1 →
        b.1 = P.1 ∧ ‖halfTails P β δ τ v b r‖ < 1 ∧
          ∀ a, a.1 = P.1 → v a r ≠ halfTails P β δ τ v b r := by
      intro b hb
      have hn : ∀ y, y ∈ Icc 0 (2 * δ) ∨ y ∈ Icc (Real.pi - 2 * δ) Real.pi →
          ‖strandPoint P y‖ < 1 := fun y hy => by
        rw [← strandPlace_of_mem P]
        · exact norm_strandPlace_lt_one P y
        · rcases hy with hy | hy <;> constructor <;> linarith [hy.1, hy.2, hβ.2]
      rcases (ends_new P b).2 hb with rfl | rfl
      · refine ⟨(startEnd_spec P).1, ?_⟩
        simp only [halfTails, s1, ex]
        exact ⟨hn x (.inl hx), fun a ha => hoff a ha r hr x (.inl hx)⟩
      · refine ⟨(lastEnd_spec P).1, ?_⟩
        simp only [halfTails, s2, eθ]
        exact ⟨hn θ (.inr hθ), fun a ha => hoff a ha r hr θ (.inr hθ)⟩
    refine ⟨fun b => ?_, fun b b' hb e => ?_⟩
    · beta_reduce
      rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | h
      · rw [halfTails, s0]; exact hv.2.2.1 a r hr
      · exact (hlast b h).2.1
    · beta_reduce at e
      rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | h <;>
        rcases Strand.old_or_new k P.1 b' with ⟨a', rfl⟩ | h'
      · simp only [halfTails, s0] at e
        exact congrArg _ (hv.2.2.2 a a' r hr (by simpa using hb) e)
      · obtain ⟨hi, -, hne'⟩ := hlast b' h'
        have ha : a.1 = P.1 := by simpa [hi] using hb
        exact absurd (by simpa [halfTails, s0] using e) (hne' a ha)
      · obtain ⟨hi, -, hne'⟩ := hlast b h
        have ha : a'.1 = P.1 := by simpa [hi] using hb.symm
        exact absurd (by simpa [halfTails, s0] using e.symm) (hne' a' ha)
      · rcases (ends_new P b).2 h with rfl | rfl <;>
          rcases (ends_new P b').2 h' with rfl | rfl <;>
          simp only [halfTails, s1, s2, ex, eθ] at e
        exacts [rfl, absurd e (hne x θ hx hθ), absurd e.symm (hne x θ hx hθ), rfl]

/-- **The half tails retract.** -/
theorem mk_halfTails {v : Strand k → ℝ → ℂ} (hv : IsBraidPath (1 : CablePerm k) v)
    (hoff : IsOffTails P δ v) :
    Path.Homotopic.Quotient.mk
        (isBraidPath_halfTails P hδ hβ hδβ hv hoff (τ := 1) ⟨zero_le_one, le_rfl⟩).toPath =
      Path.Homotopic.Quotient.mk
        (isBraidPath_halfTails P hδ hβ hδβ hv hoff (τ := 0) ⟨le_rfl, zero_le_one⟩).toPath := by
  have hW : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsBraidPath (1 : CablePerm (addPair k P.1)) (halfTails P β δ τ v) :=
    fun τ hτ => isBraidPath_halfTails P hδ hβ hδβ hv hoff hτ
  have hmem : ∀ q : unitInterval × unitInterval,
      (fun b => halfTails P β δ (1 - q.1) v b ((1 + q.2) / 2)) ∈
        strandConfigurations (addPair k P.1) := fun q =>
    (hW _ ⟨by linarith [q.1.2.2], by linarith [q.1.2.1]⟩).mem_strandConfigurations
      ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩
  have hc : Continuous fun q : unitInterval × unitInterval =>
      fun b => halfTails P β δ (1 - q.1) v b ((1 + q.2) / 2) := by
    refine continuous_pi fun b => ?_
    have hr : Continuous fun q : unitInterval × unitInterval => ((1 : ℝ) + q.2) / 2 :=
      (continuous_const.add (continuous_subtype_val.comp continuous_snd)).div_const 2
    have ht : ∀ a c, Continuous fun q : unitInterval × unitInterval =>
        tailAt P δ (1 - q.1) a c ((1 + q.2) / 2 / 2) := fun a c =>
      (contDiff_point.continuous : Continuous (strandPoint P)).comp (continuous_const.add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((contDiff_excursion δ).continuous.comp
            ((continuous_const.mul ((hr.div_const 2).sub continuous_const)).div_const a))))
    rcases Strand.old_or_new k P.1 b with ⟨a, rfl⟩ | hb
    · simp only [halfTails, (extendPaths_spec P v _ _).1]
      exact (hv.1 a).continuous.comp hr
    · rcases (ends_new P b).2 hb with rfl | rfl
      · simp only [halfTails, (extendPaths_spec P v _ _).2.1]
        exact ht _ _
      · simp only [halfTails, (extendPaths_spec P v _ _).2.2]
        exact ht _ _
  refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun q => ⟨_, hmem q⟩, hc.subtype_mk hmem⟩,
    fun u => ?_, fun u => ?_⟩, fun t u hu => ?_⟩⟩
  · exact Subtype.ext (funext fun b => by simp [IsBraidPath.toPath])
  · exact Subtype.ext (funext fun b => by simp [IsBraidPath.toPath])
  · refine Subtype.ext (funext fun b => ?_)
    have h' := (hW (1 - t) ⟨by linarith [t.2.2], by linarith [t.2.1]⟩).2.1 b
    have h1 := (hW 1 ⟨zero_le_one, le_rfl⟩).2.1 b
    rcases hu with rfl | rfl
    · show halfTails P β δ (1 - t) v b ((1 + (0 : ℝ)) / 2) =
        halfTails P β δ 1 v b ((1 + (0 : ℝ)) / 2)
      rw [add_zero, h'.1, h1.1]
    · show halfTails P β δ (1 - t) v b ((1 + (1 : ℝ)) / 2) =
        halfTails P β δ 1 v b ((1 + (1 : ℝ)) / 2)
      rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, h'.2, h1.2]

end FurtherProofs.LasagnaBraid.Opposite

end
