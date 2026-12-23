/-
Finitely many trajectories of index one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RegularEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Transitions

/-!
# Finitely many trajectories of index one

A clock shows a given value at exactly one translate of each trajectory of index one between two
critical classes.  The solutions on the cylinder at which it shows this value have dimension zero,
so there are finitely many of them up to gauge transformations.

## Main result

* `FurtherProofs.InstantonKnot.SliceDatum.IsCount.finite_image_rigidTrajectories`: **there are
  finitely many trajectories of index one** up to translation.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- **Finitely many trajectories** of index one start at one connection and end in one class, up to
translation. -/
theorem IsCount.finite_image_rigidTrajectories (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (hS : ∀ t, ∃ S, N.IsClock S t) {o : N.Signs}
    (hi : ∀ x, (o x).IsInvariant) {n : N.CriticalClass → N.CriticalClass → ℂ} (hn : IsCount o n)
    {X : {B // N.term.IsCritical B}} {t : N.CriticalClass} {β : Type*}
    {e : (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → β}
    (he : ∀ a ∈ N.rigidTrajectories X t, ∀ a' ∈ N.rigidTrajectories X t,
      e a = e a' ↔ ∃ τ : ℝ, a' = fun θ => a (θ + τ)) :
    (e '' N.rigidTrajectories X t).Finite := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  by_cases hX : (⟦X⟧ : N.CriticalClass) = t
  · refine (eq_empty_of_forall_notMem ?_ : e '' N.rigidTrajectories X t = ∅) ▸ finite_empty
    rintro _ ⟨a, ⟨h1, Y, hY, ha⟩, rfl⟩
    exact index_operator_ne_one hE hM (hX.trans hY.symm) ha h1
  obtain ⟨S, hS⟩ := hS t
  -- a clock which shows one value exactly once
  obtain ⟨r, hr⟩ := exists_forall_isTransition hE hN hS hS.isIndicator (s := ⟦X⟧)
  obtain ⟨ρ, h1, h2⟩ := ((hn.outgoing hS.isIndicator).and
    (eventually_forall_exists_clock_eq r (u := 1) (v := 0) (.inl ⟨rfl, rfl⟩))).exists
  let C (_ : Unit) (A : ℝ × N.Slice → FormSpace) : ℝ :=
    N.cylinder.clock (k := .inr 0) S ρ (ρ + 1) A - ρ
  have hC : N.bundle.cylinder.theory.IsCondition C :=
    (N.cylinder.isCondition_clock (k := .inr 0) S (lt_add_one ρ) Unit).comp
      (f := fun p => p.2 - ρ) (contDiff_snd.sub contDiff_const)
  have h3 : (N.family Unit).IsRegularOver N.cylinder C univ 0 := by
    refine hM.isRegularOver hN.isCylindrical (fun x => ⟨x (.inl 0), x (.inr 0), congrArg _ ?_⟩) hC
      fun s t => (h1 ρ ⟨by linarith, by linarith⟩ (ρ + 1) (lt_add_one ρ) s t).1
    exact funext fun k => by rcases k with k | k <;> rw [Subsingleton.elim k 0] <;> rfl
  obtain ⟨-, R, hR, hR'⟩ := h3.isCounted le_rfl (fun k => by rcases k with k | k <;> exact hM)
    N.exists_time_pos (by rw [finrank_prod, finrank_self, hE]) hE (by rw [finrank_self]; norm_num)
    (hi (limits ⟦X⟧ t))
  have key (b : β) (hb : b ∈ e '' N.rigidTrajectories X t) : ∃ z ∈ R, ∃ a ∈ N.rigidTrajectories X t,
      e a = b ∧ N.bundle.cylinder.IsGaugeEquivalent z.2 (pathForm a) := by
    obtain ⟨a, ha, rfl⟩ := hb
    have h4 : IsTransition r 1 0 fun τ => S.function (a τ) := by
      obtain ⟨h5, Y, hY, ha⟩ := ha
      have h6 := hr X Y a rfl hY ha h5.le
      rwa [indicator_of_mem (show (⟦X⟧ : N.CriticalClass) ∈ ({t}ᶜ : Set N.CriticalClass) from hX),
        indicator_of_notMem (by simp)] at h6
    obtain ⟨τ, hτ, -, -⟩ := h2 _ h4 ρ ⟨by linarith, by linarith⟩ (ρ + 1)
    have h := mem_rigidTrajectories_translate hE hM ha (τ - 1)
    have ⟨h5, Y, hY, h6⟩ := h
    have h7 : C () (pathForm fun θ => a (θ + (τ - 1))) = 0 := by
      refine sub_eq_zero.2 (Eq.trans ?_ hτ)
      show clock ρ (ρ + 1) (fun θ => S.function (a (1 * θ + 1 + (τ - 1)))) = _
      exact congrArg _ (funext fun θ => congrArg (fun t => S.function (a t)) (by ring))
    have h8 := hasDimension_pathForm hE hM hC h6
    rw [h5, sub_self] at h8
    have h9 := pathForm_mem_withLimits hE h6
    rw [hY] at h9
    have h10 : ((), pathForm fun θ => a (θ + (τ - 1))) ∈ ((N.family Unit).problem C).solutions
        {z | z.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ t) ∧ z.1 ∈ univ} := by
      have h11 := (pathForm_mem_solutions hE h6).1
      exact ⟨⟨h11.isField, h11.equation_eq_zero, h7⟩, h9, mem_univ _⟩
    obtain ⟨z, ⟨hz, -, hz'⟩, -⟩ := hR' _ h10 ((h3.isRegularTo _).isRegular
      ⟨h10.1, h9, subset_closure (mem_univ _)⟩ h8 le_rfl)
    exact ⟨z, hz, _, h, ((he a ha _ h).2 ⟨_, rfl⟩).symm, hz'⟩
  choose! z hz a ha hab hza using key
  refine Set.Finite.of_finite_image (f := z) (R.finite_toSet.subset ?_) fun b hb b' hb' h => ?_
  · rintro _ ⟨b, hb, rfl⟩
    exact hz b hb
  · rw [← hab b hb, ← hab b' hb']
    obtain ⟨-, Y, -, h4⟩ := ha b hb
    obtain ⟨-, Y', -, h5⟩ := ha b' hb'
    exact congrArg e (eq_of_isGaugeEquivalent_pathForm hM.isRegular h4 h5
      ((hza b hb).symm.trans (h ▸ hza b' hb')))

end FurtherProofs.InstantonKnot.SliceDatum
