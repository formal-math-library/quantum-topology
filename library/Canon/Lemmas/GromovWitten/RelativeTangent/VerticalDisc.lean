/-
Converging discs at the places of the last marks of converging curves.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.LiftDisc

/-!
# Discs at the places of the last marks

When stable curves converge there are, along a subsequence, converging discs at the places which
their last marks have once they are forgotten.

## Main results

* `GromovWitten.exists_isDiscLimit`.
-/

open Filter Function Set Topology StableMappingClass.Moduli RiemannSurface
open FurtherTheory.DeligneMumford (pointSection)

noncomputable section

namespace GromovWitten

/-- **Converging discs at the marks** of converging curves, along a subsequence. -/
theorem exists_isDiscLimit_mark {g n : ℕ} (hg : 2 < 2 * g + n) {C : StableNodalCurve g n}
    {D : ℕ → StableNodalCurve g n} {f : ∀ k, C.carrier → (D k).carrier} (hf : IsNearLimit C D f)
    {i : Fin n} {x : ∀ k, (D k).carrier} (hx : TendsToPoint i f x (C.mark i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ P Q, IsDiscLimit (fun k => f (φ k)) ρ P Q ∧
      (∀ᶠ k in atTop, P k 0 = x (φ k)) ∧ Q 0 = C.mark i := by
  obtain ⟨φ, hφ, r, s, H, hr⟩ := exists_tendsToLift hf
    (ChartLift.nonempty_iff (K := curveChart hg (.mk C)).2
      ⟨0, (curveAtlas hg _).zero_mem, (isOrbifoldAtlas_curveAtlas hg).apply_zero _⟩).some
  obtain ⟨ρ, hρ⟩ := hr.exists_isDiscLimit (hf.comp hφ) (hx.comp hφ) s.inDisc_mark
  exact ⟨φ, hφ, ρ, _, _, hρ, (hr.tendsto_coord (hf.comp hφ) (hx.comp hφ) s.inDisc_mark).1.mono
    fun k hk => hk.discAt_zero, s.inDisc_mark.discAt_zero⟩

variable {g n : ℕ} {C' : StableNodalCurve g (n + 1)} {D' : ℕ → StableNodalCurve g (n + 1)}
  {h : ∀ k, C'.carrier → (D' k).carrier}

/-- Curves near a curve without a contracted tail have none. -/
theorem eventually_not_isTailPoint (hg : 2 < 2 * g + n) (H : IsNearLimit C' D' h)
    (hC : ∀ p, ¬IsTailPoint C' p) : ∀ᶠ k in atTop, ∀ p, ¬IsTailPoint (D' k) p := by
  obtain _ | m := n
  · exact .of_forall fun k p ⟨_, _, i, _⟩ => i.elim0
  have key : ∀ D : StableNodalCurve g (m + 2), (∀ p, ¬IsTailPoint D p) ↔
      StableNodalCurve.Moduli.mk D ∈ ⋂ i : Fin (m + 1), (range (pointSection (g := g) i))ᶜ := by
    intro D
    obtain ⟨C, i₀, h₀ : IsStabilisationMap D C i₀⟩ := exists_isStabilisation hg D
    simp only [mem_iInter, mem_compl_iff, mk_mem_range_pointSection_iff hg h₀]
    refine ⟨fun h i hi => h _ (h₀.isTailPoint hi.1 hi.2), fun h p hp => ?_⟩
    obtain ⟨hl, i, hi, -⟩ := h₀.exists_of_isTailPoint hp
    exact h i ⟨hi, hl⟩
  have := compactSpace_moduli g (m + 1)
  have := t2Space g (m + 2)
  simp only [key] at hC ⊢
  exact H.tendsto_mk.eventually ((isOpen_iInter_of_finite fun i =>
    (isCompact_range (pointSection i).continuous).isClosed.isOpen_compl).mem_nhds hC)

/-- **Converging discs at the places of the last marks** of converging curves, along a
subsequence. -/
theorem exists_isDiscLimit (hg : 2 < 2 * g + n) (H : IsNearLimit C' D' h) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ P Q, IsDiscLimit (fun k => h (φ k)) ρ P Q ∧
      (∀ᶠ k in atTop, P k 0 = verticalPoint (D' (φ k))) ∧ Q 0 = verticalPoint C' := by
  obtain ⟨C, i₀, h₀ : IsStabilisationMap C' C i₀⟩ := exists_isStabilisation hg C'
  choose D j hj using fun k => exists_isStabilisation hg (D' k)
  change ∀ k, IsStabilisationMap (D' k) (D k) (j k) at hj
  by_cases ht : ∃ p, IsTailPoint C' p
  · obtain ⟨p, hp⟩ := ht
    obtain ⟨hl, i, hi, hpi⟩ := h₀.exists_of_isTailPoint hp
    obtain ⟨N, hN⟩ := eventually_atTop.1 (H.tendsto_mk.eventually ((isOpen_sameComponentSet (g := g)
      (Fin.last n) i.castSucc).mem_nhds ((mk_mem_sameComponentSet_iff (isPresented_self C')).2 hi)))
    have hx : ∀ k, ∃ x, j (k + N) x = verticalPoint (D' (k + N)) := fun k => by
      by_cases ht' : ∃ p, IsTailPoint (D' (k + N)) p
      · obtain ⟨p', hp'⟩ := ht'
        obtain ⟨-, i', -, h'⟩ := (hj _).exists_of_isTailPoint hp'
        exact ⟨_, h'.symm.trans hp'.verticalPoint_eq.symm⟩
      · rw [verticalPoint_eq_mark (not_exists.1 ht')]
        by_contra hn
        exact ht' ⟨_, (hj _).isTailPoint ((mk_mem_sameComponentSet_iff (isPresented_self _)).1
          (hN _ (Nat.le_add_left _ _))) hn⟩
    choose x hx using hx
    have hsh : StrictMono fun k => k + N := fun _ _ h => Nat.add_lt_add_right h N
    obtain ⟨φ, hφ, f, hf, hfol, hpt⟩ := exists_follows hg h₀ (H.comp hsh) (fun k => hj (k + N))
      (hpi.symm.trans hp.verticalPoint_eq.symm) (.inr rfl) hx
    obtain ⟨ψ, hψ, ρ, P, Q, hP, hP0, hQ0⟩ := exists_isDiscLimit_mark hg hf hpt
    refine ⟨_, hsh.comp (hφ.comp hψ), ρ, _, _, (hfol.comp hψ).isDiscLimit hg h₀
      (fun k => hj _) hP fun z _ _ h => hl ⟨_, h⟩, hP0.mono fun k hk => ?_, ?_⟩
    · exact (congrArg _ hk).trans (hx _)
    · rw [comp_apply, hQ0, ← hpi, hp.verticalPoint_eq]
  · obtain ⟨φ, hφ, ρ, P, Q, hP, hP0, hQ0⟩ := exists_isDiscLimit_mark (by omega) H
      (.inr ⟨rfl, H.tendsToMark_mark (Fin.last n)⟩)
    rw [not_exists] at ht
    refine ⟨φ, hφ, ρ, P, Q, hP, ?_, hQ0.trans (verticalPoint_eq_mark ht).symm⟩
    filter_upwards [hP0, hφ.tendsto_atTop.eventually (eventually_not_isTailPoint hg H ht)]
      with k hk hk'
    rw [hk, verticalPoint_eq_mark hk']

end GromovWitten
