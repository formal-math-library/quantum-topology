/-
Schedule evaluations in families of parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Families
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Independence
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Slide

/-!
# Evaluations in families

A schedule over a parameter is one over all nearby parameters, with the same heights.  When it
stays one along a rested path of parameters, the evaluations at the two ends agree through the
sweeps of the levels and of the inserted classes.

## Main results

* `CappedSystem.IsSchedule.eventually`: schedules persist.
* `CappedSystem.fold_sweep`: evaluations are constant in families.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type}
  [DecidableEq ι]

/-- **Schedules persist.** -/
theorem IsSchedule.eventually {X : CappedSystem P ι} {p : P} {a : ι → ℝ} :
    ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}, X.IsSchedule p a J t l τ →
      ∀ᶠ p' in 𝓝 p, X.IsSchedule p' a J t l τ := by
  have hlevel : ∀ {J : Finset ι} {t : ℝ}, X.IsLevel J (p, t) →
      ∀ᶠ p' in 𝓝 p, X.IsLevel J (p', t) := fun h =>
    (continuous_id.prodMk continuous_const).continuousAt.eventually h.eventually
  intro J t l
  induction l generalizing J t with
  | nil =>
    intro τ hs
    filter_upwards [hlevel hs.2.2.1, hlevel hs.2.2.2] with p' h h'
    exact ⟨hs.1, hs.2.1, h, h'⟩
  | cons i l ih =>
    intro τ hs
    have hsect : ∀ᶠ p' in 𝓝 p, (p', a i) ∈ (X.sect i).dom :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        ((X.sect i).isOpen_dom'.mem_nhds hs.2.2.2.2.1)
    filter_upwards [hlevel hs.2.2.1, hlevel hs.2.2.2.1, hsect, ih hs.2.2.2.2.2] with p' h h' hd hr
    exact ⟨hs.1, hs.2.1, h, h', hd, hr⟩

variable (X : CappedSystem P ι) {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)
  {c : ℝ → P} {a : ι → ℝ} {d : ι → ℤ}

/-- **Evaluations are constant in families.**  Along a rested path of parameters on which a
schedule stays one, the evaluation at the end, on the swept classes, after the sweep of the first
level is the sweep of the last level after the evaluation at the beginning. -/
theorem fold_sweep (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1)
    (ha : ∀ u i, (c u, a i) ∈ (X.sect i).dom)
    (v : ∀ i, A.space (X.sectLink (ha 0 i)) (d i)) :
    ∀ (J : Finset ι) (t : ℝ) (l : List ι) (τ : ℝ) (hs : ∀ u, X.IsSchedule (c u) a J t l τ)
      {n m : ℤ} (e : n + (l.map d).sum = m),
      X.fold B (ha 1) (fun i => X.sectSweep A hc hrest (fun u => ha u i) (d i) (v i)) J t l τ
          (hs 1) e ∘ₗ X.sweep A hc hrest (fun u => (hs u).start) n =
        X.sweep A hc hrest (fun u => (hs u).finish) m ∘ₗ X.fold B (ha 0) v J t l τ (hs 0) e := by
  intro J t l
  induction l generalizing J t with
  | nil =>
    intro τ hs n m e
    obtain rfl : J = ∅ := (hs 0).1
    obtain rfl : n = m := by simpa using e
    exact (X.sweep_slab A hc hrest (hs 0).2.1 (fun u => (hs u).2.2.1) (fun u => (hs u).2.2.2)
      n).symm
  | cons i l ih =>
    intro τ hs n m e
    set v' := fun i => X.sectSweep A hc hrest (fun u => ha u i) (d i) (v i)
    have hi : i ∈ J := (hs 0).1
    have hl : ∀ u, X.IsLevel J (c u, a i) := fun u => (hs u).2.2.2.1
    have h₁ := X.sweep_slab A hc hrest (hs 0).2.1 (fun u => (hs u).2.2.1) hl n
    have h₂ := X.pathMap_ins B hi (γ := fun u => (c u, a i))
      (LevelFamily.isTransversal_of_isRegular (hc.prodMk contDiff_const) (rest_sweepPath hrest)
        fun u => (hl u).isRegular)
      (fun u => ha u i) (hl 0) (hl 1) (rfl : n + d i = n + d i) (v i)
    have h₃ := ih (J.erase i) (a i) τ (fun u => (hs u).2.2.2.2.2) (n := n + d i) (m := m)
      (by simpa [add_assoc] using e)
    refine LinearMap.ext fun x => ?_
    have e₁ := LinearMap.congr_fun h₁ x
    simp only [LinearMap.comp_apply] at e₁
    have e₂ := LinearMap.congr_fun h₂ (X.slab A (hs 0).2.1 (hs 0).2.2.1 (hl 0) n x)
    simp only [LinearMap.comp_apply] at e₂
    have e₃ := LinearMap.congr_fun h₃
      (X.ins B hi (hl 0) (ha 0 i) rfl (v i) (X.slab A (hs 0).2.1 (hs 0).2.2.1 (hl 0) n x))
    simp only [LinearMap.comp_apply] at e₃
    simp only [X.fold_cons B _ _ _ e rfl (by simpa [add_assoc] using e), LinearMap.comp_apply]
    refine Eq.trans ?_ e₃
    refine congrArg (X.fold B (ha 1) v' (J.erase i) (a i) l τ (hs 1).2.2.2.2.2
      (by simpa [add_assoc] using e)) ?_
    exact (congrArg (X.ins B hi (hl 1) (ha 1 i) rfl (v' i)) e₁.symm).trans e₂.symm

end Lasagna.GlTwo.CappedSystem

end
