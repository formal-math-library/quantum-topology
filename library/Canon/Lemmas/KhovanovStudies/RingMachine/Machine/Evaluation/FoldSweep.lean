/-
The lasagna machine over a commutative ring: fold sweep (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.FoldSweep
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Slide
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Families

/-!
# Over a commutative ring: fold sweep

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.FoldSweep`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.fold_sweep`: **Evaluations are constant in families.**  Along a rested path of
  parameters on which a schedule stays one, the evaluation at the end, on the swept classes, after
  the sweep of the first level is the sweep of the last level after the evaluation at the
  beginning.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem

namespace KhovanovStudies.RingMachine.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type}
  [DecidableEq ι]

variable (X : CappedSystem P ι) {k : Type} [CommRing k] {A : SpaceTheory k} (B : BallProduct A)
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
      CappedSystem.fold X B (ha 1) (fun i => CappedSystem.sectSweep X A hc hrest (fun u => ha u i)
          (d i) (v i))
          J t l τ
          (hs 1) e ∘ₗ CappedSystem.sweep X A hc hrest (fun u => (hs u).start) n =
        CappedSystem.sweep X A hc hrest (fun u => (hs u).finish) m ∘ₗ CappedSystem.fold X B (ha 0) v
            J t l τ (hs
            0) e := by
  intro J t l
  induction l generalizing J t with
  | nil =>
    intro τ hs n m e
    obtain rfl : J = ∅ := (hs 0).1
    obtain rfl : n = m := by simpa using e
    exact (CappedSystem.sweep_slab X A hc hrest (hs 0).2.1 (fun u => (hs u).2.2.1)
        (fun u => (hs u).2.2.2)
      n).symm
  | cons i l ih =>
    intro τ hs n m e
    set v' := fun i => CappedSystem.sectSweep X A hc hrest (fun u => ha u i) (d i) (v i)
    have hi : i ∈ J := (hs 0).1
    have hl : ∀ u, X.IsLevel J (c u, a i) := fun u => (hs u).2.2.2.1
    have h₁ := CappedSystem.sweep_slab X A hc hrest (hs 0).2.1 (fun u => (hs u).2.2.1) hl n
    have h₂ := CappedSystem.pathMap_ins X B hi (γ := fun u => (c u, a i))
      (LevelFamily.isTransversal_of_isRegular (hc.prodMk contDiff_const) (rest_sweepPath hrest)
        fun u => (hl u).isRegular)
      (fun u => ha u i) (hl 0) (hl 1) (rfl : n + d i = n + d i) (v i)
    have h₃ := ih (J.erase i) (a i) τ (fun u => (hs u).2.2.2.2.2) (n := n + d i) (m := m)
      (by simpa [add_assoc] using e)
    refine LinearMap.ext fun x => ?_
    have e₁ := LinearMap.congr_fun h₁ x
    simp only [LinearMap.comp_apply] at e₁
    have e₂ := LinearMap.congr_fun h₂ (CappedSystem.slab X A (hs 0).2.1 (hs 0).2.2.1 (hl 0) n x)
    simp only [LinearMap.comp_apply] at e₂
    have e₃ := LinearMap.congr_fun h₃
      (CappedSystem.ins X B hi (hl 0) (ha 0 i) rfl (v i)
          (CappedSystem.slab X A (hs 0).2.1 (hs 0).2.2.1 (hl 0) n
          x))
    simp only [LinearMap.comp_apply] at e₃
    simp only [fold, LinearMap.comp_apply]
    refine Eq.trans ?_ e₃
    refine congrArg (CappedSystem.fold X B (ha 1) v' (J.erase i) (a i) l τ (hs 1).2.2.2.2.2
      (by simpa [add_assoc] using e)) ?_
    exact (congrArg (CappedSystem.ins X B hi (hl 1) (ha 1 i) rfl (v' i)) e₁.symm).trans e₂.symm

end KhovanovStudies.RingMachine.CappedSystem

end
