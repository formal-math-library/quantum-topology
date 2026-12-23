/-
Smooth families of equations on the scale of a solvable operator have smooth solutions.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth families of equations on a scale

Let the operators `L q` depend smoothly on the parameter in operator norm, from order `m + r` to
order `m` of the scale of a solvable operator, and let each of them have a left inverse on the image
of one projection that gains `r` orders.  Then a family in this image is smooth into every order as
soon as the family of its images is.

## Main results

* `SpectralFlow.SolvableOperator.contDiffOn_embed_of_apply`: the smoothness of the solutions.
-/

open Module Filter Topology UniformSpace
open scoped ContDiff

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {V : Set Q}

/-- **Smooth families of equations have smooth solutions** in the image of a projection `P` on which
each operator has a left inverse that gains all orders lost. -/
theorem contDiffOn_embed_of_apply (hV : IsOpen V) {r : ℕ} {P : End ℝ S}
    (hP : ∀ m, hT.IsScaleBounded m m P) {L : Q → End ℝ S}
    {E : ℕ → Q → Completion S →L[ℝ] Completion S} (hE : ∀ m, ContDiffOn ℝ ∞ (E m) V)
    (hL : ∀ m, ∀ q ∈ V, ∀ u, E m q (hT.embed (m + r) u) = hT.embed m (L q u))
    (hG : ∀ q ∈ V, ∃ G : End ℝ S, (∀ u, G (L q (P u)) = P u) ∧
      ∀ m, hT.IsScaleBounded m (m + r) G) {σ : Q → S} (hσP : ∀ q ∈ V, P (σ q) = σ q)
    (hσ : ∀ m, ContDiffOn ℝ ∞ (fun q => hT.embed m (L q (σ q))) V) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun q => hT.embed m (σ q)) V := by
  suffices h : ContDiffOn ℝ ∞ (fun q => hT.embed (m + r) (σ q)) V from
    ((hT.inclusion ^ r).contDiff.comp_contDiffOn h).congr fun q _ =>
      (hT.inclusion_pow_embed m r (σ q)).symm
  intro p hp
  obtain ⟨G, hGL, hGb⟩ := hG p hp
  set G₀ := scaleMap (hGb m) with hG₀
  set P₀ := scaleMap (hP (m + r)) with hP₀
  set A : Q → Completion S →L[ℝ] Completion S := fun q =>
    G₀.comp ((E m q).comp P₀) + (ContinuousLinearMap.id ℝ (Completion S) - P₀) with hA
  have hAu : ∀ q ∈ V, ∀ u, A q (hT.embed (m + r) u) =
      G₀ (hT.embed m (L q (P u))) + (hT.embed (m + r) u - hT.embed (m + r) (P u)) :=
    fun q hq u => by
      simp only [hA, hP₀, add_apply, sub_apply, ContinuousLinearMap.comp_apply, scaleMap_embed,
        ContinuousLinearMap.id_apply, hL m q hq]
  have hA1 : A p = 1 := ext_embed (hT := hT) (m := m + r) fun u => by
    rw [hAu p hp, hG₀, scaleMap_embed, hGL, add_sub_cancel]
    rfl
  have hAs : ContDiffAt ℝ ∞ A p := ((contDiffOn_const.clm_comp
    ((hE m).clm_comp contDiffOn_const)).add contDiffOn_const).contDiffAt (hV.mem_nhds hp)
  have hinv : ContDiffAt ℝ ∞ (fun q => Ring.inverse (A q)) p := by
    have h1 : ContDiffAt ℝ ∞ (Ring.inverse (M₀ := Completion S →L[ℝ] Completion S)) (A p) := by
      rw [hA1]
      exact contDiffAt_ringInverse ℝ (R := Completion S →L[ℝ] Completion S) 1
    exact h1.comp p hAs
  have hunit : ∀ᶠ q in 𝓝 p, IsUnit (A q) := by
    have h1 : IsOpen {B : Completion S →L[ℝ] Completion S | IsUnit B} :=
      Units.isOpen (R := Completion S →L[ℝ] Completion S)
    exact hAs.continuousAt.eventually_mem (h1.mem_nhds (hA1 ▸ isUnit_one))
  refine ((hinv.clm_apply ((contDiffAt_const (c := G₀)).clm_apply
    ((hσ m).contDiffAt (hV.mem_nhds hp)))).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hunit, hV.mem_nhds hp] with q hq hqV
  have h1 : A q (hT.embed (m + r) (σ q)) = G₀ (hT.embed m (L q (σ q))) := by
    rw [hAu q hqV, hσP q hqV, sub_self, add_zero]
  rw [← h1]
  exact (congrArg (fun B : Completion S →L[ℝ] Completion S => B (hT.embed (m + r) (σ q)))
    (Ring.inverse_mul_cancel _ hq)).symm

end SpectralFlow.SolvableOperator
