/-
The time on the reversed cobordism of a shell with one saddle of the radius.
-/
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Lasagna.Twist.Saddle.Critical

/-!
# The reversed cobordism of a shell with one saddle of the radius

The charts of the reversed cobordism are those of the cobordism with the parameters swapped and
the time flipped, so the second derivative of the time at a critical point changes its sign.  As
the one critical point of the shell has both signs, the reversed cobordism has a ribbon height and
each of its components meets its bottom.

## Main results

* `Lasagna.Diagram.IsShellOf.hasRibbonHeight_reverse`;
* `Lasagna.Diagram.IsShellOf.exists_mem_connectedComponentIn_bottom_reverse`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Lasagna.Diagram.IsShellOf

variable {K K' : SphereLink} {m m' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}
  {E : Diagram (fun _ : Unit => K) K'} {y₀ : EuclideanSpace ℝ (Fin 4)} (hE : E.IsShellOf S)
  (h : E.surface.IsRadiusSaddle y₀) {V : Set (ℝ × ℝ)}
  {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
  (hφ : Knot.IsPositiveChart S.reverse.carrier S.reverse.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V)

include hE h hφ hq

/-- At a critical point the time of the reversed cobordism is non-degenerate and takes both
signs. -/
theorem hessian_reverse (hc : fderiv ℝ (fun r => (φ r).2) q = 0) :
    Injective (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q) ∧
      (∃ v, 0 < fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v) ∧
      ∃ v, fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v < 0 := by
  have hψ : Knot.IsPositiveChart S.carrier S.coframe (Prod.swap ⁻¹' V)
      (Knot.timeFlip ∘ φ ∘ Prod.swap) := by
    have := Knot.LinkCobordism.isPositiveChart_reverse hφ
    rwa [Knot.LinkCobordism.reverse_reverse] at this
  set ψ := Knot.timeFlip ∘ φ ∘ Prod.swap
  set T : ℝ × ℝ → ℝ := fun r => (φ r).2
  let σ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hσ : ∀ v, σ v = v.swap := fun _ => rfl
  have hT : ContDiffAt ℝ 2 T q := (contDiff_snd.contDiffAt.comp q
    (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq))).of_le (by norm_cast)
  set U : ℝ × ℝ → ℝ := T ∘ σ
  have hU : ContDiffAt ℝ 2 U q.swap := ContDiffAt.comp q.swap
    (by rwa [hσ, Prod.swap_swap]) σ.contDiff.contDiffAt
  have hU0 : fderiv ℝ U q.swap = 0 := by
    rw [fderiv_comp q.swap (by rw [hσ, Prod.swap_swap]; exact hT.differentiableAt (by simp))
      σ.differentiableAt, hσ, Prod.swap_swap, hc, ContinuousLinearMap.zero_comp]
  have hψT : (fun r => (ψ r).2) = fun r => 1 - U r := funext fun r => by
    simp [ψ, U, T, hσ, Knot.timeFlip_apply]
  have hd : fderiv ℝ (fun r => (ψ r).2) = fun r => -fderiv ℝ U r := by
    rw [hψT]
    exact funext fun r => fderiv_const_sub 1
  have hcψ : fderiv ℝ (fun r => (ψ r).2) q.swap = 0 := by
    rw [hd]
    simp [hU0]
  obtain ⟨hi, ⟨u, hu⟩, v, hv⟩ := (hessian_of_shellPoint_eq hE h hψ (q := q.swap)
    (by simpa using hq) (snd_mem_Ioo_of_fderiv_eq_zero hψ (by simpa using hq) hcψ)
    (shellPoint_eq_of_fderiv_eq_zero hE h hψ (by simpa using hq) hcψ)).2
  have hH : ∀ a b, fderiv ℝ (fderiv ℝ fun r => (ψ r).2) q.swap a b =
      -fderiv ℝ (fderiv ℝ T) q a.swap b.swap := fun a b => by
    rw [hd, fderiv_fun_neg, neg_apply, neg_apply, neg_inj]
    have e := Port.fderiv_fderiv_comp_apply (g := T) (φ := σ) (p := q.swap)
      (by rwa [hσ, Prod.swap_swap]) σ.contDiff.contDiffAt (by rwa [hσ, Prod.swap_swap]) a b
    rwa [σ.fderiv, hσ, hσ, hσ, Prod.swap_swap] at e
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, ⟨v.swap, by linarith [hH v v]⟩,
    ⟨u.swap, by linarith [hH u u]⟩⟩
  rw [← Prod.swap_swap z, hi (a₁ := z.swap) (a₂ := 0) (ContinuousLinearMap.ext fun b => by
    rw [hH, Prod.swap_swap, hz]; simp)]
  rfl

omit hφ hq

/-- **The reversed cobordism has a ribbon height.** -/
theorem hasRibbonHeight_reverse : S.reverse.HasRibbonHeight := fun _ _ hφ _ hq hc =>
  ⟨(hessian_reverse hE h hφ hq hc).1, (hessian_reverse hE h hφ hq hc).2.1⟩

/-- **Each component of the reversed cobordism meets its bottom.** -/
theorem exists_mem_connectedComponentIn_bottom_reverse {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ S.reverse.surface) :
    ∃ r ∈ connectedComponentIn S.reverse.surface p, r.2 = 0 :=
  exists_mem_connectedComponentIn_bottom_of_neg
    (fun _ _ hφ _ hq hc => (hessian_reverse hE h hφ hq hc).2.2) hp

end Lasagna.Diagram.IsShellOf

end
