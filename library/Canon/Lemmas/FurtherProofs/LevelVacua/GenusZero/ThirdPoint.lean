/-
The functions of a surface of genus zero at three points without pole at one of them.
-/
import Canon.Lemmas.ConformalBlock.GenusZero.GlobalCoordinate

/-!
# Three points in genus zero

The functions on a compact connected Riemann surface without holomorphic forms which are
holomorphic off two points are spanned by the powers of a global coordinate.  At a third point
their values are the powers of its value there.

## Main results

* `CFT.InsertionData.exists_expansions_three`: the expansions at the three points.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

attribute [local instance 1100] HahnSeries.instAlgebra

namespace CFT.InsertionData

open Propagation LaurentSeries

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {κ : Type*} [Unique κ]

/-- **The values of the global coordinate.**  After changes of variable at two points the functions
without pole at a third are spanned by opposite powers of the variables at the two points, with the
powers of a number as their values at the third. -/
theorem exists_expansions_three (Q : InsertionData X (Option (Option κ)))
    (hX : RiemannSurface.holomorphicOneForms X = ⊥) :
    ∃ (σ τ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ) (α : ℂ)
      (d : ℤ → Option (Option κ) → LaurentSeries ℂ),
      (∀ N, ∀ f ∈ orderFrom ℂ N, σ f ∈ orderFrom ℂ N) ∧ (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0 ∧
      (∀ N, ∀ f ∈ orderFrom ℂ N, τ f ∈ orderFrom ℂ N) ∧ (τ (HahnSeries.single 1 1)).coeff 1 ≠ 0 ∧
      α ≠ 0 ∧ (∀ m, d m ∈ Q.expansions ∧ VanishesBelow 0 (d m none) ∧
        (d m none).coeff 0 = α ^ m ∧ ∀ j : Option κ, d m (some j) =
          j.elim (σ (HahnSeries.single (-m) 1)) fun _ => τ (HahnSeries.single m 1)) ∧
      ∀ c ∈ Q.expansions, VanishesBelow 0 (c none) → c ∈ Submodule.span ℂ (range d) := by
  obtain ⟨σ, τ, hσ, hσ1, hτ, hτ1, hspan⟩ := exists_expansions_eq_span_monomials hX Q.forgetNone
  have hmem : ∀ m : ℤ, (fun j : Option κ => j.elim (σ (HahnSeries.single (-m) 1))
      fun _ => τ (HahnSeries.single m 1)) ∈ Q.forgetNone.expansions := fun m =>
    hspan.ge (Submodule.subset_span ⟨-m, by simp only [neg_neg]⟩)
  choose d hd hd0 hdc using fun m => Q.exists_extend_expansions (hmem m)
  have heq : ∀ c ∈ Q.expansions, ∀ c' ∈ Q.expansions, (∀ j, c (some j) = c' (some j)) → c = c' :=
    fun c hc c' hc' h => sub_eq_zero.1 <| Q.eq_zero_of_apply_eq_zero (j := some none)
      (sub_mem hc hc') (sub_eq_zero.2 (h none))
  have hmul : ∀ m n, d (m + n) = d m * d n := fun m n =>
    heq _ (hd _) _ (Q.mul_mem_expansions (hd m) (hd n)) fun j => by
      rw [Pi.mul_apply, hdc, hdc, hdc]
      cases j with
      | none => simp [← map_mul, HahnSeries.single_mul_single, add_comm]
      | some i => simp [← map_mul, HahnSeries.single_mul_single]
  have hone : d 0 = 1 := heq _ (hd 0) _ Q.one_mem_expansions fun j => by
    rw [hdc]
    cases j <;> simp [HahnSeries.single_zero_one]
  have hadd : ∀ m n, (d (m + n) none).coeff 0 = (d m none).coeff 0 * (d n none).coeff 0 :=
    fun m n => by
      rw [hmul]
      exact (hd0 m).coeff_mul (hd0 n)
  have hzero : (d 0 none).coeff 0 = 1 := by simp [hone]
  have hinv : (d 1 none).coeff 0 * (d (-1) none).coeff 0 = 1 := by
    rw [← hadd, add_neg_cancel, hzero]
  have h1 : (d 1 none).coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  refine ⟨σ, τ, (d 1 none).coeff 0, d, hσ, hσ1, hτ, hτ1, h1, fun m => ⟨hd m, hd0 m, ?_, hdc m⟩,
    fun c hc hc0 => ?_⟩
  · induction m with
    | zero => rw [hzero, zpow_zero]
    | succ n ih => rw [hadd, ih, zpow_add_one₀ h1]
    | pred n ih => rw [sub_eq_add_neg, hadd, ih, ← sub_eq_add_neg, zpow_sub_one₀ h1,
        eq_inv_of_mul_eq_one_right hinv]
  · have h : (fun j => c (some j)) ∈
        (Submodule.span ℂ (range d)).map (LinearMap.funLeft ℂ (LaurentSeries ℂ) some) := by
      rw [Submodule.map_span, ← range_comp]
      refine (Submodule.span_mono ?_) (hspan.le (Q.restrict_mem_expansions hc hc0))
      rintro _ ⟨m, rfl⟩
      exact ⟨-m, funext fun j => (hdc (-m) j).trans (by rw [neg_neg])⟩
    obtain ⟨c', hc', h⟩ := h
    rwa [← heq c' (Submodule.span_le.2 (range_subset_iff.2 hd) hc') c hc (congrFun h)]

end CFT.InsertionData

end
