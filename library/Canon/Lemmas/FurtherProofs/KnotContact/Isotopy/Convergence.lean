/-
Convergence of the data of a Legendrian algebra.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.ClassSum
import Canon.Lemmas.FloerAnalysis.TR.PathFamily

/-!
# Convergence of knots and of structures

## Main definitions

* `KnotContact.KnotTendsto K K₀`: the knots `K n` converge to `K₀` with all derivatives.
* `KnotContact.StructureTendsto R J J₀`: the fields `J n` converge to `J₀`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The knots `K n` converge with all derivatives. -/
def KnotTendsto (K : ℕ → SpaceKnot) (K₀ : SpaceKnot) : Prop :=
  ∀ m : ℕ, TendstoUniformly (fun n => iteratedDeriv m (K n 0)) (iteratedDeriv m (K₀ 0)) atTop

/-- The fields `J n` converge with all derivatives on compact sets off the zero section, and agree
with the limit over the points of `ℝ³` of length at least `R`. -/
structure StructureTendsto (R : ℝ) (J : ℕ → Phase → Phase →L[ℝ] Phase)
    (J₀ : Phase → Phase →L[ℝ] Phase) : Prop where
  /-- All derivatives converge. -/
  tendsto : ∀ (m : ℕ) (C : Set Phase), IsCompact C → C ⊆ {x | x.2 ≠ 0} →
    TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ m (J n) {x | x.2 ≠ 0})
      (iteratedFDerivWithin ℝ m J₀ {x | x.2 ≠ 0}) atTop C
  /-- Far away they agree. -/
  far : ∀ n, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → J n x = J₀ x

/-- Knots converge if they are given by a smooth map at parameters that converge. -/
theorem knotTendsto_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → Space} (hf : ContDiff ℝ ∞ f) {x : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀))
    {K : ℕ → SpaceKnot} {K₀ : SpaceKnot} (hK : ∀ n s, K n 0 s = f (x n, s))
    (hK₀ : ∀ s, K₀ 0 s = f (x₀, s)) : KnotTendsto K K₀ := by
  intro m
  have h1 := FloerAnalysis.tendstoUniformlyOn_iteratedFDerivWithin_section (U := univ) isOpen_univ
    (T := univ) uniqueDiffOn_univ (by simpa using hf.contDiffOn) m (mem_univ x₀)
    (K := Icc 0 (2 * Real.pi)) isCompact_Icc (subset_univ _)
  simp only [iteratedFDerivWithin_univ, nhdsWithin_univ] at h1
  have hper (L : SpaceKnot) : Function.Periodic (iteratedDeriv m (L 0)) (2 * Real.pi) := fun s =>
    (congrFun (iteratedDeriv_comp_add_const (f := L 0) m (2 * Real.pi)) s).symm.trans
      (congrArg (fun f => iteratedDeriv m f s) (funext (L.periodic 0)))
  rw [Metric.tendstoUniformlyOn_iff] at h1
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hx.eventually (h1 ε hε)] with n hn s
  have h2 := toIcoMod_mem_Ico Real.two_pi_pos 0 s
  rw [zero_add] at h2
  have h3 (L : SpaceKnot) : iteratedDeriv m (L 0) s =
      iteratedDeriv m (L 0) (toIcoMod Real.two_pi_pos 0 s) := ((hper L).sub_zsmul_eq _).symm
  rw [h3, h3, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, dist_eq_norm,
    ← sub_apply, funext (hK n), funext hK₀]
  refine lt_of_le_of_lt ((_ : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) Space).le_opNorm _) ?_
  simpa [dist_eq_norm] using hn _ ⟨h2.1, h2.2.le⟩

/-- The knots of a smooth family converge when the parameter does. -/
theorem knotTendsto_of_family {F : ℝ → SpaceKnot}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 0 p.2) {r : ℕ → ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) : KnotTendsto (fun n => F (r n)) (F r₀) :=
  knotTendsto_of_contDiff hF hr (fun _ _ => rfl) fun _ => rfl

end KnotContact
