/-
Solutions of total differential equations extend over subspaces of high codimension.
-/
import Canon.Lemmas.Gauge.RemovableSingularity.LineExtension

/-!
# Total differential equations off a thin subspace

Let `ℓ` be a closed subspace such that no point together with `ℓ` spans the space.  A solution `f`
of the equation `f' = Φ(x, f)` off `ℓ` extends to a smooth solution on an open convex set, if `Φ` is
smooth and the derivative of `f` is bounded.

## Main result

* `Gauge.RemovableSingularity.exists_contDiffOn_of_hasFDerivAt`
-/

open Set
open scoped ContDiff

noncomputable section

namespace Gauge.RemovableSingularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {ℓ : Submodule ℝ E} {U : Set E}

/-- **Solutions of total differential equations** with bounded derivatives extend smoothly. -/
theorem exists_contDiffOn_of_hasFDerivAt (hℓ : ∀ x : E, ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤)
    (hcl : IsClosed (ℓ : Set E)) (hU : IsOpen U) (hconv : Convex ℝ U) {f : E → F}
    {Φ : E × F → E →L[ℝ] F} (hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ univ))
    (hf : ∀ x ∈ U \ (ℓ : Set E), HasFDerivAt f (Φ (x, f x)) x) {C : ℝ}
    (hb : ∀ x ∈ U \ (ℓ : Set E), ‖Φ (x, f x)‖ ≤ C) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U \ (ℓ : Set E)) := by
  have h1 (x) (hx : x ∈ U \ (ℓ : Set E)) : ‖fderiv ℝ f x‖ ≤ C := (hf x hx).fderiv ▸ hb x hx
  have hd (x) (hx : x ∈ U \ (ℓ : Set E)) : DifferentiableAt ℝ f x := (hf x hx).differentiableAt
  set g : E → F := extendFrom (U \ (ℓ : Set E)) f
  have hg : EqOn g f (U \ (ℓ : Set E)) := fun x hx =>
    extendFrom_eq (subset_closure hx) (hd x hx).continuousAt.continuousWithinAt
  have hc : ContinuousOn g U := continuousOn_extendFrom_of_norm_fderiv_le hℓ hcl hU hconv hd h1
  have h2 (x) (hx : x ∈ U) : HasFDerivAt g (Φ (x, g x)) x := by
    refine hasFDerivAt_extendFrom hℓ hcl hU hconv hd h1 (f' := fun x => Φ (x, g x)) ?_
      (fun y hy => ?_) hx
    · exact hΦ.continuousOn.comp (continuousOn_id.prodMk hc) fun y hy => ⟨hy, mem_univ _⟩
    · rw [(hf y hy).fderiv, hg hy]
  refine ⟨g, contDiffOn_infty.2 fun n => ?_, hg⟩
  induction n with
  | zero => exact contDiffOn_zero.2 hc
  | succ n ih =>
    have h3 : ContDiffOn ℝ n (fderiv ℝ g) U :=
      ((hΦ.of_le (by exact_mod_cast le_top)).comp (contDiffOn_id.prodMk ih)
        fun y hy => ⟨hy, mem_univ _⟩).congr fun x hx => (h2 x hx).fderiv
    exact_mod_cast (contDiffOn_succ_iff_fderiv_of_isOpen hU).2 ⟨fun x hx =>
      (h2 x hx).differentiableAt.differentiableWithinAt,
        fun h => (WithTop.natCast_ne_top n h).elim, h3⟩

end Gauge.RemovableSingularity
