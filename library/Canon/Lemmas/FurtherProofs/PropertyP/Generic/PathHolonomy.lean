/-
The holonomy along a family of paths as a function on the box, and its variations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathOrder
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportSecond

/-!
# The holonomy and its variation

The holonomies along the paths of a family are a smooth function on the box.  Its derivatives and
its variations with the connection are bounded by integrals along the paths.

## Main definitions

* `FurtherProofs.PropertyP.PathFamily.holonomyDeriv γ q A a`: the variation.
* `FurtherProofs.PropertyP.PathFamily.pathNorm γ a`: the integral of the size of a form.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

namespace PathFamily

variable (γ : PathFamily e G)

/-- The first variation of the holonomy. -/
def holonomyDeriv (q : G → ℍ[ℝ]) (A a : Fin 4 → M → ℍ[ℝ]) (p : Fin 4 → ℝ) : ℍ[ℝ] :=
  star (q γ.element) * transportDeriv (fun s => γ.along A (s, p)) fun s => γ.along a (s, p)

variable {γ} {A B a b c : Fin 4 → M → ℍ[ℝ]}

variable (γ) in
/-- A connection along the paths. -/
theorem isImaginaryFamily (hA : IsConnection I q A) : IsImaginaryFamily (γ.along A) :=
  γ.isImaginaryFamily_along (fun j => (hA j).1) fun j => (hA j).2.1

theorem norm_holonomy (hq : ‖q γ.element‖ = 1) (hA : IsConnection I q A) (p : Fin 4 → ℝ) :
    ‖γ.holonomy q A p‖ = 1 := by
  rw [holonomy, norm_mul, Quaternion.norm_star, hq, one_mul,
    ((γ.isImaginaryFamily hA).path p).norm_transport]

theorem contDiff_holonomy (hA : IsConnection I q A) : ContDiff ℝ ∞ (γ.holonomy q A) :=
  contDiff_const.mul (γ.isImaginaryFamily hA).contDiff_transport

theorem contDiff_holonomyDeriv (hA : IsConnection I q A) (ha : IsConnection I q a) :
    ContDiff ℝ ∞ (γ.holonomyDeriv q A a) :=
  contDiff_const.mul ((γ.isImaginaryFamily hA).contDiff_transportDeriv (γ.isImaginaryFamily ha))

theorem holonomyDeriv_add (hA : IsConnection I q A) (ha : IsConnection I q a)
    (hb : IsConnection I q b) :
    γ.holonomyDeriv q A (a + b) = γ.holonomyDeriv q A a + γ.holonomyDeriv q A b := by
  funext p
  rw [Pi.add_apply, holonomyDeriv, along_add]
  exact (congrArg (star (q γ.element) * ·) (((γ.isImaginaryFamily hA).path p).transportDeriv_add
    ((γ.isImaginaryFamily ha).path p) ((γ.isImaginaryFamily hb).path p))).trans (mul_add _ _ _)

theorem holonomyDeriv_smul (r : ℝ) :
    γ.holonomyDeriv q A (r • a) = r • γ.holonomyDeriv q A a := by
  funext p
  rw [Pi.smul_apply, holonomyDeriv, along_smul]
  exact (congrArg (star (q γ.element) * ·) (transportDeriv_smul _ _ r)).trans (mul_smul_comm _ _ _)

/-! ### Estimates along the paths -/

variable (γ) in
/-- The integral of the norm of a form along the path from a point of the box. -/
def pathNorm (a : Fin 4 → M → ℍ[ℝ]) (p : Fin 4 → ℝ) : ℝ :=
  pathSize fun s => γ.along a (s, p)

theorem pathNorm_nonneg (a : Fin 4 → M → ℍ[ℝ]) (p : Fin 4 → ℝ) : 0 ≤ γ.pathNorm a p :=
  pathSize_nonneg _

theorem norm_holonomyDeriv_le (hq : ‖q γ.element‖ = 1) (hA : IsConnection I q A)
    (ha : IsConnection I q a) (p : Fin 4 → ℝ) :
    ‖γ.holonomyDeriv q A a p‖ ≤ γ.pathNorm a p := by
  rw [holonomyDeriv, norm_mul, Quaternion.norm_star, hq, one_mul]
  exact ((γ.isImaginaryFamily hA).path p).norm_transportDeriv_le ((γ.isImaginaryFamily ha).path p)

theorem norm_holonomy_add_sub_le (hq : ‖q γ.element‖ = 1) (hA : IsConnection I q A)
    (ha : IsConnection I q a) (p : Fin 4 → ℝ) :
    ‖γ.holonomy q (A + a) p - γ.holonomy q A p - γ.holonomyDeriv q A a p‖ ≤
      γ.pathNorm a p ^ 2 := by
  have h := ((γ.isImaginaryFamily hA).path p).norm_transport_add_sub_le
    ((γ.isImaginaryFamily ha).path p)
  rw [holonomy, holonomy, holonomyDeriv, ← mul_sub, ← mul_sub, norm_mul, Quaternion.norm_star, hq,
    one_mul, along_add]
  exact h

theorem norm_holonomyDeriv_add_sub_le (hq : ‖q γ.element‖ = 1) (hA : IsConnection I q A)
    (hb : IsConnection I q b) (ha : IsConnection I q a) (p : Fin 4 → ℝ) :
    ‖γ.holonomyDeriv q (A + b) a p - γ.holonomyDeriv q A a p‖ ≤
      3 * γ.pathNorm b p * γ.pathNorm a p := by
  have h := ((γ.isImaginaryFamily hA).path p).norm_transportDeriv_add_sub_le
    ((γ.isImaginaryFamily hb).path p) ((γ.isImaginaryFamily ha).path p)
  rw [holonomyDeriv, holonomyDeriv, ← mul_sub, norm_mul, Quaternion.norm_star, hq, one_mul,
    along_add]
  exact h

theorem norm_holonomyDeriv_secondDifference_le (hq : ‖q γ.element‖ = 1) (hA : IsConnection I q A)
    (hb : IsConnection I q b) (hc : IsConnection I q c) (ha : IsConnection I q a)
    (p : Fin 4 → ℝ) :
    ‖γ.holonomyDeriv q (A + b + c) a p - γ.holonomyDeriv q (A + b) a p -
        γ.holonomyDeriv q (A + c) a p + γ.holonomyDeriv q A a p‖ ≤
      27 * γ.pathNorm b p * γ.pathNorm c p * γ.pathNorm a p := by
  have h := ((γ.isImaginaryFamily hA).path p).norm_transportDeriv_secondDifference_le
    ((γ.isImaginaryFamily hb).path p) ((γ.isImaginaryFamily hc).path p)
    ((γ.isImaginaryFamily ha).path p)
  simp only [holonomyDeriv, along_add]
  rw [← mul_sub, ← mul_sub, ← mul_add, norm_mul, Quaternion.norm_star, hq, one_mul]
  exact h

end PathFamily

end FurtherProofs.PropertyP
