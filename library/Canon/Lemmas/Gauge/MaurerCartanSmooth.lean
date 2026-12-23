/-
The Maurer–Cartan form of a Lie group is smooth.
-/
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smoothness of the Maurer–Cartan form

The left Maurer–Cartan form of a Lie group `G` sends a tangent vector `w` at `g` to its left
translate `d(L_{g⁻¹})_g w` in the Lie algebra, the tangent space at `1`.  It is smooth as a map
from the tangent bundle of `G` to the Lie algebra.

## Main results

* `TangentBundle.trivializationAt_snd_of_proj_eq`: the coordinate of a tangent vector at a point
  `x` in the trivialisation of the tangent bundle at `x` is the vector.
* `ContMDiff.snd_of_proj_eq`: a smooth map into the tangent bundle whose foot point is constant
  has a smooth second component.
* `LieGroup.contMDiff_maurerCartan`: the Maurer–Cartan form is smooth on the tangent bundle.
-/

open Bundle Set
open scoped Manifold ContDiff

section Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- In the trivialisation of the tangent bundle at a point `x`, the coordinate of a tangent
vector at `x` is the vector itself. -/
theorem TangentBundle.trivializationAt_snd_of_proj_eq (x : M) (z : TangentBundle I M)
    (hz : z.1 = x) : (trivializationAt E (TangentSpace I) x z).2 = z.2 := by
  obtain ⟨a, w⟩ := z
  obtain rfl : a = x := hz
  rw [TangentBundle.trivializationAt_apply]
  exact tangentCoordChange_self (mem_extChartAt_source (I := I) a)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

/-- A map of class `Cⁿ` into the tangent bundle whose values are tangent vectors at one and the
same point `x` has a second component, a map into the model vector space, of class `Cⁿ`. -/
theorem ContMDiff.snd_of_proj_eq {n : WithTop ℕ∞} {f : N → TangentBundle I M}
    (hf : ContMDiff J I.tangent n f) (x : M) (hx : ∀ y, (f y).1 = x) :
    ContMDiff J 𝓘(ℝ, E) n fun y ↦ @id E (f y).2 := by
  intro y₀
  have h := (contMDiffAt_totalSpace.1 (hf y₀)).2
  rw [hx y₀] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (TangentBundle.trivializationAt_snd_of_proj_eq x (f y) (hx y)).symm)

end Fibre

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The left Maurer–Cartan form of a Lie group is smooth: the map that sends a tangent vector
`w` at `g` to `d(L_{g⁻¹})_g w`, a vector of the Lie algebra, is smooth on the tangent bundle.
It is the derivative of the smooth map `(a, b) ↦ a⁻¹ b` at `(g, g)` in the second variable. -/
theorem contMDiff_maurerCartan :
    ContMDiff I.tangent 𝓘(ℝ, E) ∞ fun w : TangentBundle I G ↦
      @id E (mfderiv I I (fun h : G ↦ w.1⁻¹ * h) w.1 w.2) := by
  have hμ : ContMDiff (I.prod I) I ∞ fun p : G × G ↦ p.1⁻¹ * p.2 :=
    contMDiff_fst.inv.mul contMDiff_snd
  have S₁ : ContMDiff I.tangent (I.tangent.prod I.tangent) ∞
      fun w : TangentBundle I G ↦ ((⟨w.1, 0⟩ : TangentBundle I G), w) :=
    ((contMDiff_zeroSection ℝ (TangentSpace I (M := G))).comp
      (contMDiff_proj (TangentSpace I (M := G)))).prodMk contMDiff_id
  have S₂ : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞
      (equivTangentBundleProd I G I G).symm := contMDiff_equivTangentBundleProd_symm
  have S₃ : ContMDiff (I.prod I).tangent I.tangent ∞
      (tangentMap (I.prod I) I fun p : G × G ↦ p.1⁻¹ * p.2) := hμ.contMDiff_tangentMap le_rfl
  have S := (S₃.comp S₂).comp S₁
  have h1 := S.snd_of_proj_eq 1 fun w ↦ inv_mul_cancel w.1
  refine h1.congr fun w ↦ ?_
  have h2 := mfderiv_prod_eq_add_apply (I := I) (I' := I) (I'' := I) (p := (w.1, w.1))
    (v := ((0 : E), (w.2 : E))) (hμ.mdifferentiableAt (by simp))
  show @id E (mfderiv I I (fun h : G ↦ w.1⁻¹ * h) w.1 w.2) =
    mfderiv (I.prod I) I (fun p : G × G ↦ p.1⁻¹ * p.2) (w.1, w.1) ((0 : E), (w.2 : E))
  rw [h2]
  exact ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm

end LieGroup
