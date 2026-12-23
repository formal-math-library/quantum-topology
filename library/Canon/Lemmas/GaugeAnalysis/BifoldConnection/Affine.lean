/-
Isomorphisms of bifold bundles and the connection forms that they carry.
-/
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Isomorphisms of bifold bundles

Isomorphisms of bundles have identities, inverses and composites, and so do the correspondences of
connection forms that they give.

## Main results

* `GaugeAnalysis.BifoldConnection.isBundleIso_refl`, `GaugeAnalysis.BifoldConnection.isBundleIso_trans`:
  identities and composites of bundle isomorphisms.
* `GaugeAnalysis.BifoldConnection.carries_symm`, `GaugeAnalysis.BifoldConnection.carries_trans`: inverses
  and composites of the correspondences of connection forms.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace GaugeAnalysis.BifoldConnection

/-- The adjoint is a continuous linear map of the endomorphisms of the fibre. -/
theorem contDiff_star : ContDiff ℝ ∞ (star : End3 → End3) :=
  (starL' ℝ : End3 ≃L[ℝ] End3).contDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q R : BifoldBundle A}

/-- The identity of the frames is an isomorphism of a bundle with itself. -/
theorem isBundleIso_refl (P : BifoldBundle A) : P.IsBundleIso P fun _ _ => 1 :=
  ⟨fun _ => contDiffOn_const, fun _ _ _ => FlatModel.isRotation_one, fun _ _ _ _ _ _ _ => by simp⟩

/-- The composite of two isomorphisms of bundles is one. -/
theorem isBundleIso_trans {τ τ' : FrameZeroForm A} (h : P.IsBundleIso Q τ)
    (h' : Q.IsBundleIso R τ') : P.IsBundleIso R fun i x => τ' i x * τ i x :=
  ⟨fun i => (h'.1 i).clm_comp (h.1 i), fun i x hx => isRotation_mul (h'.2.1 i x hx) (h.2.1 i x hx),
    fun i j x y hx hy hxy => by
      rw [← mul_assoc, h'.2.2 i j x y hx hy hxy, mul_assoc, h.2.2 i j x y hx hy hxy, mul_assoc]⟩

/-- The identity carries a form to itself. -/
theorem carries_refl (B : FrameOneForm A) : Carries (fun _ _ => 1) B B :=
  fun i x _ μ => by simp [pderiv]

/-- Forms carried by two isomorphisms are carried by their composite. -/
theorem carries_trans {τ τ' : FrameZeroForm A} {B B' B'' : FrameOneForm A}
    (hs : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i)) (hs' : ∀ i, ContDiffOn ℝ ∞ (τ' i) (A.domain i))
    (h : Carries τ B B') (h' : Carries τ' B' B'') :
    Carries (fun i x => τ' i x * τ i x) B B'' := by
  intro i x hx μ
  have hd : ∀ {f : FrameZeroForm A}, (∀ i, ContDiffOn ℝ ∞ (f i) (A.domain i)) →
      DifferentiableAt ℝ (f i) x := fun {f} hf =>
    ((hf i).differentiableOn (by simp)).differentiableAt ((A.isOpen_domain i).mem_nhds hx)
  rw [pderiv_mul_end (hd hs') (hd hs), ← mul_assoc, h' i x hx μ, sub_mul, mul_assoc (τ' i x),
    h i x hx μ, mul_sub, mul_assoc (τ' i x) (τ i x)]
  abel

/-- A form carried by rotations is carried back by the inverse rotations. -/
theorem carries_symm {τ : FrameZeroForm A} {B B' : FrameOneForm A}
    (hs : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i))
    (hr : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x)) (h : Carries τ B B') :
    Carries (fun i x => star (τ i x)) B' B := by
  intro i x hx μ
  have hO := (A.isOpen_domain i).mem_nhds hx
  have ht : DifferentiableAt ℝ (τ i) x :=
    ((hs i).differentiableOn (by simp)).differentiableAt hO
  have ht' : DifferentiableAt ℝ (fun t => star (τ i t)) x :=
    (contDiff_star.differentiable (by simp)).differentiableAt.comp x ht
  have e : pderiv μ (fun t => star (τ i t) * τ i t) x = 0 := by
    have : (fun t => star (τ i t) * τ i t) =ᶠ[nhds x] fun _ => (1 : End3) :=
      Filter.eventually_of_mem hO fun t htm => (hr i t htm).1
    simp [pderiv, this.fderiv_eq]
  rw [pderiv_mul_end ht' ht] at e
  have e' : star (τ i x) * pderiv μ (τ i) x =
      -(pderiv μ (fun t => star (τ i t)) x * τ i x) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e
  calc B i x μ * star (τ i x)
      = star (τ i x) * (τ i x * B i x μ) * star (τ i x) := by
        rw [← mul_assoc (star (τ i x)), (hr i x hx).1, one_mul]
    _ = star (τ i x) * (B' i x μ * τ i x + pderiv μ (τ i) x) * star (τ i x) := by
        rw [h i x hx μ, sub_add_cancel]
    _ = star (τ i x) * B' i x μ - pderiv μ (fun t => star (τ i t)) x := by
        rw [mul_add, e', add_mul, neg_mul_end3,
          mul_assoc, mul_assoc (B' i x μ), mul_assoc, mul_star_of_isRotation (hr i x hx),
          mul_one, mul_one,
          ← sub_eq_add_neg]

end GaugeAnalysis.BifoldConnection

end
