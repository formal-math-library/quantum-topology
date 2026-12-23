/-
Bands of a page with tunnels whose lower circles meet the upper arcs once.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowAngle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TubeFrame
import Canon.Lemmas.Knot.TubeFlip

/-!
# Upper bands

The surface of a tube with tunnels in a page of an open book has lower circles, of which the last
one lies in the page and each other one crosses one of the upper circles about the tunnels over the
page, once, and no other one there.  The orientation of the surface asks for the tube with the
angle of its discs reversed.

## Main definitions and results

* `FurtherProofs.ContactClass.backTube`: the tube with the angle reversed.
* `FurtherProofs.ContactClass.exists_backAngle`: its angle on the complement of the binding.
* `FurtherProofs.ContactClass.IsUpperBands`: radial bands with such lower circles.
* `FurtherProofs.ContactClass.upperArcs`: the halves of the upper circles over the page.
-/

open Set Function Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open FarFloer.LensSpace
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- The tube with the angle of its discs reversed and moved by half a turn. -/
abbrev backTube {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) : Knot.Tube K :=
  T.conj.scale (-1) (neg_ne_zero.2 one_ne_zero)

section Angle

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M}

omit [T2Space M] in
/-- A point of the reversed tube. -/
theorem backTube_apply (T : Knot.Tube K) (a : ℝ) (w : ℂ) :
    backTube T 0 (a, w) = T 0 (a, -conj w) := by
  rw [scale_neg_one_apply, Knot.Tube.conj_apply, map_neg]

omit [T2Space M] in
/-- On the boundary torus it is the tube turned half round with the angle reversed. -/
theorem backTube_exp (T : Knot.Tube K) (a s : ℝ) : backTube T 0 (a, (Circle.exp s : ℂ)) =
    T.scale (-1) (neg_ne_zero.2 one_ne_zero) 0 (a, (Circle.exp (-s) : ℂ)) := by
  rw [backTube_apply, scale_neg_one_apply, Circle.exp_neg, Circle.coe_inv_eq_conj]

omit [T2Space M] in
/-- The reversed tube has the same closed tube. -/
theorem closedTube_backTube (T : Knot.Tube K) : (backTube T).closedTube = T.closedTube := by
  rw [closedTube_scale_neg_one]
  ext x
  constructor <;> intro hx <;> obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx <;>
    refine mem_iUnion.2 ⟨i, (t, conj w), ⟨mem_univ _, by simpa using hw⟩, ?_⟩ <;>
    simp [Knot.Tube.conj_apply]

omit [T2Space M] in
/-- **The reversed angle** reads the boundary torus of the reversed tube. -/
theorem exists_backAngle (h : IsPageTunnels θ H T G)
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ (⋃ j, range (K j))ᶜ) :
    ∃ A : M → Circle, (∀ x ∉ ⋃ j, range (K j), (A x : ℂ) = -conj (θ x)) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (A x : ℂ)) (⋃ j, range (K j))ᶜ ∧
      (∀ a s : ℝ, A (backTube T 0 (a, (Circle.exp s : ℂ))) = Circle.exp s) ∧
      ∀ i v, A (pageTunnel H G i v) = Circle.exp (-Real.arctan (v 0)) := by
  obtain ⟨A, hAθ, hAs, -, hAT, hAφ⟩ := h.exists_angle hθ
  refine ⟨fun x => (A x)⁻¹, fun x hx => ?_, ?_, fun a s => ?_, fun i v => ?_⟩
  · rw [Circle.coe_inv_eq_conj, hAθ x hx, map_neg]
  · simp only [Circle.coe_inv_eq_conj]
    exact Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn hAs
  · change (A _)⁻¹ = _
    rw [backTube_exp, hAT, Circle.exp_neg, inv_inv]
  · change (A _)⁻¹ = _
    rw [hAφ, Circle.exp_neg]

end Angle

/-- The radial bands `B` of the lower circles `α` on the surface of a tube with tunnels in a page
are *upper bands*: the last lower circle consists of the points of the page of angle `π`, on the
tops of the tunnels the others are the middle lines, and none stands on the meridian from the
angle of the parallel up to the page. -/
structure IsUpperBands {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (θ : M → ℂ) (T : Knot.Tube K)
    (φ : Fin d → EuclideanSpace ℝ (Fin 3) → M) (ι : S → M) (a₀ θ₀ : ℝ)
    (α : Fin (d + 1) → Circle → S) (B : Fin (d + 1) → ℝ × ℝ → S) (c : Circle → S)
    (δ : ℝ) (σ : ℝ × ℝ → ℝ) : Prop where
  isRadialBands : IsRadialBands T φ ι a₀ θ₀ α B c δ σ
  angle_mem : θ₀ ∈ Ioo (π / 2) π
  isPreconnected_compl : IsPreconnected (⋃ i, range (α i))ᶜ
  boundsSingularDisc : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) (ι '' range (α i))
  mem_last_iff : ∀ x, x ∈ range (α (Fin.last d)) ↔ θ (ι x) = -1
  mem_top_iff : ∀ (i j : Fin d) (x : S) (u : Circle), 0 < (u : ℂ).re → ι x = φ j (sidePoint 0 u) →
    (x ∈ range (α i.castSucc) ↔ i = j ∧ u = 1)
  notMem_meridian : ∀ i, ∀ s ∈ Ico θ₀ (2 * π), B (Fin.last d) (s, 0) ∉ range (α i)

/-- The halves of the upper circles about the tunnels that lie over the page. -/
def upperArcs {M : Type*} {S : Type*} [TopologicalSpace S] {d : ℕ} (θ : M → ℂ) (ι : S → M)
    (B : Fin (d + 1) → ℝ × ℝ → S) : Set S :=
  {x | (θ (ι x)).im ≤ 0} ∩ ⋃ j : Fin d, range (graphCircle (B j.castSucc) 0)

end FurtherProofs.ContactClass

end
