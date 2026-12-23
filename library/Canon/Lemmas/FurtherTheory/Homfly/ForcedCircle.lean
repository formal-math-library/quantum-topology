/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Kink
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.TrivialKnot

/-!
# The value of the circle is forced

A kink gives a circle beside a component `z` times the value `a - a⁻¹`.  So the framed HOMFLYPT
skein of a three-manifold is zero as soon as its circle is worth another value than this, and not
zero.

## Main results

* `Homfly.FramedSkein.subsingleton_of_mul_ne`.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace Homfly.FramedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [Nonempty M]

/-- **The skein is zero unless `z δ = a - a⁻¹`**, `δ` being non-zero. -/
theorem subsingleton_of_mul_ne (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {K : Type*} [Field K] {a z δ : K} (ha : a ≠ 0) (hδ : δ ≠ 0) (h : z * δ ≠ a - a⁻¹) :
    Subsingleton (FramedSkein o a z δ) := by
  have hpos : ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b), 0 < n →
      mk o a z δ b hb = 0 := fun {n b} hb hn => by
    obtain ⟨b₁, φ, hb₁, hb₂, hcl, hφ, hd, e⟩ :=
      exists_smul_mk_circle_eq (o := o) (a := Units.mk0 a ha) (z := z) (δ := δ) hE hb ⟨0, hn⟩
    rw [mk_circle hb₁ hb₂ hφ hd, hcl, smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
    exact e.resolve_left (by simpa [sub_eq_zero] using h)
  obtain ⟨φ, h1, h2, h3, -, -⟩ := exists_contMDiff_injective_preserves_disjoint o hE ∅
    (BoundarylessManifold.isInteriorPoint (x := Classical.arbitrary M)) Filter.univ_mem
  have hring : circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun _ p => tiltedBand 0 p := by
    funext i p
    simp [circleBand, tiltedBand, flatRing]
  have hb : IsBandFamily I (circleBand φ) := (hring ▸ isBandFamily_tiltedBand 0 :
    IsBandFamily _ (circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))))
      |>.comp_of_preserves h1 h2 h3
  have h0 : IsBandFamily I (Fin.append Fin.elim0 (circleBand φ)) :=
    (IsBandFamily.of_fin_zero _).append hb (Set.disjoint_left.2 fun x ⟨i, _⟩ => i.elim0)
  have hempty : mk o a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) = 0 := by
    have hr := mk_circle (o := o) (a := a) (z := z) (δ := δ) (IsBandFamily.of_fin_zero _) h0
      ⟨h1, h3, h2.injOn⟩ (Set.disjoint_right.2 fun x ⟨i, _⟩ => i.elim0)
    rw [hpos h0 (Nat.succ_pos _), eq_comm, smul_eq_zero] at hr
    exact hr.resolve_left hδ
  have hid : (LinearMap.id : FramedSkein o a z δ →ₗ[K] FramedSkein o a z δ) = 0 :=
    hom_ext fun n b hb => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : b = Fin.elim0 := funext fun i => i.elim0
        exact hempty
      · exact hpos hb hn
  exact ⟨fun x y => (LinearMap.congr_fun hid x).trans (LinearMap.congr_fun hid y).symm⟩

end Homfly.FramedSkein
