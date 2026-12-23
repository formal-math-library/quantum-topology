/-
A smooth map of a closed surface to the circle with a turn has a connected regular level.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inducing
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandMap
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.GroupMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.ClassLattice

/-!
# Connected levels of maps to the circle

A smooth map `g` of a closed connected oriented surface to the unit circle that winds once along
some loop is homotopic, through the maps `g * exp (i t u)`, to a smooth map whose level `-1` is
connected and regular.

The group of diffeomorphisms is transitive on the classes of such maps, and the map across a band is
one of them.

## Main results

* `FurtherProofs.PropertyP.exists_connected_level`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.PropertyP

section Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

open Bruschlinsky

/-- **A smooth map of a closed oriented surface to the circle that winds once along a loop is
homotopic to one with a connected regular level.** -/
theorem exists_connected_level [ConnectedSpace S] (o : Manifold.Orientation (𝓡 2) S) {g : S → ℂ}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1) {c : ℝ → S} {θ : ℝ → ℝ}
    (hc : Continuous c) (hθ : Continuous θ) (hc1 : ∀ t, c (t + 1) = c t)
    (hθ1 : ∀ t, θ (t + 1) = θ t + 1)
    (hgc : ∀ t, g (c t) = Complex.exp (2 * Real.pi * θ t * Complex.I)) :
    ∃ u : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u ∧
      IsConnected {x | g x * Complex.exp (u x * Complex.I) = -1} ∧
      ∀ x, g x * Complex.exp (u x * Complex.I) = -1 →
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => g y * Complex.exp (u y * Complex.I)) x ≠ 0 := by
  obtain ⟨n, hS⟩ := exists_isOfType o
  have := hS.pathConnectedSpace
  let γ : C(S, Circle) :=
    ⟨fun x => ⟨g x, mem_sphere_zero_iff_norm.2 (hg1 x)⟩, hg.continuous.subtype_mk _⟩
  let l : Path (c 0) (c 0) := ⟨⟨fun t => c t, by fun_prop⟩, by simp, by simpa using hc1 0⟩
  have hγ : Surjective (loopDegree (c 0) γ) := by
    refine surjective_loopDegree γ (l := l) ?_ _
    rw [Circle.displacement_eq γ l ⟨fun t => 2 * Real.pi * θ t, by fun_prop⟩ fun t =>
      Circle.ext ((Circle.coe_exp _).trans (by simp [← hgc]; rfl)),
      div_eq_one_iff_eq (by positivity)]
    have := hθ1 0
    rw [zero_add] at this
    simp [this, mul_add]
  cases n with
  | zero =>
    obtain ⟨E⟩ := nonempty_fundamentalGroup_mulEquiv hS (c 0)
    have := (PresentedGroup.mk_surjective {Surface.surfaceRelator 0}).subsingleton
    exact absurd (hγ.comp E.symm.surjective).subsingleton (not_subsingleton _)
  | succ n =>
    obtain ⟨d, hd, hdc, hdr, hds⟩ := exists_bandMap ⟨o, hS⟩ n.succ_pos
    obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_cls_eq o hS (hds (c 0)) hγ
    obtain ⟨u, hu⟩ := cls_eq_cls_iff.1 hΦ
    have key : ∀ x, g x * Complex.exp (u x * Complex.I) = d (Φ x) := fun x => by
      have h : d (Φ x) / γ x = Circle.exp (u x) := hu x
      rw [← Circle.coe_exp, div_eq_iff_eq_mul'.1 h, Circle.coe_mul]
      rfl
    have hs := (hd.comp Φ.contMDiff).congr key
    refine ⟨u, contMDiff_of_mul_exp_eq hg hs (fun x => norm_ne_zero_iff.1 (by simp [hg1]))
      u.continuous fun _ => rfl, ?_,
      fun x hx h0 => hdr (Φ x) (Circle.ext ((key x).symm.trans hx)) ?_⟩
    · simp only [key]
      convert Φ.toHomeomorph.isConnected_preimage.2 hdc using 1
      exact Set.ext fun x => ⟨fun h => Circle.ext h, fun h => congrArg ((↑) : Circle → ℂ) h⟩
    · have h1 := (hs.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
      rw [h0, ← Φ.symm_apply_apply x] at h1
      exact ((h1.comp (Φ x) (Φ.symm.mdifferentiable (by simp) _).hasMFDerivAt)
        |>.congr_of_eventuallyEq (f₁ := fun y => (d y : ℂ)) (.of_forall fun y => by
          simp [key])).mfderiv.trans (ContinuousLinearMap.zero_comp _)

end Surface

end FurtherProofs.PropertyP
