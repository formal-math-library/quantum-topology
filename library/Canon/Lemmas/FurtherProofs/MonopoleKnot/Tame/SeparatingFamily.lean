/-
A family of tame perturbations that separates the gauge classes of pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.OrbitFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveFamily

/-!
# A separating family of tame perturbations

The products of waves with the square of a function that vanishes on finitely many gauge classes of
pairs give a family of tame perturbations that vanishes to second order on these classes and
separates all others.

## Main results

* `FurtherProofs.MonopoleKnot.exists_separating_tameFamily`: the family.
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **A separating family of tame perturbations.**  There are tame perturbations with a parameter in
`ℓ¹` which vanish to second order on a finite union of gauge classes of smooth pairs and separate
off it. -/
theorem exists_separating_tameFamily
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {R : Finset (MonopoleFloer.Field Y)} {C : Set (MonopoleFloer.Field Y)}
    (hC : ∀ x ∈ C, IsSmoothField x ∧ ∃ r ∈ R, ∃ g ∈ gaugeGroup Y, x = gaugeField he u g r)
    (hR : ∀ r ∈ R, IsSmoothField r ∧ ∀ g ∈ gaugeGroup Y, gaugeField he u g r ∈ C) :
    ∃ Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1), Q.VanishesOn C ∧ Q.Separates C := by
  obtain ⟨P⟩ := nonempty_phaseAtlas he
  obtain ⟨V⟩ := nonempty_denseCurve Y P.Test
  obtain ⟨H, hH, hHg, hH0⟩ := exists_orbitFunction he hu R fun r hr => (hR r hr).1
  have hHC {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : H x = 0 ↔ x ∈ C :=
    (hH0 x hx).2.trans ⟨by rintro ⟨r, hr, g, hg, rfl⟩; exact (hR r hr).2 g hg,
      fun h => (hC x h).2⟩
  obtain ⟨Q, p, hp, hQ, hQ0⟩ := hH.exists_flat_tameFamily he hu (P.isCosineFamily_wave he hu V) hHg
    (fun p g hg x hx => P.wave_gaugeField he hu V hg p hx) (fun x hx => (hH0 x hx).1)
    (K := Icc 0 1 ×ˢ Icc (-π) π) (isCompact_Icc.prod isCompact_Icc)
    ⟨(0, 0), by simp, by simp [Real.pi_nonneg]⟩
  refine ⟨Q, fun x hx ε => ?_, fun x hx y hy z w hz hw hzx hzy hzC hinj himm hwi horth t => ?_⟩
  · have h := hQ0 ε x (hC x hx).1 ((hHC (hC x hx).1).2 hx)
    exact ⟨h 0 (by simp) ![] (by simp), fun h' hh => h 1 (by simp) ![h'] (by simpa)⟩
  · obtain ⟨B, hB⟩ := hH.exists_abs_le
    have hzs := fun t => isSmoothField_slice hz t
    have hc : Continuous fun t => H (z t) :=
      (hH.contDiff he (s := fun _ => 0) contDiff_const hz).continuous
    have h1 {x : MonopoleFloer.Field Y} (hx : x ∈ C) (g) (hg : g ∈ gaugeGroup Y) :
        z t ≠ gaugeField he u g x := fun h => by
      obtain ⟨r, hr, g', hg', rfl⟩ := (hC x hx).2
      rw [gaugeField_gaugeField hu.2 hg hg'] at h
      exact (hzC t).2 (h ▸ (hR r hr).2 _ (mul_mem_gaugeGroup hg' hg))
    exact P.exists_eq_timeDeriv_add_of_fieldInner he hu hH V hp hQ hz hw (hC x hx).1 (hC y hy).1 hzx
      hzy (hwi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun t => hB 0 _ (hzs t)))
      (fun j => horth _) hinj himm (hzC t).1 (fun h => (hzC t).2 ((hHC (hzs t)).1 h))
      fun g hg => ⟨h1 hx g hg, h1 hy g hg⟩

end FurtherProofs.MonopoleKnot
