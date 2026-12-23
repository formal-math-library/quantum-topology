/-
Diffeomorphisms that exchange the two caps come from the surface before surgery.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CapLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.RoundDuals

/-!
# Lifts of half turns

A diffeomorphism of the capped surface that exchanges the two caps, with a reflection in the second
axis, comes from a diffeomorphism of the surface before surgery. It turns the circle of the cut by
half a turn.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_induces_of_reflect`.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- The coordinates of a point of the plane with a given angle and radius. -/
theorem turnPolar_eq_cos_sin (x s : ℝ) :
    turnPolar (x, s) = !₂[s * Real.cos (2 * Real.pi * x), s * Real.sin (2 * Real.pi * x)] := by
  ext i
  fin_cases i <;> simp [turnPolar, Complex.exp_re, Complex.exp_im]

/-- The points on a ray tend to the origin. -/
theorem tendsto_turnPolar (x : ℝ) : Tendsto (fun s => turnPolar (x, s)) (𝓝 0) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 (by
    simpa only [norm_turnPolar] using continuous_abs.tendsto' (0 : ℝ) 0 abs_zero)

/-- Half a turn of the circle of a cut keeps its points. -/
theorem Cut.range_band_add_half (K : Cut F) :
    (range fun t => K.cap.band (t + 1 / 2, 0)) = K.curve.range := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨t + 1 / 2, (K.cap.band_core _).symm⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨t - 1 / 2, (congrArg K.cap.band ?_).trans (K.cap.band_core t)⟩
    ext <;> simp

/-- The cut with the circle turned by half a turn, and the same capped surface. -/
def Cut.halfTurned (K : Cut F) : Cut F :=
  have hb : IsAnnularBand (𝓡 2) fun q : ℝ × ℝ => K.cap.band (q.1 + 1 / 2, q.2) :=
    Band.isAnnularBand_comp_prod K.cap.isAnnularBand_band (u := (· + 1 / 2)) (σ := id)
      (contDiff_id.add contDiff_const) (fun x => by ring) (fun x => by simp) contDiff_id
      fun x => by simp
  have hr : (hb.parallel 0).range = K.curve.range := K.range_band_add_half
  have hd : ∀ {d : EuclideanSpace ℝ (Fin 2) → K.cap.surface.carrier},
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d → IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun v => d (-v) :=
    fun hd v =>
      ((LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp
        (hg := hd _)
  { curve := hb.parallel 0
    notMem := hr ▸ K.notMem
    isConnected := hr ▸ K.isConnected
    cap := {
      surface := K.cap.surface
      band := fun q => K.cap.band (q.1 + 1 / 2, q.2)
      isAnnularBand_band := hb
      band_core := fun _ => rfl
      toFun := K.cap.toFun
      invFun := K.cap.invFun
      disc₁ := fun v => K.cap.disc₁ (-v)
      disc₂ := fun v => K.cap.disc₂ (-v)
      isLocalDiffeomorph_disc₁ := hd K.cap.isLocalDiffeomorph_disc₁
      isLocalDiffeomorph_disc₂ := hd K.cap.isLocalDiffeomorph_disc₂
      injective_disc₁ := K.cap.injective_disc₁.comp neg_injective
      injective_disc₂ := K.cap.injective_disc₂.comp neg_injective
      disjoint_discs := K.cap.disjoint_discs.mono (range_comp_subset_range _ _)
        (range_comp_subset_range _ _)
      contMDiffOn_toFun := hr ▸ K.cap.contMDiffOn_toFun
      contMDiffOn_invFun := by simpa using K.cap.contMDiffOn_invFun
      mapsTo_toFun := by rw [hr]; simpa using K.cap.mapsTo_toFun
      mapsTo_invFun := by rw [hr]; simpa using K.cap.mapsTo_invFun
      leftInvOn := hr ▸ K.cap.leftInvOn
      rightInvOn := by simpa using K.cap.rightInvOn
      preservesOrientationAt := hr ▸ K.cap.preservesOrientationAt
      toFun_band_pos := fun q hq => by
        rw [← turnPolar_add_half]
        exact K.cap.toFun_band_pos (q.1 + 1 / 2, q.2) hq
      toFun_band_neg := fun q hq => by
        rw [← turnPolar_add_half]
        exact K.cap.toFun_band_neg (q.1 + 1 / 2, q.2) hq } }

/-- **Half turns lift.** A diffeomorphism of the capped surface that exchanges the two caps near
their centres, with a reflection in the second axis, comes from the surface before surgery. -/
theorem Cut.exists_induces_of_reflect {K : Cut F} (h : Diffeo K.base K.base)
    (hh : ∀ b, ∀ᶠ v in 𝓝 0, h (K.disc b v) = K.disc (!b) !₂[-v 0, v 1]) :
    ∃ g : Diffeo F F, K.Induces K g h := by
  obtain ⟨g, hg, -⟩ := exists_induces_of_discs (K := K) (K' := K.halfTurned) h (σ := -1) (τ := -1)
    (A := fun v => !₂[v 0, -v 1]) (.inr rfl) (.inr rfl) (fun t r => by
      rw [turnPolar_eq_cos_sin, turnPolar_eq_cos_sin]
      simp) fun b => by
      filter_upwards [hh b] with v hv
      rw [if_neg (by norm_num)]
      have : ∀ b v, K.halfTurned.disc b v = K.disc b (-v) := fun b v => by cases b <;> rfl
      refine hv.trans ((congrArg (K.disc !b) ?_).trans (this _ _).symm)
      ext i
      fin_cases i <;> simp
  exact ⟨g, hg.image_curve.trans K.range_band_add_half, hg.apply_toFun⟩

end FurtherProofs.FloerNaturality

end
