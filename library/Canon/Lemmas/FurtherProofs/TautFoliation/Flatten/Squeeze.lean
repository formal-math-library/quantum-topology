/-
One-forms flattened along a surface by squeezing.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.ChangeInChart
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Horizontal
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.SideIntegral

/-!
# Squeezing a one-form

In a chart let the differential of a one-form vanish in the vertical direction.  The form is changed
such that its differential vanishes near the plane on which the second coordinate is zero, and is
multiplied by a non-negative function elsewhere.  The change is small.

## Main definitions

* `FurtherProofs.TautFoliation.reading φ σ`: a form read in the coordinates given by a map from
  space.
* `FurtherProofs.TautFoliation.density φ σ`: the density of a two-form.

## Main results

* `FurtherProofs.TautFoliation.exists_squeeze`
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] {k : ℕ}

/-- A form read in the coordinates given by a map from space. -/
def reading (φ : Space → M) (σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) :
    Space → Space [⋀^Fin k]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) (𝓡 3) φ σ

theorem reading_apply (φ : Space → M) (σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ)
    (y : Space) (m : Fin k → Space) :
    reading φ σ y m = σ (φ y) fun i => mfderiv (𝓡 3) (𝓡 3) φ y (m i) :=
  rfl

/-- The density of a two-form in the coordinates given by a map from space. -/
def density (φ : Space → M) (σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (y : Space) : ℝ :=
  reading φ σ y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- The two-form vanishes in the vertical direction near `y`. -/
def IsVerticalAt (φ : Space → M) (σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (y : Space) :
    Prop :=
  ∀ᶠ z in 𝓝 y, ∀ v : Space, reading φ σ z ![EuclideanSpace.single 2 1, v] = 0

variable [IsManifold (𝓡 3) ∞ M] {φ : Space → M} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
include hφ

/-- A smooth form has a smooth reading. -/
theorem contDiff_reading {σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    (hσ : Manifold.IsSmoothForm (𝓡 3) σ) : ContDiff ℝ ∞ (reading φ σ) :=
  (Manifold.isSmoothForm_self_iff _).1 (hσ.pullback hφ)

/-- The reading of the differential is the differential of the reading. -/
theorem extDeriv_reading {σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    (hσ : Manifold.IsSmoothForm (𝓡 3) σ) :
    extDeriv (reading φ σ) = reading φ (Manifold.extDeriv (𝓡 3) σ) :=
  (Manifold.extDeriv_self (reading φ σ)).symm.trans (Manifold.extDeriv_pullback hσ hφ)

variable {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hl : Manifold.IsSmoothForm (𝓡 3) l)
include hl

/-- The density is smooth. -/
theorem contDiff_density : ContDiff ℝ ∞ (density φ (Manifold.extDeriv (𝓡 3) l)) :=
  (ContinuousAlternatingMap.apply ℝ Space ℝ ![EuclideanSpace.single 0 1,
    EuclideanSpace.single 1 1]).contDiff.comp (contDiff_reading hφ hl.extDeriv)

/-- The density of a closed two-form that vanishes in the vertical direction does not depend on the
height. -/
theorem IsVerticalAt.fderiv_density {y : Space}
    (h : IsVerticalAt φ (Manifold.extDeriv (𝓡 3) l) y) :
    fderiv ℝ (density φ (Manifold.extDeriv (𝓡 3) l)) y (EuclideanSpace.single 2 1) = 0 := by
  refine fderiv_density_eq_zero (contDiff_reading hφ hl.extDeriv) ?_ h
  rw [← extDeriv_reading hφ hl, extDeriv_extDeriv (contDiff_reading hφ hl) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)]
  rfl

/-- **Squeezing a one-form.**  A small change of a one-form `l` in a chart, given by a cut-off
function `c`, which multiplies its density where `c` does not depend on the height. -/
theorem exists_squeeze [T2Space M] {Φ : OpenPartialHomeomorph Space M} (hΦ : ⇑Φ = φ)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) {c : Space → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcc : HasCompactSupport c) (hcΦ : tsupport c ⊆ Φ.source) :
    ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) l' ∧
      (∀ p ∉ φ '' tsupport c, l' p = l p ∧
        Manifold.extDeriv (𝓡 3) l' p = Manifold.extDeriv (𝓡 3) l p) ∧
      ∀ y ∈ Φ.source, (∀ v : Space, reading φ l' y ![v] = reading φ l y ![v] +
          c y * sideIntegral (density φ (Manifold.extDeriv (𝓡 3) l)) y * v 0) ∧
        (fderiv ℝ c y (EuclideanSpace.single 2 1) *
            sideIntegral (density φ (Manifold.extDeriv (𝓡 3) l)) y = 0 →
          (∀ r ∈ uIcc 0 (y 1), IsVerticalAt φ (Manifold.extDeriv (𝓡 3) l) !₂[y 0, r, y 2]) →
          ∀ v w : Space, reading φ (Manifold.extDeriv (𝓡 3) l') y ![v, w] =
            (density φ (Manifold.extDeriv (𝓡 3) l) y * (1 - c y) -
              fderiv ℝ c y (EuclideanSpace.single 1 1) *
                sideIntegral (density φ (Manifold.extDeriv (𝓡 3) l)) y) *
                  (v 0 * w 1 - v 1 * w 0)) := by
  subst hΦ
  set ρ := density Φ (Manifold.extDeriv (𝓡 3) l)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_density hφ hl
  set G : Space → ℝ := fun y => c y * sideIntegral ρ y
  have hG : ContDiff ℝ ∞ G := hc.mul (contDiff_sideIntegral hρ)
  set γ : Space → Space [⋀^Fin 1]→L[ℝ] ℝ := fun y =>
    G y • ContinuousAlternatingMap.ofSubsingleton ℝ Space ℝ (0 : Fin 1) (EuclideanSpace.proj 0)
  have hγ : ContDiff ℝ ∞ γ := hG.smul contDiff_const
  have hγv : ∀ y (v : Space), γ y ![v] = G y * v 0 := fun y v => by simp [γ]
  obtain ⟨l', hl', h1, h2⟩ := exists_add_in_chart hφ.contMDiffOn hΦ' hl
    ((Manifold.isSmoothForm_self_iff γ).2 hγ) hcc hcΦ fun y hy => by
      simp only [γ, G, image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_smul]
      rfl
  refine ⟨l', hl', h1, fun y hy => ⟨fun v => ?_, fun hcy hseg v w => ?_⟩⟩
  · rw [← hγv]
    exact congrArg (fun a : Space [⋀^Fin 1]→L[ℝ] ℝ => a ![v]) (h2 y hy).1
  -- the derivative of the change
  have h3 : (!₂[y 0, y 1, y 2] : Space) = y := by
    ext l
    fin_cases l <;> rfl
  have h4 : ∀ v : Space, fderiv ℝ G y v = v 0 * fderiv ℝ G y (EuclideanSpace.single 0 1) +
      v 1 * (fderiv ℝ c y (EuclideanSpace.single 1 1) * sideIntegral ρ y + c y * ρ y) := fun v => by
    have h5 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
        v 2 • EuclideanSpace.single 2 1 := by
      ext l
      fin_cases l <;> simp
    have h6 : ∀ v : Space, fderiv ℝ G y v = c y * fderiv ℝ (sideIntegral ρ) y v +
        sideIntegral ρ y * fderiv ℝ c y v := fun v => by
      rw [fderiv_fun_mul (hc.differentiable (by simp) y)
        ((contDiff_sideIntegral hρ).differentiable (by simp) y)]
      rfl
    conv_lhs => rw [h5]
    rw [map_add, map_add, map_smul, map_smul, map_smul, h6 (EuclideanSpace.single 1 1),
      h6 (EuclideanSpace.single 2 1), mul_comm (sideIntegral ρ y) (fderiv ℝ c y _),
      mul_comm (sideIntegral ρ y) (fderiv ℝ c y _), hcy, fderiv_sideIntegral_one hρ,
      fderiv_sideIntegral_two hρ fun r hr => (hseg r hr).fderiv_density hφ hl]
    simp only [smul_eq_mul]
    ring
  have h5 := congrArg (fun a : Space [⋀^Fin 2]→L[ℝ] ℝ => a ![v, w]) (h2 y hy).2
  refine h5.trans ?_
  have h6 := Manifold.extDeriv_oneForm_apply (hγ.differentiable (by simp) y) v w
  have h7 := apply_eq_mul_of_vertical (h3 ▸ hseg (y 1) right_mem_uIcc).self_of_nhds v w
  have h8 : ∀ v w : Space, fderiv ℝ (fun y => γ y ![w]) y v = fderiv ℝ G y v * w 0 := fun v w => by
    simp only [hγv]
    rw [fderiv_mul_const (hG.differentiable (by simp) y)]
    simp [mul_comm]
  rw [h8, h8, h4 v, h4 w] at h6
  refine (congrArg₂ (· + ·) h7 h6).trans ?_
  simp only [ρ, density]
  ring

end FurtherProofs.TautFoliation

end
