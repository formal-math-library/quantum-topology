/-
Tangent vectors of surfaces in `ℝ × S³`, and almost complex submanifolds.
-/
import Canon.Lemmas.Analysis.LevelCurve
import Canon.Lemmas.InstantonFloer.SurfaceEquation

/-!
# Tangent vectors of surfaces in `ℝ × S³`

The tangent vectors of a surface in `ℝ × S³` are the velocities of its curves.  They are the vectors
killed by the differential of an equation.  So a surface is an almost complex submanifold for a
field `J` of endomorphisms exactly when `J` carries its tangent vectors to tangent vectors.

## Main definition

* `SingularInstanton.tangentVectors`: the velocities of the curves in a set.

## Main results

* `SingularInstanton.IsSurfaceFunctionOn.mem_tangentVectors_iff`: tangent vectors and equations.
* `SingularInstanton.isAlmostComplex_iff`: **almost complex submanifolds.**
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Set Filter

noncomputable section

namespace SingularInstanton

variable {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {p : ℝ × ℍ[ℝ]} {c : Fin 4 → ℝ} {J : Gram4}

/-- The tangent vectors of the set `S` at the point `p`, given by their components in the frame of
`ℝ × S³`: the velocities of the curves in `S` through `p`. -/
def tangentVectors (S : Set (ℝ × ℍ[ℝ])) (p : ℝ × ℍ[ℝ]) : Set (Fin 4 → ℝ) :=
  {c | ∃ γ : ℝ → ℝ × ℍ[ℝ], γ 0 = p ∧ HasDerivAt γ (ofComponents p c) 0 ∧ ∀ᶠ s in 𝓝 0, γ s ∈ S}

/-- The sphere is tangent to the frame. -/
private theorem inner_ofComponents (p : ℝ × ℍ[ℝ]) (c : Fin 4 → ℝ) :
    ⟪p.2, (ofComponents p c).2⟫ = 0 := by
  have h (k : Fin 3) : ⟪p.2, p.2 * imUnit k⟫ = 0 := by
    rw [inner_eq_components, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    fin_cases k <;> simp [imUnit] <;> ring
  simp [ofComponents, inner_sum, inner_smul_right, h]

/-- Curves whose velocity is tangent to `ℝ × S³` may be moved into it. -/
theorem hasDerivAt_toCylinder {γ : ℝ → ℝ × ℍ[ℝ]} (hγ : HasDerivAt γ (ofComponents p c) 0)
    (h0 : γ 0 = p) (hp : ‖p.2‖ = 1) :
    HasDerivAt (fun s => toCylinder (γ s)) (ofComponents p c) 0 := by
  have h1 : HasDerivAt (fun s => (γ s).2) (ofComponents p c).2 0 := hγ.snd
  have h2 := h1.norm_sq
  rw [h0, inner_ofComponents, mul_zero] at h2
  have h3 : HasDerivAt (fun s => ‖(γ s).2‖⁻¹) 0 0 := by
    simpa using (h2.sqrt (by simp [h0, hp])).fun_inv (by simp [h0, hp])
  refine hγ.fst.prodMk ((h3.smul h1).congr_deriv ?_)
  simp [h0, hp]

/-- **The tangent vectors of a surface** are the vectors killed by the differential of an
equation. -/
theorem IsSurfaceFunctionOn.mem_tangentVectors_iff (hζ : IsSurfaceFunctionOn S U ζ)
    (hS : IsSurface S) (hp : p ∈ S) (hU : p ∈ U) :
    c ∈ tangentVectors S p ↔ surfaceDeriv ζ p c = 0 := by
  have hp1 := hS.1 p hp
  have hp0 : toCylinder p = p := toCylinder_of_norm_eq_one hp1
  have hp2 : p.2 ≠ 0 := fun h0 => by simp [h0] at hp1
  have ho := (isOpen_overCylinder hζ.1).mem_nhds (⟨hp2, by rwa [hp0]⟩ : p ∈ overCylinder U)
  have hg := hζ.2.1.contDiffAt ho
  have hg1 := hg.differentiableAt (by simp)
  have hz {q : ℝ × ℍ[ℝ]} (hq : q ∈ overCylinder U) :
      ζ q.1 (‖q.2‖⁻¹ • q.2) = 0 ↔ toCylinder q ∈ S :=
    hζ.2.2.1 _ _ (norm_toCylinder hq.1) hq.2
  have hzp := (hz (mem_of_mem_nhds ho)).2 (by rwa [hp0])
  rw [surfaceDeriv_eq_fderiv hp1 hg1]
  constructor
  · rintro ⟨γ, h0, hγ, hγS⟩
    have h1 := hg1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hγS, hγ.continuousAt.tendsto.eventually (h0.symm ▸ ho)] with s hs hs'
    exact (hz hs').2 (by rwa [toCylinder_of_norm_eq_one (hS.1 _ hs)])
  · intro h
    obtain ⟨γ, h0, hγ, h1⟩ := hg.exists_curve_of_fderiv_eq_zero (by simp) (fun z => by
      obtain ⟨d, hd⟩ := hζ.2.2.2 p ⟨hp, hU⟩ z
      exact ⟨_, (surfaceDeriv_eq_fderiv hp1 hg1 d).symm.trans hd⟩) h
    refine ⟨fun s => toCylinder (γ s), by simp only [h0, hp0], hasDerivAt_toCylinder hγ h0 hp1, ?_⟩
    filter_upwards [h1, hγ.continuousAt.tendsto.eventually (h0.symm ▸ ho)] with s hs hs'
    exact (hz hs').1 (hs.trans hzp)

/-- **Almost complex submanifolds**: a surface is one for an almost complex structure `J` exactly
when `J` carries its tangent vectors to tangent vectors. -/
theorem isAlmostComplex_iff : IsAlmostComplex S J ↔ IsSurface S ∧
    (∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν) {p | p.2 ≠ 0}) ∧
      (∀ t x, ‖x‖ = 1 → J t x * J t x = -1 ∧ IsPositive (J t x)) ∧
        ∀ p ∈ S, MapsTo (J p.1 p.2).mulVec (tangentVectors S p) (tangentVectors S p) := by
  constructor
  · refine fun h => ⟨h.isSurface, h.contDiffOn,
      fun t x hx => ⟨h.mul_self t x hx, h.isPositive t x hx⟩, fun p hp c hc => ?_⟩
    obtain ⟨U, ζ, hU, hζ⟩ := h.isSurface.2 p.1 p.2 (h.isSurface.1 p hp)
    rw [hζ.mem_tangentVectors_iff h.isSurface hp hU] at hc ⊢
    exact h.tangent U ζ hζ p ⟨hp, hU⟩ c hc
  · rintro ⟨hS, hJ, h1, h⟩
    refine ⟨hS, hJ, fun t x hx => (h1 t x hx).1, fun t x hx => (h1 t x hx).2,
      fun U ζ hζ p hp c hc => ?_⟩
    rw [← hζ.mem_tangentVectors_iff hS hp.1 hp.2] at hc ⊢
    exact h p hp.1 hc

end SingularInstanton
