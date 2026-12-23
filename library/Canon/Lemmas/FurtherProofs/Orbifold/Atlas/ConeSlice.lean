/-
Slices of surfaces at times when they stand still.
-/
import Canon.Lemmas.Manifold.EquationCollar
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeComap

/-!
# Slices of surfaces

A submanifold of codimension two in the product of the line with a manifold has local equations.  If
near some time these do not depend on the time, then the points of this time are a submanifold with
local equations.

## Main definition

* `FurtherProofs.Orbifold.ConeStructure.slice`

## Main result

* `FurtherProofs.Orbifold.ConeStructure.mem_stillSet_slice`
-/

open scoped ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.Orbifold.ConeStructure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  {D : ConeStructure (𝓘(ℝ, ℝ).prod J) (ℝ × M)} {t : ℝ}

private theorem contMDiff_mk (t : ℝ) : ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞ fun y : M => (t, y) :=
  contMDiff_const.prodMk contMDiff_id

/-- **The slice** at a time near which the equations do not depend on the time. -/
def slice (D : ConeStructure (𝓘(ℝ, ℝ).prod J) (ℝ × M)) (t : ℝ)
    (h : ∀ y k, (t, y) ∈ D.source k → ∃ e : M → ℂ,
      IsConformalAt (𝓘(ℝ, ℝ).prod J) (D.equation k) (e ∘ Prod.snd) (t, y)) : ConeStructure J M where
  zeros := {y | (t, y) ∈ D.zeros}
  Index := D.Index
  source k := {y | (t, y) ∈ D.source k}
  equation k y := D.equation k (t, y)
  isEquationSystem :=
    { isOpen := fun k => (D.isEquationSystem.isOpen k).preimage (Continuous.prodMk_right t)
      contMDiffOn := fun k => (D.isEquationSystem.contMDiffOn k).comp (contMDiff_mk t).contMDiffOn
        fun _ hy => hy
      eq_zero_iff := fun hy => D.isEquationSystem.eq_zero_iff hy
      surjective := fun {k y} hy hy' => by
        obtain ⟨e, he⟩ := h y k hy
        have h1 := D.eventually_contMDiffAt hy
        have h2 := (he.symm.eventually_contMDiffAt h1).self_of_nhds
        have h3 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ e y := h2.comp y (contMDiff_mk t).contMDiffAt
        have h4 := he.symm.surjective_mfderiv h1.self_of_nhds
          ((D.isEquationSystem.eq_zero_iff hy).2 hy') (D.isEquationSystem.surjective hy hy')
        rw [mfderiv_comp (t, y) (h3.mdifferentiableAt (by simp)) mdifferentiableAt_snd] at h4
        exact IsConformalAt.surjective_mfderiv (g := e) (he.comp (contMDiff_mk t)) h3
          (he.eq_zero_iff.1 ((D.isEquationSystem.eq_zero_iff hy).2 hy')) fun z =>
            (h4 z).elim fun _ hv => ⟨_, hv⟩
      isConformalAt := fun hy hy' => (D.isEquationSystem.isConformalAt hy hy').comp
        (contMDiff_mk t) }
  exists_mem_source y := D.exists_mem_source (t, y)

/-- The surface stands still where it has the same equation as the slice. -/
theorem mem_stillSet_slice {h : ∀ y k, (t, y) ∈ D.source k → ∃ e : M → ℂ,
    IsConformalAt (𝓘(ℝ, ℝ).prod J) (D.equation k) (e ∘ Prod.snd) (t, y)} {s : ℝ} {y : M} {e : M → ℂ}
    {k l : D.Index} (hk : (t, y) ∈ D.source k) (hl : (s, y) ∈ D.source l)
    (he : IsConformalAt (𝓘(ℝ, ℝ).prod J) (D.equation k) (e ∘ Prod.snd) (t, y))
    (he' : IsConformalAt (𝓘(ℝ, ℝ).prod J) (D.equation l) (e ∘ Prod.snd) (s, y)) :
    (s, y) ∈ (D.slice t h).stillSet D :=
  have h1 : IsConformalAt J ((D.slice t h).equation k) e y :=
    IsConformalAt.comp (f := D.equation k) (g := e ∘ Prod.snd) (x := y) (contMDiff_mk t) he
  ⟨k, l, hk, hl, he'.trans (h1.comp (x := (s, y)) contMDiff_snd).symm⟩

end FurtherProofs.Orbifold.ConeStructure
