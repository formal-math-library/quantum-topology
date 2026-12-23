/-
Irreducibility off curves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Irreducible connections off a small set

A section which is parallel off a closed set of codimension two extends, so connections irreducible
over an open set are irreducible over its complement.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsIrreducibleOver.diff`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Irreducible connections** over an open set are irreducible off a closed set of codimension
two. -/
theorem QuaternionBundle.IsIrreducibleOver.diff {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R Z : Set X} (h : F.IsIrreducibleOver R a)
    (hR : IsOpen R) (ha : F.IsConnection a)
    (hZ : IsSlight (𝓡 3) (proj ⁻¹' Z : Set (Cover (𝓡 3) X))) : F.IsIrreducibleOver (R \ Z) a := by
  intro f hf x hx
  have hD : IsSlight (𝓡 3) (proj ⁻¹' Zᶜ : Set (Cover (𝓡 3) X))ᶜ := by
    rwa [preimage_compl, compl_compl]
  obtain ⟨g, hg, hgf⟩ := MetricBundle.exists_isSmoothAt_of_isSlight (f := f) (b := 0)
    (F := (F.recentre ha.1).toMetricBundle) hD hR
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x)
    fun y hy => ⟨(hf y hy).1, (congrFun (gradient_recentre ha.1 f) y).trans (hf y hy).2.2⟩
  have h1 (y : X) (hy : y ∈ R) : F.IsSmoothAt (fun y => (g y).im) y ∧ (g y).im.re = 0 ∧
      F.covForm a (fun y => (g y).im) y = 0 := by
    refine ⟨F.isParallel_im.isSmoothAt (hg y hy).1, rfl, ?_⟩
    rw [← gradient_recentre ha.1]
    refine PiLp.ext fun i => ((F.recentre ha.1).isParallel_im.deriv (hg y hy).1.isDiffAt i).trans ?_
    have h3 : (F.recentre ha.1).deriv i g y = 0 :=
      congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (hg y hy).2
    rw [h3, map_zero]
    rfl
  have h2 : (g x).im = 0 := h _ h1 x hx.1
  rw [← hgf hx, ← Quaternion.re_add_im (g x), h2, hgf hx, (hf x hx).2.1, Quaternion.coe_zero,
    add_zero]

end FurtherProofs.Orbifold
