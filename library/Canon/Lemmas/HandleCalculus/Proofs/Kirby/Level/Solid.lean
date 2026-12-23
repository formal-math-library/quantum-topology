/-
The new solid tori of a surgery as tubes of period two pi.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.CoreBand
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DipoleExchange
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The new solid tori as tubes

Off its core a new solid torus of a surgery is seen in space as the tube of the surgery link with
the two angles exchanged, so the solid tori are disjoint tubes off the cores of space less the link.

## Main definitions

* `HandleCalculus.solidTube`: the new solid tori, shrunk and of period `2π`.

## Main results

* `HandleCalculus.gluing_polar`, `HandleCalculus.solid_injective`,
  `HandleCalculus.isTubes_solidTube`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree unitPoint)

namespace HandleCalculus

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

/-- Every number is its norm times a point of the circle. -/
theorem exists_eq_norm_mul_unitPoint (w : ℂ) : ∃ u, w = ‖w‖ * unitPoint u := by
  refine ⟨Complex.arg w / (2 * π), ?_⟩
  rw [Canon.unitPoint_eq_exp, mul_div_cancel₀ _ two_pi_pos.ne', Complex.norm_mul_exp_arg_mul_I]

/-- The parameter of a point of the circle is determined up to the period. -/
theorem exists_int_of_unitPoint_eq {s t : ℝ} (h : unitPoint s = unitPoint t) :
    ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t))
  refine ⟨-k, ?_⟩
  have := mul_left_cancel₀ two_pi_pos.ne' (show 2 * π * s = 2 * π * (t + k) by linarith)
  push_cast
  linarith

/-- A point of a tube off its core is off the link. -/
theorem tube_notMem_image (h : F.toLink.IsOpenTubeFamily τ) (i : Fin F.numComponents) (u : ℝ)
    {z : ℂ} (hz : z ≠ 0) : τ i (u, z) ∉ F.toLink.image := fun hm => by
  obtain ⟨l, t, hl⟩ := mem_iUnion.1 hm
  rw [← h.core] at hl
  exact hz (h.eq_imp l i (t, 0) (u, z) hl).2.1.symm

variable (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
include g

/-- Off its core a solid torus is the tube with the angles exchanged. -/
theorem gluing_polar (i : Fin F.numComponents) (t u : ℝ) {R : ℝ} (hR : 0 < R) :
    τ i (u, R * unitPoint t) ∉ F.toLink.image ∧
      ψ (toSphereThree (τ i (u, R * unitPoint t))) = σ i (t, R * unitPoint u) :=
  ⟨tube_notMem_image g.tubes i u (mul_ne_zero (by exact_mod_cast hR.ne')
    fun e => by simpa [e] using Canon.norm_unitPoint t), (g.gluing i t u R hR).symm⟩

/-- A solid torus off its core lies over space less the link. -/
theorem solid_mem_exteriorImage (i : Fin F.numComponents) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    σ i (t, w) ∈ exteriorImage F ψ := by
  obtain ⟨u, hu⟩ := exists_eq_norm_mul_unitPoint w
  obtain ⟨h1, h2⟩ := gluing_polar g i t u (norm_pos_iff.2 hw)
  exact ⟨_, h1, h2.trans (by rw [← hu])⟩

/-- The cores of the solid tori lie outside. -/
theorem core_notMem_exteriorImage (i : Fin F.numComponents) (t : ℝ) :
    σ i (t, 0) ∉ exteriorImage F ψ := fun ⟨x, hx, e⟩ =>
  g.core_notMem i t
    ⟨toSphereThree x, fun hm => hx (Canon.toSphereThree_injective.mem_set_image.1 hm), e⟩

/-- Only the period separates points of the solid tori with one image. -/
theorem solid_injective {i j : Fin F.numComponents} {s t : ℝ} {w z : ℂ}
    (h : σ i (s, w) = σ j (t, z)) : i = j ∧ w = z ∧ ∃ k : ℤ, t = s + k := by
  by_cases hw : w = 0
  · subst hw
    by_cases hz : z = 0
    · subst hz
      obtain ⟨rfl, hk⟩ := g.core_eq_imp i j s t h
      exact ⟨rfl, rfl, hk⟩
    · exact absurd (h ▸ solid_mem_exteriorImage g j t hz) (core_notMem_exteriorImage g i s)
  · by_cases hz : z = 0
    · subst hz
      exact absurd (h.symm ▸ solid_mem_exteriorImage g i s hw) (core_notMem_exteriorImage g j t)
    · obtain ⟨u, hu⟩ := exists_eq_norm_mul_unitPoint w
      obtain ⟨v, hv⟩ := exists_eq_norm_mul_unitPoint z
      obtain ⟨h1, h2⟩ := gluing_polar g i s u (norm_pos_iff.2 hw)
      obtain ⟨h3, h4⟩ := gluing_polar g j t v (norm_pos_iff.2 hz)
      rw [← hu] at h2
      rw [← hv] at h4
      obtain ⟨rfl, he, k, hk⟩ := g.tubes.eq_imp _ _ _ _
        (injOn_gluing g h1 h3 (h2.trans (h.trans h4.symm)))
      have hn : ‖w‖ = ‖z‖ := by
        simpa [Canon.norm_unitPoint, abs_of_nonneg] using congrArg norm he
      refine ⟨rfl, ?_, exists_int_of_unitPoint_eq (mul_left_cancel₀ ?_ (hn ▸ he))⟩
      · rw [hu, hv, hn, show v = u + k from hk, Canon.Dipole.unitPoint_add_int]
      · exact_mod_cast norm_ne_zero_iff.2 hz

omit g

/-- The new solid tori of period `2π`, shrunk to the radius `r`. -/
def solidTube (r : ℝ) (σ : Fin F.numComponents → ℝ × ℂ → Y.carrier) :
    Fin F.numComponents → ℝ × ℂ → Y.carrier :=
  shrink r fun a p => σ a (p.1 / (2 * π), p.2)

/-- A shrunk solid torus in terms of the solid torus. -/
theorem solidTube_apply (r : ℝ) (a : Fin F.numComponents) (s : ℝ) (w : ℂ) :
    solidTube r σ a (s, w) = σ a (s / (2 * π), squeezeMix 0 r w) :=
  rfl

include g

/-- The shrunk solid tori are tubes. -/
theorem isTubes_solidTube {r : ℝ} (hr : 0 < r) : IsTubes (solidTube r σ) := by
  set σ' : Fin F.numComponents → ℝ × ℂ → Y.carrier := fun a p => σ a (p.1 / (2 * π), p.2)
  set L : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π)⁻¹ (by positivity))).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ))
  have hσ' : ∀ a, σ' a = σ a ∘ L := fun a => funext fun p => by
    show σ a (p.1 / (2 * π), p.2) = σ a ((2 * π)⁻¹ • p.1, p.2)
    rw [smul_eq_mul, inv_mul_eq_div]
  have hloc : ∀ a p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ' a) p := fun a p => by
    rw [hσ', ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (L.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := Y.carrier)
      (g.solid_localDiffeomorph a (L p))
  refine isTubes_squeezeMix (S := univ) (fun a p => (hloc a p).contMDiffAt)
    (fun a t w => ?_) (fun a s w _ => ?_) (fun i j s t w _ w' _ e => ?_) le_rfl hr.le
    (by linarith) fun _ => mem_univ _
  · show σ a ((t + 2 * π) / (2 * π), w) = σ a (t / (2 * π), w)
    rw [add_div, div_self two_pi_pos.ne', g.solid_periodic]
  · exact ((hloc a (s, w)).mfderivToContinuousLinearEquiv (by simp)).bijective
  · obtain ⟨rfl, rfl, k, hk⟩ := solid_injective g e
    refine ⟨rfl, rfl, -k, ?_⟩
    field_simp at hk
    push_cast
    linarith

end HandleCalculus

end
