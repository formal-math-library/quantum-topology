/-
A framed tangle with disks has one value.
-/
import Canon.Lemmas.Kirby.DiskValue.AnyMotion

/-!
# The value of a framed tangle with disks is unique

The value of a framed tangle with disks is read off in a position where the tangle is a ribbon
diagram and passes vertically through the disks.  It does not depend on this position.

## Main results

* `Kirby.DiskValue.arrow_mk_presentedVal_eq`: two positions give the same value.
* `Kirby.DiskValue.HasArrow.unique`: the value is unique.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff

universe w

noncomputable section

namespace Kirby.DiskValue

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B A' B' : Boundary E.Obj} {D R : Diagram A B}
  {D' R' : Diagram A' B'} {𝒟 : Set (Set (ℝ × ℝ × ℝ))} {Θ Θ' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The point of the box `[0, 1] × [-1, 1] × [0, 1]` for a point of the unit cube. -/
def ofCube (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.2.1, 1 - 2 * q.1, q.2.2)

theorem contDiff_ofCube : ContDiff ℝ ∞ ofCube := by
  unfold ofCube
  fun_prop

theorem ofCube_toCube (p : ℝ × ℝ × ℝ) : ofCube (toCube p) = p := by
  simp [ofCube, toCube, mul_div_cancel₀]

theorem toCube_ofCube (q : ℝ × ℝ × ℝ) : toCube (ofCube q) = q := by
  simp [ofCube, toCube]

/-- Two motions of the box differ by a motion of the cube. -/
theorem exists_motion_of_cube (hΘ : IsSupportedFamily (openBox 1 1) Θ)
    (hΘ' : IsSupportedFamily (openBox 1 1) Θ') : ∃ G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsSupportedFamily openCube G ∧ G 1 ∘ toCube ∘ Θ 1 = toCube ∘ Θ' 1 := by
  obtain ⟨Φ, hΦ, hΦΘ⟩ := hΘ.exists_inverse
  obtain ⟨a, b, ⟨Ψ, c, d⟩, S, hS, hSO, e⟩ := hΘ'.comp hΦ
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => (p.1, ofCube p.2) :=
    contDiff_fst.prodMk (contDiff_ofCube.comp contDiff_snd)
  refine ⟨fun t q => toCube (Θ' t (Φ t (ofCube q))), ⟨contDiff_toCube.comp (a.comp hs),
    fun q => (congrArg toCube (b _)).trans (toCube_ofCube q),
    ⟨fun t q => toCube (Ψ t (ofCube q)), contDiff_toCube.comp (c.comp hs), fun t q => ?_⟩,
    toCube '' S, hS.image contDiff_toCube.continuous, ?_, fun t q hq =>
      (congrArg toCube (e t _ fun h => hq ⟨_, h, toCube_ofCube q⟩)).trans (toCube_ofCube q)⟩,
    funext fun x => ?_⟩
  · simp only [ofCube_toCube, (d t _).1, (d t _).2, toCube_ofCube, and_self]
  · exact image_subset_iff.2 fun p hp => toCube_mem_openCube_iff.2 (hSO hp)
  · simp only [Function.comp_apply, ofCube_toCube, (hΦΘ 1 x).1]

/-- **The value does not depend on the position.**  Two motions of the box carry the same half
planes and disks to diagrams of strands with disks.  With rings in place of the disks both diagrams
have the same value. -/
theorem arrow_mk_presentedVal_eq (hΘ : IsSupportedFamily (openBox 1 1) Θ)
    (hΘ' : IsSupportedFamily (openBox 1 1) Θ') {P : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    (hf : framedPoints D.figure = pushPair (toCube ∘ Θ 1) '' P)
    (hR : IsRinged D R ((toCube ∘ Θ 1 '' ·) '' 𝒟))
    (hf' : framedPoints D'.figure = pushPair (toCube ∘ Θ' 1) '' P)
    (hR' : IsRinged D' R' ((toCube ∘ Θ' 1 '' ·) '' 𝒟)) (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) :
    Arrow.mk (R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB) =
      Arrow.mk (R'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA' hB') := by
  obtain ⟨G, hG, e⟩ := exists_motion_of_cube hΘ hΘ'
  obtain ⟨D₁, h0, hc, hD₁⟩ := exists_moved hR.1 hR.2.1 hG
  have hd : Differentiable ℝ (toCube ∘ Θ 1) :=
    (contDiff_toCube.comp (hΘ.contDiff 1)).differentiable (by simp)
  obtain ⟨R₁, hR₁, hv⟩ := hR'.exists_redirected h0 hc (by
    rw [hf', hD₁, framedPoints_map, hf, ← e, pushPair_comp hd
      ((hG.contDiff 1).differentiable (by simp)), image_comp]
    rfl) hA' hB' hA hB
  rw [← hv, hR.presentedVal_eq_of_motion hA hB (D' := D₁) (R' := R₁) ?_ hG hD₁]
  convert hR₁ using 1
  rw [image_image]
  refine image_congr fun Δ _ => ?_
  rw [← image_comp, e]

/-- **The value is unique** in every enlargement. -/
theorem HasArrow.unique {a c : ℕ} {T : FramedTangleB a c} {f g : Arrow E.Obj}
    (hf : HasArrow E T 𝒟 f) (hg : HasArrow E T 𝒟 g) : f = g := by
  obtain ⟨Θ, A, B, hA, hB, D, R, hΘ, h, hR, rfl⟩ := hf
  obtain ⟨Θ', A', B', hA', hB', D', R', hΘ', h', hR', rfl⟩ := hg
  exact arrow_mk_presentedVal_eq hΘ hΘ' h hR h' hR' hA hB hA' hB'

/-- Two morphisms of Kirby tangles that are values of the same framed tangle with disks are equal,
since different Kirby tangles are different linear combinations. -/
theorem HasVal.unique {a c k l : ℕ} {T : FramedTangleB a c} {v v' : KirbyTangleCat.mk k ⟶ .mk l}
    (h : HasVal (linear kirbyRings (ULift.{w} ℤ)) T 𝒟 v)
    (h' : HasVal (linear kirbyRings (ULift.{w} ℤ)) T 𝒟 v') : v = v' :=
  have e := Arrow.mk_injective _ _ (HasArrow.unique h h')
  LinearRibbon.of_injective (k := ULift.{w} ℤ) e

end Kirby.DiskValue

end
