/-
The capped-off surface of a page function is a fibre of the zero surgery.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SurgerySpace
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Bundle
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.PageAngle
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.SurgeryBundle
import Canon.Manifold3.CappedSurface

/-!
# Capped-off pages are fibres

If a Seifert surface of a knot of the three-sphere has a page function, the surface capped off in
the zero surgery is a fibre of a bundle over the circle.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isFiberBundle_of_isCappedOff`
-/

open Set Metric Knot
open FarFloer.FibredDetection (IsPageFunction)
open FarTopology.CG
open Knot.CappedTube (Sphere₃)
open scoped Manifold

namespace FurtherTheorems.ZeroSurgery

variable {K : Link (𝓡 3) Sphere₃ 1} {T : Tube K} {F : Set Sphere₃} {g : Sphere₃ → ℂ}

/-- A point of the new solid torus off its core, moved into the tube, lies on a surface that is
the annulus of real disc coordinates in the tube if and only if it lies on a meridian disc. -/
theorem tubePoint_mem_iff
    (hF : F ∩ T.closedTube = (fun p : ℝ × ℝ => T 0 (p.1, p.2)) '' (univ ×ˢ Icc 0 1))
    {q : closedBall (0 : ℂ) 1 × Circle} (hq : (q.1 : ℂ) ≠ 0) : tubePoint T q ∈ F ↔ q.2 = 1 := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (Complex.circleArg q.1)
  have hp : tubePoint T q = T 0 (t, ‖(q.1 : ℂ)‖ • (q.2 : ℂ)) := by
    rw [tubePoint, ← ht, T.circleTubeMap_exp]
  have h1 : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
  have hmem : tubePoint T q ∈ T.closedTube := hp ▸ mem_iUnion.2 ⟨0, _, ⟨mem_univ _, by
    rwa [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, norm_norm]⟩, rfl⟩
  rw [← and_iff_left hmem (a := tubePoint T q ∈ F), ← mem_inter_iff, hF, hp]
  constructor
  · rintro ⟨⟨t', s⟩, ⟨-, hs⟩, hts⟩
    have h2 : (s : ℂ) = ‖(q.1 : ℂ)‖ • (q.2 : ℂ) := (T.injective (s := t') (t := t) hts).2.1
    have h3 : s = ‖(q.1 : ℂ)‖ := by
      have h4 := congrArg norm h2
      rwa [norm_smul, Circle.norm_coe, mul_one, norm_norm, Complex.norm_real,
        Real.norm_of_nonneg hs.1] at h4
    rw [h3, Complex.real_smul] at h2
    exact Circle.ext (mul_left_cancel₀ (by simpa using hq) (h2.symm.trans (mul_one _).symm))
  · intro h2
    exact ⟨(t, ‖(q.1 : ℂ)‖), ⟨mem_univ _, norm_nonneg _, h1⟩, by simp [h2]⟩

/-- **Capped-off pages are fibres.** -/
theorem exists_isFiberBundle_of_isCappedOff (hg : IsPageFunction K F g) {W : Type*}
    [TopologicalSpace W] {S : Set W} (hS : Manifold3.IsCappedOff T F S) :
    ∃ (p : C(W, Circle)) (z : Circle), Bundle.IsFiberBundle S p ∧ p ⁻¹' {z} = S := by
  obtain ⟨-, hF, j, i, hvia, rfl⟩ := hS
  obtain ⟨P, c, hc, hP, htube, hPF⟩ := exists_pageAngle hg T hF
  obtain ⟨U, hU, hUe, hUt, hUc⟩ := exists_isFiberBundle_zeroSurgerySpace T hc hP htube
  obtain ⟨e, -, he⟩ := hvia.exists_homeomorph_image_union isDehnSurgeryVia_zeroSurgerySpace F
  simp only [iUnion_const] at he
  have hext : ∀ x : T.exterior, U (T.toSurgery x) = 1 ↔ (x : Sphere₃) ∈ F := fun x => by
    rw [← Circle.coe_inj, hUe, Circle.coe_one, hPF _ (notMem_carrier_of_mem_exterior T x.2)]
  have htor : ∀ q, U (T.newTorus q) = 1 ↔ q.2 = 1 := fun q => by
    by_cases hq : (q.1 : ℂ) = 0
    · rw [show T.newTorus q = newCore T q.2 from
        congrArg T.newTorus (Prod.ext (Subtype.ext hq) rfl), hUc]
    · rw [← Circle.coe_inj, hUt q hq, Circle.coe_one, hPF _ (tubePoint_notMem_carrier T hq),
        tubePoint_mem_iff hF hq]
  have hfib : U ⁻¹' {1} = T.toSurgery '' (Subtype.val ⁻¹' F) ∪ T.newTorus '' {x | x.2 = 1} := by
    refine Subset.antisymm (fun z hz => ?_) (union_subset ?_ ?_)
    · rcases T.surgery_cases z with ⟨x, rfl⟩ | ⟨q, rfl⟩
      · exact .inl ⟨x, (hext x).1 hz, rfl⟩
      · exact .inr ⟨q, (htor q).1 hz, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hext x).2 hx
    · rintro _ ⟨q, hq, rfl⟩
      exact (htor q).2 hq
  rw [← hfib] at he
  let p : C(W, Circle) := U.comp e
  have hp : p ⁻¹' {1} = j '' (Subtype.val ⁻¹' F) ∪ i '' {x | x.2 = 1} := by
    rw [show p ⁻¹' {1} = e ⁻¹' (U ⁻¹' {1}) from rfl, ← he, e.injective.preimage_image]
  exact ⟨p, 1, (isFiberBundle_comp hU e).congr_fiber
    ((Homeomorph.setCongr he.symm).trans (e.image _).symm), hp⟩

end FurtherTheorems.ZeroSurgery
