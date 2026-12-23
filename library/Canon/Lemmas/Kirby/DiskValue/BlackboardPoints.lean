/-
The framed points of a diagram on the image of a Kirby tangle.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Parts
import Canon.Lemmas.FurtherNotions.KirbyValue.AnyDirections

/-!
# The framed points of a diagram on the image of a Kirby tangle

A ribbon diagram whose points are the image of a Kirby tangle in the cube, and whose half planes
contain the images of the blackboard framing, has the images of the half planes of the Kirby tangle.

## Main results

* `Kirby.DiskValue.framedPoints_eq_of_image_eq`: this criterion.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB Topology
open FurtherNotions.KirbyValue
open scoped ContDiff

universe v u

noncomputable section

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {X Y : Finset ℝ}
  {A B : Boundary V}

/-- The tangent lines of a diagram on the image of a Kirby tangle are the images of its tangent
lines. -/
theorem exists_fst_snd_eq_smul_fderiv {K : CubeTangle X Y} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiff ℝ ∞ G) (hGi : Function.Injective G)
    (hGd : ∀ q, 0 < det3 (fderiv ℝ G q (1, 0, 0)) (fderiv ℝ G q (0, 1, 0)) (fderiv ℝ G q (0, 0, 1)))
    {D : Diagram A B} (hp : Prod.fst '' D.figure.1 ⊆ G '' K.undotted) {p : ℝ × ℝ × ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ D.figure.1) (e : z.1 = G p) :
    ∃ v, (p, v) ∈ K.toKirbyTangle.orientedCarrier ∧
      ∃ l : ℝ, l ≠ 0 ∧ z.2.1 = l • fderiv ℝ G p v := by
  have h0 := (D.linearIndependent_of_mem_figure hz).ne_zero 0
  obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hz
  -- the inverse of `G` near the point
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ G p).toLinearMap
    (injective_of_det3_pos _ (hGd p))).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt G (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p :=
    hG.contDiffAt.hasStrictFDerivAt (by simp)
  have h1 : G p = D.strand r s := e.symm
  have h2 := hL.to_localInverse.hasFDerivAt
  have h3 := hL.eventually_right_inverse
  have h4 := hL.localInverse_apply_image
  rw [h1] at h2 h3 h4
  have h5 := (h2.comp_hasDerivAt s
    ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt).hasDerivWithinAt (s := Icc 0 1)
  have h6 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ × ℝ} (hq : G q = D.strand r t) :
      q ∈ K.undotted := by
    obtain ⟨k, hk, e⟩ := hp ⟨_, ⟨r, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    rwa [hGi (hq.trans e.symm)]
  obtain ⟨l, v, hv, h7⟩ := K.toKirbyTangle.exists_mem_jets_of_hasDerivWithinAt h5
    (uniqueDiffOn_Icc zero_lt_one s hs) (h6 hs (by rw [Function.comp_apply, h4, h1])) <| by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((D.strand_contDiff r).continuous.continuousAt.eventually h3)] with t ht h using h6 ht h
  rw [Function.comp_apply, h4] at hv
  have h8 : deriv (D.strand r) s = l • fderiv ℝ G p v := by
    have h := congrArg L h7
    rw [map_smul] at h
    exact (L.apply_symm_apply _).symm.trans h
  have h9 := (congrArg ((a * outward (D.graph.dir r)) • ·) h8).trans (smul_smul _ _ _)
  exact ⟨v, K.toKirbyTangle.jets_subset_orientedCarrier hv, _, fun hl => h0 <| by
    rw [hl, zero_smul] at h9
    exact h9, h9⟩

/-- **The framed points of a diagram** on the image of a Kirby tangle are the images of its half
planes, if they contain the images of the blackboard framing. -/
theorem framedPoints_eq_of_image_eq {K : CubeTangle X Y} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiff ℝ ∞ G) (hGi : Function.Injective G)
    (hGd : ∀ q, 0 < det3 (fderiv ℝ G q (1, 0, 0)) (fderiv ℝ G q (0, 1, 0)) (fderiv ℝ G q (0, 0, 1)))
    {D : Diagram A B} (hp : Prod.fst '' D.figure.1 = G '' K.undotted)
    (hf : ∀ p ∈ K.undotted, (G p, fderiv ℝ G p (0, -1, 0)) ∈ framedPoints D.figure) :
    framedPoints D.figure = pushPair G '' halfPlanes K.toKirbyTangle.toFramedTangleB := by
  have key {p : ℝ × ℝ × ℝ} (hpK : p ∈ K.undotted) : ∃ z ∈ D.figure.1, z.1 = G p ∧
      z.2.2.1 = fderiv ℝ G p (0, -1, 0) ∧ ∃ v, (∀ w, (p, w) ∈
        halfPlanes K.toKirbyTangle.toFramedTangleB ↔
          ∃ s r : ℝ, 0 < s ∧ w = s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + r • v) ∧
        ∃ l : ℝ, l ≠ 0 ∧ z.2.1 = l • fderiv ℝ G p v := by
    obtain ⟨z, hz, e⟩ := hf p hpK
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨v, hv, hl⟩ := exists_fst_snd_eq_smul_fderiv hG hGi hGd hp.subset hz e₁
    exact ⟨z, hz, e₁, e₂, v, fun w => mem_halfPlanes_iff
      (mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hpK) hv, hl⟩
  ext ⟨q, w⟩
  constructor
  · rintro ⟨z, hz, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨p, hpK, e⟩ := hp.subset (mem_image_of_mem _ hz)
    obtain ⟨z', hz', e₁, e₂, v, hv, l, -, hl⟩ := key hpK
    obtain ⟨-, s, r, hs, h⟩ := D.exists_smul_of_mem_figure hz' hz (e₁.trans e)
    refine ⟨(p, _), (hv _).2 ⟨s, r * l, hs, rfl⟩, Prod.ext e ?_⟩
    simp only [pushPair, map_add, map_smul]
    rw [h, e₂, hl, smul_smul]
  · rintro ⟨⟨p, u⟩, hu, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hpK : p ∈ K.undotted := by
      obtain ⟨ν, -, hν, -⟩ := hu
      exact FramedTangleB.fst_mem_carrier_of_mem_framing _ hν
    obtain ⟨z, hz, e₁, e₂, v, hv, l, hl, h⟩ := key hpK
    obtain ⟨s, r, hs, rfl⟩ := (hv u).1 hu
    refine ⟨_, D.mem_figure_rescale hz one_pos hs (r / l), Prod.ext e₁ ?_⟩
    simp only [map_add, map_smul]
    rw [e₂, h, smul_smul, div_mul_cancel₀ _ hl]

end Kirby.DiskValue

end
