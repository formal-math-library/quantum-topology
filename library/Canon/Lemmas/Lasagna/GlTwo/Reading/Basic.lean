/-
Readings of a lasagna diagram in space-time, and their coned surfaces.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.DiagramRegion
import Canon.Lemmas.Lasagna.GlTwo.Coned.Surface
import Canon.Lemmas.Lasagna.GlTwo.SphereTheory

/-!
# Readings of a diagram

A reading of a diagram over parameters is a map of space-time into the region of the diagram,
defined on an open set and transversal to the surface, whose preimage of the surface is a moving
surface with upward cone points, one for each inner ball.  Near a cone point it is the inner sphere
seen in the direction from the point, through a moving diffeomorphism of the sphere; at nonnegative
heights it is the outer sphere, likewise through a moving diffeomorphism.

The orientation of cobordisms is opposite to that of surfaces of diagrams, so the coned surface of
a reading takes the equations of the surface in the other order.

## Main definitions and results

* `Lasagna.GlTwo.skyPoint`: the point of the sphere that a point of space stands for.
* `Lasagna.GlTwo.Reading P D`: the structure.
* `Reading.toConed`: its coned surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A point of space stands for the inverse stereographic projection of its mirror image. -/
def skyPoint (x : R3) : S3 := Knot.stereoInv (Knot.mirrorMap x)

/-- The slope of the direction from `c` to `z`. -/
def slopeFrom (c z : R3 × ℝ) : R3 := (z.2 - c.2)⁻¹ • (z.1 - c.1)

/-- A reading of a diagram in space-time over parameters `P`. -/
structure Reading (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Finite ι]
    {L : ι → SphereLink} {T : SphereLink} (D : Lasagna.Diagram L T) where
  /-- Where the map is defined. -/
  dom : Set (P × (R3 × ℝ))
  /-- An open set. -/
  isOpen_dom' : IsOpen dom
  /-- The map. -/
  toFun : P × (R3 × ℝ) → E4
  /-- It is smooth. -/
  contDiffOn' : ContDiffOn ℝ ∞ toFun dom
  /-- It takes values in the region of the diagram. -/
  mem_region' : ∀ q ∈ dom, toFun q ∈ diagramRegion D
  /-- In space-time it is transversal to the surface. -/
  transversal' : ∀ q ∈ dom, toFun q ∈ D.surface.carrier →
    ∀ U g, IsSurfaceEquation D.surface (diagramRegion D) U g → toFun q ∈ U →
      Surjective fun v : R3 × ℝ => fderiv ℝ g (toFun q) (fderiv ℝ toFun q (0, v))
  /-- The cone points. -/
  centre : ι → P → R3 × ℝ
  /-- They move smoothly. -/
  centre_contDiff' : ∀ i, ContDiff ℝ ∞ (centre i)
  /-- The radius of the balls in which the surface is a cone. -/
  eta : P → ℝ
  /-- It varies continuously. -/
  eta_continuous' : Continuous eta
  /-- It is positive. -/
  eta_pos' : ∀ p, 0 < eta p
  /-- The balls are apart. -/
  separated' : ∀ p i j, i ≠ j → eta p ≤ dist (centre i p) (centre j p)
  /-- The balls are at negative heights. -/
  centre_add_neg' : ∀ p i, (centre i p).2 + eta p < 0
  /-- The least slope of the cones. -/
  tilt : P → ℝ
  /-- It varies smoothly. -/
  tilt_contDiff' : ContDiff ℝ ∞ tilt
  /-- It is positive. -/
  tilt_pos' : ∀ p, 0 < tilt p
  /-- The surface avoids the cone points. -/
  ne_centre' : ∀ q ∈ dom, toFun q ∈ D.surface.carrier → ∀ i, q.2 ≠ centre i q.1
  /-- With the cone points it is closed. -/
  isClosed' : IsClosed ({q | q ∈ dom ∧ toFun q ∈ D.surface.carrier} ∪
    {q | ∃ i, q.2 = centre i q.1})
  /-- Locally in the parameter it is bounded below, and in space up to every height. -/
  bounded' : ∀ p₀, ∃ U ∈ 𝓝 p₀,
    (∃ t₀, ∀ p ∈ U, ∀ t ≤ t₀, ∀ x, (p, (x, t)) ∈ dom → toFun (p, (x, t)) ∉ D.surface.carrier) ∧
    ∀ R', ∃ R, ∀ p ∈ U, ∀ t ≤ R', ∀ x, (p, (x, t)) ∈ dom →
      toFun (p, (x, t)) ∈ D.surface.carrier → ‖x‖ ≤ R
  /-- In the balls the surface lies above the cones of slope `tilt`. -/
  above' : ∀ p i z, (p, z) ∈ dom → toFun (p, z) ∈ D.surface.carrier →
    dist z (centre i p) < eta p → tilt p * dist z (centre i p) ≤ z.2 - (centre i p).2
  /-- How the inner spheres are seen from the cone points. -/
  input : ι → P → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- These diffeomorphisms keep the orientation. -/
  input_preserves' : ∀ i p,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (input i p)
  /-- They move smoothly. -/
  input_contMDiff' : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞
    fun q : P × S3 => input i q.1 q.2
  /-- So do their inverses. -/
  input_symm_contMDiff' : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞
    fun q : P × S3 => (input i q.1).symm q.2
  /-- In a ball the surface is the cone on the link of the inner sphere. -/
  mem_germ' : ∀ p i z, dist z (centre i p) < eta p →
    ((p, z) ∈ dom ∧ toFun (p, z) ∈ D.surface.carrier ↔
      (centre i p).2 < z.2 ∧ input i p (skyPoint (slopeFrom (centre i p) z)) ∈ (L i).carrier)
  /-- Near it the map is the inner sphere seen from the cone point. -/
  germ' : ∀ p i z, dist z (centre i p) < eta p → (p, z) ∈ dom →
    toFun (p, z) ∈ D.surface.carrier → ∀ᶠ q in 𝓝 (p, z),
      toFun q = (D.ball i).sphereMap (input i q.1 (skyPoint (slopeFrom (centre i q.1) q.2)))
  /-- How the outer sphere is seen from space. -/
  output : P → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- These diffeomorphisms keep the orientation. -/
  output_preserves' : ∀ p,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (output p)
  /-- They move smoothly. -/
  output_contMDiff' : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => output q.1 q.2
  /-- So do their inverses. -/
  output_symm_contMDiff' : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞
    fun q : P × S3 => (output q.1).symm q.2
  /-- At nonnegative heights the surface is the product on the outer link. -/
  mem_top' : ∀ p z, 0 ≤ z.2 →
    ((p, z) ∈ dom ∧ toFun (p, z) ∈ D.surface.carrier ↔ output p (skyPoint z.1) ∈ T.carrier)
  /-- Near it the map is the outer sphere seen from space. -/
  top' : ∀ p z, 0 < z.2 → (p, z) ∈ dom → toFun (p, z) ∈ D.surface.carrier →
    ∀ᶠ q in 𝓝 (p, z), toFun q = Ball.standard.sphereMap (output q.1 (skyPoint q.2.1))

namespace Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Finite ι]
  {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T} (Ψ : Reading P D)

/-- The point of `P × (ℝ³ × ℝ)` under a point of a family of levels. -/
def spacePoint : ((P × ℝ) × R3) ≃L[ℝ] P × (R3 × ℝ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ P ℝ R3).trans
    ((ContinuousLinearEquiv.refl ℝ P).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ R3))

omit [Finite ι] in
theorem spacePoint_apply (q : (P × ℝ) × R3) : spacePoint q = (q.1.1, (q.2, q.1.2)) := rfl

/-- The equations of the surface, in the other order. -/
def pulled (g : E4 → ℝ × ℝ) (q : (P × ℝ) × R3) : ℝ × ℝ := (g (Ψ.toFun (spacePoint q))).swap

theorem fderiv_pulled {U : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation D.surface (diagramRegion D) U g) {q : (P × ℝ) × R3}
    (hd : spacePoint q ∈ Ψ.dom) (hU : Ψ.toFun (spacePoint q) ∈ U) (v : (P × ℝ) × R3) :
    fderiv ℝ (Ψ.pulled g) q v =
      (fderiv ℝ g (Ψ.toFun (spacePoint q)) (fderiv ℝ Ψ.toFun (spacePoint q) (spacePoint v))).swap := by
  have h1 : HasFDerivAt g (fderiv ℝ g (Ψ.toFun (spacePoint q))) (Ψ.toFun (spacePoint q)) :=
    ((hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt Ψ.toFun (fderiv ℝ Ψ.toFun (spacePoint q)) (spacePoint q) :=
    ((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hd)).differentiableAt (by simp)).hasFDerivAt
  have h3 := ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp q
    ((h1.comp _ h2).comp q (spacePoint (P := P)).toContinuousLinearMap.hasFDerivAt))
  rw [show fderiv ℝ (Ψ.pulled g) q = _ from h3.fderiv]
  rfl

/-- **The coned surface of a reading.** -/
def toConed : ConedSurface P ι where
  centre := Ψ.centre
  centre_contDiff' := Ψ.centre_contDiff'
  eta := Ψ.eta
  eta_continuous' := Ψ.eta_continuous'
  eta_pos' := Ψ.eta_pos'
  separated' := Ψ.separated'
  tilt := Ψ.tilt
  tilt_contDiff' := Ψ.tilt_contDiff'
  tilt_pos' := Ψ.tilt_pos'
  carrier := {q | spacePoint q ∈ Ψ.dom ∧ Ψ.toFun (spacePoint q) ∈ D.surface.carrier}
  ne_centre' q hq := Ψ.ne_centre' _ hq.1 hq.2
  isClosed' := Ψ.isClosed'.preimage (spacePoint (P := P)).continuous
  IsEquation U' g' := ∃ U g, IsSurfaceEquation D.surface (diagramRegion D) U g ∧
    g' = Ψ.pulled g ∧ U' = {q | spacePoint q ∈ Ψ.dom ∧ Ψ.toFun (spacePoint q) ∈ U}
  isEquation' := by
    rintro _ _ ⟨U, g, hg, rfl, rfl⟩
    have ho : IsOpen {q | spacePoint q ∈ Ψ.dom ∧ Ψ.toFun (spacePoint q) ∈ U} :=
      (Ψ.contDiffOn'.continuousOn.isOpen_inter_preimage Ψ.isOpen_dom' hg.isOpen).preimage
        (spacePoint (P := P)).continuous
    refine ⟨ho, (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.comp_contDiffOn
      (hg.contDiffOn.comp (Ψ.contDiffOn'.comp (spacePoint (P := P)).contDiff.contDiffOn
        fun q h => h.1) fun q h => h.2), fun q hq => ?_,
      fun q hq y => ?_⟩
    · show spacePoint q ∈ Ψ.dom ∧ _ ↔ _
      rw [and_iff_right hq.1, hg.mem_iff _ ⟨hq.2, Ψ.mem_region' _ hq.1⟩]
      simp [pulled, Prod.ext_iff, and_comm]
    · obtain ⟨⟨hd, hU⟩, -, hS⟩ := hq
      obtain ⟨v, hv⟩ := Ψ.transversal' _ hd hS U g hg hU y.swap
      refine ⟨v, ?_⟩
      show fderiv ℝ (Ψ.pulled g) q ((0, v.2), v.1) = y
      rw [Ψ.fderiv_pulled hg hd hU]
      simp only at hv
      rw [spacePoint_apply ((0, v.2), v.1)]
      simp only [Prod.mk.eta, hv, Prod.swap_swap]
  exists_equation' q hq := by
    obtain ⟨U, g, hg, hU⟩ := exists_diagramEquation D hq.2
    exact ⟨_, _, ⟨U, g, hg, rfl, rfl⟩, hq.1, hU⟩
  compatible' := by
    rintro _ _ _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ q hq hU hU' a b ha hb
    rw [Ψ.fderiv_pulled hg hq.1 hU.2] at ha hb
    rw [Ψ.fderiv_pulled hg' hq.1 hU'.2, Ψ.fderiv_pulled hg' hq.1 hU'.2]
    have h := hg.pairDet_pos hg' hq.2 hU.2 hU'.2
      (a := fderiv ℝ Ψ.toFun (spacePoint q) (spacePoint b))
      (b := fderiv ℝ Ψ.toFun (spacePoint q) (spacePoint a))
      (by rw [← Prod.swap_swap (fderiv ℝ g _ _), hb]; rfl)
      (by rw [← Prod.swap_swap (fderiv ℝ g _ _), ha]; rfl)
    simp only [pairDet, Prod.fst_swap, Prod.snd_swap] at h ⊢
    linarith
  bounded' p₀ := by
    obtain ⟨U, hU, ⟨t₀, ht₀⟩, hR⟩ := Ψ.bounded' p₀
    exact ⟨U, hU, ⟨t₀, fun p hp t ht x hx => ht₀ p hp t ht x hx.1 hx.2⟩,
      fun R' => (hR R').imp fun R h p hp t ht x hx => h p hp t ht x hx.1 hx.2⟩
  scale' p i z hz hd s hs hsd := by
    obtain ⟨ht, hm⟩ := (Ψ.mem_germ' p i z hd).1 hz
    have hd' : dist (Ψ.centre i p + s • (z - Ψ.centre i p)) (Ψ.centre i p) < Ψ.eta p := by
      rwa [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.le, ← dist_eq_norm]
    refine (Ψ.mem_germ' p i _ hd').2 ⟨?_, ?_⟩
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      nlinarith [mul_pos hs (sub_pos.2 ht)]
    · convert hm using 3
      simp only [slopeFrom, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, add_sub_cancel_left, smul_eq_mul, smul_smul, mul_inv]
      congr 1
      rw [mul_assoc, mul_comm (z.2 - _)⁻¹ s, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  above' p i z hz hd := Ψ.above' p i z hz.1 hz.2 hd

end Reading

end Lasagna.GlTwo

end
