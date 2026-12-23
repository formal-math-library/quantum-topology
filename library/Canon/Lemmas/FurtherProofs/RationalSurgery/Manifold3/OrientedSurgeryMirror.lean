/-
The mirror image of an oriented Dehn surgery on a link of the 3-sphere.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.MultivariableInvariance
import Canon.Manifold.OrientedHomeomorphic

/-!
# The mirror image of an oriented surgery

An orientation-reversing diffeomorphism `Φ` of the 3-sphere carries a surgery on a link `L` with
coefficients `p / q` to the surgery on `Φ L` with coefficients `-p / q` along the conjugate of
the image tube, with the opposite orientation of the result.

## Main results

* `Manifold3.IsOrientedDehnSurgery.mapDiffeo_conj`: the mirror image of an oriented surgery.
* `Manifold.Orientation.HomeomorphPreserves.neg_neg`: a homeomorphism that preserves orientation
  also preserves the reversed orientations.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3
open FurtherProofs.RationalSurgery
open Knot.SphereTube

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- **The mirror image of an oriented Dehn surgery.**  Let `(M, oM)` be obtained from the
3-sphere by the oriented surgery along the tube `T` with coefficients `p / q`, and let `Φ` be an
orientation-reversing diffeomorphism of the sphere.  Then `(M, -oM)` is obtained by the oriented
surgery along the conjugate of the tube `Φ ∘ T` with coefficients `-p / q`.

Route: the complement is embedded through `Φ⁻¹` and the new solid tori are run backwards, as in
`Manifold3.UnknotSurgery.isOrientedDehnSurgery_tube_neg`. -/
theorem IsOrientedDehnSurgery.mapDiffeo_conj {oM : Manifold.Orientation I' M} {p q : Fin n → ℤ}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (T.mapDiffeo Φ).conj
      (fun i => -p i) q (-oM) := by
  obtain ⟨hM, hT, e, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue⟩ := hs
  set c := L.mapDiffeoComplementHomeomorph Φ
  have hcs : ContMDiff (𝓡 3) (𝓡 3) ∞ c := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact Φ.symm.contMDiff.comp contMDiff_subtype_val
  have hsymm : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3)
      Φ.symm := fun x => by
    have h1 := (hΦ.diffeomorph_symm x).neg_neg
    rwa [Manifold.Orientation.neg_neg] at h1
  have hc : ((Manifold.sphereOrientation 3).restrictOpens
      (L.mapDiffeo Φ).complement).Preserves (-oU) c := by
    have h1 : ((Manifold.sphereOrientation 3).restrictOpens
        (L.mapDiffeo Φ).complement).Preserves (-Manifold.sphereOrientation 3)
        (Subtype.val ∘ c) := fun x =>
      Manifold.Orientation.PreservesAt.comp (g := Φ.symm) (f := Subtype.val) (hsymm _)
        (Manifold.Orientation.restrictOpens_preserves _ _ x)
        (Φ.symm.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    have h2 := Manifold.Orientation.Preserves.of_subtype_val_comp
      (hcs.mdifferentiable (by simp)) h1
    have h3 : (-Manifold.sphereOrientation 3).restrictOpens L.complement = -oU :=
      Manifold.Orientation.Preserves.eq_left (Manifold.Orientation.restrictOpens_preserves _ _)
        fun x => (hoU x).neg_neg
    rwa [h3] at h2
  refine ⟨hM, fun i => (T.mapDiffeo Φ).preserves_comp_discConj i fun x =>
      Manifold.Orientation.PreservesAt.comp (g := Φ) (f := T i) (hΦ _) (hT i x)
        (Φ.contMDiff.mdifferentiableAt (by simp))
        (((T.contMDiff_self i) x).mdifferentiableAt (by simp)),
    e ∘ c, fun i x => h i (angleChange (-1) 0 0 1 x), r, fun i => -s i, he.comp c.isOpenEmbedding,
    hes.comp hcs, ⟨_, Manifold.Orientation.restrictOpens_preserves _ _, fun x => ?_⟩,
    fun i => (hhs i).comp (angleChange (-1) 0 0 1).contDiff.contMDiff, fun i x => ?_, ?_,
    fun i => ?_, fun i y t u θ hy => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (g := e) (f := c) (hoe _).neg_neg (hc x)
      (hes.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))
  · exact Manifold.Orientation.PreservesAt.comp (g := h i) (f := angleChange (-1) 0 0 1)
      (hho i _).neg_neg (preservesAt_neg_angleChange (a := -1) (b := 0) (c := 0) (d := 1)
        (by norm_num) x)
      ((hhs i).mdifferentiableAt (by simp))
      (angleChange (-1) 0 0 1).differentiableAt.mdifferentiableAt
  · have h1 : Set.range (e ∘ c) = Set.range e := c.surjective.range_comp e
    have h2 : ∀ i, Set.range (fun x => h i (angleChange (-1) 0 0 1 x)) = Set.range (h i) :=
      fun i => Function.Surjective.range_comp (fun x => ⟨(-x.1, x.2), by
        rw [angleChange_neg_one_one, neg_neg]⟩) (h i)
    rw [h1, Set.iUnion_congr h2]
    exact hcov
  · rw [neg_mul_neg]
    exact hdet i
  · change e (c y) =
      h i (angleChange (-1) 0 0 1 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    rw [angleChange_neg_one_one]
    refine hglue i (c y) (-t) u θ ?_
    change Φ.symm (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [hy, Knot.Tube.conj_apply, Knot.Tube.mapDiffeo_apply, Φ.symm_apply_apply,
      ← Complex.exp_conj]
    congr 3
    · push_cast
      ring
    · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring

end FurtherProofs.RationalSurgery.Manifold3

namespace FurtherProofs.RationalSurgery.Manifold.Orientation.HomeomorphPreserves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {h : M ≃ₜ M'}

/-- A homeomorphism that preserves orientation carries the reversed orientation of its source to
the reversed orientation of its target. -/
theorem neg_neg (hf : o.HomeomorphPreserves o' h) : (-o).HomeomorphPreserves (-o') h := by
  intro x hx
  obtain ⟨A, U, G, hA, hrest⟩ := hf x hx
  refine ⟨A, U, G, ?_, hrest⟩
  rw [Manifold.Orientation.neg_toFun, Manifold.Orientation.neg_toFun, ← hA,
    _root_.Orientation.map_neg]
  exact _root_.Orientation.reindex_neg _ _

end FurtherProofs.RationalSurgery.Manifold.Orientation.HomeomorphPreserves

end
