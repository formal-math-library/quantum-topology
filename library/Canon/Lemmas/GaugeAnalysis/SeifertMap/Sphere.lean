/-
A circle-valued map of the complement of a knot of the three-sphere with a Seifert surface as the
regular fibre over `1`.
-/
import Canon.Knot.Slice
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Space
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Manifold.SphereCone
import Canon.Manifold.Period
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Seifert maps in the three-sphere

Every knot of the three-sphere has a positive tube, a Seifert surface and a map of its complement
to the unit circle of `ℂ` that is smooth, takes the value `1` exactly on the surface and regularly
there, and is, in the tube of radius `2`, a collapse of the angle of the disc coordinate.

The map of `GaugeAnalysis.exists_seifertMap_space` is carried to the sphere by the inverse
stereographic projection and a rotation, with the value `-1` at the point at infinity; if the
tube is then negative, both the map and the disc coordinate are conjugated.

## Main results

* `GaugeAnalysis.exists_forall_seifertMap`: the map for a given tube.
* `GaugeAnalysis.exists_seifertMap`: the map.
-/

open Set Filter Function Topology
open scoped Real Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace GaugeAnalysis

open Metric (sphere)

/-- The knot of the sphere is a turn of the image of the knot of space. -/
theorem exists_space_embedding (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (ι : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (π' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡 3) (𝓡 3) ∞ ι ∧ IsOpenEmbedding ι ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ π' (range ι) ∧ (∀ x, π' (ι x) = x) ∧
      K.carrier = ι '' k.carrier ∧
      (∀ F, Knot.IsSeifertSurface k F → Knot.IsSeifertSurface K (ι '' F)) ∧
      ∀ T : Knot.Tube k, ∃ T' : Knot.Tube K, ∀ p, T' 0 p = ι (T 0 p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k, A, hk, -⟩ := K.exists_rotate_eq_toSphere
  have hK : K = k.toSphere.rotate A.symm := by rw [← hk, Knot.Link.rotate_rotate_symm]
  have hA : ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv A.symm) :=
    (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top
  have hcar : K.carrier = Manifold.sphereEquiv A.symm '' (K.rotate A).carrier := by
    conv_lhs => rw [← K.rotate_rotate_symm A]
    exact Knot.Link.carrier_rotate _ _
  have hinv : ∀ z, Manifold.sphereEquiv A (Manifold.sphereEquiv A.symm z) = z := fun z => by
    rw [← Manifold.sphereEquiv_symm, Equiv.apply_symm_apply]
  have hopen : IsOpenEmbedding (Manifold.sphereEquiv A.symm) :=
    (Manifold.sphereDiffeomorph (n := 3) A.symm).toHomeomorph.isOpenEmbedding
  refine ⟨k, fun x => Manifold.sphereEquiv A.symm (Knot.stereoInv x),
    fun y => Knot.stereoChart (Manifold.sphereEquiv A y), hA.comp Knot.contMDiff_stereoInv,
    hopen.comp Knot.isOpenEmbedding_stereoInv, ?_, fun x => ?_, ?_, fun F hF => ?_,
    fun T => ⟨(T.toSphere.rotate A.symm).copy K fun i t => by rw [hK], fun p => rfl⟩⟩
  · refine (contMDiffOn_of_mem_maximalAtlas Knot.stereoChart_mem_maximalAtlas).comp
      ((Manifold.contMDiff_sphereEquiv A).of_le le_top).contMDiffOn ?_
    rintro _ ⟨x, rfl⟩
    rw [mem_preimage, hinv]
    exact Knot.stereoInv_mem_stereoChart_source x
  · simp only [hinv, Knot.stereoChart_stereoInv]
  · rw [hcar, hk, Knot.Link.carrier_toSphere, image_image]
  · have h1 : Knot.IsSeifertSurface (K.rotate A) (Knot.stereoInv '' F) := hk ▸ hF.toSphere
    have h2 := h1.image (Manifold.sphereDiffeomorph (n := 3) A.symm) (by simp) hcar
    rwa [image_image] at h2

/-- **Seifert maps in `S³` from tubes in `ℝ³`**: a knot of `S³` is the image of a knot of `ℝ³` under
an immersion `ι`.  For every tube of this one whose parallel does not link it, the knot of `S³` has
a positive tube, a Seifert surface and a smooth map of the complement to the circle with the surface
as regular fibre over `1`, equal to a collapse of the angle in the tube of radius `2`.  This tube is
the image of the given one up to a linear map `A` of the discs. -/
theorem exists_forall_seifertMap
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (ι : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ContMDiff (𝓡 3) (𝓡 3) ∞ ι ∧ (∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) ι x)) ∧
      ∀ T₀ : Knot.Tube k, Knot.linkingIntegral (k 0) (fun t => T₀ 0 (t, 1)) = 0 →
        ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (T : Knot.Tube K) (A : ℂ ≃L[ℝ] ℂ)
          (δ : ℝ) (θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ),
          (∀ t w, T 0 (t, w) = ι (T₀ 0 (t, A w))) ∧
          T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ Knot.IsSeifertSurface K F ∧
          0 < δ ∧ δ ≤ 1 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ ∧
          (∀ y ∉ K.carrier, ‖θ y‖ = 1) ∧ (∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F) ∧
          (∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) ∧
          ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖) := by
  obtain ⟨k, ι, π', hι, hιo, hπ, hπι, hK, hF', hT'⟩ := exists_space_embedding K
  refine ⟨k, ι, hι, fun x => ?_, fun T₀' hlk => ?_⟩
  · have hπx := hπ.contMDiffAt (hιo.isOpen_range.mem_nhds ⟨x, rfl⟩)
    have h1 := mfderiv_comp x (hπx.mdifferentiableAt (by simp)) ((hι x).mdifferentiableAt (by simp))
    rw [show π' ∘ ι = id from funext hπι, mfderiv_id] at h1
    exact Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3) π' (ι x))
      (fun v w hvw => (DFunLike.congr_fun h1 v).trans (hvw.trans (DFunLike.congr_fun h1 w).symm))
  obtain ⟨F, T₀, A, δ, θ₀, hA, hF, hδ, hδ1, hθ, hθn, hθF, hθd, hθT, R, hθR⟩ :=
    exists_seifertMap_space T₀' hlk
  obtain ⟨T₁, hT₁⟩ := hT' T₀
  set θ₁ := extend ι θ₀ fun _ => (-1 : ℂ) with hθ₁
  have hext : ∀ x, θ₁ (ι x) = θ₀ x := fun x => hιo.injective.extend_apply _ _ x
  have hfarθ : ∀ y, y ∉ ι '' Metric.closedBall 0 R → θ₁ y = -1 := by
    intro y hy
    by_cases h : ∃ x, ι x = y
    · obtain ⟨x, rfl⟩ := h
      rw [hext]
      refine hθR x (le_of_not_gt fun hlt => hy ⟨x, ?_, rfl⟩)
      exact mem_closedBall_zero_iff.2 hlt.le
    · exact extend_apply' _ _ _ h
  have hnotK : ∀ x, ι x ∉ K.carrier → x ∉ k.carrier := fun x hx h => hx (hK ▸ ⟨x, h, rfl⟩)
  have hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ₁ K.carrierᶜ := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases h : y ∈ range ι
    · obtain ⟨x, rfl⟩ := h
      have hx := hnotK x hy
      have h0 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ₀ x :=
        contMDiffAt_iff_contDiffAt.2
          (hθ.contDiffAt ((isCompact_carrier k).isClosed.isOpen_compl.mem_nhds hx))
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ π' (ι x) :=
        hπ.contMDiffAt (hιo.isOpen_range.mem_nhds ⟨x, rfl⟩)
      refine (((hπι x).symm ▸ h0).comp (ι x) h1).congr_of_eventuallyEq ?_
      filter_upwards [hιo.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
      obtain ⟨x', rfl⟩ := hy
      rw [comp_apply, hπι, hext]
    · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      have hc : IsClosed (ι '' Metric.closedBall 0 R) :=
        ((isCompact_closedBall _ _).image hι.continuous).isClosed
      filter_upwards [hc.isOpen_compl.mem_nhds fun hmem => h (image_subset_range _ _ hmem)]
        with y hy
      exact hfarθ y hy
  have hn : ∀ y ∉ K.carrier, ‖θ₁ y‖ = 1 := by
    intro y hy
    by_cases h : y ∈ range ι
    · obtain ⟨x, rfl⟩ := h
      rw [hext, hθn x (hnotK x hy)]
    · rw [hfarθ y fun hmem => h (image_subset_range _ _ hmem), norm_neg, norm_one]
  have h1 : ∀ y ∉ K.carrier, θ₁ y = 1 ↔ y ∈ ι '' F := by
    intro y hy
    by_cases h : y ∈ range ι
    · obtain ⟨x, rfl⟩ := h
      rw [hext, hθF x (hnotK x hy), hιo.injective.mem_set_image]
    · rw [hfarθ y fun hmem => h (image_subset_range _ _ hmem)]
      exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd (image_subset_range _ _ h') h⟩
  have hopenK : IsOpen K.carrierᶜ := (isCompact_carrier K).isClosed.isOpen_compl
  have hd : ∀ y ∉ K.carrier, θ₁ y = 1 → ∃ v, (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ₁ y v : ℂ).im ≠ 0 := by
    intro y hy hy1
    obtain ⟨x, hxF, rfl⟩ := (h1 y hy).1 hy1
    obtain ⟨v, hv⟩ := hθd x (hnotK x hy) (hext x ▸ hy1)
    refine ⟨mfderiv (𝓡 3) (𝓡 3) ι x v, ?_⟩
    have hdθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ₁ (ι x) :=
      (hs.contMDiffAt (hopenK.mem_nhds hy)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp x hdθ ((hι x).mdifferentiableAt (by simp))
    rw [show θ₁ ∘ ι = θ₀ from funext hext, mfderiv_eq_fderiv] at hc
    rw [hc] at hv
    exact hv
  have hTθ : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ₁ (T₁ 0 (t, w)) = collapse δ (w / ‖w‖) :=
    fun t w hw hw2 => by rw [hT₁, hext, hθT t w hw hw2]
  have hform : ∀ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ) y, g y = 1 →
      (∃ v, (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y v : ℂ).im ≠ 0) →
      Manifold.angularForm (𝓡 3) g y ≠ 0 := by
    rintro g y hgy ⟨v, hv⟩ h0
    have h : (2 * π)⁻¹ * (conj (g y) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y v)).im = 0 :=
      DFunLike.congr_fun h0 fun _ => v
    rw [hgy, map_one, one_mul, mul_eq_zero, or_iff_right (by positivity)] at h
    exact hv h
  rcases T₁.preserves_or_preserves_neg 0 (Manifold.sphereOrientation 3)
    Manifold3.stdOrientationRealComplex with ho | ho
  · refine ⟨ι '' F, T₁, A, δ, θ₁, fun t w => (hT₁ _).trans (congrArg ι (hA t w)), fun i => ?_,
      hF' F hF, hδ, hδ1, hs, hn, h1, fun y hy hy1 => hform θ₁ y hy1 (hd y hy hy1), hTθ⟩
    rwa [Subsingleton.elim i 0]
  · refine ⟨ι '' F, T₁.conj, Complex.conjCLE.trans A, δ, fun y => conj (θ₁ y),
      fun t w => (hT₁ _).trans (congrArg ι (hA t _)), fun i => ?_, hF' F hF, hδ, hδ1,
      Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn hs,
      fun y hy => by rw [Complex.norm_conj, hn y hy], fun y hy => ?_, fun y hy hy1 => ?_,
      fun t w hw hw2 => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact T₁.preserves_comp_discConj 0 ho
    · rw [map_eq_one_iff _ (starRingEnd ℂ).injective, h1 y hy]
    · refine hform _ y hy1 ?_
      have hy1' : θ₁ y = 1 := (map_eq_one_iff _ (starRingEnd ℂ).injective).1 hy1
      obtain ⟨v, hv⟩ := hd y hy hy1'
      refine ⟨v, ?_⟩
      have hdθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ₁ y :=
        (hs.contMDiffAt (hopenK.mem_nhds hy)).mdifferentiableAt (by simp)
      have hconj := Complex.conjCLE.toContinuousLinearMap.contMDiff (n := 1) (θ₁ y)
      have hc := mfderiv_comp y (hconj.mdifferentiableAt one_ne_zero) hdθ
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
      change (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (Complex.conjCLE.toContinuousLinearMap ∘ θ₁) y v : ℂ).im ≠ 0
      rw [hc]
      change (conj (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ₁ y v)).im ≠ 0
      rw [Complex.conj_im]
      exact neg_ne_zero.2 hv
    · rw [Knot.Tube.conj_apply]
      beta_reduce
      rw [hTθ t (conj w) (by simpa using hw) (by rwa [Complex.norm_conj]),
        Complex.norm_conj, ← collapse_conj, map_div₀, Complex.conj_conj, Complex.conj_ofReal]

/-- **Seifert maps in `S³`**: every knot has a positive tube, a Seifert surface and a smooth map of
the complement to the circle with the surface as regular fibre over `1`, equal to a collapse of
the angle in the tube of radius `2`. -/
theorem exists_seifertMap (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (T : Knot.Tube K) (δ : ℝ)
      (θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ Knot.IsSeifertSurface K F ∧
      0 < δ ∧ δ ≤ 1 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ ∧
      (∀ y ∉ K.carrier, ‖θ y‖ = 1) ∧ (∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F) ∧
      (∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) ∧
      ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖) := by
  obtain ⟨k, ι, -, -, h⟩ := exists_forall_seifertMap K
  obtain ⟨T₀, hT₀⟩ := Knot.Tube.exists_linkingIntegral_parallel_eq_zero k
  obtain ⟨F, T, -, δ, θ, -, h⟩ := h T₀ hT₀
  exact ⟨F, T, δ, θ, h⟩

end GaugeAnalysis

end
