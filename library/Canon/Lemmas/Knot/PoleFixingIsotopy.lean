/-
Isotopies of the 3-sphere made to fix the pole, and tameness read in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.PolygonalApproximation
import Canon.Lemmas.Knot.PolygonRounding
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Knot.StereoIsotopyProper
import Mathlib.Analysis.Quaternion

/-!
# Isotopies of the 3-sphere that fix the pole

The 3-sphere is the group of the quaternions of norm one, so that the left multiplications are
linear isometries of `ℝ⁴` which move any point of the sphere to any other, and depend
continuously on the two points.  Following an ambient isotopy of the sphere by the left
multiplications that bring the moving image of the pole back gives an ambient isotopy all of
whose homeomorphisms fix the pole; its end differs from the end of the given one by a linear
isometry.

* `Knot.quaternionMulLeft`: left multiplication by a quaternion of norm one, a linear isometry.
* `Knot.exists_family_fixing_pole`: the corrected family.
* `Knot.ambientIsotopic_of_family_fixing_pole`: an ambient isotopy of the sphere that fixes the
  pole restricts to an ambient isotopy of `ℝ³`.
* `Knot.IsPolygonal.exists_ambientIsotopic_of_image_stereoInv`: a subset of `ℝ³` whose image is
  ambient isotopic in the sphere to the image of a polygonal knot is ambient isotopic in `ℝ³` to
  a polygonal knot.
-/

open scoped Quaternion
open Metric

namespace Knot

/-- Left multiplication by a quaternion of norm one, as a linear isometry of the quaternions. -/
noncomputable def quaternionMulLeft (u : ℍ) (hu : ‖u‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (LinearMap.mulLeft ℝ u) (LinearMap.mulLeft ℝ u⁻¹)
      (LinearMap.ext fun x => by
        have hu0 : u ≠ 0 := fun h => by simp [h] at hu
        simp [mul_inv_cancel_left₀ hu0])
      (LinearMap.ext fun x => by
        have hu0 : u ≠ 0 := fun h => by simp [h] at hu
        simp [inv_mul_cancel_left₀ hu0])
  norm_map' x := by simp [norm_mul, hu]

/-- Left multiplication by a quaternion of norm one multiplies on the left. -/
@[simp] theorem quaternionMulLeft_apply (u : ℍ) (hu : ‖u‖ = 1) (x : ℍ) :
    quaternionMulLeft u hu x = u * x := rfl

/-- A jointly continuous family `h t`, `0 ≤ t ≤ 1`, of homeomorphisms of the 3-sphere that
starts at the identity can be followed by linear isometries of `ℝ⁴` so as to fix the pole: there
are a linear isometry `A` and a jointly continuous family `g t` of homeomorphisms of the sphere,
starting at the identity, all fixing the pole, with `g 1` equal to `h 1` followed by `A`. -/
theorem exists_family_fixing_pole
    (h : unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hc : Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl _) :
    ∃ (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (g : unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous (fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g p.1 p.2) ∧
      g 0 = Homeomorph.refl _ ∧ (∀ t, g t spherePole = spherePole) ∧
      ∀ x, (g 1 x : EuclideanSpace ℝ (Fin 4)) = A (h 1 x) := by
  set φ : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := Quaternion.linearIsometryEquivTuple with hφ
  -- the pole and its moving image, as quaternions of norm one
  set p : ℍ := φ.symm (spherePole : EuclideanSpace ℝ (Fin 4)) with hp
  set q : unitInterval → ℍ := fun t => φ.symm (h t spherePole : EuclideanSpace ℝ (Fin 4)) with hq
  have hpn : ‖p‖ = 1 := by
    rw [hp, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 spherePole.2
  have hqn : ∀ t, ‖q t‖ = 1 := fun t => by
    rw [hq, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 (h t spherePole).2
  have hq0 : ∀ t, q t ≠ 0 := fun t ht => by
    have := hqn t
    rw [ht, norm_zero] at this
    exact zero_ne_one this
  have hun : ∀ t, ‖p * (q t)⁻¹‖ = 1 := fun t => by
    rw [norm_mul, norm_inv, hpn, hqn, inv_one, mul_one]
  have hqc : Continuous q :=
    φ.symm.continuous.comp (continuous_subtype_val.comp
      (hc.comp (continuous_id.prodMk continuous_const)))
  -- the isometry of `ℝ⁴` that brings the image of the pole at the time `t` back to the pole
  set A : unitInterval → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := fun t =>
    φ.symm.trans ((quaternionMulLeft (p * (q t)⁻¹) (hun t)).trans φ) with hA
  have hAapp : ∀ t x, A t x = φ (p * (q t)⁻¹ * φ.symm x) := fun t x => rfl
  refine ⟨A 1, fun t => (h t).trans ((A t).toHomeomorph.subtype fun x => by simp), ?_, ?_, ?_,
    fun x => rfl⟩
  · refine Continuous.subtype_mk ?_ _
    change Continuous fun a : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      A a.1 (h a.1 a.2 : EuclideanSpace ℝ (Fin 4))
    simp only [hAapp]
    refine φ.continuous.comp ((continuous_const.mul ((hqc.comp continuous_fst).inv₀
      fun a => hq0 a.1)).mul (φ.symm.continuous.comp (continuous_subtype_val.comp hc)))
  · ext1 x
    apply Subtype.ext
    change A 0 (h 0 x : EuclideanSpace ℝ (Fin 4)) = x
    have hq00 : q 0 = p := by simp [hq, hp, h0]
    rw [hAapp, hq00, mul_inv_cancel₀ (fun hp0 => by simp [hp0] at hpn), one_mul,
      LinearIsometryEquiv.apply_symm_apply, h0]
    rfl
  · intro t
    apply Subtype.ext
    change A t (h t spherePole : EuclideanSpace ℝ (Fin 4)) = spherePole
    rw [hAapp]
    change φ (p * (q t)⁻¹ * q t) = spherePole
    rw [inv_mul_cancel_right₀ (hq0 t), hp, LinearIsometryEquiv.apply_symm_apply]

/-- An ambient isotopy of the 3-sphere all of whose homeomorphisms fix the pole restricts to an
ambient isotopy of `ℝ³`: if its end maps the image of `K` onto the image of `K'`, then `K` and
`K'` are ambient isotopic in `ℝ³`. -/
theorem ambientIsotopic_of_family_fixing_pole
    (g : unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hc : Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      g p.1 p.2)
    (h0 : g 0 = Homeomorph.refl _) (hpole : ∀ t, g t spherePole = spherePole)
    {K K' : Set (EuclideanSpace ℝ (Fin 3))} (h1 : g 1 '' (stereoInv '' K) = stereoInv '' K') :
    AmbientIsotopic K K' := by
  have hmiss : ∀ x : EuclideanSpace ℝ (Fin 3), stereoInv x ≠ spherePole := by
    intro x hx
    have hmem : spherePole ∈ Set.range stereoInv := ⟨x, hx⟩
    rw [range_stereoInv_eq_compl_pole] at hmem
    exact hmem rfl
  have hne : ∀ t x, g t (stereoInv x) ≠ spherePole := fun t x hx =>
    hmiss x ((g t).injective (hx.trans (hpole t).symm))
  have hpole' : ∀ t, (g t).symm spherePole = spherePole := fun t => by
    rw [Homeomorph.symm_apply_eq, hpole]
  have hne' : ∀ t x, (g t).symm (stereoInv x) ≠ spherePole := fun t x hx =>
    hmiss x ((g t).symm.injective (hx.trans (hpole' t).symm))
  have hind := isOpenEmbedding_stereoInv.isEmbedding.isInducing
  -- the homeomorphisms of `ℝ³` read off from the family
  let Ψ : unitInterval → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := fun t =>
    { toFun := fun x => stereoProj (g t (stereoInv x) : EuclideanSpace ℝ (Fin 4))
      invFun := fun x => stereoProj ((g t).symm (stereoInv x) : EuclideanSpace ℝ (Fin 4))
      left_inv := fun x => by
        simp only
        rw [stereoInv_stereoProj_of_ne_spherePole (hne t x), Homeomorph.symm_apply_apply,
          stereoProj_stereoInv]
      right_inv := fun x => by
        simp only
        rw [stereoInv_stereoProj_of_ne_spherePole (hne' t x), Homeomorph.apply_symm_apply,
          stereoProj_stereoInv]
      continuous_toFun := by
        rw [hind.continuous_iff]
        have h2 : (stereoInv ∘ fun x : EuclideanSpace ℝ (Fin 3) =>
            stereoProj (g t (stereoInv x) : EuclideanSpace ℝ (Fin 4))) =
            fun x => g t (stereoInv x) :=
          funext fun x => stereoInv_stereoProj_of_ne_spherePole (hne t x)
        rw [h2]
        exact (g t).continuous.comp continuous_stereoInv
      continuous_invFun := by
        rw [hind.continuous_iff]
        have h2 : (stereoInv ∘ fun x : EuclideanSpace ℝ (Fin 3) =>
            stereoProj ((g t).symm (stereoInv x) : EuclideanSpace ℝ (Fin 4))) =
            fun x => (g t).symm (stereoInv x) :=
          funext fun x => stereoInv_stereoProj_of_ne_spherePole (hne' t x)
        rw [h2]
        exact (g t).symm.continuous.comp continuous_stereoInv }
  have hΨ : ∀ t x, stereoInv (Ψ t x) = g t (stereoInv x) := fun t x =>
    stereoInv_stereoProj_of_ne_spherePole (hne t x)
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · rw [hind.continuous_iff]
    have h2 : (stereoInv ∘ fun p : unitInterval × EuclideanSpace ℝ (Fin 3) => Ψ p.1 p.2) =
        fun p => g p.1 (stereoInv p.2) := funext fun p => hΨ p.1 p.2
    rw [h2]
    exact hc.comp (continuous_fst.prodMk (continuous_stereoInv.comp continuous_snd))
  · ext1 x
    apply stereoInv_injective
    rw [hΨ, h0]
    rfl
  · apply stereoInv_injective.image_injective
    rw [← h1, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => hΨ 1 x

/-- If the image in the 3-sphere of a subset `K` of `ℝ³` is ambient isotopic, in the sphere, to
the image of a polygonal knot, then `K` is ambient isotopic in `ℝ³` to a polygonal knot.  The
isotopy of the sphere is made to fix the pole; its end then differs from the given one by a
linear isometry of `ℝ⁴`, which carries a smooth knot near the polygon to a smooth knot that
misses the pole, and a smooth knot of `ℝ³` is ambient isotopic in `ℝ³` to an inscribed
polygon. -/
theorem IsPolygonal.exists_ambientIsotopic_of_image_stereoInv
    {K P₀ : Set (EuclideanSpace ℝ (Fin 3))} (hP₀ : IsPolygonal P₀)
    (h : AmbientIsotopic (stereoInv '' K) (stereoInv '' P₀)) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonal P ∧ AmbientIsotopic K P := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hmissK : ∀ x : EuclideanSpace ℝ (Fin 3), stereoInv x ≠ spherePole := by
    intro x hx
    have hmem : spherePole ∈ Set.range stereoInv := ⟨x, hx⟩
    rw [range_stereoInv_eq_compl_pole] at hmem
    exact hmem rfl
  -- an isotopy of the sphere from the image of `K` to a smooth knot, made to fix the pole
  obtain ⟨k, hk⟩ := hP₀.exists_link_ambientIsotopic
  obtain ⟨f, fc, f0, f1⟩ := h.trans hk
  obtain ⟨A, g, gc, g0, gpole, g1⟩ := exists_family_fixing_pole f fc f0
  have hcar : (k.toSphere.rotate A).carrier = g 1 '' (stereoInv '' K) := by
    rw [Link.carrier_rotate, ← f1, Set.image_image]
    exact Set.image_congr fun x _ => Subtype.ext (g1 x).symm
  -- the turned smooth knot misses the pole, so it comes from a smooth knot of `ℝ³`
  have hmiss : ∀ i t, k.toSphere.rotate A i t ≠ spherePole := by
    intro i t hpole
    have hmem : spherePole ∈ (k.toSphere.rotate A).carrier :=
      hpole ▸ Link.mem_carrier.2 ⟨i, t, rfl⟩
    rw [hcar] at hmem
    obtain ⟨y, ⟨x, -, rfl⟩, hy⟩ := hmem
    exact hmissK x ((g 1).injective (hy.trans (gpole 1).symm))
  obtain ⟨k', hk', -⟩ := (k.toSphere.rotate A).exists_toSphere_eq hmiss
  have hiso : AmbientIsotopic K k'.carrier :=
    ambientIsotopic_of_family_fixing_pole g gc g0 gpole
      (by rw [← Link.carrier_toSphere, hk', hcar])
  -- a smooth knot of `ℝ³` is ambient isotopic in `ℝ³` to an inscribed polygon
  obtain ⟨n, v, Ψ, hinj, hc, h0, -, himg⟩ :=
    exists_family_image_range_eq_polygonPath (γ := k' 0) Real.two_pi_pos
      ((k'.contDiff 0).of_le (by simp)) (k'.periodic 0) (k'.deriv_ne_zero 0)
      (fun s t h => (k'.injective h).2)
  have hcar' : k'.carrier = Set.range (k' 0) := by
    ext x
    rw [Link.mem_carrier]
    exact ⟨fun ⟨i, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim i 0]⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  exact ⟨_, ⟨n, v, hinj, rfl⟩, hiso.trans ⟨Ψ, hc, h0, by rw [hcar', himg]⟩⟩

end Knot
