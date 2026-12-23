import Canon.Lemmas.Hyperbolic.Rigidity.Lines
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Boundary points of the upper half-space and two kinds of isometries

The boundary of `Uⁿ⁺¹` is `ℝⁿ ∪ {∞}`, with the filters of the points of `Uⁿ⁺¹` tending to each
boundary point.

* `Hyperbolic.HalfSpaceModel.boundaryNhds`: those filters, nontrivial and pairwise disjoint.
* `Hyperbolic.HalfSpaceModel.similarity`: the isometry `(a, r) ↦ (s L a + b, s r)`.
* `Hyperbolic.HalfSpaceModel.horiz_inversion`: the inversion in coordinates.
-/

open Filter Topology Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The filter of the points of the upper half-space that tend to a boundary point: the vectors
`(horiz x, height x)` tend to `(a, 0)`, or leave every bounded set. -/
def boundaryNhds (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) : Filter (HalfSpaceModel n) :=
  comap (fun x : HalfSpaceModel n => ((x.1 : EuclideanSpace ℝ (Fin (n + 1))) : OnePoint _))
    (𝓝 (ξ.map fun a => joinCoord a 0))

/-- The vector with coordinates `(a, r)` depends continuously on them. -/
theorem continuous_joinCoord :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => joinCoord p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp
    (Continuous.finSnoc (A := fun _ : Fin (n + 1) => ℝ)
      (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.1.ofLp)
      ((PiLp.continuous_ofLp 2 _).comp continuous_fst) continuous_snd)

/-- The horizontal coordinate is continuous. -/
theorem continuous_horiz : Continuous (horiz : HalfSpaceModel n → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (EuclideanSpace.proj i.castSucc).continuous.comp continuous_subtype_val)

/-- The filter of a finite boundary point is pulled back from the ambient space. -/
theorem boundaryNhds_coe (a : EuclideanSpace ℝ (Fin n)) :
    boundaryNhds (a : OnePoint _) = comap (fun x : HalfSpaceModel n => x.1) (𝓝 (joinCoord a 0)) := by
  rw [boundaryNhds, OnePoint.map_some,
    show (fun x : HalfSpaceModel n => ((x.1 : EuclideanSpace ℝ (Fin (n + 1))) : OnePoint _)) =
      OnePoint.some ∘ (fun x : HalfSpaceModel n => x.1) from rfl,
    ← comap_comap, ← OnePoint.isOpenEmbedding_coe.isInducing.nhds_eq_comap]

/-- The filter of `∞` is pulled back from the complements of bounded sets. -/
theorem boundaryNhds_infty :
    boundaryNhds (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin n))) =
      comap (fun x : HalfSpaceModel n => ‖x.1‖) atTop := by
  rw [boundaryNhds, OnePoint.map_infty,
    show (fun x : HalfSpaceModel n => ((x.1 : EuclideanSpace ℝ (Fin (n + 1))) : OnePoint _)) =
      OnePoint.some ∘ (fun x : HalfSpaceModel n => x.1) from rfl,
    ← comap_comap, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
    ← comap_norm_atTop.trans Metric.cobounded_eq_cocompact, comap_comap]
  rfl

/-- Tending to a finite boundary point, in coordinates. -/
theorem tendsto_boundaryNhds_coe {α : Type*} {l : Filter α} {f : α → HalfSpaceModel n}
    {a : EuclideanSpace ℝ (Fin n)} :
    Tendsto f l (boundaryNhds (a : OnePoint _)) ↔
      Tendsto (fun t => horiz (f t)) l (𝓝 a) ∧ Tendsto (fun t => (f t).height) l (𝓝 0) := by
  rw [boundaryNhds_coe, tendsto_comap_iff]
  constructor
  · intro h1
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
        (WithLp.toLp 2 fun i : Fin n => v i.castSucc : EuclideanSpace ℝ (Fin n)) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous)
    refine ⟨?_, ?_⟩
    · have h2 := (hc.tendsto _).comp h1
      rw [show (WithLp.toLp 2 fun i : Fin n => joinCoord a 0 i.castSucc :
        EuclideanSpace ℝ (Fin n)) = a by ext i; simp] at h2
      exact h2
    · have h2 :=
        ((EuclideanSpace.proj (Fin.last n)).continuous.tendsto (joinCoord a (0 : ℝ))).comp h1
      rw [show (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
        (joinCoord a 0) = 0 from joinCoord_last a 0] at h2
      exact h2
  · rintro ⟨h1, h2⟩
    exact ((continuous_joinCoord.tendsto (a, (0 : ℝ))).comp (h1.prodMk_nhds h2)).congr
      fun t => (coe_eq_joinCoord (f t)).symm

/-- Tending to `∞` means that the norm tends to infinity. -/
theorem tendsto_boundaryNhds_infty {α : Type*} {l : Filter α} {f : α → HalfSpaceModel n} :
    Tendsto f l (boundaryNhds OnePoint.infty) ↔ Tendsto (fun t => ‖(f t).1‖) l atTop := by
  rw [boundaryNhds_infty, tendsto_comap_iff]
  rfl

/-- The boundary points are approached from the half-space. -/
instance boundaryNhds_neBot (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    (boundaryNhds ξ).NeBot := by
  induction ξ using OnePoint.rec with
  | infty =>
    have h : Tendsto (fun k : ℕ => mk' (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) (by positivity))
        atTop (boundaryNhds OnePoint.infty) := tendsto_boundaryNhds_infty.2 <|
      tendsto_atTop_mono (fun k => by
        have := height_le_rad 0 (mk' (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) (by positivity))
        rw [height_mk', rad_zero] at this
        linarith) tendsto_natCast_atTop_atTop
    exact h.neBot
  | coe a =>
    have h : Tendsto (fun k : ℕ => mk' a (1 / ((k : ℝ) + 1)) (by positivity)) atTop
        (boundaryNhds (a : OnePoint _)) := tendsto_boundaryNhds_coe.2
      ⟨by simp, by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))⟩
    exact h.neBot

/-- A map cannot tend to two different boundary points. -/
theorem eq_of_tendsto_boundaryNhds {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → HalfSpaceModel n} {ξ η : OnePoint (EuclideanSpace ℝ (Fin n))}
    (h₁ : Tendsto f l (boundaryNhds ξ)) (h₂ : Tendsto f l (boundaryNhds η)) : ξ = η := by
  have h := tendsto_nhds_unique (tendsto_comap_iff.1 h₁) (tendsto_comap_iff.1 h₂)
  exact Option.map_injective
    (fun a b hab => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
      (WithLp.toLp 2 fun i : Fin n => v i.castSucc : EuclideanSpace ℝ (Fin n))) hab) h

/-- The similarity `(a, r) ↦ (s L a + b, s r)`, an isometry of the upper half-space. -/
def similarity (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) : HalfSpaceModel n ≃ᵢ HalfSpaceModel n where
  toFun x := mk' (s • L (horiz x) + b) (s * x.height) (mul_pos hs x.2)
  invFun x := mk' (L.symm (s⁻¹ • (horiz x - b))) (s⁻¹ * x.height) (mul_pos (inv_pos.2 hs) x.2)
  left_inv x := ext_horiz (by simp [hs.ne']) (by simp [hs.ne'])
  right_inv x := ext_horiz (by simp [hs.ne']) (by simp [hs.ne'])
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    refine Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
    rw [cosh_dist_horiz, cosh_dist_horiz]
    simp only [horiz_mk', height_mk', add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
      L.norm_map, Real.norm_eq_abs, abs_of_pos hs, ← mul_sub, mul_pow]
    have := height_pos' x
    have := height_pos' y
    field_simp

/-- The horizontal coordinate of the image under a similarity. -/
@[simp] theorem horiz_similarity (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n) :
    horiz (similarity s hs L b x) = s • L (horiz x) + b :=
  horiz_mk' _ _ (mul_pos hs x.2)

/-- The height of the image under a similarity. -/
@[simp] theorem height_similarity (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n) :
    (similarity s hs L b x).height = s * x.height :=
  height_mk' (s • L (horiz x) + b) _ (mul_pos hs x.2)

/-- A similarity multiplies the distances from the boundary points. -/
theorem rad_similarity (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n) :
    rad b (similarity s hs L b x) = s * ‖x.1‖ := by
  refine (sq_eq_sq₀ (rad_pos _ _).le (mul_nonneg hs.le (norm_nonneg _))).1 ?_
  rw [rad_sq, horiz_similarity, height_similarity, add_sub_cancel_right, norm_smul, L.norm_map,
    norm_of_nonneg hs.le, mul_pow, mul_pow, mul_pow, ← mul_add, ← rad_zero, rad_sq, sub_zero]

/-- The horizontal translation is a similarity. -/
theorem horizTranslation_eq_similarity (a : EuclideanSpace ℝ (Fin n)) :
    horizTranslation a = similarity 1 one_pos (.refl ℝ _) a :=
  IsometryEquiv.ext fun x => ext_horiz (by simp [horiz_horizTranslation])
    (by simp [height_horizTranslation])

/-- The inverse of a similarity. -/
theorem similarity_symm (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) :
    (similarity s hs L b).symm = similarity s⁻¹ (inv_pos.2 hs) L.symm (-(s⁻¹ • L.symm b)) :=
  IsometryEquiv.ext fun x => by
    rw [IsometryEquiv.symm_apply_eq]
    exact ext_horiz (by simp [smul_add, hs.ne']) (by simp [hs.ne'])

/-- The horizontal coordinate of the inverted point. -/
theorem horiz_inversion (x : HalfSpaceModel n) :
    horiz (inversion x) = (‖x.1‖ ^ 2)⁻¹ • horiz x := by
  ext i
  simp [horiz, inversion_apply_coe]

/-- The norm of the inverted point. -/
theorem norm_inversion (x : HalfSpaceModel n) : ‖(inversion x).1‖ = ‖x.1‖⁻¹ := by
  have := norm_coe_pos x
  rw [inversion_apply_coe, norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp

end Hyperbolic.HalfSpaceModel
