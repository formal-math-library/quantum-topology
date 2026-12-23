/-
Limits of bounded families of isometries of the upper half-space, on the boundary.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryAction

/-!
# Limits of the boundary actions of a bounded family of isometries

For a boundary point `ξ` the ratio `cosh d(x, y) / cosh d(e, y)`, with `e` the point over the
origin at height one, has a limit as `y` tends to `ξ`. It is continuous in `(ξ, x)`, equivariant
and determines `ξ`, so the boundary actions of a bounded family of isometries tend along an
ultrafilter to the boundary action of the pointwise limit.

* `Hyperbolic.HalfSpaceModel.boundaryRatio`: the limit of that ratio.
* `Hyperbolic.HalfSpaceModel.exists_tendsto_boundaryMap_of_bounded`: the limit isometry.
-/

open Filter Topology Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The limit of `cosh d(x, y) / cosh d(e, y)` as `y` tends to the boundary point `ξ`. -/
def boundaryRatio (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) (x : HalfSpaceModel n) : ℝ :=
  Option.elim ξ x.height⁻¹ fun a => rad a x ^ 2 / ((‖a‖ ^ 2 + 1) * x.height)

@[simp] theorem boundaryRatio_infty (x : HalfSpaceModel n) :
    boundaryRatio OnePoint.infty x = x.height⁻¹ := rfl

@[simp] theorem boundaryRatio_coe (a : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n) :
    boundaryRatio (a : OnePoint _) x = rad a x ^ 2 / ((‖a‖ ^ 2 + 1) * x.height) := rfl

theorem boundaryRatio_pos (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) (x : HalfSpaceModel n) :
    0 < boundaryRatio ξ x := by
  have := height_pos' x
  induction ξ using OnePoint.rec with
  | infty => simpa using this
  | coe a =>
    have := rad_pos a x
    simp only [boundaryRatio_coe]
    positivity

/-- The ratio is one at the base point. -/
@[simp] theorem boundaryRatio_base (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    boundaryRatio ξ (mk' 0 1 one_pos) = 1 := by
  induction ξ using OnePoint.rec with
  | infty => simp
  | coe a =>
    simp only [boundaryRatio_coe, rad_sq, horiz_mk', height_mk', zero_sub, norm_neg, mul_one,
      one_pow]
    exact div_self (by positivity)

/-- The defining limit of `boundaryRatio`. -/
theorem tendsto_boundaryRatio (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) (x : HalfSpaceModel n) :
    Tendsto (fun y => cosh (dist x y) / cosh (dist (mk' 0 1 one_pos) y)) (boundaryNhds ξ)
      (𝓝 (boundaryRatio ξ x)) := by
  induction ξ using OnePoint.rec with
  | infty =>
    simpa using tendsto_cosh_dist_div (tendsto_boundaryNhds_infty.1 tendsto_id) x
      (mk' (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos)
  | coe a =>
    have hh := tendsto_height_boundaryNhds a
    have hv := tendsto_horiz_boundaryNhds a
    have key : ∀ z : HalfSpaceModel n,
        Tendsto (fun y => cosh (dist z y) * (2 * y.height)) (boundaryNhds (a : OnePoint _))
          (𝓝 (rad a z ^ 2 / z.height)) := fun z => by
      have hz := height_pos' z
      have h : Tendsto (fun y : HalfSpaceModel n => 2 * y.height +
          (‖horiz z - horiz y‖ ^ 2 + (z.height - y.height) ^ 2) / z.height)
          (boundaryNhds (a : OnePoint _)) (𝓝 (rad a z ^ 2 / z.height)) := by
        simpa [rad_sq] using (hh.const_mul 2).add
          (((((tendsto_const_nhds (x := horiz z)).sub hv).norm.pow 2).add
            (((tendsto_const_nhds (x := z.height)).sub hh).pow 2)).div_const z.height)
      refine h.congr fun y => ?_
      have := height_pos' y
      rw [cosh_dist_horiz]
      field_simp
    have h := (key x).div (key (mk' 0 1 one_pos)) (by
      have := rad_pos a (mk' (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos)
      have := height_pos' (mk' (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos)
      positivity)
    convert h.congr fun y => ?_ using 2
    · simp only [boundaryRatio_coe, rad_sq a (mk' 0 1 one_pos), horiz_mk', height_mk', zero_sub,
        norm_neg, one_pow, div_one]
      rw [div_div, mul_comm]
    · have := height_pos' y
      simp only [Pi.div_apply]
      field_simp

/-- The ratio is equivariant. -/
theorem boundaryRatio_boundaryMap (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) (x : HalfSpaceModel n) :
    boundaryRatio (boundaryMap g ξ) (g x) /
      boundaryRatio (boundaryMap g ξ) (g (mk' 0 1 one_pos)) = boundaryRatio ξ x := by
  have h := ((tendsto_boundaryRatio (boundaryMap g ξ) (g x)).div
    (tendsto_boundaryRatio (boundaryMap g ξ) (g (mk' 0 1 one_pos)))
    (boundaryRatio_pos _ _).ne').comp (tendsto_boundaryMap g ξ)
  refine tendsto_nhds_unique h ((tendsto_boundaryRatio ξ x).congr fun y => ?_)
  simp only [Function.comp_apply, Pi.div_apply, g.isometry.dist_eq]
  have := cosh_pos (dist (mk' (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos) (g y))
  field_simp

/-- The ratio is continuous in the boundary point and the point. -/
theorem continuous_boundaryRatio :
    Continuous fun p : OnePoint (EuclideanSpace ℝ (Fin n)) × HalfSpaceModel n =>
      boundaryRatio p.1 p.2 := by
  have hcoe : ∀ (a : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n),
      ContinuousAt (fun p : OnePoint (EuclideanSpace ℝ (Fin n)) × HalfSpaceModel n =>
        boundaryRatio p.1 p.2) ((a : OnePoint _), x) := fun a x => by
    refine ((OnePoint.isOpenEmbedding_coe.prodMap IsOpenEmbedding.id).continuousAt_iff
      (x := (a, x))).1 ?_
    have hh : Continuous fun x : HalfSpaceModel n => x.height :=
      (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val
    have h : Continuous fun p : EuclideanSpace ℝ (Fin n) × HalfSpaceModel n =>
        (‖horiz p.2 - p.1‖ ^ 2 + p.2.height ^ 2) / ((‖p.1‖ ^ 2 + 1) * p.2.height) := by
      refine Continuous.div ((((continuous_horiz.comp continuous_snd).sub continuous_fst).norm.pow
        2).add ((hh.comp continuous_snd).pow 2))
        (((continuous_fst.norm.pow 2).add continuous_const).mul (hh.comp continuous_snd))
        fun p => ?_
      have := height_pos' p.2
      positivity
    exact (h.congr fun p => by simp [rad_sq]).continuousAt
  refine continuous_iff_continuousAt.2 fun ⟨ξ, x⟩ => ?_
  induction ξ using OnePoint.rec with
  | coe a => exact hcoe a x
  | infty =>
    have he : inversion (mk' (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos) = mk' 0 1 one_pos := by
      have h1 : ‖(mk' (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos).1‖ ^ 2 = 1 := by
        rw [← rad_zero, rad_sq, horiz_mk', height_mk']
        simp
      exact ext_horiz (by simp [horiz_inversion]) (by simp [height_inversion, h1])
    have hi : ∀ (ζ : OnePoint (EuclideanSpace ℝ (Fin n))) (y : HalfSpaceModel n),
        boundaryRatio (boundaryMap inversion ζ) (inversion y) = boundaryRatio ζ y := fun ζ y => by
      simpa [he] using boundaryRatio_boundaryMap inversion ζ y
    have h := (hcoe 0 (inversion x))
    rw [← boundaryMap_inversion_infty] at h
    exact (h.comp (f := fun p : OnePoint (EuclideanSpace ℝ (Fin n)) × HalfSpaceModel n =>
      (boundaryMap inversion p.1, inversion p.2)) (x := (OnePoint.infty, x))
      (((continuous_boundaryMap inversion).comp continuous_fst).prodMk
        (inversion.continuous.comp continuous_snd)).continuousAt).congr
      (.of_forall fun p => hi p.1 p.2)

/-- The ratio determines the boundary point. -/
theorem eq_of_boundaryRatio_eq {ξ η : OnePoint (EuclideanSpace ℝ (Fin n))}
    (h : ∀ x, boundaryRatio ξ x = boundaryRatio η x) : ξ = η := by
  have aux : ∀ a : EuclideanSpace ℝ (Fin n),
      ¬ ∀ x, boundaryRatio OnePoint.infty x =
        boundaryRatio (a : OnePoint (EuclideanSpace ℝ (Fin n))) x := fun a ha => by
    have h1 := ha (mk' a 1 one_pos)
    have h2 := ha (mk' a 2 two_pos)
    simp only [boundaryRatio_infty, boundaryRatio_coe, rad_sq, horiz_mk', height_mk', sub_self,
      norm_zero] at h1 h2
    field_simp at h1 h2
    linarith
  induction ξ using OnePoint.rec with
  | infty =>
    induction η using OnePoint.rec with
    | infty => rfl
    | coe b => exact (aux b h).elim
  | coe a =>
    induction η using OnePoint.rec with
    | infty => exact (aux a fun x => (h x).symm).elim
    | coe b =>
      have h1 := h (mk' a 1 one_pos)
      have h2 := h (mk' a 2 two_pos)
      simp only [boundaryRatio_coe, rad_sq, horiz_mk', height_mk', sub_self, norm_zero] at h1 h2
      field_simp at h1 h2
      have h3 : ‖a - b‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a - b‖]
      rw [sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))]

/-- Along an ultrafilter a bounded family of isometries has the boundary action of an isometry
as the limit of the boundary actions. -/
theorem exists_tendsto_boundaryMap_of_bounded {ι : Type*} (U : Ultrafilter ι)
    (g : ι → HalfSpaceModel n ≃ᵢ HalfSpaceModel n) {R : ℝ}
    (hb : ∀ᶠ t in (U : Filter ι), dist (g t (mk' 0 1 one_pos)) (mk' 0 1 one_pos) ≤ R) :
    ∃ g₀ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ ξ,
      Tendsto (fun t => boundaryMap (g t) ξ) U (𝓝 (boundaryMap g₀ ξ)) := by
  set e : HalfSpaceModel n := mk' 0 1 one_pos
  have hlim : ∀ (f : ι → HalfSpaceModel n) (C : ℝ), (∀ᶠ t in (U : Filter ι), dist (f t) e ≤ C) →
      ∃ y, Tendsto f U (𝓝 y) := fun f C hC => by
    obtain ⟨y, -, hy⟩ := (isCompact_closedBall e C).ultrafilter_le_nhds (U.map f) (by
      rw [le_principal_iff]
      exact hC)
    exact ⟨y, hy⟩
  choose G hG using fun x => hlim (fun t => g t x) (dist x e + R) (hb.mono fun t ht => by
    have := dist_triangle (g t x) (g t e) e
    rw [(g t).isometry.dist_eq] at this
    linarith)
  choose G' hG' using fun x => hlim (fun t => (g t).symm x) (dist x e + R) (hb.mono fun t ht => by
    have h := ((g t).isometry.dist_eq ((g t).symm x) e).symm
    rw [(g t).apply_symm_apply] at h
    have := dist_triangle x e (g t e)
    rw [dist_comm e] at this
    linarith)
  have hGi : Isometry G := Isometry.of_dist_eq fun x y =>
    tendsto_nhds_unique ((hG x).dist (hG y))
      (tendsto_const_nhds.congr fun t => ((g t).isometry.dist_eq x y).symm)
  have hright : ∀ y, G (G' y) = y := fun y =>
    tendsto_nhds_unique (hG (G' y)) (tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 (hG' y)).congr fun t => by
        rw [dist_comm, ← (g t).isometry.dist_eq, (g t).apply_symm_apply]))
  let g₀ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n :=
    ⟨⟨G, G', fun x => hGi.injective (hright (G x)), hright⟩, hGi⟩
  refine ⟨g₀, fun ξ => ?_⟩
  obtain ⟨η, -, hη⟩ := isCompact_univ.ultrafilter_le_nhds
    (U.map fun t => boundaryMap (g t) ξ) (by simp)
  have hη' : Tendsto (fun t => boundaryMap (g t) ξ) U (𝓝 η) := hη
  have hB : ∀ x, boundaryRatio η (G x) / boundaryRatio η (G e) = boundaryRatio ξ x := fun x =>
    tendsto_nhds_unique
      (((continuous_boundaryRatio.tendsto (η, G x)).comp (hη'.prodMk_nhds (hG x))).div
        ((continuous_boundaryRatio.tendsto (η, G e)).comp (hη'.prodMk_nhds (hG e)))
        (boundaryRatio_pos _ _).ne')
      (tendsto_const_nhds.congr fun t => (boundaryRatio_boundaryMap (g t) ξ x).symm)
  suffices η = boundaryMap g₀ ξ by rwa [← this]
  refine eq_of_boundaryRatio_eq fun y => ?_
  have h : ∀ y, boundaryRatio η y / boundaryRatio η (G e) =
      boundaryRatio (boundaryMap g₀ ξ) y / boundaryRatio (boundaryMap g₀ ξ) (G e) := fun y => by
    rw [← hright y, hB]
    exact (boundaryRatio_boundaryMap g₀ ξ (G' y)).symm
  have h0 := h e
  simp only [e, boundaryRatio_base, one_div, inv_inj] at h0
  have h1 := h y
  rwa [h0, div_left_inj' (boundaryRatio_pos _ _).ne'] at h1

end Hyperbolic.HalfSpaceModel

end
