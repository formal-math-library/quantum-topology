/-
The framed oriented surface of the model of a fold.
-/
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.TwoHandle.FoldModel

/-!
# The surface of the model of a fold

A diffeomorphism of `ℝ⁴` carries the flat disc onto the part `x₀ ≥ -12/5` of the straightened
paraboloid.  This gives it an orientation and the framing `fieldLength • e₃`.  On the straight
bands the positive bases are read off from the rays and the circles.

## Main definitions and results

* `Lasagna.FoldModel.discMap`: the diffeomorphism.
* `Lasagna.FoldModel.exists_foldSurface`: the surface with its framing and positive bases.
* `Lasagna.FoldModel.mem_bandFrames`: (ray, circle) is positive on the bands.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Knot

noncomputable section

namespace Lasagna.FoldModel

open FoldProfile

/-- The diffeomorphism that carries the flat disc onto the model. -/
def discMap : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space where
  toFun q := stretchMap !₂[q 3 + 13 / 5 - 5 * (q 0 ^ 2 + q 1 ^ 2), q 0, q 1, q 2]
  invFun x := !₂[unstretchMap x 1, unstretchMap x 2, unstretchMap x 3,
    unstretchMap x 0 - 13 / 5 + 5 * (unstretchMap x 1 ^ 2 + unstretchMap x 2 ^ 2)]
  left_inv q := by
    simp only [unstretchMap_stretchMap]
    ext i
    fin_cases i <;> simp
    ring
  right_inv x := by
    have h : (!₂[unstretchMap x 0, unstretchMap x 1, unstretchMap x 2, unstretchMap x 3] :
        Space) = unstretchMap x := by
      ext i
      fin_cases i <;> simp
    conv_rhs => rw [← stretchMap_unstretchMap x, ← h]
    refine congrArg stretchMap ?_
    ext i
    fin_cases i <;> simp
    ring
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_stretchMap.comp (by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop))
  contMDiff_invFun := by
    refine contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun i => ?_)
    have h : ∀ j, ContDiff ℝ ∞ fun x : Space => unstretchMap x j :=
      contDiff_euclidean.1 contDiff_unstretchMap
    fin_cases i
    · simpa using h 1
    · simpa using h 2
    · simpa using h 3
    · simpa using ((h 0).sub contDiff_const).add (contDiff_const.mul (((h 1).pow 2).add ((h 2).pow 2)))

/-- The image of a point of the flat plane. -/
theorem discMap_plane (y : EuclideanSpace ℝ (Fin 2)) :
    discMap (FlatDisc.plane y) =
      !₂[13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2), stretch (13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2)) * y 0,
        stretch (13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2)) * y 1, 0] := by
  show stretchMap _ = _
  rw [FlatDisc.plane_apply]
  ext i
  fin_cases i <;> simp [stretchMap]

/-- The disc goes onto the part `x₀ ≥ -12/5` of the surface. -/
theorem discMap_image :
    discMap '' (FlatDisc.plane '' closedBall 0 1) = {x | x ∈ surface ∧ -12 / 5 ≤ x 0} := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy2 : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
      have h := mem_closedBall_zero_iff.1 hy
      have e : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [norm_nonneg y]
    rw [discMap_plane]
    refine ⟨⟨by simp, ?_⟩, by simp; linarith⟩
    simp [radiusSq]
    ring
  · rintro ⟨⟨h3, hr⟩, hx0⟩
    have hs := (stretch_pos (x 0)).ne'
    set y : EuclideanSpace ℝ (Fin 2) := !₂[x 1 / stretch (x 0), x 2 / stretch (x 0)] with hy
    have hsum : y 0 ^ 2 + y 1 ^ 2 = (13 / 5 - x 0) / 5 := by
      simp [hy, div_pow, ← add_div, hr, radiusSq, hs]
    have hx : 13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2) = x 0 := by rw [hsum]; ring
    refine ⟨_, ⟨y, mem_closedBall_zero_iff.2 ?_, rfl⟩, ?_⟩
    · have e : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [norm_nonneg y]
    · rw [discMap_plane, hx]
      ext i
      fin_cases i <;> simp [hy, h3, mul_div_cancel₀ _ hs]

/-- The differential of the map on `e₂` at a point of the plane is `fieldLength • e₃`. -/
theorem tangentMap_discMap_normal (y : EuclideanSpace ℝ (Fin 2)) :
    tangentMap (𝓡 4) (𝓡 4) discMap ⟨FlatDisc.plane y, FlatDisc.normalVector⟩ =
      ⟨discMap (FlatDisc.plane y), fieldLength • EuclideanSpace.single 3 1⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 4) (𝓡 4) discMap _ FlatDisc.normalVector = _
  rw [mfderiv_eq_fderiv]
  have hd : DifferentiableAt ℝ discMap (FlatDisc.plane y) :=
    (contMDiff_iff_contDiff.1 discMap.contMDiff).differentiable (by simp) _
  have hline : HasDerivAt (fun s : ℝ => FlatDisc.plane y + s • FlatDisc.normalVector)
      FlatDisc.normalVector 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const FlatDisc.normalVector).const_add
      (FlatDisc.plane y)
  have h1 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
    (by simpa using hd.hasFDerivAt) hline
  refine h1.unique ?_
  have h2 : HasDerivAt (fun s : ℝ => discMap (FlatDisc.plane y) +
      s • (fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
      (fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).const_add (discMap (FlatDisc.plane y))
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show stretchMap _ = _
  rw [discMap_plane, FlatDisc.plane_apply]
  ext i
  fin_cases i <;> simp [stretchMap, FlatDisc.normalVector]; ring

/-- **The surface of the model**: the part `x₀ ≥ -12/5` of the surface of revolution, framed by
`fieldLength • e₃`, its positive bases the images of those of the flat disc. -/
theorem exists_foldSurface : ∃ S : Surface (𝓡 4) Space,
    S.carrier = {x | x ∈ surface ∧ -12 / 5 ≤ x 0} ∧
    S.boundary ⊆ {x | x 0 = -12 / 5} ∧
    S.normal = (fun x : Space => (⟨x, fieldLength • EuclideanSpace.single 3 1⟩ :
      TangentBundle (𝓡 4) Space)) '' S.carrier ∧
    S.frames =
      Prod.map (tangentMap (𝓡 4) (𝓡 4) discMap) (tangentMap (𝓡 4) (𝓡 4) discMap) ''
        FlatDisc.discFrames := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) SeifertSurface.Hemisphere.Hemi :=
    SeifertSurface.Hemisphere.hemiChartedSpace
  have : IsManifold (𝓡∂ 2) ∞ SeifertSurface.Hemisphere.Hemi :=
    SeifertSurface.Hemisphere.hemiIsManifold
  let S₀ : Surface (𝓡 4) Space :=
    { carrier := range FlatDisc.disc
      boundary := FlatDisc.disc '' (𝓡∂ 2).boundary Kirby.UnknotZeroTrace.Disc
      frames := FlatDisc.discFrames
      normal := range FlatDisc.discField
      exists_parametrization' := ⟨Kirby.UnknotZeroTrace.Disc, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, Kirby.UnknotZeroTrace.Disc.orientation,
        FlatDisc.disc, FlatDisc.discField, FlatDisc.contMDiff_disc, FlatDisc.disc_injective,
        FlatDisc.mfderiv_disc_injective, FlatDisc.contMDiff_discField, fun _ => rfl,
        FlatDisc.discField_ne, rfl, rfl, FlatDisc.frames_eq.symm, rfl⟩ }
  have hr : range FlatDisc.disc = FlatDisc.plane '' closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.val, mem_closedBall_zero_iff.2 (Kirby.UnknotZeroTrace.Disc.norm_val_le s), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Kirby.UnknotZeroTrace.Disc.mk y (mem_closedBall_zero_iff.1 hy),
        congrArg FlatDisc.plane (Kirby.UnknotZeroTrace.Disc.val_mk _ _)⟩
  refine ⟨S₀.push discMap, ?_, ?_, ?_, rfl⟩
  · show discMap '' range FlatDisc.disc = _
    rw [hr, discMap_image]
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hn : ‖s.val‖ = 1 := (Kirby.UnknotZeroTrace.Disc.norm_val_eq_one_iff s).2 hs
    have e : ‖s.val‖ ^ 2 = s.val 0 ^ 2 + s.val 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    show discMap (FlatDisc.plane s.val) 0 = _
    rw [discMap_plane, hn] at *
    simp
    linarith
  · show tangentMap (𝓡 4) (𝓡 4) discMap '' range FlatDisc.discField = _ '' (discMap '' range _)
    rw [← range_comp, ← range_comp, ← range_comp]
    exact congrArg range (funext fun s => tangentMap_discMap_normal s.val)

/-- The velocity of a circle of the surface, pulled back to the plane. -/
private theorem fderiv_discMap_rotate {x : Space} (h3 : x 3 = 0) (y : EuclideanSpace ℝ (Fin 2))
    (hxy : discMap (FlatDisc.plane y) = x) (u : ℝ) :
    fderiv ℝ discMap (FlatDisc.plane y) (FlatDisc.plane (u • !₂[-y 1, y 0])) =
      u • !₂[0, -x 2, x 1, 0] := by
  have hd : HasFDerivAt discMap (fderiv ℝ discMap (FlatDisc.plane y)) (FlatDisc.plane y) :=
    ((contMDiff_iff_contDiff.1 discMap.contMDiff).differentiable (by simp) _).hasFDerivAt
  set J : EuclideanSpace ℝ (Fin 2) := !₂[-y 1, y 0] with hJ
  set V : Space := !₂[0, -x 2, x 1, 0]
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (u * t) • y + Real.sin (u * t) • J) (u • J) 0 := by
    have ha : HasDerivAt (fun t : ℝ => u * t) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul u
    simpa using (ha.cos.smul_const y).fun_add (ha.sin.smul_const J)
  have h1 : HasDerivAt
      (fun t : ℝ => discMap (FlatDisc.plane (Real.cos (u * t) • y + Real.sin (u * t) • J)))
      (fderiv ℝ discMap (FlatDisc.plane y) (FlatDisc.plane (u • J))) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by simpa using hd)
      (FlatDisc.plane.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcos)
  have h2 : HasDerivAt (fun t : ℝ => x + ((Real.cos (u * t) - 1) • (!₂[0, x 1, x 2, 0] : Space) +
      Real.sin (u * t) • V)) (u • V) 0 := by
    have ha : HasDerivAt (fun t : ℝ => u * t) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul u
    simpa using (((ha.cos.sub_const 1).smul_const (!₂[0, x 1, x 2, 0] : Space)).fun_add
      (ha.sin.smul_const V)).const_add x
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  have hn : ((Real.cos (u * t) • y + Real.sin (u * t) • J) 0) ^ 2 +
      ((Real.cos (u * t) • y + Real.sin (u * t) • J) 1) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    simp [hJ]
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.cos_sq_add_sin_sq (u * t)
  show discMap _ = _
  rw [discMap_plane, hn]
  subst hxy
  rw [discMap_plane] at *
  ext i
  fin_cases i <;> simp [hJ, V, discMap_plane] <;> ring

/-- On the straight bands a vector along the ray from the centre of the side followed by the
velocity of a circle run backwards on the side `true`, forwards on the other, is a positive basis
of the surface. -/
theorem mem_bandFrames {x : Space} (hx : x ∈ surface) (b : Bool)
    (hb : (if b then x 0 else -x 0) ∈ Ioo (29 / 50 : ℝ) (43 / 50)) {c : ℝ} (hc : 0 < c) {u : ℝ}
    (hu : if b then u < 0 else 0 < u) :
    ((⟨x, c • (x - splitCentre b)⟩ : TangentBundle (𝓡 4) Space),
      (⟨x, u • !₂[0, -x 2, x 1, 0]⟩ : TangentBundle (𝓡 4) Space)) ∈
      Prod.map (tangentMap (𝓡 4) (𝓡 4) discMap) (tangentMap (𝓡 4) (𝓡 4) discMap) ''
        FlatDisc.discFrames := by
  obtain ⟨h3, hr⟩ := hx
  set C : ℝ := if b then (1 / 2 : ℝ) else -(1 / 2) with hC
  have hside : |x 0| = (if b then x 0 else -x 0) ∧ |x 0| ∈ Ioo (29 / 50 : ℝ) (43 / 50) := by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢
    · have : |x 0| = -x 0 := abs_of_nonpos (by linarith [hb.1])
      exact ⟨this, this.symm ▸ hb⟩
    · have : |x 0| = x 0 := abs_of_nonneg (by linarith [hb.1])
      exact ⟨this, this.symm ▸ hb⟩
  obtain ⟨hsx, hband⟩ := hside
  have hs0 := stretch_pos (x 0)
  set y : EuclideanSpace ℝ (Fin 2) := !₂[x 1 / stretch (x 0), x 2 / stretch (x 0)] with hy
  have hsum : y 0 ^ 2 + y 1 ^ 2 = (13 / 5 - x 0) / 5 := by
    simp [hy, div_pow, ← add_div, hr, radiusSq, hs0.ne']
  have hlt : x 0 < 43 / 50 := lt_of_le_of_lt (le_abs_self _) hband.2
  have hgt : -(43 / 50) < x 0 := by linarith [neg_abs_le (x 0), hband.2]
  have hpos : 0 < y 0 ^ 2 + y 1 ^ 2 := by rw [hsum]; linarith
  have hxy : discMap (FlatDisc.plane y) = x := by
    rw [discMap_plane, hsum, show (13 / 5 : ℝ) - 5 * ((13 / 5 - x 0) / 5) = x 0 by ring]
    ext i
    fin_cases i <;> simp [hy, h3, mul_div_cancel₀ _ hs0.ne']
  have hd : HasFDerivAt discMap (fderiv ℝ discMap (FlatDisc.plane y)) (FlatDisc.plane y) :=
    ((contMDiff_iff_contDiff.1 discMap.contMDiff).differentiable (by simp) _).hasFDerivAt
  -- the ray, and what it comes from in the plane
  set w₀ : ℝ := x 0 - C with hw₀
  set φ : ℝ → ℝ := fun t => (1 + c * t) * stretch (x 0) / stretch (x 0 + t * (c * w₀)) with hφ
  obtain ⟨k, hk⟩ : ∃ k, HasDerivAt φ k 0 := ⟨_, (DifferentiableAt.div (by fun_prop)
    (((contDiff_stretch.differentiable (by simp)) _).comp (0 : ℝ) (by fun_prop))
    (stretch_pos _).ne').hasDerivAt⟩
  have hφ0 : φ 0 = 1 := by simp [hφ, hs0.ne']
  have hray : ∀ᶠ t in 𝓝 (0 : ℝ),
      discMap (FlatDisc.plane (φ t • y)) = x + t • c • (x - splitCentre b) ∧
      φ t ^ 2 * (y 0 ^ 2 + y 1 ^ 2) = (13 / 5 - (x 0 + t * (c * w₀))) / 5 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |x 0 + t * (c * w₀)| ∈ Ioo (29 / 50 : ℝ) (43 / 50) :=
      (show Continuous fun t : ℝ => |x 0 + t * (c * w₀)| by fun_prop).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simpa using hband))
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + c * t :=
      (show Continuous fun t : ℝ => 1 + c * t by fun_prop).continuousAt.eventually_const_lt
        (by simp)
    filter_upwards [h1, h2] with t ht ht'
    set z := x 0 + t * (c * w₀) with hz
    have habs : 2 * |z| - 1 = (1 + c * t) * (2 * |x 0| - 1) := by
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hsx hC
      · rcases abs_cases z with ⟨e, e'⟩ | ⟨e, e'⟩
        · exfalso
          have : z = x 0 + t * c * (x 0 + 1 / 2) := by rw [hz, hw₀, hC]; ring
          nlinarith [ht.1, hband.1]
        · rw [e, hsx, hz, hw₀, hC]; ring
      · rcases abs_cases z with ⟨e, e'⟩ | ⟨e, e'⟩
        · rw [e, hsx, hz, hw₀, hC]; ring
        · exfalso
          have : z = x 0 + t * c * (x 0 - 1 / 2) := by rw [hz, hw₀, hC]; ring
          nlinarith [ht.1, hband.1]
    have hR : radiusSq z = (1 + c * t) ^ 2 * radiusSq (x 0) := by
      rw [radiusSq_straight ht.1.le ht.2.le, radiusSq_straight hband.1.le hband.2.le, habs,
        mul_pow]
    have hsz := (stretch_pos z).ne'
    have hq : φ t ^ 2 * (y 0 ^ 2 + y 1 ^ 2) = (13 / 5 - z) / 5 := by
      rw [hsum]
      simp only [hφ, ← hz]
      rw [radiusSq, radiusSq] at hR
      field_simp at hR ⊢
      linear_combination (norm := ring_nf) -hR
    refine ⟨?_, hq⟩
    have hz' : 13 / 5 - 5 * ((φ t • y) 0 ^ 2 + (φ t • y) 1 ^ 2) = z := by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add, hq]
      ring
    rw [discMap_plane, hz']
    obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply b
    ext i
    fin_cases i <;>
      simp [hy, hφ, ← hz, c0, c1, c2, c3, h3] <;> field_simp
    all_goals ring
  have hk' : 2 * k * (y 0 ^ 2 + y 1 ^ 2) = -(c * w₀) / 5 := by
    have h1 : HasDerivAt (fun t => φ t ^ 2 * (y 0 ^ 2 + y 1 ^ 2))
        (2 * k * (y 0 ^ 2 + y 1 ^ 2)) 0 := by
      simpa [hφ0] using (hk.pow 2).mul_const (y 0 ^ 2 + y 1 ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => (13 / 5 - (x 0 + t * (c * w₀))) / 5) (-(c * w₀) / 5) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (c * w₀)).const_add (x 0)).const_sub
        (13 / 5 : ℝ)).div_const 5
    exact h1.unique (h2.congr_of_eventuallyEq (hray.mono fun t ht => ht.2))
  have hu1 : fderiv ℝ discMap (FlatDisc.plane y) (FlatDisc.plane (k • y)) =
      c • (x - splitCentre b) := by
    have h1 : HasDerivAt (fun t => discMap (FlatDisc.plane (φ t • y)))
        (fderiv ℝ discMap (FlatDisc.plane y) (FlatDisc.plane (k • y))) 0 :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by simpa [hφ0] using hd)
        (FlatDisc.plane.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hk.smul_const y))
    have h2 : HasDerivAt (fun t : ℝ => x + t • c • (x - splitCentre b))
        (c • (x - splitCentre b)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c • (x - splitCentre b))).const_add x
    exact h1.unique (h2.congr_of_eventuallyEq (hray.mono fun t ht => ht.1))
  -- the circle, and what it comes from
  set J : EuclideanSpace ℝ (Fin 2) := !₂[-y 1, y 0] with hJ
  have hu2 := fderiv_discMap_rotate h3 y hxy u
  have hy1 : ‖y‖ ≤ 1 := by
    have e : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg y]
  have hdet : 0 < (k • y) 0 * (u • J) 1 - (k • y) 1 * (u • J) 0 := by
    have : 0 < k * u := by
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hu hC hb
      · have : w₀ < 0 := by rw [hw₀, hC]; linarith [hb.1]
        have : 0 < k := by nlinarith [mul_neg_of_pos_of_neg hc this]
        positivity
      · have : 0 < w₀ := by rw [hw₀, hC]; linarith [hb.1]
        have : k < 0 := by nlinarith [mul_pos hc this]
        exact mul_pos_of_neg_of_neg this hu
    simp [hJ]
    nlinarith [mul_pos this hpos]
  refine ⟨_, ⟨y, k • y, u • J, hy1, hdet, rfl⟩, Prod.ext ?_ ?_⟩ <;>
    refine Bundle.TotalSpace.ext hxy (heq_of_eq ?_)
  · show mfderiv (𝓡 4) (𝓡 4) discMap (FlatDisc.plane y) (FlatDisc.plane (k • y)) = _
    rw [mfderiv_eq_fderiv]
    exact hu1
  · show mfderiv (𝓡 4) (𝓡 4) discMap (FlatDisc.plane y) (FlatDisc.plane (u • J)) = _
    rw [mfderiv_eq_fderiv]
    exact hu2

end Lasagna.FoldModel

end
