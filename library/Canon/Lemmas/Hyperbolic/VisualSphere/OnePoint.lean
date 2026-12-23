/-
The sphere at infinity of the hyperboloid model and the Riemann sphere.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.VisualSphere.Estimates

/-!
# The Riemann sphere as the sphere of null directions

The points at infinity `ℂ ∪ {∞}` of the upper half-space correspond to the points of the unit
sphere of `ℝ³`, the sphere at infinity of the hyperboloid model, by stereographic projection. A
filter of points tends to a point at infinity exactly when their points in the projective model
tend to the corresponding point of the sphere, so the action of a Möbius transformation on
`ℂ ∪ {∞}` agrees with that of its isometry on the sphere.

## Main results

* `Hyperbolic.toIdealSphere`: the homeomorphism of the two spheres.
* `Hyperbolic.tendsto_idealNhds_iff_ballPoint`: convergence to a point at infinity in both models.
* `Hyperbolic.toIdealSphere_moebiusAtInfinity`: equivariance.
* `Hyperbolic.tendsto_ballPoint_apply`: isometries extend continuously by their boundary action.
* `Hyperbolic.visualDist_toIdealSphere_zero_infty`: the points that see `0` and `∞` opposite.
-/

open Metric Filter Topology Set
open scoped OnePoint MatrixGroups

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The projective-model point of a point `(z, t)`, extended to the compactified space, `∞` going
to the north pole. -/
def extendedBallPoint : OnePoint (ℂ × ℝ) → EuclideanSpace ℝ (Fin 3) := fun x =>
  x.elim !₂[0, 0, 1] fun q => (1 + (Complex.normSq q.1 + q.2 ^ 2))⁻¹ •
    !₂[2 * q.1.re, 2 * q.1.im, Complex.normSq q.1 + q.2 ^ 2 - 1]

/-- The value of the map at a finite point. -/
theorem extendedBallPoint_coe (q : ℂ × ℝ) :
    extendedBallPoint q = (1 + (Complex.normSq q.1 + q.2 ^ 2))⁻¹ •
      !₂[2 * q.1.re, 2 * q.1.im, Complex.normSq q.1 + q.2 ^ 2 - 1] :=
  rfl

/-- On the upper half-space the map is the projective model. -/
theorem extendedBallPoint_coords (p : UpperHalfSpace) :
    extendedBallPoint ((p.z, p.t) : ℂ × ℝ) = ballPoint p := by
  have := p.t_pos
  have := Complex.normSq_nonneg p.z
  rw [extendedBallPoint_coe, ballPoint]
  ext i
  fin_cases i <;> simp [toHyperboloid] <;> field_simp

/-- The map is continuous. -/
theorem continuous_extendedBallPoint : Continuous extendedBallPoint := by
  have hpos : ∀ q : ℂ × ℝ, 0 < 1 + (Complex.normSq q.1 + q.2 ^ 2) := fun q => by
    have := Complex.normSq_nonneg q.1
    positivity
  refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun q : ℂ × ℝ => ‖q‖) (cocompact (ℂ × ℝ)) atTop :=
      tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun q : ℂ × ℝ => 2 * ‖q‖⁻¹) (cocompact (ℂ × ℝ)) (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ h2
    filter_upwards [h1.eventually_gt_atTop 0] with q hq
    have hp := hpos q
    have hn : ‖q‖ ^ 2 ≤ 1 + (Complex.normSq q.1 + q.2 ^ 2) := by
      rw [Prod.norm_def, Complex.normSq_eq_norm_sq, Real.norm_eq_abs, ← sq_abs q.2]
      rcases le_total ‖q.1‖ |q.2| with h | h
      · rw [max_eq_right h]; nlinarith [norm_nonneg q.1]
      · rw [max_eq_left h]; nlinarith [abs_nonneg q.2]
    have key : ‖extendedBallPoint q - !₂[0, 0, 1]‖ ^ 2 ≤ (2 * ‖q‖⁻¹) ^ 2 := by
      have e : ‖extendedBallPoint q - !₂[0, 0, 1]‖ ^ 2 =
          4 * (1 + Complex.normSq q.1) / (1 + (Complex.normSq q.1 + q.2 ^ 2)) ^ 2 := by
        rw [extendedBallPoint_coe, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, smul_eq_mul]
        field_simp
        rw [Complex.normSq_apply]
        ring
      rw [e, mul_pow, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hn hp.le, sq_nonneg q.2, Complex.normSq_nonneg q.1,
        mul_le_mul (show 1 + Complex.normSq q.1 ≤ 1 + (Complex.normSq q.1 + q.2 ^ 2) by
          nlinarith [sq_nonneg q.2]) hn (sq_nonneg _) hp.le]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key
  · change Continuous fun q : ℂ × ℝ => extendedBallPoint q
    simp only [extendedBallPoint_coe]
    have hs : Continuous fun q : ℂ × ℝ => Complex.normSq q.1 + q.2 ^ 2 :=
      (Complex.continuous_normSq.comp continuous_fst).add (continuous_snd.pow 2)
    refine ((continuous_const.add hs).inv₀ fun q => (hpos q).ne').smul
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop

/-- The closed upper half-space with the point `∞`. -/
def closedHalfSpace : Set (OnePoint (ℂ × ℝ)) :=
  ((↑) '' {q : ℂ × ℝ | q.2 < 0})ᶜ

/-- The closed half-space with `∞` is compact. -/
theorem isCompact_closedHalfSpace : IsCompact closedHalfSpace :=
  (OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_snd continuous_const)).isClosed_compl.isCompact

/-- The map is injective on the closed half-space with `∞`. -/
theorem injOn_extendedBallPoint : InjOn extendedBallPoint closedHalfSpace := by
  have hne : ∀ q : ℂ × ℝ, extendedBallPoint q ≠ extendedBallPoint ∞ := fun q h => by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) 2
    have := Complex.normSq_nonneg q.1
    have hp : 0 < 1 + (Complex.normSq q.1 + q.2 ^ 2) := by positivity
    simp [extendedBallPoint] at *
    field_simp at *
    linarith
  intro x hx y hy h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe q => exact absurd h.symm (hne q)
  | coe p =>
    induction y using OnePoint.rec with
    | infty => exact absurd h (hne p)
    | coe q =>
      simp only [closedHalfSpace, mem_compl_iff, OnePoint.coe_injective.mem_set_image,
        mem_ofPred_eq, not_lt] at hx hy
      have hpp : 0 < 1 + (Complex.normSq p.1 + p.2 ^ 2) := by
        have := Complex.normSq_nonneg p.1
        positivity
      have hqq : 0 < 1 + (Complex.normSq q.1 + q.2 ^ 2) := by
        have := Complex.normSq_nonneg q.1
        positivity
      rw [extendedBallPoint_coe, extendedBallPoint_coe] at h
      have hi : ∀ i : Fin 3, _ = _ := fun i =>
        congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h) i
      have h0 := hi 0
      have h1 := hi 1
      have h2 := hi 2
      simp at h0 h1 h2
      have hs : Complex.normSq p.1 + p.2 ^ 2 = Complex.normSq q.1 + q.2 ^ 2 := by
        field_simp at h2
        linarith
      rw [hs] at h0 h1
      have hre : p.1.re = q.1.re := by simpa [hqq.ne'] using h0
      have him : p.1.im = q.1.im := by simpa [hqq.ne'] using h1
      have hz : p.1 = q.1 := Complex.ext hre him
      rw [hz] at hs
      have ht : p.2 = q.2 := (sq_eq_sq₀ hx hy).1 (by linarith)
      rw [show p = q from Prod.ext hz ht]

/-- The image of a point of the plane at infinity is on the sphere. -/
theorem norm_extendedBallPoint_map (w : OnePoint ℂ) :
    extendedBallPoint (w.map fun b : ℂ => ((b, 0) : ℂ × ℝ)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  induction w using OnePoint.rec with
  | infty => simp [extendedBallPoint, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  | coe b =>
    have := Complex.normSq_nonneg b
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, OnePoint.map_some,
      extendedBallPoint_coe, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [Complex.normSq_apply]
    field_simp
    ring

/-- The point at infinity of the plane lies in the closed half-space. -/
theorem map_mem_closedHalfSpace (w : OnePoint ℂ) :
    (w.map fun b : ℂ => ((b, 0) : ℂ × ℝ)) ∈ closedHalfSpace := by
  induction w using OnePoint.rec with
  | infty => simp [closedHalfSpace]
  | coe b => simp [closedHalfSpace]

/-- The Riemann sphere mapped to the sphere of null directions by stereographic projection. -/
def toIdealSphereFun (w : OnePoint ℂ) : IdealSphere :=
  ⟨extendedBallPoint (w.map fun b : ℂ => ((b, 0) : ℂ × ℝ)), norm_extendedBallPoint_map w⟩

/-- The map of the spheres is continuous. -/
theorem continuous_toIdealSphereFun : Continuous toIdealSphereFun := by
  refine Continuous.subtype_mk (continuous_extendedBallPoint.comp ?_) _
  refine OnePoint.continuous_map (by fun_prop) ?_
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact (Isometry.of_dist_eq fun a b => by simp [Prod.dist_eq]).isClosedEmbedding.tendsto_cocompact

/-- The map of the spheres is bijective. -/
theorem bijective_toIdealSphereFun : Function.Bijective toIdealSphereFun := by
  constructor
  · intro v w h
    have h' := injOn_extendedBallPoint (map_mem_closedHalfSpace v) (map_mem_closedHalfSpace w)
      (congrArg Subtype.val h)
    exact Option.map_injective (fun a b hab => congrArg Prod.fst hab) h'
  · rintro ⟨u, hu⟩
    have hu' := (IdealSphere.sum_sq ⟨u, hu⟩ : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    by_cases h : u 2 = 1
    · refine ⟨∞, Subtype.ext ?_⟩
      have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
      have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
      ext i
      fin_cases i <;> simp [toIdealSphereFun, extendedBallPoint, h0, h1, h]
    · refine ⟨((⟨u 0 / (1 - u 2), u 1 / (1 - u 2)⟩ : ℂ) : OnePoint ℂ), Subtype.ext ?_⟩
      have hne : 1 - u 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      have hn : Complex.normSq ⟨u 0 / (1 - u 2), u 1 / (1 - u 2)⟩ = (1 + u 2) / (1 - u 2) := by
        rw [Complex.normSq_mk]
        field_simp
        linear_combination hu'
      have hs : 1 + (1 + u 2) / (1 - u 2) = 2 / (1 - u 2) := by field_simp; ring
      simp only [toIdealSphereFun, OnePoint.map_some, extendedBallPoint_coe, hn, zero_pow two_ne_zero,
        add_zero, hs]
      ext i
      fin_cases i <;> simp <;> field_simp
      ring

/-- The Riemann sphere at infinity of the upper half-space is homeomorphic to the sphere of null
directions. -/
def toIdealSphere : OnePoint ℂ ≃ₜ IdealSphere :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_toIdealSphereFun)
    continuous_toIdealSphereFun

/-- The homeomorphism of the spheres in coordinates. -/
theorem coe_toIdealSphere (w : OnePoint ℂ) :
    (toIdealSphere w : EuclideanSpace ℝ (Fin 3)) =
      extendedBallPoint (w.map fun b : ℂ => ((b, 0) : ℂ × ℝ)) :=
  rfl

/-- A filter of points tends to a point at infinity exactly when it does so in the projective
model. -/
theorem tendsto_idealNhds_iff_ballPoint {ι : Type*} {l : Filter ι} {f : ι → UpperHalfSpace}
    {w : OnePoint ℂ} :
    Tendsto f l (idealNhds w) ↔
      Tendsto (fun i => ballPoint (f i)) l
        (𝓝 (toIdealSphere w : EuclideanSpace ℝ (Fin 3))) := by
  have hind : IsInducing fun x : closedHalfSpace => extendedBallPoint x := by
    have : CompactSpace closedHalfSpace := isCompact_iff_compactSpace.1 isCompact_closedHalfSpace
    exact ((continuous_extendedBallPoint.comp continuous_subtype_val).isClosedEmbedding
      fun a b h => Subtype.ext (injOn_extendedBallPoint a.2 b.2 h)).isInducing
  have hmem : ∀ i, (((f i).z, (f i).t) : ℂ × ℝ) ∉ {q : ℂ × ℝ | q.2 < 0} :=
    fun i => not_lt.2 (f i).t_pos.le
  let g : ι → closedHalfSpace := fun i => ⟨(((f i).z, (f i).t) : ℂ × ℝ), by
    simpa [closedHalfSpace, OnePoint.coe_injective.mem_set_image] using hmem i⟩
  have e : (fun i => ballPoint (f i)) = (fun x : closedHalfSpace => extendedBallPoint x) ∘ g :=
    funext fun i => (extendedBallPoint_coords (f i)).symm
  rw [idealNhds, tendsto_comap_iff, e]
  exact (tendsto_subtype_rng (f := g) (x := ⟨_, map_mem_closedHalfSpace w⟩)).symm.trans
    hind.tendsto_nhds_iff

/-- The points of the projective model approach every point at infinity. -/
theorem exists_tendsto_ballPoint (ξ : IdealSphere) :
    ∃ x : ℕ → UpperHalfSpace,
      Tendsto (fun n => ballPoint (x n)) atTop (𝓝 (ξ : EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨w, rfl⟩ := toIdealSphere.surjective ξ
  simp only [← tendsto_idealNhds_iff_ballPoint]
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨fun n => mk 0 ((n : ℝ) + 1) (by positivity), tendsto_idealNhds_infty_iff.2 ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simp [Prod.norm_def, le_abs_self]
  | coe b =>
    refine ⟨fun n => mk b (1 / ((n : ℝ) + 1)) (by positivity), tendsto_idealNhds_coe_iff.2 ?_⟩
    exact tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat

/-- An isometry extends continuously to the sphere at infinity by its boundary action. -/
theorem tendsto_ballPoint_apply {ι : Type*} {l : Filter ι} {x : ι → UpperHalfSpace}
    {ξ : IdealSphere} (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (h : Tendsto (fun i => ballPoint (x i)) l (𝓝 (ξ : EuclideanSpace ℝ (Fin 3)))) :
    Tendsto (fun i => ballPoint (g (x i))) l
      (𝓝 (idealMap g ξ : EuclideanSpace ℝ (Fin 3))) := by
  let lift : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := fun u => lorentzMap g ![1, u 0, u 1, u 2]
  let proj : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun v => (v 0)⁻¹ • !₂[v 1, v 2, v 3]
  have hX : ∀ p : UpperHalfSpace,
      ![1, ballPoint p 0, ballPoint p 1, ballPoint p 2] =
        (toHyperboloid p 0)⁻¹ • toHyperboloid p := fun p => by
    have := (toHyperboloid_zero_pos p).ne'
    funext i
    fin_cases i <;> simp [ballPoint, this]
  have hscale : ∀ (c : ℝ) (v : Fin 4 → ℝ), c ≠ 0 → proj (c • v) = proj v := fun c v hc => by
    ext i
    fin_cases i <;> simp [proj] <;> field_simp
  have heq : ∀ p, ballPoint (g p) = proj (lift (ballPoint p)) := fun p => by
    simp only [lift, hX, map_smul, lorentzMap_toHyperboloid]
    rw [hscale _ _ (inv_ne_zero (toHyperboloid_zero_pos p).ne')]
    rfl
  have hξ : (idealMap g ξ : EuclideanSpace ℝ (Fin 3)) = proj (lift ξ) := by
    ext i
    fin_cases i <;> simp [idealMap, ofNullVector, proj, lift, sphereNullVector, div_eq_inv_mul]
  have hL : Continuous (lorentzMap g) :=
    LinearMap.continuous_of_finiteDimensional
      (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
  have hlift : Continuous lift := by
    refine hL.comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hne : lift ξ 0 ≠ 0 := (lorentzMap_sphereNullVector_zero_pos g ξ).ne'
  have hproj : ContinuousAt proj (lift ξ) := by
    refine ((continuous_apply 0).continuousAt.inv₀ hne).smul
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousAt
    fin_cases i <;> simp <;> fun_prop
  rw [hξ]
  exact ((hproj.tendsto.comp (hlift.tendsto _)).comp h).congr fun i => (heq _).symm

/-- The Möbius action on the Riemann sphere agrees with the action of the isometry on the sphere
of null directions. -/
theorem toIdealSphere_moebiusAtInfinity (g : SL(2, ℂ)) (w : OnePoint ℂ) :
    toIdealSphere (moebiusAtInfinity g w) = idealMap (moebius g) (toIdealSphere w) := by
  obtain ⟨x, hx⟩ := exists_tendsto_ballPoint (toIdealSphere w)
  have h1 := (tendsto_smul_idealNhds g w).comp (tendsto_idealNhds_iff_ballPoint.2 hx)
  have h2 := tendsto_idealNhds_iff_ballPoint.1 h1
  exact Subtype.ext (tendsto_nhds_unique h2 (tendsto_ballPoint_apply (moebius g) hx))

/-- The point of the sphere of the origin of the plane. -/
theorem sphereNullVector_toIdealSphere_zero :
    sphereNullVector (toIdealSphere ((0 : ℂ) : OnePoint ℂ)) = ![1, 0, 0, -1] := by
  funext i
  fin_cases i <;> simp [coe_toIdealSphere, extendedBallPoint, sphereNullVector]

/-- The point of the sphere of `∞`. -/
theorem sphereNullVector_toIdealSphere_infty :
    sphereNullVector (toIdealSphere (∞ : OnePoint ℂ)) = ![1, 0, 0, 1] := by
  funext i
  fin_cases i <;> simp [coe_toIdealSphere, extendedBallPoint, sphereNullVector]

/-- The points that see `0` and `∞` at visual distance one are those of the vertical axis. -/
theorem visualDist_toIdealSphere_zero_infty (p : UpperHalfSpace) :
    visualDist p (toIdealSphere ((0 : ℂ) : OnePoint ℂ)) (toIdealSphere ∞) = 1 ↔ p.z = 0 := by
  have ht := p.t_pos
  have hn := Complex.normSq_nonneg p.z
  have h0 : visualHeight p (toIdealSphere ((0 : ℂ) : OnePoint ℂ)) =
      (Complex.normSq p.z + p.t ^ 2) / p.t := by
    rw [visualHeight, sphereNullVector_toIdealSphere_zero]
    simp [lorentz_apply, toHyperboloid]
    field_simp
    ring
  have h1 : visualHeight p (toIdealSphere ∞) = 1 / p.t := by
    rw [visualHeight, sphereNullVector_toIdealSphere_infty]
    simp [lorentz_apply, toHyperboloid]
    field_simp
    ring
  have h2 : lorentz (sphereNullVector (toIdealSphere ((0 : ℂ) : OnePoint ℂ)))
      (sphereNullVector (toIdealSphere ∞)) = -2 := by
    rw [sphereNullVector_toIdealSphere_zero, sphereNullVector_toIdealSphere_infty]
    simp [lorentz_apply]
    norm_num
  rw [← pow_eq_one_iff_of_nonneg (visualDist_nonneg _ _ _) two_ne_zero, visualDist_sq, h0, h1, h2,
    ← Complex.normSq_eq_zero, div_eq_one_iff_eq (by positivity)]
  field_simp
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

end Hyperbolic
