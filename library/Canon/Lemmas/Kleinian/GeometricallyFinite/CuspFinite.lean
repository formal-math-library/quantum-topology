/-
Finiteness of the cusps of a group all of whose limit points are radial or bounded parabolic.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.HullNearOrbit

/-!
# Finitely many cusps

Let every point of a closed invariant set of a discrete group be radial or bounded parabolic. In
every orbit of bounded parabolic points some point sees no orbit point of the base point at a
horosphere more than twice as deep as the base point, as small parabolic displacements are
excluded. The points with this property form a closed set. It contains no radial point, and its
points do not accumulate at a bounded parabolic one, since the stabiliser would give deeper
horospheres. Hence there are finitely many of them.

## Main results

* `Kleinian.exists_pairing_sphereNullVector_eq`: horospheres in coordinates.
* `Kleinian.exists_isGeometricallyFiniteOn`: the finiteness.
-/

noncomputable section

open Set Filter Topology Matrix Kleinian.Uniformisation
open scoped MatrixGroups
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left)
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace Kleinian

variable {Γ : Subgroup SL(2, ℂ)} {Λ : Set (OnePoint ℂ)}

/-- Up to a factor the pairing with a null vector is the inverse height, with the point of the
null vector at infinity. -/
theorem exists_pairing_sphereNullVector_eq (G : SL(2, ℂ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ q : Hyperbolic.UpperHalfSpace,
      minkowskiPairing (sphereNullVector (toIdealSphere (moebiusAtInfinity G OnePoint.infty)))
        (sheetVector q) = κ / (G⁻¹ • q).t := by
  obtain ⟨ι, hι, e⟩ := exists_lorentzMap_sphereNullVector G OnePoint.infty
  refine ⟨ι⁻¹, inv_pos.2 hι, fun q => ?_⟩
  have h : minkowskiPairing (lorentzMap (moebius G) (sphereNullVector (toIdealSphere
      OnePoint.infty)))
      (lorentzMap (moebius G) (sheetVector (G⁻¹ • q))) = 1 / (G⁻¹ • q).t := by
    rw [minkowskiPairing_lorentzMap, sphereNullVector_toIdealSphere_infty,
      ← toHyperboloid_eq_sheetVector]
    have := (G⁻¹ • q).t_pos
    simp [minkowskiPairing, toHyperboloid]
    field_simp
    ring
  rw [lorentzMap_sheetVector, show moebius G (G⁻¹ • q) = q from smul_inv_smul G q, e,
    minkowskiPairing_smul_left] at h
  field_simp at h ⊢
  linarith

/-- An element changes the pairing with a null vector by a factor. -/
theorem exists_pairing_smul_eq (δ : SL(2, ℂ)) (x : OnePoint ℂ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ q : Hyperbolic.UpperHalfSpace,
      minkowskiPairing (sphereNullVector (toIdealSphere x)) (sheetVector q) =
        κ * minkowskiPairing (sphereNullVector (toIdealSphere (moebiusAtInfinity δ x)))
          (sheetVector (δ • q)) := by
  obtain ⟨κ, hκ, e⟩ := exists_lorentzMap_sphereNullVector δ x
  refine ⟨κ, hκ, fun q => ?_⟩
  rw [← minkowskiPairing_smul_left, ← e, ← minkowskiPairing_lorentzMap (moebius δ),
    lorentzMap_sheetVector]
  rfl

/-- The pairing of a null vector with the base point is one. -/
theorem pairing_sphereNullVector_basePoint (x : OnePoint ℂ) :
    minkowskiPairing (sphereNullVector (toIdealSphere x)) (sheetVector basePoint) = 1 := by
  rw [← toHyperboloid_eq_sheetVector, toHyperboloid_basePoint]
  simp [minkowskiPairing, sphereNullVector]

/-- The points at which no orbit point of the base point is more than twice as deep as the base
point. -/
def shallowPoints (Γ : Subgroup SL(2, ℂ)) : Set (OnePoint ℂ) :=
  {x | ∀ δ ∈ Γ,
    1 ≤ 2 * minkowskiPairing (sphereNullVector (toIdealSphere x)) (sheetVector (δ • basePoint))}

/-- The shallow points form a closed set. -/
theorem isClosed_shallowPoints (Γ : Subgroup SL(2, ℂ)) : IsClosed (shallowPoints Γ) := by
  simp only [shallowPoints, ofPred_forall]
  exact isClosed_iInter fun δ => isClosed_iInter fun _ => isClosed_le continuous_const
    (continuous_const.mul
      ((continuous_sphereNullVector.comp toIdealSphere.continuous).minkowskiPairing
          continuous_const))

/-- No radial point is shallow. -/
theorem IsRadialPoint.notMem_shallowPoints {x : OnePoint ℂ} (h : IsRadialPoint Γ x) :
    x ∉ shallowPoints Γ := fun hx => by
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  change IsRadialPoint Γ (moebiusAtInfinity G OnePoint.infty) at h
  change moebiusAtInfinity G OnePoint.infty ∈ shallowPoints Γ at hx
  obtain ⟨κ, hκ, hB⟩ := exists_pairing_sphereNullVector_eq G
  obtain ⟨C, hC⟩ := h.exists_dist_axis (g := G * flipMatrix)
    (by rw [moebiusAtInfinity_mul, moebiusAtInfinity_flipMatrix.1])
  obtain ⟨t, ht, hts, δ, hδ, hd⟩ := hC ((2 * κ * Real.exp C)⁻¹) (by positivity)
  have hh : (G⁻¹ • (G * flipMatrix) • Hyperbolic.UpperHalfSpace.mk 0 t ht).t = t⁻¹ := by
    rw [← mul_smul, inv_mul_cancel_left]
    rw [smul_t, denom, show flipMatrix 1 0 = 1 from rfl, show flipMatrix 1 1 = 0 from rfl]
    simp [sq]
  have hle := t_le_mul_exp_dist (G⁻¹ • (G * flipMatrix) • Hyperbolic.UpperHalfSpace.mk 0 t ht)
    (G⁻¹ • δ • basePoint)
  rw [hh, dist_smul, dist_comm] at hle
  have h1 := hx δ hδ
  rw [hB] at h1
  have hpos := (G⁻¹ • δ • basePoint).t_pos
  rw [mul_div_assoc', le_div_iff₀ hpos, one_mul] at h1
  have h2 : t⁻¹ ≤ 2 * κ * Real.exp C := hle.trans (by
    exact mul_le_mul h1 (Real.exp_le_exp.2 hd) (Real.exp_pos _).le (by positivity))
  exact absurd ((inv_le_comm₀ ht (by positivity)).1 h2) hts.not_ge

/-- The orbit of a point at which the horospheres through orbit points of the base point are
bounded in depth contains a shallow point. -/
theorem exists_mem_shallowPoints_of_le (x : OnePoint ℂ) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ δ ∈ Γ, c ≤
      minkowskiPairing (sphereNullVector (toIdealSphere x)) (sheetVector (δ • basePoint))) :
    ∃ δ ∈ Γ, moebiusAtInfinity δ x ∈ shallowPoints Γ := by
  set f : Γ → ℝ := fun δ => minkowskiPairing (sphereNullVector (toIdealSphere x))
    (sheetVector ((δ : SL(2, ℂ)) • basePoint))
  have : Nonempty Γ := ⟨1⟩
  have hb : BddBelow (range f) := ⟨c, by rintro _ ⟨δ, rfl⟩; exact hlow δ δ.2⟩
  have hm : 0 < ⨅ δ, f δ := hc.trans_le (le_ciInf fun δ => hlow δ δ.2)
  obtain ⟨δ, hδ⟩ := exists_lt_of_ciInf_lt (show ⨅ δ, f δ < 2 * ⨅ δ, f δ by linarith)
  refine ⟨(δ : SL(2, ℂ))⁻¹, inv_mem δ.2, fun γ hγ => ?_⟩
  obtain ⟨ι, hι, he⟩ := exists_pairing_smul_eq ((δ : SL(2, ℂ))⁻¹) x
  have h1 : f δ = ι := by
    simp only [f]
    rw [he, inv_smul_smul, pairing_sphereNullVector_basePoint, mul_one]
  have h2 : f δ ≤ 2 * f ⟨(δ : SL(2, ℂ)) * γ, mul_mem δ.2 hγ⟩ :=
    hδ.le.trans (mul_le_mul_of_nonneg_left (ciInf_le hb _) zero_le_two)
  have h3 : f ⟨(δ : SL(2, ℂ)) * γ, mul_mem δ.2 hγ⟩ = ι * minkowskiPairing
      (sphereNullVector (toIdealSphere (moebiusAtInfinity (δ : SL(2, ℂ))⁻¹ x)))
      (sheetVector (γ • basePoint)) := by
    simp only [f]
    rw [he, mul_smul, inv_smul_smul]
  rw [h1, h3] at h2
  exact le_of_mul_le_mul_left (by linarith) hι

/-- Every orbit of a parabolic fixed point contains a shallow point. -/
theorem exists_mem_shallowPoints [DiscreteTopology Γ] {x : OnePoint ℂ} {τ : SL(2, ℂ)}
    (hτ : τ ∈ Γ) (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ x = x) :
    ∃ δ ∈ Γ, moebiusAtInfinity δ x ∈ shallowPoints Γ := by
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity τ (moebiusAtInfinity G OnePoint.infty) =
    moebiusAtInfinity G OnePoint.infty at hfix
  show ∃ δ ∈ Γ, moebiusAtInfinity δ (moebiusAtInfinity G OnePoint.infty) ∈ shallowPoints Γ
  obtain ⟨κ, hκ, hB⟩ := exists_pairing_sphereNullVector_eq G
  obtain ⟨η, hη, -, hηle⟩ := exists_pos_le_dist_smul Γ 0
  set v := (G⁻¹ * τ * G) 0 0 * (G⁻¹ * τ * G) 0 1
  set T := Real.sqrt (Complex.normSq v / (2 * (Real.cosh η - 1)))
  have hch : 1 < Real.cosh η := Real.one_lt_cosh.2 hη.ne'
  have hT : 0 < T := Real.sqrt_pos.2
    (div_pos (Complex.normSq_pos.2 (parabolic_coordinates hpar hfix).2.2) (by linarith))
  have hlow : ∀ δ ∈ Γ, κ / T ≤ minkowskiPairing
      (sphereNullVector (toIdealSphere (moebiusAtInfinity G OnePoint.infty)))
      (sheetVector (δ • basePoint)) := fun δ hδ => by
    rw [hB]
    refine div_le_div_of_nonneg_left hκ.le (G⁻¹ • δ • basePoint).t_pos ?_
    have hd : η ≤ dist (δ • basePoint) (τ • δ • basePoint) := by
      have h := hηle (δ⁻¹ * τ * δ) (mul_mem (mul_mem (inv_mem hδ) hτ) hδ)
        ((isParabolic_conj_iff' δ τ).2 hpar)
        ⟨moebiusAtInfinity δ⁻¹ (moebiusAtInfinity G OnePoint.infty), by
          rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_apply_inv, hfix]⟩
        basePoint (dist_self _).le
      rwa [mul_smul, mul_smul, ← dist_smul δ, smul_inv_smul] at h
    have hc := cosh_dist_parabolic_smul hpar hfix (δ • basePoint)
    have h2 : Real.cosh η ≤ Real.cosh (dist (δ • basePoint) (τ • δ • basePoint)) :=
      Real.cosh_le_cosh.2 (by rwa [abs_of_pos hη, abs_of_nonneg dist_nonneg])
    rw [hc] at h2
    have hpos := (G⁻¹ • δ • basePoint).t_pos
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by linarith)]
    have h3 : Real.cosh η - 1 ≤ Complex.normSq v / (2 * (G⁻¹ • δ • basePoint).t ^ 2) := by
      linarith
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  exact exists_mem_shallowPoints_of_le _ (div_pos hκ hT) hlow

/-- The shallow points of the set do not accumulate at a bounded parabolic point. -/
theorem IsBoundedParabolicPoint.eventually_notMem_shallowPoints [DiscreteTopology Γ]
    {x : OnePoint ℂ} (h : IsBoundedParabolicPoint Γ Λ x) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ Λ → y ∉ shallowPoints Γ := by
  obtain ⟨⟨τ, hτ, hpar, hfix⟩, K, hK, hxK, hcov⟩ := h
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  set ν : OnePoint ℂ → Fin 4 → ℝ := fun y => sphereNullVector (toIdealSphere y)
  have hν : Continuous ν := continuous_sphereNullVector.comp toIdealSphere.continuous
  set p := moebiusAtInfinity G OnePoint.infty
  change moebiusAtInfinity τ p = p at hfix
  change p ∉ K at hxK
  change ∀ y ∈ Λ, y ≠ p → _ at hcov
  show ∀ᶠ y in 𝓝[≠] p, _
  obtain ⟨κ, hκ, hB⟩ := exists_pairing_sphereNullVector_eq G
  -- the stabiliser keeps the null vector
  have hkeep : ∀ δ ∈ Γ, moebiusAtInfinity δ p = p → lorentzMap (moebius δ) (ν p) = ν p := by
    intro δ hδ hfx
    obtain ⟨ι, hι, e⟩ := exists_lorentzMap_sphereNullVector δ p
    rw [hfx] at e
    show lorentzMap (moebius δ) (sphereNullVector (toIdealSphere p)) = _
    rw [e]
    set d := G⁻¹ * δ * G with hd_def
    have hd0 : d 1 0 = 0 := by
      rw [← moebiusAtInfinity_infty_iff, hd_def, moebiusAtInfinity_mul, moebiusAtInfinity_mul]
      change moebiusAtInfinity G⁻¹ (moebiusAtInfinity δ p) = _
      rw [hfx, moebiusAtInfinity_inv_apply]
    have hd1 : ‖d 0 0‖ = 1 := norm_apply_zero_zero_eq_one hτ hδ hpar hfix hfx
    have h1 := minkowskiPairing_lorentzMap (moebius δ) (sphereNullVector (toIdealSphere p))
      (sheetVector basePoint)
    rw [e, lorentzMap_sheetVector, minkowskiPairing_smul_left, hB, hB] at h1
    have ht : (G⁻¹ • moebius δ basePoint).t = (G⁻¹ • basePoint).t := by
      show (G⁻¹ • δ • basePoint).t = _
      rw [show G⁻¹ • δ • basePoint = d • G⁻¹ • basePoint by simp [hd_def, mul_smul],
        smul_t_of_lower_left_eq_zero d hd0, Complex.normSq_eq_norm_sq, hd1, one_pow, one_mul]
    rw [ht] at h1
    have hne : κ / (G⁻¹ • basePoint).t ≠ 0 := (div_pos hκ (G⁻¹ • basePoint).t_pos).ne'
    rw [show ι = 1 from mul_right_cancel₀ hne (by rw [h1, one_mul]), one_smul]
  obtain ⟨c, hc, hcK⟩ : ∃ c, 0 < c ∧ ∀ w ∈ K, c ≤ minkowskiPairing (ν w) (ν p) := by
    refine hK.exists_forall_le' (a := (0 : ℝ)) (hν.minkowskiPairing continuous_const).continuousOn
      fun w hw => ?_
    have hne : toIdealSphere w ≠ toIdealSphere p :=
      toIdealSphere.injective.ne fun e => hxK (e ▸ hw)
    have h1 := lorentz_sphereNullVector (toIdealSphere w) (toIdealSphere p)
    rw [lorentz_eq_neg_minkowskiPairing, neg_inj] at h1
    show 0 < minkowskiPairing (sphereNullVector (toIdealSphere w)) _
    rw [h1]
    have := dist_pos.2 hne
    positivity
  have hzero : Tendsto (fun y => minkowskiPairing (ν y) (ν p)) (𝓝 p) (𝓝 0) := by
    have h0 : minkowskiPairing (ν p) (ν p) = 0 := by
      simpa [lorentz_eq_neg_minkowskiPairing] using lorentz_sphereNullVector_self (toIdealSphere p)
    simpa [h0] using (hν.minkowskiPairing (continuous_const (y := ν p))).tendsto p
  filter_upwards [self_mem_nhdsWithin, (hzero.eventually_lt_const (half_pos hc)).filter_mono
    nhdsWithin_le_nhds] with y hy hsmall hyΛ hmem
  obtain ⟨δ, hδ, hfx, hδK⟩ := hcov y hyΛ hy
  obtain ⟨ι, hι, e⟩ := exists_lorentzMap_sphereNullVector δ y
  -- the orbit point brought by the stabiliser is deep at `y`
  have h1 : minkowskiPairing (sphereNullVector (toIdealSphere y)) (sheetVector (δ⁻¹ • basePoint)) =
      ι := by
    rw [← minkowskiPairing_lorentzMap (moebius δ), lorentzMap_sheetVector, e,
      minkowskiPairing_smul_left, show moebius δ (δ⁻¹ • basePoint) = basePoint from
        smul_inv_smul δ basePoint, pairing_sphereNullVector_basePoint, mul_one]
  have h2 : minkowskiPairing (ν y) (ν p) = ι * minkowskiPairing (ν (moebiusAtInfinity δ y))
      (ν p) := by
    rw [← minkowskiPairing_lorentzMap (moebius δ), hkeep δ hδ hfx]
    show minkowskiPairing (lorentzMap (moebius δ) (sphereNullVector (toIdealSphere y))) _ = _
    rw [e, minkowskiPairing_smul_left]
  have h3 := hmem _ (inv_mem hδ)
  rw [h1] at h3
  nlinarith [hcK _ hδK]

/-- A closed set of radial or bounded parabolic points has finitely many shallow points. -/
theorem finite_inter_shallowPoints [DiscreteTopology Γ] (hΛ : IsClosed Λ)
    (h : ∀ x ∈ Λ, IsRadialPoint Γ x ∨ IsBoundedParabolicPoint Γ Λ x) :
    (Λ ∩ shallowPoints Γ).Finite := by
  by_contra hinf
  obtain ⟨x, hx⟩ := Set.Infinite.exists_accPt_principal hinf
  have hmem : x ∈ Λ ∩ shallowPoints Γ :=
    (hΛ.inter (isClosed_shallowPoints Γ)).closure_subset
      (mem_closure_iff_clusterPt.2 hx.clusterPt)
  rcases h x hmem.1 with hr | hb
  · exact hr.notMem_shallowPoints hmem.2
  · obtain ⟨y, hy, hy'⟩ := ((accPt_iff_frequently_nhdsNE.1 hx).and_eventually
      hb.eventually_notMem_shallowPoints).exists
    exact hy' hy.1 hy.2

/-- **Finitely many cusps.** If every point of a closed invariant set is radial or bounded
parabolic, then the group is geometrically finite on the set. -/
theorem exists_isGeometricallyFiniteOn [DiscreteTopology Γ] (hΛ : IsClosed Λ)
    (hinv : ∀ γ ∈ Γ, ∀ x ∈ Λ, moebiusAtInfinity γ x ∈ Λ)
    (h : ∀ x ∈ Λ, IsRadialPoint Γ x ∨ IsBoundedParabolicPoint Γ Λ x) :
    ∃ X, IsGeometricallyFiniteOn Γ Λ X := by
  refine ⟨Λ ∩ shallowPoints Γ, finite_inter_shallowPoints hΛ h, fun x hx => ?_,
    fun y hy => ?_⟩
  · exact (h x hx.1).resolve_left fun hr => hr.notMem_shallowPoints hx.2
  · refine (h y hy).imp id fun hb => ?_
    obtain ⟨⟨τ, hτ, hpar, hfix⟩, -⟩ := hb
    obtain ⟨δ, hδ, hmem⟩ := exists_mem_shallowPoints hτ hpar hfix
    exact ⟨_, ⟨hinv δ hδ y hy, hmem⟩, δ⁻¹, inv_mem hδ, moebiusAtInfinity_inv_apply δ y⟩

end Kleinian
