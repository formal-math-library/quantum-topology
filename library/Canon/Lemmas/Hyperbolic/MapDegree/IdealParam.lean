/-
The translates of a point in an ideal simplex, by their barycentric coordinates.
-/
import Canon.Lemmas.FurtherNotions.IdealDegree.EdgeIdealization

/-!
# Barycentric coordinates in an ideal simplex

The null vectors of the vertices of an ideal simplex, scaled to diagonal sum one, give its points
barycentric coordinates. For the group of a complete hyperbolic manifold, the translates of almost
every point that lie in the simplex are finitely many interior points, and there are none if the
simplex is flat.

## Main definitions and results

* `FurtherNotions.IdealDegree.idealParam`: the point with given barycentric coordinates.
* `FurtherNotions.IdealDegree.ae_exists_finset_idealParam`: the translates of almost every point.
-/

noncomputable section

open Set Module Hyperbolic Hyperbolic.SiteCells MeasureTheory
open scoped OnePoint

namespace FurtherNotions.IdealDegree

/-- The point of hyperbolic space on the ray of a vector does not change when it is scaled. -/
theorem conePoint_smul {c : ℝ} (hc : 0 < c) {x : Space} (hx : x ∈ future) :
    conePoint (c • x) = conePoint x := by
  conv_lhs => rw [← smul_ofPoint_conePoint hx, smul_smul]
  exact conePoint_smul_ofPoint (mul_pos hc (Real.sqrt_pos.2 hx.2)) _

/-- The diagonal sums of the vectors of points are positive. -/
theorem diagonalSum_ofPoint_pos (q : UpperHalfSpace) : 0 < diagonalSum (ofPoint q) :=
  diagonalSum_pos (future_subset_causal (ofPoint_mem_future q))
    fun h => zero_notMem_future (h ▸ ofPoint_mem_future q)

/-- The diagonal sums of null vectors are positive. -/
theorem diagonalSum_infinityVector_pos (w : OnePoint ℂ) : 0 < diagonalSum (infinityVector w) :=
  diagonalSum_pos (infinityVector_mem_causal w).1 (infinityVector_mem_causal w).2

/-- The null vector of a point at infinity with diagonal sum one. -/
def unitVector (w : OnePoint ℂ) : Space := (diagonalSum (infinityVector w))⁻¹ • infinityVector w

/-- Its diagonal sum is one. -/
theorem diagonalSum_unitVector (w : OnePoint ℂ) : diagonalSum (unitVector w) = 1 := by
  rw [unitVector, map_smul, smul_eq_mul, inv_mul_cancel₀ (diagonalSum_infinityVector_pos w).ne']

/-- It is positive semidefinite. -/
theorem unitVector_mem_causal (w : OnePoint ℂ) : unitVector w ∈ causal :=
  smul_mem_causal (inv_pos.2 (diagonalSum_infinityVector_pos w)).le (infinityVector_mem_causal w).1

/-- It does not lie in the open cone. -/
theorem unitVector_notMem_future (w : OnePoint ℂ) : unitVector w ∉ future := fun h => by
  have e := polar_infinityVector w w
  rw [polar_self, (PreBloch.det_eq_zero_iff _ _).2 rfl, map_zero] at e
  refine h.2.ne' ?_
  rw [unitVector, quad_smul, (mul_eq_zero.1 e).resolve_left two_ne_zero, mul_zero]

/-- The combination of vectors with the coordinates of a vertex. -/
theorem sum_vertex_smul {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (u : Fin n → E)
    (i : Fin n) : ∑ j, (stdSimplex.vertex i : stdSimplex ℝ (Fin n)) j • u j = u i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

variable {v : Fin 4 → OnePoint ℂ}

/-- The combination of the null vectors of different points with the coordinates of a point that is
no vertex lies in the open cone. -/
theorem sum_smul_unitVector_mem_future (hv : Function.Injective v) {z : stdSimplex ℝ (Fin 4)}
    (hz : ∀ i, z ≠ stdSimplex.vertex i) : ∑ i, z i • unitVector (v i) ∈ future := by
  obtain ⟨c, d, hcd, hc, hd⟩ := stdSimplex.exists_ne_zero_pair hz
  refine sum_mem_future (i := c) (j := d) (fun i _ => smul_mem_causal (z.2.1 i)
    (unitVector_mem_causal _)) (Finset.mem_univ _) (Finset.mem_univ _) ?_
  have h := Complex.normSq_pos.2 fun h => hv.ne hcd ((PreBloch.det_eq_zero_iff _ _).1 h)
  rw [unitVector, unitVector, smul_smul, smul_smul, map_smul, map_smul, LinearMap.smul_apply,
    polar_infinityVector, smul_eq_mul, smul_eq_mul]
  have : 0 < z c := (z.2.1 c).lt_of_ne' hc
  have : 0 < z d := (z.2.1 d).lt_of_ne' hd
  have := diagonalSum_infinityVector_pos (v c)
  have := diagonalSum_infinityVector_pos (v d)
  positivity

/-- The point of an ideal simplex with given barycentric coordinates. -/
def idealParam (v : Fin 4 → OnePoint ℂ) (z : stdSimplex ℝ (Fin 4)) : UpperHalfSpace :=
  conePoint (∑ i, z i • unitVector (v i))

/-- It depends continuously on the coordinates. -/
theorem continuousOn_idealParam (hv : Function.Injective v) :
    ContinuousOn (idealParam v) {z | ∀ i, z ≠ stdSimplex.vertex i} :=
  continuousOn_conePoint.comp (continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp continuous_subtype_val).smul continuous_const :
      Continuous fun z : stdSimplex ℝ (Fin 4) => z i • unitVector (v i))).continuousOn
    fun _ hz => sum_smul_unitVector_mem_future hv hz

/-- The vector of a point with given barycentric coordinates, scaled to diagonal sum one. -/
theorem inv_smul_ofPoint_idealParam (hv : Function.Injective v) {z : stdSimplex ℝ (Fin 4)}
    (hz : ∀ i, z ≠ stdSimplex.vertex i) :
    (diagonalSum (ofPoint (idealParam v z)))⁻¹ • ofPoint (idealParam v z) =
      ∑ i, z i • unitVector (v i) := by
  have hX := sum_smul_unitVector_mem_future hv hz
  have hT : diagonalSum (∑ i, z i • unitVector (v i)) = 1 := by
    simp [diagonalSum_unitVector]
  have h := smul_ofPoint_conePoint hX
  have h1 := congrArg diagonalSum h
  rw [map_smul, smul_eq_mul, hT] at h1
  rw [idealParam, ← eq_inv_of_mul_eq_one_left h1]
  exact h

/-- The vector of a point with given barycentric coordinates as a combination of null vectors. -/
theorem exists_ofPoint_idealParam_eq (hv : Function.Injective v) {z : stdSimplex ℝ (Fin 4)}
    (hz : ∀ i, z ≠ stdSimplex.vertex i) : ∃ c : Fin 4 → ℝ, (∀ i, 0 < c i) ∧
      ofPoint (idealParam v z) = ∑ i, (c i * z i) • infinityVector (v i) := by
  have hT := diagonalSum_ofPoint_pos (idealParam v z)
  refine ⟨fun i => diagonalSum (ofPoint (idealParam v z)) * (diagonalSum (infinityVector (v i)))⁻¹,
    fun i => mul_pos hT (inv_pos.2 (diagonalSum_infinityVector_pos _)), ?_⟩
  conv_lhs =>
    rw [← smul_inv_smul₀ hT.ne' (ofPoint (idealParam v z)), inv_smul_ofPoint_idealParam hv hz]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [unitVector, smul_smul, smul_smul]; ring_nf

/-- Every point of the ideal simplex has barycentric coordinates. -/
theorem exists_idealParam_eq {q : UpperHalfSpace} (hq : q ∈ idealSimplex v) :
    ∃ z : stdSimplex ℝ (Fin 4), (∀ i, z ≠ stdSimplex.vertex i) ∧ idealParam v z = q := by
  rw [idealSimplex_eq_sector] at hq
  obtain ⟨c, hc, h⟩ := hq
  have hT := diagonalSum_ofPoint_pos q
  have hz : ∑ i, c i * diagonalSum (infinityVector (v i)) = diagonalSum (ofPoint q) := by
    rw [h, map_sum]
    simp only [map_smul, smul_eq_mul, Function.comp_apply]
  set T := diagonalSum (ofPoint q)
  let z : stdSimplex ℝ (Fin 4) := ⟨fun i => T⁻¹ * (c i * diagonalSum (infinityVector (v i))),
    fun i => mul_nonneg (inv_pos.2 hT).le (mul_nonneg (hc i) (diagonalSum_infinityVector_pos _).le),
    by rw [← Finset.mul_sum, hz, inv_mul_cancel₀ hT.ne']⟩
  have e : ∑ i, z i • unitVector (v i) = T⁻¹ • ofPoint q := by
    rw [h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (T⁻¹ * (c i * diagonalSum (infinityVector (v i)))) • _ = _
    rw [mul_smul, mul_smul, unitVector, smul_inv_smul₀ (diagonalSum_infinityVector_pos _).ne']
    rfl
  refine ⟨z, fun i hi => unitVector_notMem_future (v i) ?_, ?_⟩
  · rw [← sum_vertex_smul (fun i => unitVector (v i)) i, ← hi, e]
    exact smul_mem_future (inv_pos.2 hT) (ofPoint_mem_future q)
  · rw [idealParam, e]
    exact conePoint_smul_ofPoint (inv_pos.2 hT) q

/-- If the four null vectors are independent, a point has only one set of coordinates. -/
theorem idealParam_injOn (hv : Function.Injective v)
    (hdet : spaceFrame.det (infinityVector ∘ v) ≠ 0) :
    InjOn (idealParam v) {z | ∀ i, z ≠ stdSimplex.vertex i} := by
  intro z hz z' hz' h
  have e := inv_smul_ofPoint_idealParam hv hz
  rw [h, inv_smul_ofPoint_idealParam hv hz', ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
  have hli : LinearIndependent ℝ (infinityVector ∘ v) :=
    ((Basis.is_basis_iff_det spaceFrame).2 (isUnit_iff_ne_zero.2 hdet)).1
  have h0 := Fintype.linearIndependent_iff.1 hli
    (fun i => (z' i - z i) * (diagonalSum (infinityVector (v i)))⁻¹) (by
      rw [← e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul, unitVector, smul_smul]
      rfl)
  refine stdSimplex.ext (funext fun i => ?_)
  have := (mul_eq_zero.1 (h0 i)).resolve_right (inv_pos.2 (diagonalSum_infinityVector_pos _)).ne'
  linarith

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- **The translates of almost every point in an ideal simplex**, by their barycentric coordinates:
there are finitely many, all in the interior, and none if the simplex is flat. -/
theorem ae_exists_finset_idealParam (hv : Function.Injective v) :
    ∀ᵐ p : UpperHalfSpace, ∃ Q : Finset (stdSimplex ℝ (Fin 4)), (∀ z ∈ Q, ∀ i, 0 < z i) ∧
      (∀ z, (∀ i, z ≠ stdSimplex.vertex i) →
        (idealParam v z ∈ MulAction.orbit S.Γ p ↔ z ∈ Q)) ∧
      (Q.Nonempty → spaceFrame.det (infinityVector ∘ v) ≠ 0) ∧
      SignType.sign (spaceFrame.det (infinityVector ∘ v)) * (Q.card : ℤ) =
        signedCount S (infinityVector ∘ v) p := by
  classical
  have := FiniteTypeFoundations.countable_group S
  have hnull : ∀ {T : Set UpperHalfSpace}, volume T = 0 →
      ∀ᵐ p : UpperHalfSpace, ∀ γ : S.Γ, γ • p ∉ T := fun hT => ae_all_iff.2 fun γ =>
    measure_eq_zero_iff_ae_notMem.1 ((Hyperbolic.UpperHalfSpace.measurePreserving_isometryEquiv
      γ.1).quasiMeasurePreserving.preimage_null hT)
  have hface : ∀ᵐ p : UpperHalfSpace, ∀ (i : Fin 4) (γ : S.Γ),
      γ • p ∉ ofPoint ⁻¹' (Submodule.span ℝ ((infinityVector ∘ v) '' {k | k ≠ i}) : Set Space) := by
    refine ae_all_iff.2 fun i => hnull (volume_preimage_ofPoint_eq_zero fun h => ?_)
    have h1 := finrank_span_finset_le_card (R := ℝ)
      ((Finset.univ.filter fun k : Fin 4 => k ≠ i).image (infinityVector ∘ v))
    rw [Finset.coe_image, Finset.coe_filter_univ, Set.finrank, h, finrank_top,
      finrank_eq_card_basis spaceFrame, Fintype.card_fin] at h1
    have h2 : ∀ i : Fin 4, (Finset.univ.filter fun k : Fin 4 => k ≠ i).card = 3 := by decide
    exact absurd (h1.trans (Finset.card_image_le.trans (h2 i).le)) (by norm_num)
  have hflat : ∀ᵐ p : UpperHalfSpace, spaceFrame.det (infinityVector ∘ v) = 0 →
      ∀ γ : S.Γ, γ • p ∉ idealSimplex v := by
    by_cases h : spaceFrame.det (infinityVector ∘ v) = 0
    · filter_upwards [hnull (volume_sector_eq_zero h)] with p hp _ γ
      rw [idealSimplex_eq_sector]
      exact hp γ
    · exact .of_forall fun p h' => (h h').elim
  filter_upwards [ae_finite_setOf_smul_mem S (volume_sector_infinityVector_lt_top v), hface, hflat]
    with p hfin hface hflat
  choose! w hw hwq using fun q (hq : q ∈ idealSimplex v) => exists_idealParam_eq hq
  rw [← idealSimplex_eq_sector] at hfin
  refine ⟨hfin.toFinset.image fun γ => w (γ • p), fun z hz i => ?_, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hz
    have hγ' := hfin.mem_toFinset.1 hγ
    refine ((w (γ • p)).2.1 i).lt_of_ne' fun h0 => hface i γ ?_
    obtain ⟨c, -, h⟩ := exists_ofPoint_idealParam_eq hv (hw _ hγ')
    rw [hwq _ hγ'] at h
    show ofPoint (γ • p) ∈ Submodule.span ℝ _
    rw [h]
    refine Submodule.sum_mem _ fun k _ => ?_
    rcases eq_or_ne k i with rfl | hk
    · rw [show (w (γ • p)) k = 0 from h0, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨γ, h⟩
      obtain ⟨c, hc, h1⟩ := exists_ofPoint_idealParam_eq hv hz
      have h' : γ • p ∈ idealSimplex v := by
        rw [show γ • p = idealParam v z from h, idealSimplex_eq_sector]
        exact ⟨_, fun i => mul_nonneg (hc i).le (z.2.1 i), h1⟩
      have hdet : spaceFrame.det (infinityVector ∘ v) ≠ 0 := fun h0 => hflat h0 _ h'
      exact ⟨γ, hfin.mem_toFinset.2 h',
        idealParam_injOn hv hdet (hw _ h') hz ((hwq _ h').trans h)⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨γ, (hwq _ (hfin.mem_toFinset.1 hγ)).symm⟩
  · rintro ⟨z, hz⟩ h0
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hz
    exact hflat h0 γ (hfin.mem_toFinset.1 hγ)
  · rw [Finset.card_image_of_injOn, signedCount, ← idealSimplex_eq_sector,
      Set.ncard_eq_toFinset_card _ hfin]
    intro γ hγ γ' hγ' h
    have h1 : γ • p = γ' • p := by
      rw [← hwq _ (hfin.mem_toFinset.1 hγ), ← hwq _ (hfin.mem_toFinset.1 hγ')]
      exact congrArg _ h
    refine (inv_mul_eq_one.1 (Subtype.ext (S.free _ (γ'⁻¹ * γ).2 p ?_))).symm
    show (γ'⁻¹ * γ) • p = p
    rw [mul_smul, h1, inv_smul_smul]

end FurtherNotions.IdealDegree

end
