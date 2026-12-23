import Canon.Lemmas.HigherFusion.Ribbon.Framings.Projection
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Instances.Matrix

/-!
# Linear maps to three-space made injective

A linear map `A` from a subspace `T` of `ℝ^N` to `ℝ³` is opened by the addition of its cofactors,
divided by the volume: the opened map is injective if the rank of `A` is two at least, and it leads
to `A` after a matrix whose determinant is not negative.  The opened map depends continuously on `A`
and `T` as long as the sign of the determinant of `A` does not change.

## Main definitions

* `HigherFusion.openedMap A p`: the opened map, for the projection `p` to the subspace.

## Main results

* `HigherFusion.exists_isInjectiveFactor`: a continuous family of linear maps is opened if this is
  possible near every point.
-/

open Matrix Set Filter Topology

noncomputable section

namespace HigherFusion

section Opened

/-- The matrix `m` opened by its cofactors, in terms of the metric `g` and the factor `c`. -/
def openedMatrix (m g : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  m + c • (m.adjugateᵀ * g)

variable {m g : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}

/-- The product with the transposed matrix is the sum of two metrics. -/
theorem transpose_mul_openedMatrix : mᵀ * openedMatrix m g c = mᵀ * m + (c * m.det) • g := by
  rw [openedMatrix, mul_add, Matrix.mul_smul, ← mul_assoc, ← transpose_mul, adjugate_mul,
    transpose_smul, transpose_one, smul_mul, one_mul, smul_smul]

/-- The cofactors take cross products to those of the images. -/
theorem adjugate_transpose_mulVec_cross (u v : Fin 3 → ℝ) :
    m.adjugateᵀ *ᵥ (u ⨯₃ v) = (m *ᵥ u) ⨯₃ (m *ᵥ v) := by
  ext i
  fin_cases i <;> simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three,
    adjugate_fin_three] <;> ring

/-- A matrix of rank two at least is opened to an invertible one. -/
theorem det_openedMatrix_ne_zero (hg : g.PosDef) (hc : c ≠ 0) (hm : 0 ≤ c * m.det)
    (ha : m.adjugate ≠ 0) : (openedMatrix m g c).det ≠ 0 := by
  intro h
  obtain ⟨u, hu, h⟩ := exists_mulVec_eq_zero_iff.2 h
  have h2 : (m *ᵥ u) ⬝ᵥ (m *ᵥ u) + c * m.det * (u ⬝ᵥ (g *ᵥ u)) = 0 := by
    have h' : u ⬝ᵥ ((mᵀ * openedMatrix m g c) *ᵥ u) = 0 := by
      rw [← mulVec_mulVec, h, mulVec_zero, dotProduct_zero]
    rwa [transpose_mul_openedMatrix, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      ← mulVec_mulVec, dotProduct_mulVec u mᵀ, vecMul_transpose, smul_eq_mul] at h'
  have h3 : 0 < u ⬝ᵥ (g *ᵥ u) := by simpa using hg.dotProduct_mulVec_pos hu
  have hself (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h4 : m *ᵥ u = 0 :=
    dotProduct_self_eq_zero.1 (le_antisymm (by nlinarith [mul_nonneg hm h3.le]) (hself _))
  have h5 : m.adjugateᵀ *ᵥ (g *ᵥ u) = 0 := by
    rw [openedMatrix, add_mulVec, h4, zero_add, smul_mulVec, ← mulVec_mulVec] at h
    exact (smul_eq_zero.1 h).resolve_left hc
  refine ha (transpose_injective (toLin'.injective (LinearMap.ext fun v => ?_)))
  rw [toLin'_apply, transpose_zero, map_zero, LinearMap.zero_apply]
  have h6 := adjugate_transpose_mulVec_cross (m := m) u
    ((v - ((v ⬝ᵥ u) / (u ⬝ᵥ (g *ᵥ u))) • (g *ᵥ u)) ⨯₃ u)
  rw [h4, map_zero, LinearMap.zero_apply, cross_cross_eq_smul_sub_smul', sub_dotProduct,
    smul_dotProduct, smul_eq_mul, dotProduct_comm (g *ᵥ u), div_mul_cancel₀ _ h3.ne', sub_self,
    zero_smul, sub_zero, mulVec_smul, mulVec_sub, mulVec_smul, h5, smul_zero, sub_zero] at h6
  exact (smul_eq_zero.1 h6).resolve_left fun h => hu (dotProduct_self_eq_zero.1 h)

/-- The determinants of a matrix and of the opened one have the same sign. -/
theorem det_mul_det_openedMatrix_nonneg (hg : g.PosDef) (hm : 0 ≤ c * m.det) :
    0 ≤ m.det * (openedMatrix m g c).det := by
  rw [← det_transpose m, ← det_mul, transpose_mul_openedMatrix]
  refine PosSemidef.det_nonneg (.add ?_ (hg.posSemidef.smul hm))
  simpa using posSemidef_conjTranspose_mul_self m

/-- The product of an invertible matrix `m` with `1 + adj(G) / √(det G)`, for the metric `G` that it
carries to `ℝ³`. -/
theorem add_adjugate_mul {s : ℝ} (hs : s * s = 1) (hg : g.PosDef) (hm : 0 < s * m.det) :
    (1 + (√(m * g⁻¹ * mᵀ).det)⁻¹ • (m * g⁻¹ * mᵀ).adjugate) * m =
      openedMatrix m g (s * (√g.det)⁻¹) := by
  have hd := hg.det_pos
  have h1 : (g⁻¹).adjugate = g.det⁻¹ • g := by
    rw [← mul_one (g⁻¹).adjugate, ← nonsing_inv_mul g hd.ne'.isUnit, ← mul_assoc, adjugate_mul,
      smul_mul, one_mul, det_nonsing_inv, Ring.inverse_eq_inv']
  have h2 : √(m * g⁻¹ * mᵀ).det = s * m.det * (√g.det)⁻¹ := by
    rw [det_mul, det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv',
      show m.det * g.det⁻¹ * m.det = (s * m.det) ^ 2 * g.det⁻¹ by
        linear_combination (-(m.det ^ 2 * g.det⁻¹)) * hs, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hm.le, Real.sqrt_inv]
  rw [openedMatrix, add_mul, one_mul, smul_mul, h2, adjugate_mul_distrib, adjugate_mul_distrib, h1,
    Matrix.mul_assoc, Matrix.mul_assoc, adjugate_mul, adjugate_transpose]
  congr 1
  simp only [Matrix.mul_smul, mul_one, smul_smul]
  congr 1
  have h3 : m.det ≠ 0 := fun h => by simp [h] at hm
  have h4 : √g.det ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have h5 : s ≠ 0 := fun h => by simp [h] at hs
  field_simp
  rw [Real.sq_sqrt hd.le]
  linear_combination (-g.det) * hs

/-- A linear map of the plane is injective if it takes two vectors to independent ones. -/
theorem injective_of_cross_ne_zero {m : Matrix (Fin 3) (Fin 2) ℝ} {u v : Fin 2 → ℝ}
    (h : (m *ᵥ u) ⨯₃ (m *ᵥ v) ≠ 0) : Function.Injective m.mulVec := by
  have key (x y : Fin 2 → ℝ) :
      (m *ᵥ x) ⨯₃ (m *ᵥ y) = (x 0 * y 1 - x 1 * y 0) • (m.col 0 ⨯₃ m.col 1) := by
    ext i
    fin_cases i <;> simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hc : m.col 0 ⨯₃ m.col 1 ≠ 0 := fun hc => h (by rw [key, hc, smul_zero])
  refine (injective_iff_map_eq_zero m.mulVecLin).2 fun z hz => ?_
  have hz' (y : Fin 2 → ℝ) : z 0 * y 1 - z 1 * y 0 = 0 :=
    (smul_eq_zero.1 ((key z y).symm.trans (by
      rw [show m *ᵥ z = 0 from hz, map_zero, LinearMap.zero_apply]))).resolve_right hc
  ext i
  fin_cases i
  · simpa using hz' (Pi.single 1 1)
  · simpa using hz' (Pi.single 0 1)

end Opened

variable {N d : ℕ}

/-- The linear map `A` of the subspace with the projection `p`, opened by its cofactors. -/
def openedMap (A : Matrix (Fin 3) (Fin N) ℝ) (p : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin 3) (Fin N) ℝ :=
  (1 + (√(A * p * Aᵀ).det)⁻¹ • (A * p * Aᵀ).adjugate) * (A * p)

/-- On a plane nothing changes. -/
theorem openedMap_plane (A : Matrix (Fin 3) (Fin N) ℝ) (D : Matrix (Fin N) (Fin 2) ℝ) :
    openedMap A (D * (Dᵀ * D)⁻¹ * Dᵀ) = A * D * (Dᵀ * D)⁻¹ * Dᵀ := by
  have hG : (A * (D * (Dᵀ * D)⁻¹ * Dᵀ) * Aᵀ).det = 0 := by
    obtain ⟨u, hu, hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((Dᵀ * Aᵀ).mulVecLin.ker_ne_bot_of_finrank_lt (by simp))
    refine exists_mulVec_eq_zero_iff.1 ⟨u, hu', ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ Dᵀ, ← mulVec_mulVec, ← mulVec_mulVec,
      show (Dᵀ * Aᵀ) *ᵥ u = 0 from hu, mulVec_zero, mulVec_zero]
  rw [openedMap, hG, Real.sqrt_zero, _root_.inv_zero, zero_smul, add_zero, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- The opened map in terms of a basis of a space of dimension three. -/
theorem openedMap_space {A : Matrix (Fin 3) (Fin N) ℝ} {D : Matrix (Fin N) (Fin 3) ℝ}
    (hD : Function.Injective (D *ᵥ ·)) {s : ℝ} (hs : s * s = 1) (h : 0 < s * (A * D).det) :
    openedMap A (D * (Dᵀ * D)⁻¹ * Dᵀ) =
      openedMatrix (A * D) (Dᵀ * D) (s * (√(Dᵀ * D).det)⁻¹) * (Dᵀ * D)⁻¹ * Dᵀ := by
  have hG : A * (D * (Dᵀ * D)⁻¹ * Dᵀ) * Aᵀ = A * D * (Dᵀ * D)⁻¹ * (A * D)ᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  have hg : (Dᵀ * D).PosDef := by simpa using PosDef.conjTranspose_mul_self D hD
  rw [openedMap, hG, ← add_adjugate_mul hs hg h]
  simp only [Matrix.mul_assoc]

/-- The linear map `ψ` of the subspace `T` is injective, and it leads to `A` after a matrix whose
determinant is not negative. -/
structure IsInjectiveFactor (A : Matrix (Fin 3) (Fin N) ℝ) (T : Set (Fin N → ℝ))
    (ψ : Matrix (Fin 3) (Fin N) ℝ) : Prop where
  injOn : InjOn (ψ *ᵥ ·) T
  exists_matrix : ∃ a : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ a.det ∧ ∀ v ∈ T, A *ᵥ v = a *ᵥ (ψ *ᵥ v)

/-- The linear map with the values `n` on the basis `D`. -/
theorem coordinates_mul {n : Matrix (Fin 3) (Fin d) ℝ} {D : Matrix (Fin N) (Fin d) ℝ}
    (h : Function.Injective (D *ᵥ ·)) (u : Fin d → ℝ) :
    (n * (Dᵀ * D)⁻¹ * Dᵀ) *ᵥ (D *ᵥ u) = n *ᵥ u := by
  rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    nonsing_inv_mul _ (isProjectionMatrix_range h).1.isUnit, Matrix.mul_one]

/-- Injective factors in terms of a basis. -/
theorem isInjectiveFactor_coordinates {A : Matrix (Fin 3) (Fin N) ℝ} {n : Matrix (Fin 3) (Fin d) ℝ}
    {D : Matrix (Fin N) (Fin d) ℝ} (h : Function.Injective (D *ᵥ ·))
    (hn : Function.Injective (n *ᵥ ·)) {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : 0 ≤ a.det)
    (e : A * D = a * n) : IsInjectiveFactor A (range (D *ᵥ ·)) (n * (Dᵀ * D)⁻¹ * Dᵀ) := by
  refine ⟨?_, a, ha, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ h'
    simp only [coordinates_mul h] at h'
    rw [hn h']
  · rintro _ ⟨u, rfl⟩
    rw [coordinates_mul h, mulVec_mulVec, mulVec_mulVec, e]

section Limits

variable {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X}

/-- Products of continuous families of matrices are continuous. -/
theorem continuousWithinAt_mul {l m n : ℕ} {F : X → Matrix (Fin l) (Fin m) ℝ}
    {G : X → Matrix (Fin m) (Fin n) ℝ} (hF : ContinuousWithinAt F S x₀)
    (hG : ContinuousWithinAt G S x₀) : ContinuousWithinAt (fun x => F x * G x) S x₀ :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp_continuousWithinAt (hF.prodMk hG)

/-- The metric of columns depends continuously on them. -/
theorem continuousWithinAt_transpose_mul {D : X → Matrix (Fin N) (Fin d) ℝ}
    (hD : ContinuousWithinAt D S x₀) : ContinuousWithinAt (fun x => (D x)ᵀ * D x) S x₀ :=
  continuousWithinAt_mul (continuous_id.matrix_transpose.continuousAt.comp_continuousWithinAt hD) hD

/-- A linear map of a subspace depends continuously on its values on a basis. -/
theorem continuousWithinAt_coordinates {n : X → Matrix (Fin 3) (Fin d) ℝ}
    {D : X → Matrix (Fin N) (Fin d) ℝ} (hn : ContinuousWithinAt n S x₀)
    (hD : ContinuousWithinAt D S x₀) (h : Function.Injective (D x₀ *ᵥ ·)) :
    ContinuousWithinAt (fun x => n x * ((D x)ᵀ * D x)⁻¹ * (D x)ᵀ) S x₀ := by
  have hi : ContinuousAt Inv.inv ((D x₀)ᵀ * D x₀) := continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isProjectionMatrix_range h).1)
  exact continuousWithinAt_mul (continuousWithinAt_mul hn
    (hi.comp_continuousWithinAt (f := fun x => (D x)ᵀ * D x) (continuousWithinAt_transpose_mul hD)))
      (continuous_id.matrix_transpose.continuousAt.comp_continuousWithinAt hD)

variable {A : X → Matrix (Fin 3) (Fin N) ℝ} {T : X → Set (Fin N → ℝ)}
  {p : X → Matrix (Fin N) (Fin N) ℝ} (hp : ∀ x ∈ S, IsProjectionMatrix (T x) (p x))
include hp

/-- The opened maps of planes have an injective limit. -/
theorem exists_tendsto_openedMap_plane (hx₀ : x₀ ∈ S) {D : X → Matrix (Fin N) (Fin 2) ℝ}
    (hD : ContinuousWithinAt D S x₀) (hm : ContinuousWithinAt (fun x => A x * D x) S x₀)
    (hT : ∀ᶠ x in 𝓝[S] x₀, Function.Injective (D x *ᵥ ·) ∧ range (D x *ᵥ ·) = T x)
    (hi : Function.Injective ((A x₀ * D x₀) *ᵥ ·)) :
    ∃ ψ, Tendsto (fun x => openedMap (A x) (p x)) (𝓝[S] x₀) (𝓝 ψ) ∧
      IsInjectiveFactor (A x₀) (T x₀) ψ := by
  obtain ⟨h₁, h₂⟩ := hT.self_of_nhdsWithin hx₀
  refine ⟨_, (continuousWithinAt_coordinates hm hD h₁).congr' ?_,
    h₂ ▸ isInjectiveFactor_coordinates h₁ hi (a := 1) (by simp) (Matrix.one_mul _).symm⟩
  filter_upwards [hT, eventually_mem_nhdsWithin] with x hx hxS
  rw [(hp x hxS).unique (hx.2 ▸ (isProjectionMatrix_range hx.1).2), openedMap_plane]

/-- The opened maps of spaces have an injective limit if the determinants of the maps have one
sign. -/
theorem exists_tendsto_openedMap_space (hx₀ : x₀ ∈ S) {D : X → Matrix (Fin N) (Fin 3) ℝ}
    (hD : ContinuousWithinAt D S x₀) (hm : ContinuousWithinAt (fun x => A x * D x) S x₀)
    (hT : ∀ᶠ x in 𝓝[S] x₀, Function.Injective (D x *ᵥ ·) ∧ range (D x *ᵥ ·) = T x)
    {s : ℝ} (hs : s * s = 1) (hd : ∀ᶠ x in 𝓝[S] x₀, 0 ≤ s * (A x * D x).det)
    (ha : (A x₀ * D x₀).adjugate ≠ 0) :
    ∃ ψ, Tendsto (fun x => openedMap (A x) (p x)) (𝓝[{x ∈ S | InjOn (A x *ᵥ ·) (T x)}] x₀)
      (𝓝 ψ) ∧ IsInjectiveFactor (A x₀) (T x₀) ψ := by
  obtain ⟨h₁, h₂⟩ := hT.self_of_nhdsWithin hx₀
  have hg : ((D x₀)ᵀ * D x₀).PosDef := by simpa using PosDef.conjTranspose_mul_self (D x₀) h₁
  let n : X → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    openedMatrix (A x * D x) ((D x)ᵀ * D x) (s * (√((D x)ᵀ * D x).det)⁻¹)
  have hr : 0 < (√((D x₀)ᵀ * D x₀).det)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hg.det_pos)
  have hc : 0 ≤ s * (√((D x₀)ᵀ * D x₀).det)⁻¹ * (A x₀ * D x₀).det := by
    rw [mul_right_comm]
    exact mul_nonneg (hd.self_of_nhdsWithin hx₀) hr.le
  have hn₀ : (n x₀).det ≠ 0 :=
    det_openedMatrix_ne_zero hg (mul_ne_zero (fun h => by simp [h] at hs) hr.ne') hc ha
  have hn : ContinuousWithinAt n S x₀ := by
    have hg' := continuousWithinAt_transpose_mul hD
    refine hm.fun_add (.fun_smul (continuousWithinAt_const.fun_mul (.fun_inv₀ ?_ ?_))
      (continuousWithinAt_mul ?_ hg'))
    · exact (Real.continuous_sqrt.comp'
        continuous_id.matrix_det).continuousAt.comp_continuousWithinAt hg'
    · exact (inv_pos.1 hr).ne'
    · exact continuous_id.matrix_adjugate.matrix_transpose.continuousAt.comp_continuousWithinAt hm
  refine ⟨_, Tendsto.congr' ?_ ((continuousWithinAt_coordinates hn hD h₁).mono (sep_subset _ _)),
    h₂ ▸ isInjectiveFactor_coordinates h₁ (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 hn₀.isUnit)) (a := A x₀ * D x₀ * (n x₀)⁻¹) ?_
        (nonsing_inv_mul_cancel_right _ _ hn₀.isUnit).symm⟩
  · filter_upwards [nhdsWithin_mono _ (sep_subset _ _) hT, nhdsWithin_mono _ (sep_subset _ _) hd,
      eventually_mem_nhdsWithin] with x hx hx' hxU
    rw [(hp x hxU.1).unique (hx.2 ▸ (isProjectionMatrix_range hx.1).2), openedMap_space hx.1 hs]
    refine hx'.lt_of_ne fun h => ?_
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2
      ((mul_eq_zero.1 h.symm).resolve_left fun h => by simp [h] at hs)
    rw [← mulVec_mulVec] at h
    have h0 := hxU.2 (hx.2.le ⟨v, rfl⟩) (hx.2.le ⟨0, mulVec_zero _⟩) (h.trans (mulVec_zero _).symm)
    exact hv (hx.1 (h0.trans (mulVec_zero _).symm))
  · rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_mul_inv]
    exact div_nonneg_iff.2 (mul_nonneg_iff.1 (det_mul_det_openedMatrix_nonneg hg hc))

omit hp in
/-- **A family of linear maps is opened continuously** if this is possible near every point and the
maps are injective on a dense set. -/
theorem exists_isInjectiveFactor (hS : S ⊆ closure {x ∈ S | InjOn (A x *ᵥ ·) (T x)})
    (h : ∀ x₀ ∈ S, ∃ ψ, Tendsto (fun x => openedMap (A x) (p x))
      (𝓝[{x ∈ S | InjOn (A x *ᵥ ·) (T x)}] x₀) (𝓝 ψ) ∧ IsInjectiveFactor (A x₀) (T x₀) ψ) :
    ∃ ψ : X → Matrix (Fin 3) (Fin N) ℝ, ContinuousOn ψ S ∧ (∀ x ∉ S, ψ x = 0) ∧
      ∀ x ∈ S, IsInjectiveFactor (A x) (T x) (ψ x) := by
  let ψ := extendFrom {x ∈ S | InjOn (A x *ᵥ ·) (T x)} fun x => openedMap (A x) (p x)
  refine ⟨S.indicator ψ, (continuousOn_extendFrom hS fun x hx => (h x hx).imp fun _ h => h.1).congr
    fun x hx => indicator_of_mem hx ψ, fun x hx => indicator_of_notMem hx ψ, fun x hx => ?_⟩
  obtain ⟨y, hy, hy'⟩ := h x hx
  rwa [indicator_of_mem hx, show ψ x = y from extendFrom_eq (hS hx) hy]

end Limits

end HigherFusion

end
