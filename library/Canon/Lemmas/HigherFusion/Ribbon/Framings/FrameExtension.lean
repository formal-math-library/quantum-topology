import Mathlib.Analysis.Complex.Tietze
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Metrizable.Basic

/-!
# Extension of homotopies of frames

A homotopy of matrices over a closed part of a metrizable space, of positive determinant after time
zero, extends to the whole space.  At time zero it may be prescribed on the images of projections of
rank at least two, where its determinant may vanish.  A matrix of rank two whose determinant is not
negative becomes one of positive determinant if a small multiple of its cofactor matrix is added.

## Main results

* `HigherFusion.exists_extension_frames`
-/

open Matrix Set Topology TopologicalSpace unitInterval

namespace HigherFusion

/-- The sum of the squares of the entries. -/
def sqNorm (m : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, m i j ^ 2

/-- This sum is not negative. -/
theorem sqNorm_nonneg (m : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ sqNorm m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- It is positive for matrices that are not zero. -/
theorem sqNorm_pos {m : Matrix (Fin 3) (Fin 3) ℝ} (h : m ≠ 0) : 0 < sqNorm m := by
  refine (sqNorm_nonneg m).lt_of_ne' fun h0 => h (Matrix.ext fun i j => ?_)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h0 i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 j (Finset.mem_univ j))

/-- It is continuous. -/
theorem continuous_sqNorm : Continuous sqNorm := by
  unfold sqNorm
  fun_prop

/-- The determinant of a matrix to which a multiple of its cofactor matrix is added. -/
theorem det_add_smul_cofactor (m : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    (m + c • m.adjugateᵀ).det = m.det + c * sqNorm m.adjugate + c ^ 2 * m.det * sqNorm m +
      c ^ 3 * m.det ^ 2 := by
  simp only [det_fin_three, adjugate_fin_three, sqNorm, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.smul_apply, transpose_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val]
  ring

/-- The determinant of a matrix to which a matrix of rank one is added. -/
theorem det_add_vecMulVec (b : Matrix (Fin 3) (Fin 3) ℝ) (y k : Fin 3 → ℝ) :
    (b + vecMulVec y k).det = b.det + (b.adjugateᵀ *ᵥ k) ⬝ᵥ y := by
  simp only [det_fin_three, adjugate_fin_three, Fin.sum_univ_three, Matrix.add_apply,
    vecMulVec_apply, dotProduct, mulVec, transpose_apply, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val]
  ring

/-- The cofactor matrix acts on cross products. -/
theorem crossProduct_mulVec (m : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    crossProduct (m *ᵥ u) (m *ᵥ v) = m.adjugateᵀ *ᵥ crossProduct u v := by
  ext i
  fin_cases i <;>
  · simp only [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three,
      transpose_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
    simp
    ring

/-- The adjugate of a matrix of rank at least two is not zero. -/
theorem adjugate_ne_zero {m : Matrix (Fin 3) (Fin 3) ℝ} (h : 2 ≤ m.rank) : m.adjugate ≠ 0 := by
  intro h0
  have hc : ∀ u v, crossProduct (m *ᵥ u) (m *ᵥ v) = 0 := fun u v => by
    rw [crossProduct_mulVec, h0, transpose_zero, zero_mulVec]
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨u, hu⟩ : ∃ u, m *ᵥ u ≠ 0 := by
    by_contra! h
    exact hm (ext_of_mulVec_single fun i => by rw [h, zero_mulVec])
  have h1 : m.rank ≤ 1 := finrank_le_one ⟨m *ᵥ u, u, rfl⟩ fun ⟨_, v, hv⟩ => by
    have h2 := mt crossProduct_ne_zero_iff_linearIndependent.2 (not_not.2 (hc u v))
    rw [LinearIndependent.pair_iff' hu] at h2
    push Not at h2
    obtain ⟨c, hc⟩ := h2
    exact ⟨c, Subtype.ext (hc.trans hv)⟩
  omega

/-- An orthogonal projection of rank at least two is the identity or the projection along a unit
vector. -/
theorem exists_eq_one_sub {Q : Matrix (Fin 3) (Fin 3) ℝ} (hs : Qᵀ = Q) (hi : Q * Q = Q)
    (hr : 2 ≤ Q.rank) (h1 : Q ≠ 1) : ∃ k : Fin 3 → ℝ, k ⬝ᵥ k = 1 ∧ Q = 1 - vecMulVec k k := by
  obtain ⟨v, hv⟩ : ∃ v, Q *ᵥ v ≠ v := by
    by_contra! h
    exact h1 (ext_of_mulVec_single fun i => (h _).trans (one_mulVec _).symm)
  set w := v - Q *ᵥ v with hw
  have hw' : 0 < w ⬝ᵥ w := (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)).lt_of_ne' fun h =>
    hv (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h)).symm
  have hker : ∀ x, Q *ᵥ (x - Q *ᵥ x) = 0 := fun x => by
    rw [mulVec_sub, mulVec_mulVec, hi, sub_self]
  set k := (Real.sqrt (w ⬝ᵥ w))⁻¹ • w with hk
  have hkk : k ⬝ᵥ k = 1 := by
    rw [hk, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hw'.le, inv_mul_cancel₀ hw'.ne']
  have hQk : Q *ᵥ k = 0 := by rw [hk, mulVec_smul, hw, hker, smul_zero]
  have hk0 : k ≠ 0 := fun h => by simp [h] at hkk
  have hf : Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = 1 := by
    have h2 := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
    rw [Module.finrank_fin_fun] at h2
    have h3 : 0 < Module.finrank ℝ (LinearMap.ker Q.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨k, hQk⟩, fun h => hk0 (Subtype.ext_iff.1 h)⟩
    have h4 : 2 ≤ Module.finrank ℝ (LinearMap.range Q.mulVecLin) := hr
    omega
  refine ⟨k, hkk, ext_of_mulVec_single fun i => ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨k, hQk⟩ : LinearMap.ker Q.mulVecLin)
    fun h => hk0 (Subtype.ext_iff.1 h)).1 hf ⟨_, hker (Pi.single i 1)⟩
  have hc' : c • k = Pi.single i 1 - Q *ᵥ Pi.single i 1 := Subtype.ext_iff.1 hc
  have h5 : c = k ⬝ᵥ Pi.single i 1 := by
    have h6 := congrArg (k ⬝ᵥ ·) hc'
    simp only [dotProduct_smul, hkk, smul_eq_mul, mul_one, dotProduct_sub] at h6
    rw [h6, dotProduct_mulVec, ← mulVec_transpose, hs, hQk, zero_dotProduct, sub_zero]
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, ← h5, hc', sub_sub_cancel]

/-- The vector triple product. -/
theorem cross_cross_eq (u v w : Fin 3 → ℝ) :
    crossProduct u (crossProduct v w) = (u ⬝ᵥ w) • v - (u ⬝ᵥ v) • w := by
  ext i
  fin_cases i <;>
  · simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring

/-- The correction of a matrix `m` that agrees with `b` on the image of the projection `Q`: the part
that is left free is moved so that the determinant is not negative. -/
theorem det_add_cofactor {Q b m : Matrix (Fin 3) (Fin 3) ℝ} (hs : Qᵀ = Q) (hi : Q * Q = Q)
    (hr : 2 ≤ Q.rank) (h1 : Q ≠ 1) (hm : m * Q = b) (c : ℝ) :
    b.adjugateᵀ * Q = 0 ∧ (m + c • b.adjugateᵀ).det = m.det + c * sqNorm b.adjugate := by
  obtain ⟨k, hk, rfl⟩ := exists_eq_one_sub hs hi hr h1
  have hbk : b *ᵥ k = 0 := by
    rw [← hm, ← mulVec_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hk,
      one_smul, sub_self, mulVec_zero]
  have hb : b.adjugateᵀ * (1 - vecMulVec k k) = 0 := by
    refine ext_of_mulVec_single fun i => ?_
    have h2 : crossProduct k (crossProduct (Pi.single i 1) k) =
        (1 - vecMulVec k k) *ᵥ Pi.single i 1 := by
      rw [cross_cross_eq, hk, one_smul, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
    rw [← mulVec_mulVec, ← h2, ← crossProduct_mulVec, hbk, map_zero, LinearMap.zero_apply,
      zero_mulVec]
  have hν : b.adjugateᵀ = vecMulVec (b.adjugateᵀ *ᵥ k) k := by
    rw [mul_sub, mul_one, sub_eq_zero, mul_vecMulVec] at hb
    exact hb
  have hd : b.det = 0 := exists_mulVec_eq_zero_iff.1
    ⟨k, fun h => by simp [h] at hk, hbk⟩
  have hm' : m = b + vecMulVec (m *ᵥ k) k := by
    rw [← hm, mul_sub, mul_one, mul_vecMulVec, sub_add_cancel]
  set ν := b.adjugateᵀ *ᵥ k with hν'
  have h3 : m + c • b.adjugateᵀ = b + vecMulVec (m *ᵥ k + c • ν) k := by
    rw [add_vecMulVec, smul_vecMulVec, ← hν, ← add_assoc, ← hm']
  have h4 : sqNorm b.adjugate = ν ⬝ᵥ ν := by
    have h5 : sqNorm b.adjugate = ∑ i, ∑ j, b.adjugateᵀ i j ^ 2 := Finset.sum_comm
    rw [h5, hν]
    simp only [vecMulVec_apply, mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have h6 : ∑ i, k i ^ 2 = 1 := hk ▸ Finset.sum_congr rfl fun i _ => sq (k i)
    rw [h6, mul_one]
    exact Finset.sum_congr rfl fun i _ => sq (ν i)
  have h7 : m.det = ν ⬝ᵥ (m *ᵥ k) := by
    conv_lhs => rw [hm', det_add_vecMulVec, hd, zero_add]
  refine ⟨hb, ?_⟩
  rw [h3, det_add_vecMulVec, hd, zero_add, dotProduct_add, dotProduct_smul, smul_eq_mul, h4, h7]

/-- A positive function that is one on `C`, such that the times up to its values remain in the open
set `V`. -/
theorem exists_time {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {C : Set X}
    (hC : IsClosed C) {V : Set (X × I)} (hV : IsOpen V) (h0 : ∀ w, (w, 0) ∈ V)
    (hCV : ∀ w ∈ C, ∀ t, (w, t) ∈ V) :
    ∃ r : X → I, Continuous r ∧ (∀ w, 0 < r w) ∧ (∀ w ∈ C, r w = 1) ∧
      ∀ w, ∀ t ≤ r w, (w, t) ∈ V := by
  classical
  let := metrizableSpaceMetric X
  rcases Vᶜ.eq_empty_or_nonempty with hF | hF
  · exact ⟨1, continuous_one, fun _ => zero_lt_one, fun _ _ => rfl, fun w t _ =>
      by_contra fun h => (hF ▸ h : (w, t) ∈ (∅ : Set (X × I)))⟩
  let R : X → ℝ := fun w => Metric.infDist (w, (0 : I)) Vᶜ
  have hR : Continuous R := (Metric.continuous_infDist_pt _).comp (by fun_prop)
  have hR0 : ∀ w, 0 < R w := fun w =>
    (hV.isClosed_compl.notMem_iff_infDist_pos hF).1 fun h => h (h0 w)
  have hRV : ∀ w (t : I), (t : ℝ) < R w → (w, t) ∈ V := fun w t ht => by
    by_contra h
    have h1 : R w ≤ dist (w, (0 : I)) (w, t) := Metric.infDist_le_dist_of_mem h
    have h2 : dist (w, (0 : I)) (w, t) = t := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_comm,
        Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
    exact ht.not_ge (h1.trans_eq h2)
  let U : Set X := {w | ∀ t, (w, t) ∈ V}
  have hU : IsOpen U := by
    have h : Uᶜ = Prod.fst '' Vᶜ := by
      refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
      · obtain ⟨t, ht⟩ := not_forall.1 hy
        exact ⟨(y, t), ht, rfl⟩
      · rintro ⟨p, hp, rfl⟩ hy
        exact hp (hy p.2)
    exact isClosed_compl_iff.1 (h ▸ isClosedMap_fst_of_compactSpace _ hV.isClosed_compl)
  obtain ⟨v, hv0, hv1, hv⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hC
    (disjoint_compl_left_iff_subset.2 fun w hw => hCV w hw)
  refine ⟨fun w => ⟨max (min (R w / 2) 1) (v w), le_max_of_le_right (hv w).1,
    max_le (min_le_right _ _) (hv w).2⟩, by fun_prop, fun w => ?_, fun w hw => ?_,
      fun w t ht => ?_⟩
  · exact lt_max_of_lt_left (lt_min (half_pos (hR0 w)) one_pos)
  · exact Subtype.ext ((max_eq_right ((min_le_right _ _).trans_eq (hv1 hw).symm)).trans (hv1 hw))
  · by_cases hw : w ∈ U
    · exact hw t
    · have h1 : (t : ℝ) ≤ max (min (R w / 2) 1) (v w) := ht
      rw [hv0 hw, Pi.zero_apply, max_eq_left (le_min (half_pos (hR0 w)).le zero_le_one)] at h1
      exact hRV w t ((h1.trans (min_le_left _ _)).trans_lt (half_lt_self (hR0 w)))

/-- A continuous function that is zero exactly on the closed set `C`. -/
theorem exists_zeroSet {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {C : Set X}
    (hC : IsClosed C) : ∃ g : X → ℝ, Continuous g ∧ (∀ w ∈ C, g w = 0) ∧ ∀ w ∉ C, 0 < g w := by
  let := metrizableSpaceMetric X
  rcases C.eq_empty_or_nonempty with rfl | h
  · exact ⟨1, continuous_one, fun _ h => h.elim, fun _ _ => zero_lt_one⟩
  · exact ⟨fun w => Metric.infDist w C, Metric.continuous_infDist_pt _,
      fun w hw => Metric.infDist_zero_of_mem hw, fun w hw => (hC.notMem_iff_infDist_pos h).1 hw⟩

/-- **Extension of homotopies of frames.**  Over a closed part `C` there is a homotopy `e` of
matrices, of positive determinant after time zero, that agrees at time zero with `b` on the image of
the projection `Q`.  It extends. -/
theorem exists_extension_frames {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {C : Set X}
    (hC : IsClosed C) {Q b : X → Matrix (Fin 3) (Fin 3) ℝ} (hQ : Continuous Q) (hb : Continuous b)
    (hQs : ∀ w, (Q w)ᵀ = Q w) (hQi : ∀ w, Q w * Q w = Q w) (hQr : ∀ w, 2 ≤ (Q w).rank)
    (hbQ : ∀ w, b w * Q w = b w) (hbr : ∀ w, 2 ≤ (b w).rank) (hbd : ∀ w, 0 ≤ (b w).det)
    {e : X × I → Matrix (Fin 3) (Fin 3) ℝ} (he : ContinuousOn e (C ×ˢ univ))
    (he0 : ∀ w ∈ C, e (w, 0) * Q w = b w) (hed : ∀ w ∈ C, ∀ t, 0 < t → 0 < (e (w, t)).det) :
    ∃ f : X × I → Matrix (Fin 3) (Fin 3) ℝ, Continuous f ∧ (∀ w ∈ C, ∀ t, f (w, t) = e (w, t)) ∧
      (∀ w, f (w, 0) * Q w = b w) ∧ ∀ w t, 0 < t → 0 < (f (w, t)).det := by
  let := metrizableSpaceMetric X
  have := TietzeExtension.of_tvs ℝ (E := Matrix (Fin 3) (Fin 3) ℝ)
  obtain ⟨m, hm⟩ := ContinuousMap.exists_restrict_eq (hC.prod (isClosed_univ (X := I)))
    ⟨_, he.domRestrict⟩
  have hm' : ∀ w ∈ C, ∀ t, m (w, t) = e (w, t) := fun w hw t =>
    DFunLike.congr_fun hm ⟨(w, t), hw, trivial⟩
  -- the determinants are not negative at time zero
  have hed0 : ∀ w ∈ C, 0 ≤ (e (w, 0)).det := fun w hw => by
    have h1 : Continuous fun t : I => (m (w, t)).det := by fun_prop
    have h2 : (0 : I) ∈ closure (Ioi 0) := by
      rw [closure_Ioi' ⟨1, zero_lt_one⟩]
      exact mem_Ici.2 le_rfl
    rw [← hm' w hw 0]
    exact (isClosed_Ici.preimage h1).closure_subset_iff.2 (fun t ht =>
      ((hed w hw t ht).trans_eq (congrArg det (hm' w hw t)).symm).le) h2
  -- corrections at time zero
  let m₁ : X × I → Matrix (Fin 3) (Fin 3) ℝ := fun p => m p + (b p.1 - m (p.1, 0) * Q p.1)
  have hm₁ : Continuous m₁ := by fun_prop
  have hm₁Q : ∀ w, m₁ (w, 0) * Q w = b w := fun w => by
    simp only [m₁, add_mul, sub_mul, mul_assoc, hQi, hbQ, add_sub_cancel]
  have hbN : ∀ w, 0 < sqNorm (b w).adjugate := fun w => sqNorm_pos (adjugate_ne_zero (hbr w))
  let c : X → ℝ := fun w => max 0 (-(m₁ (w, 0)).det) / sqNorm (b w).adjugate
  have hc : Continuous c := by
    refine Continuous.div (by fun_prop) (continuous_sqNorm.comp ?_) fun w => (hbN w).ne'
    exact hb.matrix_adjugate
  let n : X × I → Matrix (Fin 3) (Fin 3) ℝ := fun p => m₁ p + c p.1 • (b p.1).adjugateᵀ
  have hn : Continuous n := hm₁.add ((hc.comp continuous_fst).smul
    (hb.matrix_adjugate.matrix_transpose.comp continuous_fst))
  have hn0 : ∀ w, n (w, 0) * Q w = b w ∧ 0 ≤ (n (w, 0)).det := fun w => by
    have h1 : n (w, 0) = m₁ (w, 0) + c w • (b w).adjugateᵀ := rfl
    by_cases hQ1 : Q w = 1
    · have h2 : m₁ (w, 0) = b w := by rw [← hm₁Q w, hQ1, mul_one]
      have h3 : c w = 0 := by
        simp only [c, h2]
        rw [max_eq_left (neg_nonpos.2 (hbd w)), zero_div]
      rw [h1, h3, zero_smul, add_zero, h2]
      exact ⟨hbQ w, hbd w⟩
    · obtain ⟨h2, h3⟩ := det_add_cofactor (hQs w) (hQi w) (hQr w) hQ1 (hm₁Q w) (c w)
      rw [h1, h3, add_mul, hm₁Q, smul_mul_assoc, h2, smul_zero, add_zero]
      refine ⟨rfl, ?_⟩
      rw [div_mul_cancel₀ _ (hbN w).ne']
      linarith [le_max_right 0 (-(m₁ (w, 0)).det)]
  have hnC : ∀ w ∈ C, ∀ t, n (w, t) = e (w, t) := fun w hw t => by
    have h1 : ∀ t, m₁ (w, t) = e (w, t) := fun t => by
      simp only [m₁, hm' w hw, he0 w hw, sub_self, add_zero]
    have h2 : c w = 0 := by
      simp only [c, h1]
      rw [max_eq_left (neg_nonpos.2 (hed0 w hw)), zero_div]
    have h3 : n (w, t) = m₁ (w, t) + c w • (b w).adjugateᵀ := rfl
    rw [h3, h2, zero_smul, add_zero, h1]
  have hnN : ∀ w, 0 < sqNorm (n (w, 0)).adjugate := fun w => by
    refine sqNorm_pos (adjugate_ne_zero ((hbr w).trans ?_))
    rw [← (hn0 w).1]
    exact rank_mul_le_left _ _
  -- the determinants become positive after time zero
  obtain ⟨g, hg, hgC, hg0⟩ := exists_zeroSet hC
  have hg' : ∀ w, 0 ≤ g w := fun w => by
    by_cases hw : w ∈ C
    exacts [(hgC w hw).ge, (hg0 w hw).le]
  let δ : X × I → ℝ := fun p => 2 * (max 0 (-(n p).det) + p.2 * g p.1)
  have hδ : Continuous δ := by fun_prop
  have hδ0 : ∀ p, 0 ≤ δ p := fun p => mul_nonneg zero_le_two
    (add_nonneg (le_max_left _ _) (mul_nonneg p.2.2.1 (hg' _)))
  let V : Set (X × I) := {p | 0 < sqNorm (n p).adjugate ∧
    δ p ^ 2 * sqNorm (n p) < sqNorm (n p).adjugate ^ 2}
  have hV : IsOpen V := by
    have h1 : Continuous fun p => sqNorm (n p).adjugate :=
      continuous_sqNorm.comp hn.matrix_adjugate
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt
      ((hδ.pow 2).mul (continuous_sqNorm.comp hn)) (h1.pow 2))
  have hVδ : ∀ p, 0 < sqNorm (n p).adjugate → δ p = 0 → p ∈ V := fun p h1 h2 => by
    refine ⟨h1, ?_⟩
    rw [h2]
    nlinarith
  have hδ' : ∀ w, δ (w, 0) = 0 := fun w => by
    simp only [δ, max_eq_left (neg_nonpos.2 (hn0 w).2), Icc.coe_zero, zero_mul, add_zero, mul_zero]
  have hδC : ∀ w ∈ C, ∀ t, δ (w, t) = 0 := fun w hw t => by
    rcases eq_or_lt_of_le (show 0 ≤ t from t.2.1) with rfl | ht
    · exact hδ' w
    · have h1 := (hed w hw t ht).le
      rw [← hnC w hw] at h1
      simp only [δ, max_eq_left (neg_nonpos.2 h1), hgC w hw, mul_zero, add_zero]
  obtain ⟨r, hr, hr0, hrC, hrV⟩ := exists_time hC hV (fun w => hVδ _ (hnN w) (hδ' w))
    fun w hw t => hVδ _ (by
      rcases eq_or_lt_of_le (show 0 ≤ t from t.2.1) with rfl | ht
      · exact hnN w
      · refine sqNorm_pos fun h2 => (hed w hw t ht).ne' ?_
        have h3 := mul_adjugate (n (w, t))
        rw [h2, mul_zero, hnC w hw] at h3
        simpa using (congrFun (congrFun h3 0) 0).symm) (hδC w hw t)
  let P : X × I → Matrix (Fin 3) (Fin 3) ℝ := fun p =>
    n p + (δ p / sqNorm (n p).adjugate) • (n p).adjugateᵀ
  have hP : ContinuousOn P V := hn.continuousOn.add ((hδ.continuousOn.div
    (continuous_sqNorm.comp hn.matrix_adjugate).continuousOn fun p hp => hp.1.ne').smul
      hn.matrix_adjugate.matrix_transpose.continuousOn)
  have hPδ : ∀ p, δ p = 0 → P p = n p := fun p hp => by
    simp only [P, hp, zero_div, zero_smul, add_zero]
  have hPd : ∀ w t, (w, t) ∈ V → 0 < t → 0 < (P (w, t)).det := fun w t hV ht => by
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨h1, h2⟩ := hV
    set N := sqNorm (n (w, t)).adjugate
    set M := sqNorm (n (w, t))
    set d := (n (w, t)).det
    have h3 : (P (w, t)).det = d + δ (w, t) + (δ (w, t) / N) ^ 2 * d * M +
        (δ (w, t) / N) ^ 3 * d ^ 2 := by
      refine (det_add_smul_cofactor _ _).trans ?_
      rw [div_mul_cancel₀ _ h1.ne']
    have h4 : 0 ≤ δ (w, t) / N := div_nonneg (hδ0 _) h1.le
    have h5 : (δ (w, t) / N) ^ 2 * M < 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_lt_one (pow_pos h1 2)]
      exact h2
    have h6 : 0 ≤ (t : ℝ) * g w := mul_nonneg t.2.1 (hg' w)
    have h7 : 0 ≤ (δ (w, t) / N) ^ 3 * d ^ 2 := mul_nonneg (pow_nonneg h4 3) (sq_nonneg d)
    rw [h3]
    rcases lt_or_ge d 0 with hd | hd
    · have h8 : δ (w, t) = 2 * (-d + t * g w) := by
        simp only [δ]
        rw [max_eq_right (neg_nonneg.2 hd.le)]
      nlinarith [mul_pos (neg_pos.2 hd) (sub_pos.2 h5)]
    · have h8 : δ (w, t) = 2 * (t * g w) := by
        simp only [δ]
        rw [max_eq_left (neg_nonpos.2 hd), zero_add]
      have h9 : 0 ≤ (δ (w, t) / N) ^ 2 * d * M :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hd) (sqNorm_nonneg _)
      by_cases hw : w ∈ C
      · have h10 : 0 < d := (hed w hw t ht).trans_eq (congrArg det (hnC w hw t)).symm
        linarith
      · have h10 : 0 < (t : ℝ) * g w := mul_pos ht' (hg0 w hw)
        linarith
  refine ⟨fun p => P (p.1, p.2 * r p.1), ?_, fun w hw t => ?_, fun w => ?_, fun w t ht => ?_⟩
  · exact hP.comp_continuous (by fun_prop) fun p => hrV _ _ (unitInterval.mul_le_right)
  · change P (w, t * r w) = _
    rw [hrC w hw, mul_one, hPδ _ (hδC w hw t), hnC w hw]
  · change P (w, 0 * r w) * Q w = _
    rw [zero_mul, hPδ _ (hδ' w)]
    exact (hn0 w).1
  · exact hPd _ _ (hrV _ _ unitInterval.mul_le_right) (mul_pos ht (hr0 w))

end HigherFusion
