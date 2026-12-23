/-
Linear maps which keep the cone on the edges of a regular tetrahedron.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Tetrahedral

/-!
# Linear symmetries of the cone on the edges of a tetrahedron

The cone on the edges of a regular tetrahedron is the set of all points at which two of the products
with the four vertices are minimal.  It is straight along the rays through the vertices, but not
across them, so linear maps which keep the cone permute these rays.  They are joined to isometries
which permute the vertices.

## Main results

* `FoamBifolds.smul_mem_tetrahedralCone`, `FoamBifolds.isClosed_tetrahedralCone`: it is a closed
  cone.
* `FoamBifolds.mem_tetrahedralCone_iff`: its equations.
* `FoamBifolds.exists_path_of_tetrahedralCone`: linear maps which keep it.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

private theorem inner_vertex (i j : Fin 4) :
    ⟪tetrahedronVertex i, tetrahedronVertex j⟫ = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;>
    simp [tetrahedronVertex, PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq] <;>
      norm_num

private theorem sum_inner_smul_vertex (x : Space) :
    ∑ i, ⟪tetrahedronVertex i, x⟫ • tetrahedronVertex i = (4 : ℝ) • x := by
  ext k
  fin_cases k <;>
    simp [tetrahedronVertex, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

private theorem sum_vertex : ∑ i, tetrahedronVertex i = 0 := by
  ext k
  fin_cases k <;> simp [tetrahedronVertex, Fin.sum_univ_four]

/-- The cone is a cone. -/
theorem smul_mem_tetrahedralCone {r : ℝ} (hr : 0 < r) (q : SpaceTime) :
    r • q ∈ tetrahedralCone ↔ q ∈ tetrahedralCone := by
  have key {r : ℝ} (hr : 0 < r) {q : SpaceTime} (hq : q ∈ tetrahedralCone) :
      r • q ∈ tetrahedralCone := by
    obtain ⟨h0, j, k, s, t, hs, ht, h⟩ := hq
    exact ⟨by simp [h0], j, k, r * s, r * t, by positivity, by positivity, by
      rw [Prod.smul_snd, h, smul_add, smul_smul, smul_smul]⟩
  refine ⟨fun h => ?_, key hr⟩
  simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using key (inv_pos.2 hr) h

/-- On the cone two of the products with the vertices are minimal. -/
theorem mem_tetrahedralCone_iff {q : SpaceTime} : q ∈ tetrahedralCone ↔ q.1 = 0 ∧ ∃ i k, i ≠ k ∧
    ⟪tetrahedronVertex i, q.2⟫ = ⟪tetrahedronVertex k, q.2⟫ ∧
      ∀ l, ⟪tetrahedronVertex i, q.2⟫ ≤ ⟪tetrahedronVertex l, q.2⟫ := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, b, s, t, hs, ht, h⟩
    obtain ⟨i, k, hik, hia, hib, hka, hkb⟩ : ∃ i k, i ≠ k ∧ i ≠ a ∧ i ≠ b ∧ k ≠ a ∧ k ≠ b := by
      clear * -
      decide +revert
    rw [h]
    refine ⟨i, k, hik, ?_, fun l => ?_⟩ <;>
      simp only [inner_add_right, inner_smul_right, inner_vertex, hia, hib, hka, hkb, if_false]
    split_ifs <;> nlinarith
  · rintro ⟨i, k, hik, h1, h2⟩
    obtain ⟨a, b, hab, h3⟩ : ∃ a b, a ≠ b ∧ ∀ l, l ≠ a ∧ l ≠ b → l = i ∨ l = k := by
      clear * - hik
      decide +revert
    refine ⟨a, b, (⟪tetrahedronVertex a, q.2⟫ - ⟪tetrahedronVertex i, q.2⟫) / 4,
      (⟪tetrahedronVertex b, q.2⟫ - ⟪tetrahedronVertex i, q.2⟫) / 4, by linarith [h2 a],
      by linarith [h2 b], smul_right_injective _ (by norm_num : (4 : ℝ) ≠ 0) ?_⟩
    have h4 : ∑ l, (⟪tetrahedronVertex l, q.2⟫ - ⟪tetrahedronVertex i, q.2⟫) • tetrahedronVertex l =
        (4 : ℝ) • q.2 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_vertex, smul_zero,
        sub_zero, sum_inner_smul_vertex]
    beta_reduce
    rw [← h4, Finset.sum_eq_add a b hab (fun l _ hl => ?_) (by simp) (by simp)]
    · module
    · obtain rfl | rfl := h3 l hl
      · rw [sub_self, zero_smul]
      · rw [h1, sub_self, zero_smul]

theorem isClosed_tetrahedralCone : IsClosed tetrahedralCone := by
  have h1 : tetrahedralCone = {q : SpaceTime | q.1 = 0} ∩ ⋃ (i : Fin 4) (k : Fin 4) (_ : i ≠ k),
      {q : SpaceTime | ⟪tetrahedronVertex i, q.2⟫ = ⟪tetrahedronVertex k, q.2⟫} ∩
        ⋂ l, {q : SpaceTime | ⟪tetrahedronVertex i, q.2⟫ ≤ ⟪tetrahedronVertex l, q.2⟫} := by
    ext q
    simp only [mem_tetrahedralCone_iff, mem_inter_iff, mem_iUnion, mem_iInter, mem_ofPred_eq,
      exists_prop]
  rw [h1]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
      (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_iInter fun l => isClosed_le (by fun_prop) (by fun_prop)))

/-- The cone is straight at a point of the ray through a vertex only along this ray. -/
private theorem exists_eq_smul {a : ℝ} (ha : 0 < a) {j : Fin 4} {u : Space}
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), ((0 : ℝ), a • tetrahedronVertex j + t • u) ∈ tetrahedralCone) :
    ∃ c : ℝ, u = c • tetrahedronVertex j := by
  let f : Fin 4 → ℝ := fun i => ⟪tetrahedronVertex i, u⟫
  have hf (i : Fin 4) : ⟪tetrahedronVertex i, u⟫ = f i := rfl
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, t * (f i - f j) < 4 * a := eventually_all.2 fun i =>
    (continuous_id.mul continuous_const).continuousAt.eventually_lt_const (by simpa using ha)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (hu.and h1)
  -- for small `t` two of the products with the other vertices are minimal
  have key (t : ℝ) (ht : |t| < δ) : ∃ i k, i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ t * f i = t * f k ∧
      ∀ l ≠ j, t * f i ≤ t * f l := by
    obtain ⟨h3, h4⟩ := h2 (y := t) (by simpa using ht)
    obtain ⟨-, i, k, hik, h5, h6⟩ := mem_tetrahedralCone_iff.1 h3
    simp only [inner_add_right, inner_smul_right, inner_vertex, hf] at h5 h6
    have hij : i ≠ j := by
      rintro rfl
      obtain ⟨l, hl⟩ := exists_ne i
      have h7 := h6 l
      rw [if_pos rfl, if_neg hl] at h7
      linarith [h4 l]
    have hkj : k ≠ j := by
      rintro rfl
      rw [if_pos rfl, if_neg hij] at h5
      linarith [h4 i]
    rw [if_neg hij, if_neg hkj] at h5
    refine ⟨i, k, hik, hij, hkj, by linarith, fun l hl => ?_⟩
    have h7 := h6 l
    rw [if_neg hij, if_neg hl] at h7
    linarith
  obtain ⟨i, k, hik, hij, hkj, h3, h4⟩ := key (δ / 2) (by rw [abs_of_pos] <;> linarith)
  obtain ⟨i', k', hik', hij', hkj', h3', h4'⟩ := key (-(δ / 2))
    (by rw [abs_neg, abs_of_pos] <;> linarith)
  have h5 : ∀ l ≠ j, f l = f i := by
    have h6 : i = i' ∨ i = k' ∨ k = i' ∨ k = k' := by
      clear * - hik hij hkj hik' hij' hkj'
      decide +revert
    have h7 : f i' = f i := by
      obtain rfl | rfl | rfl | rfl := h6 <;> nlinarith
    exact fun l hl => by nlinarith [h4 l hl, h4' l hl]
  refine ⟨(f j - f i) / 4, smul_right_injective _ (by norm_num : (4 : ℝ) ≠ 0) ?_⟩
  have h6 : ∑ l, (f l - f i) • tetrahedronVertex l = (4 : ℝ) • u := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_vertex, smul_zero, sub_zero]
    exact sum_inner_smul_vertex u
  beta_reduce
  rw [← h6, Finset.sum_eq_single j (fun l _ hl => by rw [h5 l hl, sub_self, zero_smul]) (by simp),
    smul_smul, mul_div_cancel₀ _ (by norm_num)]

/-- Linear maps which keep the cone permute the rays through the vertices. -/
private theorem exists_eq_smul_vertex {N : Space →ₗ[ℝ] Space} (hN : Function.Bijective N)
    (h : ∀ y, ((0 : ℝ), N y) ∈ tetrahedralCone ↔ ((0 : ℝ), y) ∈ tetrahedralCone) (i : Fin 4) :
    ∃ k, ∃ c : ℝ, 0 < c ∧ N (tetrahedronVertex i) = c • tetrahedronVertex k := by
  have hi : N (tetrahedronVertex i) ≠ 0 := (map_ne_zero_iff N hN.1).2 fun h0 => by
    simpa [h0] using inner_vertex i i
  obtain ⟨-, j, k, s, t, hs, ht, hst⟩ := (h (tetrahedronVertex i)).2
    ⟨rfl, i, i, 1, 0, zero_le_one, le_rfl, by simp⟩
  dsimp only at hst
  obtain rfl | hs := hs.eq_or_lt
  · exact ⟨k, t, ht.lt_of_ne fun h0 => hi (by simpa [← h0] using hst), by simpa using hst⟩
  obtain rfl | ht := ht.eq_or_lt
  · exact ⟨j, s, hs, by simpa using hst⟩
  obtain rfl | hjk := eq_or_ne j k
  · exact ⟨j, s + t, add_pos hs ht, by rw [hst, add_smul]⟩
  obtain ⟨w, hw⟩ := hN.2 (tetrahedronVertex j)
  obtain ⟨c, hc⟩ := exists_eq_smul one_pos (j := i) (u := w) <| by
    filter_upwards [eventually_gt_nhds (neg_lt_zero.2 hs)] with r hr
    refine (h _).1 ⟨rfl, j, k, s + r, t, by linarith, ht.le, ?_⟩
    simp only [map_add, map_smul, one_smul, hst, hw]
    module
  rw [hc, map_smul, hst] at hw
  have h1 := congrArg (fun y => ⟪tetrahedronVertex j, y⟫) hw
  have h2 := congrArg (fun y => ⟪tetrahedronVertex k, y⟫) hw
  simp only [inner_add_right, inner_smul_right, inner_vertex, if_true, hjk, hjk.symm, if_false]
    at h1 h2
  have h3 : c * t = 0 := by linarith
  obtain rfl | rfl := mul_eq_zero.1 h3
  · norm_num at h1
  · exact (lt_irrefl _ ht).elim

/-- Linear maps which keep the cone are multiples of isometries which permute the vertices. -/
private theorem exists_eq_smul_isometry {N : Space →ₗ[ℝ] Space} (hN : Function.Bijective N)
    (h : ∀ y, ((0 : ℝ), N y) ∈ tetrahedralCone ↔ ((0 : ℝ), y) ∈ tetrahedralCone) :
    ∃ c : ℝ, 0 < c ∧ ∃ g : Space ≃ₗᵢ[ℝ] Space,
      g '' range tetrahedronVertex = range tetrahedronVertex ∧ ∀ y, N y = c • g y := by
  choose π a ha hπ using exists_eq_smul_vertex hN h
  have hinj : Function.Injective π := fun i k hik => by
    by_contra hne
    have h1 : a k • tetrahedronVertex i = a i • tetrahedronVertex k := hN.1 (by
      rw [map_smul, map_smul, hπ, hπ, hik, smul_smul, smul_smul, mul_comm])
    have h2 := congrArg (fun y => ⟪tetrahedronVertex i, y⟫) h1
    simp only [inner_smul_right, inner_vertex, if_true, hne, if_false] at h2
    linarith [ha i, ha k]
  have hsum (f : Fin 4 → ℝ) (k : Fin 4) :
      ⟪tetrahedronVertex (π k), ∑ i, f i • tetrahedronVertex (π i)⟫ = 4 * f k - ∑ i, f i := by
    have h1 (i : Fin 4) : ⟪tetrahedronVertex (π k), tetrahedronVertex (π i)⟫ =
        (if k = i then 4 else 0) - 1 := by
      simp only [inner_vertex, hinj.eq_iff]
      split_ifs <;> norm_num
    simp only [inner_sum, inner_smul_right, h1, mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_comm]
  -- the factors are the same
  have h0 : ∑ i, a i • tetrahedronVertex (π i) = 0 := by
    rw [← map_zero N, ← sum_vertex, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hπ i).symm
  have ha' (k : Fin 4) : a k = a 0 := by
    have h1 := hsum a k
    have h2 := hsum a 0
    rw [h0, inner_zero_right] at h1 h2
    linarith
  have hN' (x : Space) (k : Fin 4) :
      ⟪tetrahedronVertex (π k), N x⟫ = a 0 * ⟪tetrahedronVertex k, x⟫ := by
    have h1 := hsum (fun i => ⟪tetrahedronVertex i, x⟫) k
    have h2 : ∑ i, ⟪tetrahedronVertex i, x⟫ = 0 := by
      rw [← sum_inner, sum_vertex, inner_zero_left]
    have h3 : (4 : ℝ) • N x =
        a 0 • ∑ i, ⟪tetrahedronVertex i, x⟫ • tetrahedronVertex (π i) := by
      rw [← map_smul, ← sum_inner_smul_vertex, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hπ, ha', smul_comm]
    have h4 := congrArg (fun y => ⟪tetrahedronVertex (π k), y⟫) h3
    simp only [inner_smul_right, h1, h2] at h4
    linarith
  have hnorm (x : Space) : ∑ i, ⟪tetrahedronVertex i, x⟫ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← sum_inner_smul_vertex, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, sq]
  have hNx (x : Space) : ‖N x‖ = a 0 * ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (ha 0).le (norm_nonneg _))]
    have h1 := hnorm (N x)
    rw [← (Finite.injective_iff_bijective.1 hinj).sum_comp] at h1
    simp only [hN', mul_pow, ← Finset.mul_sum, hnorm] at h1
    linarith
  let g : Space →ₗᵢ[ℝ] Space := ⟨(a 0)⁻¹ • N, fun x => by
    rw [LinearMap.smul_apply, norm_smul, hNx, norm_inv, Real.norm_of_nonneg (ha 0).le,
      inv_mul_cancel_left₀ (ha 0).ne']⟩
  have hg (x : Space) : g x = (a 0)⁻¹ • N x := rfl
  refine ⟨a 0, ha 0, g.toLinearIsometryEquiv rfl, ?_, fun y => ?_⟩
  · have h1 : ⇑(g.toLinearIsometryEquiv rfl) ∘ tetrahedronVertex = tetrahedronVertex ∘ π := by
      ext1 i
      rw [Function.comp_apply, LinearIsometry.coe_toLinearIsometryEquiv, hg, hπ, ha' i,
        inv_smul_smul₀ (ha 0).ne', Function.comp_apply]
    rw [← range_comp, h1, (Finite.injective_iff_surjective.1 hinj).range_comp]
  · rw [LinearIsometry.coe_toLinearIsometryEquiv, hg, smul_inv_smul₀ (ha 0).ne']

/-- Linear maps which keep the cone on the edges of a regular tetrahedron are joined to symmetries
of the tetrahedron. -/
theorem exists_path_of_tetrahedralCone {L : SpaceTime →L[ℝ] SpaceTime} (hL : Function.Bijective L)
    (hLS : ∀ x, L x ∈ tetrahedralCone ↔ x ∈ tetrahedralCone) :
    ∃ (ε : ℤˣ) (g : Space ≃ₗᵢ[ℝ] Space) (P : ℝ → SpaceTime →L[ℝ] SpaceTime),
      g '' range tetrahedronVertex = range tetrahedronVertex ∧ ContDiff ℝ ∞ P ∧
        P 0 = .id ℝ SpaceTime ∧ (∀ q : SpaceTime, P 1 ((ε : ℤ) * q.1, g q.2) = L q) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (P t) ∧
            ∀ x, P t x ∈ tetrahedralCone ↔ x ∈ tetrahedralCone := by
  let N : Space →ₗ[ℝ] Space := LinearMap.snd ℝ ℝ Space ∘ₗ L.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ Space
  have hN0 (y : Space) : L (0, y) = (0, N y) := by
    refine Prod.ext ?_ rfl
    let f : Space →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ Space ∘ₗ L.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ Space
    have hf (i : Fin 4) : f (tetrahedronVertex i) = 0 := ((hLS (0, tetrahedronVertex i)).2
      ⟨rfl, i, i, 1, 0, zero_le_one, le_rfl, by simp⟩).1
    have h1 : (4 : ℝ) • f y = 0 := by
      rw [← map_smul, ← sum_inner_smul_vertex, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hf, smul_zero]
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have hL1 (q : SpaceTime) : L q = (q.1 * (L (1, 0)).1, q.1 • (L (1, 0)).2 + N q.2) := by
    have h1 : q = q.1 • ((1 : ℝ), (0 : Space)) + (0, q.2) := by simp
    conv_lhs => rw [h1, map_add, map_smul, hN0]
    simp [Prod.ext_iff]
  have hN : Function.Bijective N := by
    have h1 : Function.Injective N := fun x y hxy => by
      have h2 : L (0, x) = L (0, y) := by rw [hN0, hN0, hxy]
      exact congrArg Prod.snd (hL.1 h2)
    exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩
  obtain ⟨c, hc, g, hg, hNg⟩ := exists_eq_smul_isometry hN fun y => by rw [← hN0, hLS]
  set a := (L (1, 0)).1
  set b := (L (1, 0)).2
  have ha : a ≠ 0 := fun h0 => by
    obtain ⟨q, hq⟩ := hL.2 (1, 0)
    rw [hL1, h0, mul_zero] at hq
    exact zero_ne_one (congrArg Prod.fst hq)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) * |a| = a := by
    obtain h | h := abs_choice a
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  have hεε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self ε
  obtain ⟨P, hPs, hP⟩ : ∃ P : ℝ → SpaceTime →L[ℝ] SpaceTime, ContDiff ℝ ∞ P ∧ ∀ t q, P t q =
      ((1 - t + t * |a|) * q.1, (1 - t + t * c) • q.2 + (t * q.1 * (ε : ℤ)) • b) := by
    refine ⟨fun t => (1 - t) • .id ℝ SpaceTime + t • (|a| • ContinuousLinearMap.fst ℝ ℝ Space).prod
      (c • ContinuousLinearMap.snd ℝ ℝ Space +
        (ContinuousLinearMap.fst ℝ ℝ Space).smulRight (((ε : ℤ) : ℝ) • b)), by fun_prop,
      fun t q => Prod.ext ?_ ?_⟩
    · change (1 - t) * q.1 + t * (|a| * q.1) = _
      ring
    · change (1 - t) • q.2 + t • (c • q.2 + q.1 • ((ε : ℤ) : ℝ) • b) = _
      module
  refine ⟨ε, g, P, hg, hPs, ContinuousLinearMap.ext fun q => by simp [hP], fun q => ?_,
    fun t ht => ?_⟩
  · have h1 : 1 * ((ε : ℤ) * q.1) * (ε : ℤ) = q.1 := by linear_combination q.1 * hεε
    rw [hP, hL1, hNg, h1]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · linear_combination q.1 * hε
    · rw [sub_self, zero_add, one_mul, add_comm]
  have hpos {x : ℝ} (hx : 0 < x) : 0 < 1 - t + t * x := by
    obtain h | rfl := ht.2.lt_or_eq
    · linarith [mul_nonneg ht.1 hx.le]
    · linarith
  have h1 := hpos (abs_pos.2 ha)
  have h2 (q : SpaceTime) (hq : q.1 = 0) : P t q = (1 - t + t * c) • q := by
    rw [hP, hq]
    simp [Prod.ext_iff, hq]
  have h3 : Function.Injective (P t) := (injective_iff_map_eq_zero (P t)).2 fun q hq => by
    have h4 : q.1 = 0 := (mul_eq_zero.1 (congrArg Prod.fst ((hP t q).symm.trans hq))).resolve_left
      h1.ne'
    exact (smul_eq_zero.1 ((h2 q h4).symm.trans hq)).resolve_left (hpos hc).ne'
  refine ⟨⟨h3, (LinearMap.injective_iff_surjective (f := (P t).toLinearMap)).1 h3⟩, fun q => ?_⟩
  by_cases hq : q.1 = 0
  · rw [h2 q hq, smul_mem_tetrahedralCone (hpos hc)]
  · refine iff_of_false (fun h => ?_) fun h => hq h.1
    rw [hP] at h
    exact (mul_ne_zero h1.ne' hq) h.1

end FoamBifolds
