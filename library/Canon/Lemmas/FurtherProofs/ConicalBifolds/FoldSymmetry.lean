/-
Symmetries of the quotient maps of space by even sign changes.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Fold
import Canon.Lemmas.FurtherProofs.WebHomology.VertexMap

/-!
# Symmetries of quotients by even sign changes

Isometries which permute the directions of two triples of rays lift to the quotients of space by the
even sign changes of the coordinates.  Linear maps which lift to linear maps are conformal.

## Main results

* `FoamBifolds.exists_map_fold`
* `FoamBifolds.exists_norm_eq_of_map_fold`
-/

open scoped RealInnerProductSpace
open InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas FurtherProofs.WebHomology
open FurtherProofs.TightWeb (tip exists_isometry_tip image_tripod_eq)

noncomputable section

namespace FoamBifolds

/-! ### Lorentz maps with the same values on the model rays -/

/-- The reflection which fixes the model rays. -/
def mirror (x : Space) : Space := pt (x 0) (-x 1) (x 2)

theorem corner_neg (x : Space) : corner (-x) = mirror (corner x) := by
  refine coord_ext fun k => ?_
  fin_cases k <;> simp [corner, mirror, cW, cA, cB, cq, sq3]

/-- A linear map of time and space is given by its values on the model rays and on the normal of
their plane. -/
theorem eq_frameMap (M : (ℝ × Space) →ₗ[ℝ] ℝ × Space) (a : ℝ × Space) :
    M a = frameMap (fun i => M (1, modelDirections i)) (M (0, pt 0 1 0)) a := by
  rw [frameMap_apply, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add,
    ← map_add]
  congr 1
  refine Prod.ext ?_ (coord_ext fun k => ?_)
  · simp [modelDirections]
    ring
  · fin_cases k <;> simp [modelDirections]
    ring

/-- Lorentz maps with the same rays as values on the model rays agree up to a reflection. -/
theorem eq_or_eq_comp_mirror {M N : (ℝ × Space) →ₗ[ℝ] ℝ × Space}
    (hM : ∀ a b, lorentz (M a) (M b) = lorentz a b) (hN : ∀ a b, lorentz (N a) (N b) = lorentz a b)
    (h : ∀ i, ∃ r : ℝ, 0 < r ∧ N (1, modelDirections i) = r • M (1, modelDirections i)) :
    (∀ a, N a = M a) ∨ ∀ a, N a = M (a.1, mirror a.2) := by
  choose r hr hNr using h
  have h1 (i j : Fin 3) (hij : i ≠ j) : r i * r j = 1 := by
    have h2 := hN (1, modelDirections i) (1, modelDirections j)
    rw [hNr, hNr, map_smul, map_smul, LinearMap.smul_apply, hM, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_comm (r j)] at h2
    refine mul_right_cancel₀ ?_ (h2.trans (one_mul _).symm)
    have h3 := inner_lt_one norm_modelDirections modelDirections_ne hij
    rw [lorentz_apply, mul_one]
    exact (by linarith : ⟪modelDirections i, modelDirections j⟫ - 1 < 0).ne
  have h2 (i : Fin 3) : N (1, modelDirections i) = M (1, modelDirections i) := by
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert i; decide
    have h3 : r i ^ 2 = 1 := by
      linear_combination r i * r k * h1 i j hij + h1 i k hik - r i ^ 2 * h1 j k hjk
    rw [hNr, (pow_eq_one_iff_of_nonneg (hr i).le two_ne_zero).1 h3, one_smul]
  -- the normal of the plane of the model rays
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.1 (injective_of_lorentz hM) (N (0, pt 0 1 0))
  have h3 (i : Fin 3) : lorentz f (1, modelDirections i) = 0 := by
    rw [← hM, hf, ← h2, hN]
    fin_cases i <;> simp [lorentz_apply, inner_eq_coords, modelDirections]
  have h4 : lorentz f f = 1 := by
    rw [← hM, hf, hN, lorentz_apply, inner_eq_coords]
    simp
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ f = u • (0, pt 0 1 0) := by
    have h5 := h3 0
    have h6 := h3 1
    have h7 := h3 2
    rw [lorentz_apply, inner_eq_coords] at h4 h5 h6 h7
    simp [modelDirections] at h5 h6 h7
    have h8 : f.1 = 0 := by linarith
    have h9 : f.2 0 = 0 := by linarith
    have h10 : f.2 2 = 0 := by linarith
    refine ⟨f.2 1, sq_eq_one_iff.1 ?_, Prod.ext (by simp [h8]) (coord_ext fun k => ?_)⟩
    · simpa [h8, h9, h10, pow_two] using h4
    · fin_cases k <;> simp [h9, h10]
  have h5 (a : ℝ × Space) : N a = M (a.1, pt (a.2 0) (u * a.2 1) (a.2 2)) := by
    rw [eq_frameMap N, eq_frameMap M]
    simp only [frameMap_apply, h2, ← hf, map_smul, pt_zero, pt_one, pt_two]
    module
  obtain rfl | rfl := hu
  · refine .inl fun a => (h5 a).trans (congrArg M (Prod.ext rfl (coord_ext fun k => ?_)))
    fin_cases k <;> simp
  · exact .inr fun a => (h5 a).trans (by rw [neg_one_mul, mirror])

/-! ### Radial extensions -/

/-- Composites of radial extensions. -/
theorem radial_radial (M : (ℝ × Space) →ₗ[ℝ] ℝ × Space) {N : (ℝ × Space) →ₗ[ℝ] ℝ × Space}
    (h : ∀ x : Space, x ≠ 0 → 0 < (N (‖x‖, x)).1 ∧ ‖(N (‖x‖, x)).2‖ = (N (‖x‖, x)).1) (x : Space) :
    radial M (radial N x) = radial (M ∘ₗ N) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radial]
  obtain ⟨ht, -⟩ := h x hx
  have h1 : 0 < ‖x‖ / (N (‖x‖, x)).1 := div_pos (norm_pos_iff.2 hx) ht
  have e : (‖radial N x‖, radial N x) = (‖x‖ / (N (‖x‖, x)).1) • N (‖x‖, x) := by
    rw [norm_radial h]
    exact Prod.ext (div_mul_cancel₀ _ ht.ne').symm rfl
  rw [radial, e, map_smul, norm_radial h, radial, Prod.smul_fst, Prod.smul_snd, smul_smul,
    smul_eq_mul, LinearMap.comp_apply]
  congr 1
  by_cases h0 : (M (N (‖x‖, x))).1 = 0
  · simp [h0]
  · field_simp

/-- The map of time and space with a given map of space. -/
def liftMap (A : Space ≃ₗᵢ[ℝ] Space) : (ℝ × Space) →ₗ[ℝ] ℝ × Space :=
  LinearMap.id.prodMap A.toLinearEquiv.toLinearMap

theorem map_radial (A : Space ≃ₗᵢ[ℝ] Space) (N : (ℝ × Space) →ₗ[ℝ] ℝ × Space) (x : Space) :
    A (radial N x) = radial (liftMap A ∘ₗ N) x := by
  simp [radial, liftMap]

theorem lorentz_liftMap (A : Space ≃ₗᵢ[ℝ] Space) (a b : ℝ × Space) :
    lorentz (liftMap A a) (liftMap A b) = lorentz a b := by
  simp [lorentz_apply, liftMap]

theorem lorentz_tilt (a b : ℝ × Space) : lorentz (tilt a) (tilt b) = 3 * lorentz a b := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [lorentz_apply, inner_eq_coords, tilt, LinearMap.coe_mk, AddHom.coe_mk]
  simp
  linear_combination (a.2 0 * b.2 0 + a.2 1 * b.2 1) * h

theorem exists_tilt_modelDirections (i : Fin 3) :
    ∃ c : ℝ, 0 < c ∧ tilt (1, modelDirections i) = c • (1, tip i) := by
  refine ⟨![1, 2, 2] i, by fin_cases i <;> simp, Prod.ext ?_ (coord_ext fun k => ?_)⟩
  · fin_cases i <;> simp [tilt, modelDirections]
    ring
  · fin_cases i <;> fin_cases k <;> simp [tilt, modelDirections, tip_eq] <;> ring

variable {m : Fin 3 → Space}

/-- Quotients by sign changes are carried to each other by isometries. -/
theorem exists_map_fold (π : Equiv.Perm (Fin 3)) : ∃ Λ : Space ≃ₗᵢ[ℝ] Space,
    ∀ (m m' : Fin 3 → Space) (L : Space ≃ₗᵢ[ℝ] Space), (∀ i, ‖m i‖ = 1) →
      (∀ i j, i ≠ j → m i ≠ m j) → (∀ i, L (m i) = m' (π i)) →
        (∀ v, L (fold m v) = fold m' (Λ v)) ∨ ∀ v, L (fold m v) = fold m' (-Λ v) := by
  obtain ⟨A, hA, -⟩ := exists_isometry_tip π
  obtain ⟨B, hB⟩ := exists_vertexMap_comp_eq (image_tripod_eq hA)
  refine ⟨B, fun m m' L hm hne hL => ?_⟩
  have hm' (i : Fin 3) : ‖m' i‖ = 1 := by rw [← π.apply_symm_apply i, ← hL, L.norm_map, hm]
  have hne' (i j : Fin 3) (hij : i ≠ j) : m' i ≠ m' j := by
    rw [← π.apply_symm_apply i, ← π.apply_symm_apply j, ← hL, ← hL]
    exact L.injective.ne (hne _ _ (π.symm.injective.ne hij))
  let M := (rayMap m' ∘ₗ untilt) ∘ₗ (liftMap A ∘ₗ tilt)
  let N := liftMap L ∘ₗ rayMap m
  have h1 (v : Space) : L (fold m v) = radial N (corner v) := map_radial L _ _
  have h2 (v : Space) : fold m' (B v) = radial M (corner v) := by
    have h3 : corner (B v) = radial untilt (vertexMap (B v)) :=
      (tiltHomeomorph.symm_apply_apply (corner (B v))).symm
    rw [fold, h3, hB, show vertexMap v = radial tilt (corner v) from rfl, map_radial,
      radial_radial _ fun _ => untilt_future, radial_radial _ fun x hx => ?_]
    simpa [liftMap] using tilt_future hx
  have h3 (a b : ℝ × Space) : lorentz (M a) (M b) = lorentz a b := by
    have h4 (a b : ℝ × Space) : lorentz (untilt a) (untilt b) = lorentz a b / 3 := by
      rw [← tilt_untilt a, ← tilt_untilt b, lorentz_tilt, untilt_tilt, untilt_tilt]
      ring
    simp only [M, LinearMap.comp_apply, lorentz_rayMap hm' hne', h4, lorentz_liftMap, lorentz_tilt]
    ring
  have h4 (a b : ℝ × Space) : lorentz (N a) (N b) = lorentz a b :=
    (lorentz_liftMap L _ _).trans (lorentz_rayMap hm hne a b)
  have h5 (i : Fin 3) :
      ∃ r : ℝ, 0 < r ∧ N (1, modelDirections i) = r • M (1, modelDirections i) := by
    obtain ⟨c, hc, hci⟩ := exists_tilt_modelDirections i
    obtain ⟨d, hd, hdi⟩ := exists_tilt_modelDirections (π i)
    have e1 : liftMap A (1, tip i) = d⁻¹ • tilt (1, modelDirections (π i)) := by
      rw [hdi, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      exact Prod.ext rfl (hA i)
    have e2 : M (1, modelDirections i) = (c * d⁻¹ * rayScale m' (π i)) • (1, m' (π i)) := by
      simp only [M, LinearMap.comp_apply, hci, map_smul, e1, untilt_tilt, rayMap_modelDirections,
        smul_smul]
    have e3 : N (1, modelDirections i) = rayScale m i • (1, m' (π i)) := by
      simp only [N, LinearMap.comp_apply, rayMap_modelDirections, map_smul]
      exact congrArg _ (Prod.ext rfl (hL i))
    have hr := rayScale_pos hm hne i
    have hr' := rayScale_pos hm' hne' (π i)
    exact ⟨rayScale m i / (c * d⁻¹ * rayScale m' (π i)), by positivity, by
      rw [e2, e3, smul_smul, div_mul_cancel₀ _ (by positivity)]⟩
  obtain h | h := eq_or_eq_comp_mirror h3 h4 h5
  · exact .inl fun v => by rw [h1, h2, show N = M from LinearMap.ext h]
  · refine .inr fun v => ?_
    have h6 (x : Space) : ‖mirror x‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      simp [norm_sq_eq, mirror, sq3]
    rw [h1, ← map_neg, h2, corner_neg, radial, radial, h6, h]

/-- Linear maps which lift to quotients by sign changes are conformal. -/
theorem exists_norm_eq_of_map_fold (hm : ∀ i, ‖m i‖ = 1) (hne : ∀ i j, i ≠ j → m i ≠ m j)
    {m' : Fin 3 → Space} (hm' : ∀ i, ‖m' i‖ = 1)
    (hne' : ∀ i j, i ≠ j → m' i ≠ m' j) (L Λ : Space →L[ℝ] Space)
    (hL : ∀ v, L (fold m v) = fold m' (Λ v)) : ∃ c : ℝ, ∀ x, ‖L x‖ = c * ‖x‖ := by
  let e (k : Fin 3) : Space := EuclideanSpace.single k 1
  -- the form `‖Λ v‖ ^ 2` is diagonal
  have h1 (i j : Fin 3) (hij : i ≠ j) : ⟪Λ (e i), Λ (e j)⟫ = 0 := by
    have h2 : fold m (e i + e j) = fold m (e i - e j) := by
      refine (fold_eq_iff hm hne _ _).2 ⟨fun l => if l = i then 1 else -1,
        ⟨fun k hk => absurd (Finset.mem_univ k) hk, by clear hij; revert i; decide⟩, ?_⟩
      refine coord_ext fun l => ?_
      by_cases hl : l = i
      · simp [e, hl, hij]
      · by_cases hl' : l = j <;> simp [e, hl, hl', hij.symm]
    have h3 := congrArg norm (congrArg L h2)
    rw [hL, hL, norm_fold hm' hne', norm_fold hm' hne', map_add, map_sub, norm_add_sq_real,
      norm_sub_sq_real] at h3
    linarith
  let q (k : Fin 3) : ℝ := ‖Λ (e k)‖ ^ 2
  have h2 (v : Space) : ‖L (fold m v)‖ = ∑ k, q k * v k ^ 2 := by
    have h3 : Λ v = v 0 • Λ (e 0) + v 1 • Λ (e 1) + v 2 • Λ (e 2) := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      exact congrArg Λ (coord_ext fun k => by fin_cases k <;> simp [e])
    rw [hL, norm_fold hm' hne', h3, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h1 0 1 (by decide), h1 0 2 (by decide), h1 1 0 (by decide), h1 1 2 (by decide),
      h1 2 0 (by decide), h1 2 1 (by decide), real_inner_self_eq_norm_sq, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, q]
    ring
  -- no value is extreme at one axis only
  have h3 (k : Fin 3) (u : ℝ) : ∃ l, l ≠ k ∧ u * (q l - q k) ≤ 0 := by
    by_contra! h4
    obtain ⟨v, hv⟩ := surjective_fold hm hne (-m k)
    have h5 : fold m (e k) = m k := by simpa using fold_axis hm hne k 1
    have h6 : ∑ l, q l * v l ^ 2 = q k := by
      rw [← h2, hv, map_neg, norm_neg, ← h5, h2]
      simp [e]
    have h7 : ∑ l, v l ^ 2 = 1 := by
      rw [← hm k, ← norm_neg, ← hv, norm_fold hm hne, norm_sq_eq, Fin.sum_univ_three, sq3]
    have h8 : ∑ l, u * (q l - q k) * v l ^ 2 = 0 := by
      simp only [mul_assoc, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, h6, h7]
      ring
    have h9 (l : Fin 3) (hl : l ≠ k) : v l = 0 := by
      have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => ?_).1 h8 l (Finset.mem_univ l)
      · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h10).resolve_left (h4 l hl).ne')
      · obtain rfl | hl := eq_or_ne l k
        · simp
        · exact mul_nonneg (h4 l hl).le (sq_nonneg _)
    have h10 : v = v k • e k := coord_ext fun l => by
      by_cases hl : l = k
      · simp [e, hl]
      · simp [e, hl, h9]
    rw [h10, fold_axis hm hne] at hv
    have h11 := congrArg (⟪m k, ·⟫) hv
    simp only [real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, hm] at h11
    nlinarith [sq_nonneg (v k)]
  have h4 : q 1 = q 0 ∧ q 2 = q 0 := by
    have h5 (k : Fin 3) := And.intro (h3 k 1) (h3 k (-1))
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ] at h5
    grind
  refine ⟨q 0, fun x => ?_⟩
  obtain ⟨v, rfl⟩ := surjective_fold hm hne x
  rw [h2, norm_fold hm hne, norm_sq_eq, Fin.sum_univ_three, h4.1, h4.2, sq3]
  ring

end FoamBifolds
