import Canon.Lemmas.FurtherTheory.PointDefects.MappingCylinder

/-!
# Common subdivisions with small stars

An isomorphism of complexes, which need not map simplices to simplices, is linear on the simplices
of a subdivision of its source.  Where the distances of the coordinates from one half are linear as
well, no vertex joined to an old vertex lies in a simplex that misses the old vertex.

## Main results

* `FurtherTheory.exists_fine_subdivision`: the subdivision for the vertices of both complexes.
* `DefectTQFT.StratifiedComplex.IsLinearChart.trans`: composites of linear charts.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {A R P : StratifiedComplex L c}
  {g h : ℕ → ℕ → ℝ} {C : A.Space ≃ₜ R.Space} {C' : R.Space ≃ₜ P.Space}

/-- The composite of two charts that are linear on simplices. -/
theorem IsLinearChart.trans (H : IsLinearChart A R g C) (H' : IsLinearChart R P h C') :
    IsLinearChart A P (fun i => ∑ w ∈ R.vertexFinset, g i w • h w) (C.trans C') where
  eval x := by
    rw [Homeomorph.trans_apply, H'.eval, evalAt, evalAt, H.eval]
    simp only [evalAt, Finset.sum_apply, Pi.smul_apply, smul_sum, sum_smul, smul_assoc]
    exact sum_comm
  labelAt_eq x := (H'.labelAt_eq _).trans (H.labelAt_eq x)
  orient_pos s t k hs ht hsT htT hsupp hne := by
    obtain ⟨x, hx, hcard⟩ := id hsT
    have hVx := H.label_imageSimplex hx
    have hV : (imageSimplex R g s).card = k := by
      have h1 := R.card_le hVx
      have h2 := H.card_le_imageSimplex hsT.mem_faces
      omega
    have hVT : R.IsTop (imageSimplex R g s) := ⟨x, hVx, by omega⟩
    have hVR := subset_vertexFinset hVT.mem_faces
    have hgV : ∀ j, ∀ l ∉ imageSimplex R g s, g (s.orderEmbOfFin hs j) l = 0 := fun j l hl =>
      H.apply_eq_zero hsT.mem_faces (orderEmbOfFin_mem s hs j) hl
    have hdet : frameDet t ht (fun j => ∑ w ∈ R.vertexFinset, g (s.orderEmbOfFin hs j) w • h w) =
        frameDet _ hV (fun j => g (s.orderEmbOfFin hs j)) *
          frameDet t ht fun j => h ((imageSimplex R g s).orderEmbOfFin hV j) := by
      rw [frameDet, frameDet, frameDet, ← Matrix.det_mul]
      congr 1
      ext i l
      rw [Matrix.of_apply, ← sum_subset hVR fun w _ hw => by rw [hgV i w hw, zero_smul]]
      conv_lhs => rw [← map_orderEmbOfFin_univ _ hV, sum_map]
      simp [Matrix.mul_apply]
    rw [hdet] at hne ⊢
    have h1 := H.orient_pos s _ k hs hV hsT hVT hgV (left_ne_zero_of_mul hne)
    have h2 := H'.orient_pos _ t k hV ht hVT htT (fun j l hl => ?_) (right_ne_zero_of_mul hne)
    · refine pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos h1 h2) ?_)
        (mul_self_nonneg ((R.orient (imageSimplex R g s) : ℤ) : ℝ))
      ring
    · obtain ⟨i, hi, hw⟩ := mem_biUnion.1 (orderEmbOfFin_mem _ hV j)
      obtain ⟨m, rfl⟩ : ∃ m, s.orderEmbOfFin hs m = i :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hi)
      have h0 := hsupp m l hl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [sum_eq_zero_iff_of_nonneg fun w hw => mul_nonneg ((H.mem_points (mem_vertices_of_mem
        hsT.mem_faces hi)).1 w) ((H'.mem_points (mem_vertexFinset.1 hw)).1 l)] at h0
      exact (mul_eq_zero.1 (h0 _ (mem_support.1 hw).1)).resolve_left (mem_support.1 hw).2

end DefectTQFT.StratifiedComplex

namespace FurtherTheory

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P A Q R : StratifiedComplex L c}

namespace PointDefects

/-- A subdivision in which the star of every old vertex stays close to it. -/
theorem exists_small_stars (R : StratifiedComplex L c) :
    ∃ (A : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (C : A.Space ≃ₜ R.Space),
      IsLinearChart A R g C ∧
      ∀ s ∈ A.faces, ∀ a ∈ s, ∀ u, g a = Pi.single u 1 → ∀ v ∈ s, 0 < g v u := by
  classical
  let f : (ℕ → ℝ) → ℕ → ℝ := fun z u => if u ∈ R.vertexFinset then |z u - 1 / 2| else 0
  let ε : Finset ℕ → ℕ → ℝ := fun σ u =>
    if u ∈ R.vertexFinset then if u ∈ σ then 1 else -1 else 0
  let α : Finset ℕ → (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) := fun σ =>
    (LinearMap.pi fun u => ε σ u • LinearMap.proj u).toAffineMap +
      AffineMap.const ℝ (ℕ → ℝ) fun u => -(ε σ u / 2)
  obtain ⟨A, g, C, hC, hlab, hmem, hlin, htop⟩ := exists_linear_subdivision R (fun z => f z.1)
    (continuous_pi fun u => by
      by_cases hu : u ∈ R.vertexFinset
      · simp only [f, if_pos hu]
        exact (((continuous_apply u).comp continuous_subtype_val).sub continuous_const).abs
      · simp only [f, if_neg hu]
        exact continuous_const)
    R.vertexFinset (fun z u hu => if_neg hu) (R.vertexFinset.powerset.image α) fun z => by
      refine ⟨α (R.vertexFinset.filter fun u => 1 / 2 ≤ z.1 u), mem_image_of_mem _
        (mem_powerset.2 (filter_subset _ _)), funext fun u => ?_⟩
      by_cases hu : u ∈ R.vertexFinset
      · by_cases h : 1 / 2 ≤ z.1 u
        · simp only [f, α, ε, hu, h, if_true, mem_filter, and_self, AffineMap.coe_add, Pi.add_apply,
            LinearMap.coe_toAffineMap, LinearMap.pi_apply, LinearMap.smul_apply,
            LinearMap.proj_apply, AffineMap.const_apply, smul_eq_mul]
          rw [abs_of_nonneg (sub_nonneg.2 h)]
          ring
        · simp only [f, α, ε, hu, h, if_true, if_false, mem_filter, and_false, AffineMap.coe_add,
            Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.pi_apply, LinearMap.smul_apply,
            LinearMap.proj_apply, AffineMap.const_apply, smul_eq_mul]
          rw [abs_of_neg (sub_neg.2 (not_le.1 h))]
          ring
      · simp [f, α, ε, hu]
  refine ⟨A, g, C, ⟨hC, hlab, fun s t k hs ht hsT htT hsupp _ => ?_⟩,
    fun s hs a ha u hau v hv => ?_⟩
  · obtain ⟨V, hV, -, -, hVne, hsgn⟩ := htop s k hs hsT
    obtain rfl : V = t := eq_of_subset_of_card_le (fun l hl => by
      by_contra hlt
      obtain ⟨j, hj⟩ := hVne l hl
      exact hj (hsupp j l hlt)) (by omega)
    exact hsgn
  · have hmemv : ∀ i ∈ s, g i ∈ R.points := fun i hi => hmem i (mem_vertices_of_mem hs hi)
    have hu : u ∈ R.vertexFinset := by
      by_contra h
      simpa [hau] using (hmemv a ha).2.1 u h
    let x : ℕ → ℝ := fun i => (if i = a then 1 / 2 else 0) + if i = v then 1 / 2 else 0
    have hsum : ∀ F : ℕ → ℕ → ℝ, ∑ i ∈ s, x i • F i = (1 / 2 : ℝ) • F a + (1 / 2 : ℝ) • F v :=
      fun F => by simp [x, add_smul, sum_add_distrib, ite_smul, ha, hv]
    have hout : ∀ i ∉ s, x i = 0 := fun i hi => by
      simp [x, show i ≠ a from fun h => hi (h ▸ ha), show i ≠ v from fun h => hi (h ▸ hv)]
    have hx : x ∈ A.points := mem_points_of_mem_faces hs
      (fun i => by simp only [x]; split_ifs <;> norm_num) hout
      (by simp only [x, sum_add_distrib, sum_ite_eq', ha, hv, if_true]; norm_num)
    have hxs : A.support x ⊆ s := fun i hi => by_contra fun h => (mem_support.1 hi).2 (hout i h)
    have h := congrFun (hlin s hs ⟨x, hx⟩ hxs (fun i => f (g i)) fun i _ z hz => by rw [hz]) u
    rw [hC, evalAt_eq_sum A g _ (subset_vertexFinset hs) hxs] at h
    have h0 := (hmemv v hv).1 u
    simp only [hsum, f, if_pos hu, Pi.add_apply, Pi.smul_apply, hau, Pi.single_eq_same,
      smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * g v u - 1 / 2 = g v u / 2 by ring,
      abs_of_nonneg (by linarith), show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at h
    linarith [abs_nonneg (g v u - 1 / 2)]

variable {g h : ℕ → ℕ → ℝ} {C : A.Space ≃ₜ R.Space} {C' : R.Space ≃ₜ P.Space}

/-- Small stars stay small when the old complex is a subdivision itself. -/
theorem small_stars_trans (H : IsLinearChart A R g C) (H' : IsLinearChart R P h C')
    (hg : ∀ s ∈ A.faces, ∀ a ∈ s, ∀ u, g a = Pi.single u 1 → ∀ v ∈ s, 0 < g v u) {s : Finset ℕ}
    (hs : s ∈ A.faces) {a u v : ℕ} (ha : a ∈ s) (hv : v ∈ s)
    (hau : ∑ w ∈ R.vertexFinset, g a w • h w = Pi.single u 1) :
    0 < (∑ w ∈ R.vertexFinset, g v w • h w) u := by
  have hga := H.mem_points (mem_vertices_of_mem hs ha)
  have hgv := H.mem_points (mem_vertices_of_mem hs hv)
  have hh : ∀ w ∈ R.vertexFinset, h w ∈ P.points := fun w hw =>
    H'.mem_points (mem_vertexFinset.1 hw)
  obtain ⟨w, hw⟩ := nonempty_of_mem_faces hga.2.2.1
  obtain ⟨hwR, hw0⟩ := mem_support.1 hw
  have hwu : h w = Pi.single u 1 := by
    have hl : ∀ l ≠ u, h w l = 0 := fun l hl => by
      have h0 := congrFun hau l
      rw [Pi.single_eq_of_ne hl, Finset.sum_apply] at h0
      exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i hi =>
        mul_nonneg (hga.1 i) ((hh i hi).1 l)).1 h0 w hwR)).resolve_left hw0
    have h1 := (hh w hwR).2.2.2
    have hu : u ∈ P.vertexFinset := by
      by_contra hu
      rw [sum_eq_zero fun l hl' => hl l fun e => hu (e ▸ hl')] at h1
      exact zero_ne_one h1
    rw [sum_eq_single_of_mem u hu fun l _ => hl l] at h1
    funext l
    rcases eq_or_ne l u with rfl | hlu
    · rw [h1, Pi.single_eq_same]
    · rw [hl l hlu, Pi.single_eq_of_ne hlu]
  have hgw : g a = Pi.single w 1 := congrArg Subtype.val (H'.injective_evalAt
    (a₁ := ⟨_, hga⟩) (a₂ := ⟨_, single_mem_points (mem_vertexFinset.1 hwR)⟩)
    (hau.trans (hwu.symm.trans (evalAt_single_point h _ rfl).symm)))
  rw [Finset.sum_apply]
  refine sum_pos' (fun i hi => mul_nonneg (hgv.1 i) ((hh i hi).1 u)) ⟨w, hwR, ?_⟩
  rw [Pi.smul_apply, hwu, Pi.single_eq_same, smul_eq_mul, mul_one]
  exact hg s hs a ha w hgw v hv

end PointDefects

/-- An isomorphism is linear on the simplices of a subdivision in which the stars of the vertices
of both complexes are small. -/
theorem exists_fine_subdivision (e : Iso P Q) :
    ∃ (A : StratifiedComplex L c) (C : Iso A P) (g g' : ℕ → ℕ → ℝ),
      IsLinearChart A P g C.toHomeomorph ∧ IsLinearChart A Q g' (C.trans e).toHomeomorph ∧
      (∀ s ∈ A.faces, ∀ a ∈ s, ∀ u, g a = Pi.single u 1 → ∀ v ∈ s, 0 < g v u) ∧
      ∀ s ∈ A.faces, ∀ a ∈ s, ∀ u, g' a = Pi.single u 1 → ∀ v ∈ s, 0 < g' v u := by
  obtain ⟨R, h, h', C₁, H₁, H₂⟩ := e.exists_linearCharts
  obtain ⟨A, g, C₀, H₀, hg⟩ := PointDefects.exists_small_stars R
  obtain ⟨E, hE⟩ := PointDefects.exists_iso_of_isLinearChart (H₀.trans H₁)
  have hE₁ : E.toHomeomorph = C₀.trans C₁ := Homeomorph.ext hE
  have hE₂ : (E.trans e).toHomeomorph = C₀.trans (C₁.trans e.toHomeomorph) :=
    Homeomorph.ext fun x => congrArg e.toHomeomorph (hE x)
  exact ⟨A, E, _, _, hE₁ ▸ H₀.trans H₁, hE₂ ▸ H₀.trans H₂,
    fun s hs a ha u hau v hv => PointDefects.small_stars_trans H₀ H₁ hg hs ha hv hau,
    fun s hs a ha u hau v hv => PointDefects.small_stars_trans H₀ H₂ hg hs ha hv hau⟩

end FurtherTheory

end
