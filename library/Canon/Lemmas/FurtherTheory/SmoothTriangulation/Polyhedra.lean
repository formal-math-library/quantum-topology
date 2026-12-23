/-
Fine subdivisions of finite complexes, and piecewise affine cut-offs.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.PiecewiseLinear.AffineSelection
import Canon.Lemmas.SimplicialComplex.SignSubdivision
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Fine subdivisions and cut-offs

* `FurtherTheory.SmoothTriangulation.exists_fine_subdivision`: a finite complex has subdivisions
  with faces of small diameter.
* `FurtherTheory.SmoothTriangulation.exists_complex_inside`: a compact part of a polyhedron inside
  an open set has a neighbourhood there that is the polyhedron of a finite complex inside this open
  set.
* `FurtherTheory.SmoothTriangulation.exists_cutoff`: piecewise affine cut-offs.
-/

open Set Geometry Geometry.SimplicialComplex Metric

open scoped NNReal

namespace FurtherTheory.SmoothTriangulation

/-- The polyhedron of a finite complex of real tuples is compact. -/
theorem isCompact_space {q : ℕ} {K : SimplicialComplex ℝ (Fin q → ℝ)} (hK : K.faces.Finite) :
    IsCompact K.space := by
  have : K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set (Fin q → ℝ)) := rfl
  rw [this]
  exact hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- A finite complex of real tuples has subdivisions with faces of small diameter. -/
theorem exists_fine_subdivision {q : ℕ} {K : SimplicialComplex ℝ (Fin q → ℝ)}
    (hK : K.faces.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : SimplicialComplex ℝ (Fin q → ℝ), T.faces.Finite ∧ T.space = K.space ∧
      ∀ s ∈ T.faces, ∀ x ∈ convexHull ℝ (s : Set (Fin q → ℝ)),
        ∀ y ∈ convexHull ℝ (s : Set (Fin q → ℝ)), dist x y ≤ ε := by
  classical
  obtain ⟨R, hR⟩ := (isCompact_space hK).isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (R / ε)
  let φ : Fin q × ℤ → (Fin q → ℝ) →ᵃ[ℝ] ℝ := fun p =>
    (LinearMap.proj p.1).toAffineMap - AffineMap.const ℝ _ (p.2 * ε)
  obtain ⟨T, hT, hTK, -, hsign⟩ := exists_subdivision_sign_of_finite K hK
    (L := φ '' (univ ×ˢ Icc (-(N : ℤ)) N)) ((finite_univ.prod (finite_Icc _ _)).image _)
  refine ⟨T, hT, hTK, fun s hs x hx y hy => (dist_pi_le_iff hε.le).2 fun i => ?_⟩
  have hb : ∀ z ∈ convexHull ℝ (s : Set (Fin q → ℝ)), |z i| ≤ R := fun z hz =>
    (norm_le_pi_norm z i).trans (hR z (hTK ▸ T.convexHull_subset_space hs hz))
  -- no multiple of `ε` lies strictly between two coordinates of points of a face
  have key : ∀ a ∈ convexHull ℝ (s : Set (Fin q → ℝ)), ∀ b ∈ convexHull ℝ (s : Set (Fin q → ℝ)),
      b i - a i ≤ ε := by
    intro a ha b hb'
    by_contra! h
    set k : ℤ := ⌊a i / ε⌋ + 1 with hk
    have h1 : a i < k * ε := by
      have := Int.lt_floor_add_one (a i / ε)
      rw [div_lt_iff₀ hε] at this
      exact_mod_cast this
    have h2 : k * ε < b i := by
      have := Int.floor_le (a i / ε)
      rw [le_div_iff₀ hε] at this
      push_cast [hk]
      linarith
    have hkN : k ∈ Icc (-(N : ℤ)) N := by
      have hN' : R < N * ε := by rwa [div_lt_iff₀ hε] at hN
      have h3 := abs_le.1 (hb a ha)
      have h4 := abs_le.1 (hb b hb')
      constructor
      · have : -(N : ℝ) < k := by
          by_contra! h5
          nlinarith
        exact_mod_cast this.le
      · have : (k : ℝ) < N := by
          by_contra! h5
          nlinarith
        exact_mod_cast this.le
    rcases hsign s hs (φ (i, k)) ⟨(i, k), ⟨mem_univ _, hkN⟩, rfl⟩ with h5 | h5
    · have := h5 a ha
      simp only [φ, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply,
        AffineMap.const_apply] at this
      linarith
    · have := h5 b hb'
      simp only [φ, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply,
        AffineMap.const_apply] at this
      linarith
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [key x hx y hy, key y hy x hx]

/-- A compact part of a polyhedron inside an open set has a neighbourhood in the polyhedron that is
the polyhedron of a finite complex inside this open set. -/
theorem exists_complex_inside {q : ℕ} {K : SimplicialComplex ℝ (Fin q → ℝ)} (hK : K.faces.Finite)
    {A U : Set (Fin q → ℝ)} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ T : SimplicialComplex ℝ (Fin q → ℝ), T.faces.Finite ∧ T.space ⊆ K.space ∩ U ∧
      ∃ δ > 0, K.space ∩ thickening δ A ⊆ T.space := by
  obtain ⟨δ, hδ, hδU⟩ := hA.exists_thickening_subset_open hU hAU
  obtain ⟨S, hS, hSK, hd⟩ := exists_fine_subdivision hK (half_pos (half_pos hδ))
  refine ⟨HandleCalculus.restrictFaces S (fun s => convexHull ℝ (s : Set (Fin q → ℝ)) ⊆ U)
    fun s t hts hs => (convexHull_mono (Finset.coe_subset.2 hts)).trans hs,
    hS.subset fun s hs => hs.1, fun x hx => ?_, δ / 2, half_pos hδ, fun x hx => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact ⟨hSK ▸ S.convexHull_subset_space hs.1 hxs, hs.2 hxs⟩
  · have hxS : x ∈ S.space := hSK ▸ hx.1
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hxS
    refine mem_space_iff.2 ⟨s, ⟨hs, fun y hy => hδU ?_⟩, hxs⟩
    obtain ⟨a, ha, hxa⟩ := mem_thickening_iff.1 hx.2
    refine mem_thickening_iff.2 ⟨a, ha, ?_⟩
    have := hd s hs y hy x hxs
    have := dist_triangle y x a
    linarith

open PiecewiseLinear in
/-- A map that is a selection among finitely many affine maps on each of two sets is one on their
union. -/
theorem isAffineSelectionOn_union {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {f : E → F} {s t : Set E} (hs : IsAffineSelectionOn f s)
    (ht : IsAffineSelectionOn f t) : IsAffineSelectionOn f (s ∪ t) := by
  classical
  obtain ⟨A, hA⟩ := hs
  obtain ⟨B, hB⟩ := ht
  refine ⟨A ∪ B, fun x hx => hx.elim (fun h => ?_) fun h => ?_⟩
  · obtain ⟨a, ha, e⟩ := hA x h
    exact ⟨a, Finset.mem_union_left _ ha, e⟩
  · obtain ⟨a, ha, e⟩ := hB x h
    exact ⟨a, Finset.mem_union_right _ ha, e⟩

open PiecewiseLinear in
/-- A tuple of selections among finitely many affine maps is one. -/
theorem isAffineSelectionOn_pi {W : Type*} [Finite W] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → W → ℝ} {s : Set E} (h : ∀ w, IsAffineSelectionOn (fun x => f x w) s) :
    IsAffineSelectionOn f s := by
  classical
  have := Fintype.ofFinite W
  choose A hA using h
  refine ⟨(Fintype.piFinset A).image fun a => AffineMap.pi a, fun x hx => ?_⟩
  choose a ha e using fun w => hA w x hx
  exact ⟨AffineMap.pi a, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 ha), funext e⟩

open PiecewiseLinear in
/-- The distance of real tuples from a given one is a selection among finitely many affine maps. -/
theorem isAffineSelectionOn_dist {n : ℕ} (p : Fin n → ℝ) :
    IsAffineSelectionOn (fun y => dist y p) univ := by
  classical
  have hi : ∀ i : Fin n, IsAffineSelectionOn (fun y : Fin n → ℝ => |y i - p i|) univ := fun i =>
    (((isAffineSelectionOn_affine (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap univ).sub
      (isAffineSelectionOn_const (p i) univ)).abs)
  choose A hA using hi
  refine ⟨insert 0 (Finset.univ.biUnion A), fun y _ => ?_⟩
  rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h | h
  · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
    simp [dist_pi_def, h]
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ h fun b => nndist (y b) (p b)
    obtain ⟨a, ha, e⟩ := hA i y (mem_univ y)
    refine ⟨a, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩), ?_⟩
    refine Eq.trans ?_ e
    show dist y p = |y i - p i|
    rw [dist_pi_def, hi, coe_nndist, Real.dist_eq]

open PiecewiseLinear in
/-- Between a compact set and an open set that contains it there is a Lipschitz cut-off that is a
selection among finitely many affine maps. -/
theorem exists_cutoff {n : ℕ} {C O : Set (Fin n → ℝ)} (hC : IsCompact C) (hO : IsOpen O)
    (hCO : C ⊆ O) : ∃ μ : (Fin n → ℝ) → ℝ, (∃ k, LipschitzWith k μ) ∧
      IsAffineSelectionOn μ univ ∧ (∀ y, 0 ≤ μ y ∧ μ y ≤ 1) ∧ (∀ y ∈ C, μ y = 1) ∧
      ∀ y, μ y ≠ 0 → y ∈ O := by
  classical
  obtain ⟨δ, hδ, hδO⟩ := hC.exists_thickening_subset_open hO hCO
  have hε : 0 < δ / 2 := half_pos hδ
  obtain ⟨t, htC, ht, hcov⟩ := hC.finite_cover_balls hε
  -- one bump for each centre, and their maximum
  have key : ∀ s : Finset (Fin n → ℝ), ∃ μ : (Fin n → ℝ) → ℝ, (∃ k, LipschitzWith k μ) ∧
      IsAffineSelectionOn μ univ ∧ (∀ y, 0 ≤ μ y ∧ μ y ≤ 1) ∧
      (∀ y, (∃ p ∈ s, dist y p ≤ δ / 2) → μ y = 1) ∧ ∀ y, μ y ≠ 0 → ∃ p ∈ s, dist y p < δ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, ⟨0, LipschitzWith.const 0⟩, isAffineSelectionOn_const 0 univ,
        fun _ => ⟨le_rfl, zero_le_one⟩, fun y ⟨p, hp, _⟩ => absurd hp (Finset.notMem_empty p),
        fun y hy => absurd rfl hy⟩
    | insert p s _ ih =>
      obtain ⟨μ, ⟨k, hk⟩, hsel, h01, h1, h0⟩ := ih
      let φ : (Fin n → ℝ) → ℝ := fun y => max 0 (min 1 (2 - (δ / 2)⁻¹ * dist y p))
      have hφ1 : ∀ y, φ y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
      refine ⟨fun y => max (φ y) (μ y), ?_, ?_, fun y => ⟨(le_max_left _ _).trans (le_max_left _ _),
        max_le (hφ1 y) (h01 y).2⟩, fun y hy => ?_, fun y hy => ?_⟩
      · have hd : LipschitzWith (Real.toNNReal (δ / 2)⁻¹)
            fun y : Fin n → ℝ => 2 - (δ / 2)⁻¹ * dist y p := by
          refine LipschitzWith.of_dist_le_mul fun y z => ?_
          rw [Real.coe_toNNReal _ (inv_pos.2 hε).le, Real.dist_eq]
          have : |dist y p - dist z p| ≤ dist y z := abs_dist_sub_le y z p
          calc |2 - (δ / 2)⁻¹ * dist y p - (2 - (δ / 2)⁻¹ * dist z p)|
              = (δ / 2)⁻¹ * |dist y p - dist z p| := by
                rw [← abs_of_pos (inv_pos.2 hε), ← abs_mul, abs_of_pos (inv_pos.2 hε),
                  ← abs_neg]
                congr 1
                ring
            _ ≤ _ := by gcongr
        exact ⟨_, ((hd.const_min 1).const_max 0).max hk⟩
      · have hd : IsAffineSelectionOn (fun y : Fin n → ℝ => 2 - (δ / 2)⁻¹ * dist y p) univ :=
          (isAffineSelectionOn_const 2 univ).sub ((isAffineSelectionOn_dist p).const_smul _)
        exact (((isAffineSelectionOn_const 0 univ).max
          ((isAffineSelectionOn_const 1 univ).min hd)).max hsel)
      · obtain ⟨z, hz, hyz⟩ := hy
        rcases Finset.mem_insert.1 hz with rfl | hz
        · refine le_antisymm (max_le (hφ1 y) (h01 y).2) (le_trans ?_ (le_max_left _ _))
          refine le_trans (le_min le_rfl ?_) (le_max_right _ _)
          have : (δ / 2)⁻¹ * dist y z ≤ 1 := by
            rw [inv_mul_le_iff₀ hε, mul_one]
            exact hyz
          linarith
        · exact le_antisymm (max_le (hφ1 y) (h01 y).2)
            ((h1 y ⟨z, hz, hyz⟩).ge.trans (le_max_right _ _))
      · by_cases hμ : μ y = 0
        · refine ⟨p, Finset.mem_insert_self _ _, ?_⟩
          by_contra! hlt
          refine hy ?_
          have : 2 - (δ / 2)⁻¹ * dist y p ≤ 0 := by
            have : 2 ≤ (δ / 2)⁻¹ * dist y p := by
              rw [le_inv_mul_iff₀ hε]
              linarith
            linarith
          exact le_antisymm (max_le (max_le le_rfl ((min_le_right _ _).trans this)) hμ.le)
            ((h01 y).1.trans (le_max_right _ _))
        · obtain ⟨z, hz, hyz⟩ := h0 y hμ
          exact ⟨z, Finset.mem_insert_of_mem hz, hyz⟩
  obtain ⟨μ, hlip, hsel, h01, h1, h0⟩ := key ht.toFinset
  refine ⟨μ, hlip, hsel, h01, fun y hy => h1 y ?_, fun y hy => hδO ?_⟩
  · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hcov hy)
    exact ⟨p, ht.mem_toFinset.2 hp, (mem_ball.1 hyp).le⟩
  · obtain ⟨p, hp, hyp⟩ := h0 y hy
    exact mem_thickening_iff.2 ⟨p, htC (ht.mem_toFinset.1 hp), hyp⟩

end FurtherTheory.SmoothTriangulation
