/-
Space-time with a tetrahedral cone as a bifold in normal coordinates.
-/
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Fibres
import Canon.Lemmas.StatementNotions.ConicalBifold.SmoothChart

/-!
# The standard bifold at a tetrahedral point

Space-time is the quotient of four-space by the even sign changes, with the cone on the edges of a
regular tetrahedron as the image of the points with a stabiliser.  This is a bifold in normal
coordinates, with a flat metric and all symmetries of the cone.

## Main definitions

* `GaugeAnalysis.TetrahedralCone.atlas`, `metric`: space-time as a flat bifold.
* `GaugeAnalysis.TetrahedralCone.tetrahedralBifold`: the standard bifold at a tetrahedral point.

## Main results

* `GaugeAnalysis.TetrahedralCone.isConicalAt_atlas`: normal coordinates.
* `GaugeAnalysis.TetrahedralCone.exists_lift_of_isometry`: symmetries.
-/

open Finset Function Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open StatementNotions.ConicalBifold
open FoamBifolds (TetrahedralBifold tetrahedralCone tetrahedronVertex)
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

variable {x y : Coord 4} {i j : Fin 4}

/-- A point is free if at most one coordinate is zero. -/
theorem isFree_iff : IsFree (univ : Finset (Fin 4)) x ↔ ∀ i j, x i = 0 → x j = 0 → i = j := by
  constructor
  · intro h i j hi hj
    by_contra hij
    have h1 := h (Pi.mulSingle i (-1) * Pi.mulSingle j (-1))
      ⟨fun k hk => absurd (mem_univ k) hk, by simp [prod_mul_distrib]⟩ (coord_ext fun k => by
        rcases eq_or_ne k i with rfl | hki
        · simp [hi]
        · rcases eq_or_ne k j with rfl | hkj
          · simp [hj]
          · simp [hki, hkj])
    have := congrFun h1 i
    simp [hij] at this
  · intro h
    by_contra hf
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (two_le_card_of_not_isFree hf)
    exact hij (h i j (by simpa using hi) (by simpa using hj))

/-- A point with two coordinates equal to zero goes to the cone. -/
theorem fold_mem_cone (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) :
    timeEquiv.symm (fold x) ∈ tetrahedralCone := by
  have ha := squares_nonneg x
  have hi' : squares x i = 0 := by simp [squares, hi]
  have hj' : squares x j = 0 := by simp [squares, hj]
  have h0 : height x = 0 := by rw [height, prod_eq_zero (mem_univ i) hi, zero_div]
  set g := ‖x‖ ^ 2 / ‖blend x‖ with hg
  have hg0 : 0 ≤ g := by positivity
  have h1 : coef (squares x) i = 0 := by
    rw [coef_of_eq_zero ha hi', share, prod_eq_zero (mem_erase.2 ⟨hij.symm, mem_univ j⟩) hj',
      zero_div, neg_zero]
  have h2 : coef (squares x) j = 0 := by
    rw [coef_of_eq_zero ha hj', share, prod_eq_zero (mem_erase.2 ⟨hij, mem_univ i⟩) hi',
      zero_div, neg_zero]
  have h3 {k : Fin 4} (hk : k ≠ i) : 0 ≤ coef (squares x) k := (ha k).trans (le_coef ha hi' hk)
  obtain ⟨σ, rfl, rfl⟩ := exists_perm hij
  refine ⟨?_, σ 0, σ 1, g * coef (squares x) (σ 0), g * coef (squares x) (σ 1),
    mul_nonneg hg0 (h3 (by simp)), mul_nonneg hg0 (h3 (by simp)), ?_⟩
  · change g * (4 * √2 * height x) = 0
    simp [h0]
  · change spaceProj (g • blend x) = _
    have h4 : spaceProj (blend x) = ∑ k, coef (squares x) k • tetrahedronVertex k := rfl
    rw [map_smul, h4, ← Equiv.sum_comp σ, Fin.sum_univ_four, h1, h2]
    simp [smul_smul]

/-- **The singular set.** -/
theorem mem_cone_iff (x : Coord 4) :
    timeEquiv.symm (fold x) ∈ tetrahedralCone ↔ ¬ IsFree (univ : Finset (Fin 4)) x := by
  constructor
  · rintro ⟨h0, j, k, s, t, hs, ht, h⟩ hf
    rw [isFree_iff] at hf
    obtain ⟨hx, -⟩ := bijective_fderiv_fold hf
    have ha := squares_nonneg x
    obtain ⟨c, hc, h1⟩ := exists_fold_zero_eq x
    obtain ⟨m, -, hm⟩ := prod_eq_zero_iff.1
      ((mul_eq_zero.1 (h1.symm.trans h0)).resolve_left hc.ne')
    have hpos {l : Fin 4} (hl : l ≠ m) : 0 < squares x l :=
      sq_pos_of_ne_zero fun h => hl (hf l m h hm)
    have hm' : squares x m = 0 := by simp [squares, hm]
    have hcm : coef (squares x) m < 0 := by
      rw [coef_of_eq_zero ha hm', neg_lt_zero]
      exact div_pos (prod_pos fun l hl => hpos (ne_of_mem_erase hl)) (pairSum_squares_pos hx)
    set g := ‖x‖ ^ 2 / ‖blend x‖
    have hg : 0 < g := div_pos (pow_pos (norm_pos_iff.2 (ne_zero_of_offAxes hx)) 2)
      (norm_pos_iff.2 (blend_ne_zero (ne_zero_of_offAxes hx)))
    let b : Fin 4 → ℝ := Pi.single j s + Pi.single k t
    have hb : 0 ≤ b := add_nonneg (Pi.single_nonneg.2 hs) (Pi.single_nonneg.2 ht)
    have h2 : place 0 (g • coef (squares x) - b) = 0 := by
      have h3 : g • ∑ l, coef (squares x) l • tetrahedronVertex l =
          s • tetrahedronVertex j + t • tetrahedronVertex k := by
        rw [← h]
        exact (spaceProj.map_smul g (blend x)).symm
      have h4 : ∑ l, (g • coef (squares x) - b) l • tetrahedronVertex l = 0 := by
        simp only [b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_smul, add_smul,
          sum_sub_distrib, sum_add_distrib, smul_assoc, ← smul_sum, h3]
        simp [Pi.single_apply, ite_smul]
      rw [place, h4]
      exact coord_ext fun k => by cases k using Fin.cases <;> rfl
    obtain ⟨l, hlj, hlk, hlm⟩ : ∃ l : Fin 4, l ≠ j ∧ l ≠ k ∧ l ≠ m := by
      clear * -
      revert j k m
      decide
    have h3 := ((eq_of_place_eq_zero h2).2 l).trans ((eq_of_place_eq_zero h2).2 m).symm
    have h4 : b l = 0 := by simp [b, hlj, hlk]
    have h5 := (hpos hlm).trans_le (le_coef ha hm' hlm)
    have h6 := hb m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h4, Pi.zero_apply] at h3 h6
    nlinarith
  · intro h
    rw [isFree_iff] at h
    push Not at h
    obtain ⟨i, j, hi, hj, hij⟩ := h
    exact fold_mem_cone hij hi hj

/-- Space-time as a bifold that is singular along the cone. -/
def atlas : BifoldAtlas 4 𝓘(ℝ, ℝ × Coord 3) (ℝ × Coord 3) tetrahedralCone where
  Index := Unit
  axes _ := univ
  card_axes _ := by simp
  domain _ := Set.univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := Set.mem_univ _
  chart _ := timeEquiv.symm ∘ fold
  continuousOn_chart _ := (timeEquiv.symm.continuous.comp continuous_fold).continuousOn
  isOpen_image _ U hU _ :=
    (timeEquiv.symm.toHomeomorph.isOpenMap.comp isOpenMap_fold) U hU
  chart_eq_iff _ x _ y _ := timeEquiv.symm.injective.eq_iff.trans (fold_eq_iff x y)
  chart_mem_iff _ x _ := mem_cone_iff x
  exists_chart p := by
    obtain ⟨x, hx⟩ := surjective_fold (timeEquiv p)
    exact ⟨(), x, Set.mem_univ x, by simp [hx]⟩
  contMDiffAt_chart _ x _ hx := contMDiffAt_iff_contDiffAt.2
    (timeEquiv.symm.contDiff.contDiffAt.comp x
      (contDiffAt_fold (bijective_fderiv_fold (isFree_iff.1 hx)).1))
  bijective_mfderiv _ x _ hx := by
    rw [mfderiv_eq_fderiv, timeEquiv.symm.comp_fderiv]
    exact timeEquiv.symm.bijective.comp (bijective_fderiv_fold (isFree_iff.1 hx)).2
  exists_lift _ _ x _ y _ h := by
    obtain ⟨s, hs, rfl⟩ := (timeEquiv.symm.injective.eq_iff.trans (fold_eq_iff x y)).1 h
    exact ⟨Set.univ, signAct s, isOpen_univ, Set.mem_univ x, subset_rfl, rfl,
      fun _ _ => Set.mem_univ _, (move s (Equiv.refl _)).contDiff.contDiffOn,
      fun r _ => congrArg timeEquiv.symm ((fold_eq_iff r _).2 ⟨s, hs, rfl⟩).symm⟩

/-- **Normal coordinates.** -/
theorem isConicalAt_atlas {p : ℝ × Coord 3} (hp : p ∈ tetrahedralCone) : atlas.IsConicalAt p := by
  obtain ⟨x, hx⟩ := surjective_fold (timeEquiv p)
  have h1 : atlas.chart () x = p := timeEquiv.symm_apply_eq.2 hx
  have h2 : IsSquareNear fold x := by
    have hf := (mem_cone_iff x).1 (by rwa [← h1] at hp)
    rw [isFree_iff] at hf
    push Not at hf
    obtain ⟨i, j, hi, hj, hij⟩ := hf
    rcases eq_or_ne x 0 with rfl | hx0
    · exact isSquareNear_fold_zero
    · exact isSquareNear_fold hx0 hij hi hj
  rw [← h1]
  exact h2.isConicalAt rfl (Set.mem_univ x) (timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph _)
    (.of_forall fun v => rfl)

theorem injective_vertex : Injective tetrahedronVertex := fun j k h => by
  have h0 := congrArg (fun v : Coord 3 => 2 * v 0 + v 1) h
  fin_cases j <;> fin_cases k <;> first | rfl | norm_num [tetrahedronVertex] at h0

/-- **Symmetries.**  The isometries of space that permute the vertices of the tetrahedron, with or
without reflection of time, lift to linear maps of four-space. -/
theorem exists_lift_of_isometry (ε : ℤˣ) (g : Coord 3 ≃ₗᵢ[ℝ] Coord 3)
    (hg : g '' Set.range tetrahedronVertex = Set.range tetrahedronVertex) :
    ∃ ψ : Coord 4 ≃ₗᵢ[ℝ] Coord 4, ∀ y,
      atlas.chart () (ψ y) = ((ε : ℤ) * (atlas.chart () y).1, g (atlas.chart () y).2) := by
  have h1 (k : Fin 4) : ∃ l, tetrahedronVertex l = g (tetrahedronVertex k) := by
    rw [← Set.mem_range, ← hg]
    exact Set.mem_image_of_mem g ⟨k, rfl⟩
  choose f hf using h1
  have hi : Injective f := fun j k h =>
    injective_vertex (g.injective (by rw [← hf, ← hf, h]))
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi)
  refine ⟨move (Pi.mulSingle 0 ε) τ.symm, fun y => ?_⟩
  change timeEquiv.symm (fold (move _ _ y)) = _
  rw [fold_move, Fintype.prod_pi_mulSingle']
  change _ = (((ε : ℤ) : ℝ) * fold y 0, g (spaceProj (fold y)))
  have h2 (c : Fin 4 → ℝ) : ∑ k, (c ∘ τ.symm) k • tetrahedronVertex k =
      g (∑ k, c k • tetrahedronVertex k) := by
    rw [map_sum, ← Equiv.sum_comp τ]
    exact sum_congr rfl fun k _ => by rw [map_smul, ← hf]; simp [τ]
  rw [← place_levels (fold y), turn_place]
  exact Prod.ext rfl (h2 _)

/-- The chart is centred at the apex. -/
theorem chart_zero : atlas.chart () 0 = 0 :=
  timeEquiv.symm_apply_eq.2 (fold_zero.trans (map_zero _).symm)

private theorem transpose_jacobian_mul_self (ψ : Coord 4 ≃ₗᵢ[ℝ] Coord 4) (y : Coord 4) :
    (jacobian ψ y)ᵀ * jacobian ψ y = 1 := by
  ext μ ν
  have h1 : fderiv ℝ ψ y = ψ.toContinuousLinearEquiv := ψ.toContinuousLinearEquiv.fderiv
  have h2 : inner ℝ (ψ (EuclideanSpace.single ν 1)) (ψ (EuclideanSpace.single μ 1)) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν := by
    rw [ψ.inner_map_map]
    simp [EuclideanSpace.inner_single_left, Matrix.one_apply, eq_comm (a := ν)]
  rw [← h2]
  simp [Matrix.mul_apply, jacobian, h1, PiLp.inner_apply, -LinearIsometryEquiv.inner_map_map]

/-- The flat metric. -/
def metric : BifoldMetric atlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := .one
  gram_lift _ _ _ _ h _ hr := by rw [mul_one, BifoldAtlas.transpose_jacobian_mul_self h hr]

/-- **The standard bifold** at a tetrahedral point. -/
def tetrahedralBifold : TetrahedralBifold where
  atlas := atlas
  isConicalAt _ := isConicalAt_atlas
  metric := metric
  isFlatAt := ⟨(), 0, Set.mem_univ _, chart_zero, .of_forall fun _ => rfl⟩
  isIsometryAt ε g hg := by
    obtain ⟨ψ, hψ⟩ := exists_lift_of_isometry ε g hg
    exact ⟨(), (), ψ, 0, Set.mem_univ _, chart_zero, Set.mem_univ _,
      ψ.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0,
      .of_forall fun y => ⟨hψ y, by
        change _ * 1 * _ = 1
        rw [mul_one, transpose_jacobian_mul_self]⟩⟩

end GaugeAnalysis.TetrahedralCone
