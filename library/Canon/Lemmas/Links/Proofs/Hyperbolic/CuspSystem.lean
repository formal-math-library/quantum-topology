import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.CuspChart
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.CuspStabiliser
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary
import Canon.Lemmas.Links.Hyperbolic.CuspHoroball
import Canon.Lemmas.Links.Proofs.Hyperbolic.FixedAtInfinity
import Canon.Published.Hyperbolic.CuspSystem

/-!
# Cusp systems of discrete groups of hyperbolic isometries, in two forms

The cusps of a discrete group `Γ` of isometries of the upper half-space are finitely many points at
infinity with horoballs whose images under `Γ` are pairwise disjoint or equal, such that `Γ` acts
cocompactly outside these images. The library has this notion twice. In
`Published.Hyperbolic.IsCuspSystem` the horoballs are given by their centres and by points on their
horospheres. In `Hyperbolic.HalfSpaceModel.IsCuspSystem` they are given by isometries `a i` that
take the centres to `∞`: the horoball consists of the points that `a i` takes above the height `1`,
and the larger closed horoball at the height `exp (-3)` is still disjoint from its images.

If only the identity of `Γ` has fixed points, both are the same: one has to take the horoballs at a
height less than `exp (-3)`. In general `Hyperbolic.HalfSpaceModel.IsCuspSystem` asks for more: an
element with at most one fixed point at infinity has to fix an image of a cusp.

## Main results

* `Published.Links.CuspSystem.exists_isCuspSystem_iff`: the two notions agree.
* `Published.Links.CuspSystem.exists_of_isCuspSystem`: every cusp system is given by isometries.
* `Published.Links.CuspSystem.exists_isCuspSystem_forall_not`: a group with fixed points for which
  they differ.
-/

open Filter Hyperbolic Hyperbolic.HalfSpaceModel Metric OnePoint Set Topology

namespace Published.Links.CuspSystem

variable {n k : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}

/-! ### Cusp systems given by isometries -/

/-- The isometry `a` extends to the sphere at infinity by a map that takes `cuspPoint a` to `∞`. -/
theorem boundaryMap_eq_infty (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    Published.Hyperbolic.boundaryMap a (cuspPoint a) = ∞ := by
  rw [← BoundaryMap.boundaryMap, boundaryMap_cuspPoint]

/-- The stabilizer of the point that the isometry `a` takes to `∞`. -/
theorem cuspStab_eq (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    cuspStab Γ a = Published.Hyperbolic.stabilizerAtInfinity Γ (cuspPoint a) :=
  FixedAtInfinity.cuspStab_eq Γ (boundaryMap_eq_infty a)

/-- The horoball at the point that the isometry `a` takes to `∞` consists of the points that `a`
takes above a certain height. -/
theorem mem_horoball (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) {s : ℝ} (hs : 0 < s)
    {x : HalfSpaceModel n} :
    x ∈ Published.Hyperbolic.horoball (cuspPoint a) (a.symm (mk' 0 s hs)) ↔ s < (a x).height := by
  rw [← a.injective.mem_set_image, Published.Hyperbolic.image_horoball, boundaryMap_eq_infty,
    a.apply_symm_apply, Published.Hyperbolic.mem_horoball_infty, height_mk']

/-- The horosphere at this point consists of the points that `a` takes to a certain height. -/
theorem mem_horosphere (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) {s : ℝ} (hs : 0 < s)
    {x : HalfSpaceModel n} :
    x ∈ Published.Hyperbolic.horosphere (cuspPoint a) (a.symm (mk' 0 s hs)) ↔ (a x).height = s := by
  rw [← a.injective.mem_set_image, Published.Hyperbolic.image_horosphere, boundaryMap_eq_infty,
    a.apply_symm_apply, Published.Hyperbolic.mem_horosphere_infty, height_mk']

/-- A point can be moved to another height through the difference of the logarithms of the
heights. -/
theorem exists_dist_eq_log (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (x : HalfSpaceModel n) {s : ℝ}
    (hs : 0 < s) : ∃ y, (a y).height = s ∧ dist x y = |Real.log (s / (a x).height)| := by
  have ht : 0 < (a x).height := height_pos' _
  refine ⟨a.symm (mk' (horiz (a x)) s hs), by rw [a.apply_symm_apply, height_mk'], ?_⟩
  rw [← a.dist_eq, a.apply_symm_apply]
  refine Real.cosh_strictMonoOn.injOn (mem_Ici.2 dist_nonneg) (mem_Ici.2 (abs_nonneg _)) ?_
  rw [cosh_dist_horiz, Real.cosh_abs, Real.cosh_log (by positivity), horiz_mk', height_mk',
    sub_self, norm_zero]
  field_simp
  ring

variable {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {p0 : HalfSpaceModel n} {R : ℝ}

/-- The stabilizer of a cusp acts cocompactly between two horospheres. -/
theorem exists_isCompact (hc : IsCuspSystem Γ a p0 R) (i : Fin k) {c : ℝ} (hc0 : 0 < c) (C : ℝ) :
    ∃ K, IsCompact K ∧ ∀ x, c ≤ (a i x).height → (a i x).height ≤ C →
      ∃ g ∈ cuspStab Γ (a i), g x ∈ K := by
  set q := (a i).symm (mk' 0 1 one_pos)
  refine ⟨closedBall q (1 + (R ^ 2 + C ^ 2 + 1) / (2 * c)), isCompact_closedBall _ _,
    fun x h1 h2 => ?_⟩
  obtain ⟨g, hg, hgR⟩ := hc.cocompact i (horiz (a i x))
  refine ⟨g⁻¹, inv_mem hg, ?_⟩
  have hy : (a i (g q)).height = 1 := by
    rw [hc.height_eq i g hg, IsometryEquiv.apply_symm_apply, height_mk']
  rw [norm_sub_rev] at hgR
  have h3 := dist_le_of_bounds hy hc0 h1 h2 hgR
  rw [(a i).dist_eq] at h3
  rwa [mem_closedBall, ← g.dist_eq, show g (g⁻¹ x) = x from g.apply_symm_apply x]

/-- The horoballs can be enlarged a little without meeting. -/
theorem exists_separated [ProperlyDiscontinuousSMul Γ (HalfSpaceModel n)]
    (hc : IsCuspSystem Γ a p0 R) : ∃ s, 0 < s ∧ s < Real.exp (-3) ∧ ∀ i j, ∀ g ∈ Γ, ∀ x,
      s ≤ (a i x).height → s ≤ (a j (g x)).height → i = j ∧ g ∈ cuspStab Γ (a i) := by
  set e := Real.exp (-3) with he'
  have he : 0 < e := Real.exp_pos _
  choose C hC hCs using fun i => exists_isCompact hc i (half_pos he) e
  have key : ∀ᶠ s in 𝓝[<] e, ∀ i j, ∀ g ∈ {g : Γ | ((g • ·) '' C i ∩ C j).Nonempty}, ∀ x ∈ C i,
      s ≤ (a i x).height → s ≤ (a j (g.1 x)).height → i = j ∧ g.1 ∈ cuspStab Γ (a i) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => (eventually_all_finite
      (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (hC i) (hC j))).2 fun g _ => ?_
    by_cases hg : i = j ∧ g.1 ∈ cuspStab Γ (a i)
    · exact .of_forall fun _ _ _ _ _ => hg
    have hlt : ∀ x ∈ C i, -e < -min (a i x).height (a j (g.1 x)).height := fun x _ => by
      rw [neg_lt_neg_iff]
      by_contra! h
      exact hg (hc.separated i j g g.2 x (le_min_iff.1 h).1 (le_min_iff.1 h).2)
    obtain ⟨t, hte, ht⟩ := (hC i).exists_forall_le'
      (f := fun x => -min (a i x).height (a j (g.1 x)).height)
      ((continuous_height.comp (a i).continuous).min (continuous_height.comp
        ((a j).continuous.comp g.1.continuous))).neg.continuousOn hlt
    filter_upwards [Ioo_mem_nhdsLT (neg_lt.1 hte)] with s hs x hx h1 h2
    exact absurd (le_min h1 h2) (not_le.2 (by linarith [ht x hx, hs.1]))
  obtain ⟨s, hs, hse⟩ := (key.and (Ioo_mem_nhdsLT (half_lt_self he))).exists
  refine ⟨s, (half_pos he).trans hse.1, hse.2, ?_⟩
  have hmid : ∀ i j, ∀ g ∈ Γ, ∀ y, (a i y).height ∈ Icc s e → (a j (g y)).height ∈ Icc s e →
      i = j ∧ g ∈ cuspStab Γ (a i) := by
    intro i j g hg y hy hgy
    obtain ⟨u, hu, huC⟩ := hCs i y (hse.1.le.trans hy.1) hy.2
    obtain ⟨v, hv, hvC⟩ := hCs j (g y) (hse.1.le.trans hgy.1) hgy.2
    have huy : (v * g * u⁻¹) (u y) = v (g y) := congrArg (fun z => v (g z)) (u.symm_apply_apply y)
    obtain ⟨rfl, h⟩ := hs i j ⟨v * g * u⁻¹, mul_mem (mul_mem hv.1 hg) (inv_mem hu.1)⟩
      ⟨_, ⟨u y, huC, huy⟩, hvC⟩ (u y) huC (by rw [hc.height_eq i u hu]; exact hy.1)
      (by rw [huy, hc.height_eq j v hv]; exact hgy.1)
    refine ⟨rfl, ?_⟩
    have h1 := mul_mem (mul_mem (inv_mem hv) h) hu
    simpa [mul_assoc] using h1
  have hlow : ∀ i j, ∀ g ∈ Γ, ∀ x, s ≤ (a i x).height → s ≤ (a j (g x)).height →
      (a j (g x)).height < e → i = j ∧ g ∈ cuspStab Γ (a i) := by
    intro i j g hg x hx hgx hlt
    rcases le_or_gt (a i x).height e with h | h
    · exact hmid i j g hg x ⟨hx, h⟩ ⟨hgx, hlt.le⟩
    obtain ⟨y, hy, hxy⟩ := exists_dist_eq_log (g.trans (a j)) x he
    have hy' : (a j (g y)).height = e := hy
    have ht : 0 < (a j (g x)).height := height_pos' _
    have hxy' : Real.exp (-dist x y) = (a j (g x)).height / e := by
      have h1 : 0 ≤ Real.log (e / (a j (g x)).height) :=
        Real.log_nonneg ((one_le_div ht).2 hlt.le)
      rw [hxy, IsometryEquiv.trans_apply, abs_of_nonneg h1, ← Real.log_inv,
        Real.exp_log (by positivity), inv_div]
    have h2 := height_mul_exp_neg_dist_le (a i x) (a i y)
    rw [(a i).dist_eq, hxy'] at h2
    have h3 : s ≤ (a i y).height := by
      refine hgx.trans (le_trans ?_ h2)
      rw [mul_div_assoc', le_div_iff₀ he, mul_comm]
      exact mul_le_mul_of_nonneg_right h.le ht.le
    rcases le_or_gt (a i y).height e with h4 | h4
    · exact hmid i j g hg y ⟨h3, h4⟩ ⟨hse.2.le.trans hy'.ge, hy'.le⟩
    · exact hc.separated i j g hg y h4.le hy'.ge
  intro i j g hg x hx hgx
  rcases lt_or_ge (a j (g x)).height e with h | h
  · exact hlow i j g hg x hx hgx h
  rcases lt_or_ge (a i x).height e with h' | h'
  · have hgx' : g⁻¹ (g x) = x := g.symm_apply_apply x
    obtain ⟨rfl, h1⟩ := hlow j i g⁻¹ (inv_mem hg) (g x) hgx (by rwa [hgx']) (by rwa [hgx'])
    exact ⟨rfl, inv_mem_iff.1 h1⟩
  · exact hc.separated i j g hg x h' h

/-- A cusp system given by isometries is one in the sense of the literature, with horoballs at a
height less than `exp (-3)`. -/
theorem exists_isCuspSystem [hΓ : ProperlyDiscontinuousSMul Γ (HalfSpaceModel n)]
    (hc : IsCuspSystem Γ a p0 R) : ∃ (s : ℝ) (hs : 0 < s), s < Real.exp (-3) ∧
      Published.Hyperbolic.IsCuspSystem Γ (fun i => cuspPoint (a i))
        fun i => (a i).symm (mk' 0 s hs) := by
  obtain ⟨s, hs, hse, h⟩ := exists_separated hc
  refine ⟨s, hs, hse, hΓ, ?_, fun i => ?_, closedBall p0 R, isCompact_closedBall _ _, fun x => ?_⟩
  · rintro i j γ hγ ⟨_, ⟨x, hx, rfl⟩, hy⟩
    obtain ⟨rfl, h1⟩ := h i j γ hγ x ((mem_horoball (a i) hs).1 hx).le
      ((mem_horoball (a j) hs).1 hy).le
    refine ⟨rfl, Set.ext fun y => ?_⟩
    obtain ⟨z, rfl⟩ := γ.surjective y
    rw [γ.injective.mem_set_image, mem_horoball, mem_horoball, hc.height_eq i γ h1]
  · obtain ⟨K, hK, h1⟩ := exists_isCompact hc i hs s
    rw [cuspStab_eq] at h1
    exact ⟨K, hK, fun x hx => h1 x ((mem_horosphere (a i) hs).1 hx).ge
      ((mem_horosphere (a i) hs).1 hx).le⟩
  · obtain ⟨g, hg, hx⟩ | ⟨i, g, hg, hx⟩ := hc.cover x
    · refine ⟨g⁻¹, inv_mem hg, .inl ?_⟩
      rwa [mem_closedBall, ← g.dist_eq, show g (g⁻¹ x) = x from g.apply_symm_apply x]
    · exact ⟨g, hg, .inr (mem_iUnion.2 ⟨i, (mem_horoball (a i) hs).2
        ((hse.trans_le (Real.exp_le_one_iff.2 (by norm_num))).trans_le hx)⟩)⟩

/-! ### Cusp systems given by points -/

/-- An isometry that maps a horoball onto itself is a Euclidean isometry in a chart that takes the
centre of the horoball to `∞`. -/
theorem exists_eq_similarity {a g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} {s : ℝ} (hs : 0 < s)
    (hg : g '' Published.Hyperbolic.horoball (cuspPoint a) (a.symm (mk' 0 s hs)) =
      Published.Hyperbolic.horoball (cuspPoint a) (a.symm (mk' 0 s hs))) :
    ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (v : EuclideanSpace ℝ (Fin n)), ∀ x, a (g x) = similarity 1 one_pos L v (a x) := by
  have hfix : boundaryMap g (cuspPoint a) = cuspPoint a := by
    rw [Published.Hyperbolic.image_horoball, ← BoundaryMap.boundaryMap] at hg
    exact Published.Hyperbolic.eq_of_horoball_eq hg
  obtain ⟨r, hr, L, v, hT⟩ := exists_similarity_of_boundaryMap_cuspPoint hfix
  have h : ∀ t, 0 < t → (s < r * t ↔ s < t) := fun t ht => by
    have h1 := g.injective.mem_set_image (s := Published.Hyperbolic.horoball (cuspPoint a)
      (a.symm (mk' 0 s hs))) (a := a.symm (mk' 0 t ht))
    rwa [hg, mem_horoball, mem_horoball, hT, height_similarity, a.apply_symm_apply,
      height_mk'] at h1
  have h1 := mt (h s hs).1 (lt_irrefl s)
  have h2 := mt (h (s / r) (by positivity)).2 (by rw [mul_div_cancel₀ _ hr.ne']; exact lt_irrefl s)
  obtain rfl : r = 1 := by
    rw [not_lt] at h1 h2
    rw [div_le_iff₀ hr] at h2
    nlinarith
  exact ⟨L, v, hT⟩

/-- A discrete group without fixed points moves the points of a compact set by a positive
amount. -/
theorem exists_lt_dist [ProperlyDiscontinuousSMul Γ (HalfSpaceModel n)]
    (hΓ : ∀ g ∈ Γ, ∀ x, g x = x → g = 1) {K : Set (HalfSpaceModel n)} (hK : IsCompact K) :
    ∃ e, 0 < e ∧ ∀ g ∈ Γ, g ≠ 1 → ∀ x ∈ K, e < dist (g x) x := by
  have key : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ g ∈ {g : Γ | ((g • ·) '' K ∩ cthickening 1 K).Nonempty},
      g ≠ 1 → ∀ x ∈ K, e < dist (g.1 x) x := by
    refine (eventually_all_finite (ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK
      hK.cthickening)).2 fun g _ => ?_
    by_cases hg : g = 1
    · exact .of_forall fun _ h => absurd hg h
    obtain ⟨t, ht0, ht⟩ := hK.exists_forall_le' (f := fun x => dist (g.1 x) x)
      (g.1.continuous.dist continuous_id).continuousOn
      fun x _ => dist_pos.2 fun h => hg (Subtype.ext (hΓ g g.2 x h))
    filter_upwards [Ioo_mem_nhdsGT ht0] with e he _ x hx
    exact he.2.trans_le (ht x hx)
  obtain ⟨e, he, he1⟩ := (key.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨e, he1.1, fun g hg hg1 x hx => ?_⟩
  by_contra! h
  exact (he ⟨g, hg⟩ ⟨g x, ⟨x, hx, rfl⟩, mem_cthickening_of_dist_le _ x _ _ hx (h.trans he1.2.le)⟩
    (fun h1 => hg1 (congrArg Subtype.val h1)) x hx).not_ge h

/-- Finitely many elements of a discrete group move a point by a bounded amount. -/
theorem finite_setOf_dist_le [ProperlyDiscontinuousSMul Γ (HalfSpaceModel n)]
    (x : HalfSpaceModel n) (r : ℝ) : {g | g ∈ Γ ∧ dist (g x) x ≤ r}.Finite := by
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
    (isCompact_singleton (x := x)) (isCompact_closedBall x r)
  refine (h.image Subtype.val).subset fun g hg => ⟨⟨g, hg.1⟩, ⟨g x, ⟨x, rfl, rfl⟩, hg.2⟩, rfl⟩

/-- A cusp system in the sense of the literature whose horoballs are at a height less than
`exp (-3)` is one that is given by isometries, for some radius. -/
theorem exists_radius (hΓ : ∀ g ∈ Γ, ∀ x, g x = x → g = 1) (p0 : HalfSpaceModel n) {s : ℝ}
    (hs : 0 < s) (hse : s < Real.exp (-3))
    (h : Published.Hyperbolic.IsCuspSystem Γ (fun i => cuspPoint (a i))
      fun i => (a i).symm (mk' 0 s hs)) : ∃ R, IsCuspSystem Γ a p0 R := by
  have := h.properlyDiscontinuous
  have hse1 : s < 1 := hse.trans_le (Real.exp_le_one_iff.2 (by norm_num))
  have hstab : ∀ i, ∀ g ∈ cuspStab Γ (a i), ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)),
        ∀ x, a i (g x) = similarity 1 one_pos L v (a i x) := fun i g hg => by
    refine exists_eq_similarity hs (h.eq_of_nonempty_inter i i g hg.1 ?_).2
    rw [Published.Hyperbolic.image_horoball, ← BoundaryMap.boundaryMap, mem_fixedBoundary.1 hg.2]
    exact Published.Hyperbolic.nonempty_horoball_inter _ _ _
  have hheight : ∀ i, ∀ g ∈ cuspStab Γ (a i), ∀ x, (a i (g x)).height = (a i x).height :=
    fun i g hg x => by
      obtain ⟨L, v, hT⟩ := hstab i g hg
      rw [hT, height_similarity, one_mul]
  have hsep : ∀ i j, ∀ g ∈ Γ, ∀ x, Real.exp (-3) ≤ (a i x).height →
      Real.exp (-3) ≤ (a j (g x)).height → i = j ∧ g ∈ cuspStab Γ (a i) := by
    intro i j g hg x hx hgx
    obtain ⟨rfl, h1⟩ := h.eq_of_nonempty_inter i j g hg ⟨g x, mem_image_of_mem g
      ((mem_horoball (a i) hs).2 (hse.trans_le hx)), (mem_horoball (a j) hs).2 (hse.trans_le hgx)⟩
    rw [Published.Hyperbolic.image_horoball, ← BoundaryMap.boundaryMap] at h1
    exact ⟨rfl, hg, Published.Hyperbolic.eq_of_horoball_eq h1⟩
  -- bounded distances
  obtain ⟨K, hK, hKc⟩ := h.exists_isCompact_cover
  choose C hC hCs using h.exists_isCompact_horosphere
  simp only [← cuspStab_eq] at hCs
  have hCs' : ∀ i v, ∃ g ∈ cuspStab Γ (a i), g ((a i).symm (mk' v s hs)) ∈ C i := fun i v => by
    obtain ⟨g, hg, hgC⟩ := hCs i ((a i).symm (mk' v s hs)) ((mem_horosphere (a i) hs).2 (by
      rw [(a i).apply_symm_apply, height_mk']))
    exact ⟨g, hg, hgC⟩
  obtain ⟨R₁, hR₁⟩ := (hK.union (isCompact_iUnion hC)).isBounded.subset_closedBall p0
  obtain ⟨R₂, hR₂⟩ := (isCompact_iUnion fun i => (hC i).image (continuous_horiz.comp
    (a i).continuous)).isBounded.exists_norm_le
  set R₃ := R₁ + |Real.log s|
  have hmove : ∀ {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} {x}, dist (g x) p0 ≤ R₃ →
      dist x (g⁻¹ p0) ≤ R₃ := fun {g x} hx => by
    rwa [← g.dist_eq, show g (g⁻¹ p0) = p0 from g.apply_symm_apply p0]
  have hcover : ∀ x, (∃ g ∈ Γ, dist x (g p0) ≤ R₃) ∨ ∃ i, ∃ g ∈ Γ, 1 ≤ (a i (g x)).height := by
    intro x
    obtain ⟨γ, hγ, hx | hx⟩ := hKc x
    · exact .inl ⟨γ⁻¹, inv_mem hγ, hmove ((mem_closedBall.1 (hR₁ (.inl hx))).trans
        (le_add_of_nonneg_right (abs_nonneg _)))⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [mem_horoball] at hi
    rcases le_or_gt 1 (a i (γ x)).height with h1 | h1
    · exact .inr ⟨i, γ, hγ, h1⟩
    obtain ⟨y, hy, hxy⟩ := exists_dist_eq_log (a i) (γ x) hs
    obtain ⟨δ, hδ, hδy⟩ := hCs i y ((mem_horosphere (a i) hs).2 hy)
    refine .inl ⟨(δ * γ)⁻¹, inv_mem (mul_mem hδ.1 hγ), hmove ?_⟩
    have h2 : dist (γ x) y ≤ |Real.log s| := by
      have h3 := hs.trans hi
      rw [hxy, Real.log_div hs.ne' h3.ne', abs_of_neg (Real.log_neg hs hse1), abs_sub_comm,
        abs_of_pos (sub_pos.2 (Real.log_lt_log hs hi))]
      linarith [Real.log_neg h3 h1]
    have h3 := mem_closedBall.1 (hR₁ (.inr (mem_iUnion.2 ⟨i, hδy⟩)))
    have h4 := dist_triangle (δ (γ x)) (δ y) p0
    rw [δ.dist_eq] at h4
    exact h4.trans (by linarith)
  obtain ⟨e, he, hlt⟩ := exists_lt_dist hΓ (isCompact_closedBall p0 R₃)
  refine ⟨max R₂ R₃, fun x => (hcover x).imp_left fun ⟨g, hg, hx⟩ => ⟨g, hg,
    hx.trans (le_max_right _ _)⟩, hheight, hsep, fun i v => ?_, fun g hg hg1 hgs => ?_⟩
  · obtain ⟨g, hg, hgC⟩ := hCs' i v
    obtain ⟨L, w, hT⟩ := hstab i g⁻¹ (inv_mem hg)
    refine ⟨g⁻¹, inv_mem hg, ?_⟩
    have h1 := congrArg horiz (hT (g ((a i).symm (mk' v s hs))))
    rw [show g⁻¹ (g _) = _ from g.symm_apply_apply _, (a i).apply_symm_apply, horiz_mk',
      horiz_similarity, one_smul] at h1
    rw [hT, (a i).apply_symm_apply, horiz_similarity, horiz_mk', map_zero, smul_zero, zero_add]
    rw [norm_sub_rev, sub_eq_iff_eq_add.2 h1, L.norm_map]
    exact (hR₂ _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ hgC⟩)).trans (le_max_left _ _)
  · obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hΓ (fun x r => finite_setOf_dist_le x r) hg hg1
    obtain ⟨b, rfl⟩ := exists_cuspPoint_eq ξ
    obtain ⟨L, w, hL⟩ := exists_eq_similarity_one_of_subsingleton hξ hgs
    obtain ⟨H, hH1, hH⟩ := exists_height_dist_lt (n := n) ‖w‖ (lt_min he one_pos)
    set x := b.symm (mk' 0 H (one_pos.trans_le hH1))
    have hgx : dist (g x) x < min e 1 := by
      have h1 := hH L w 0 H (one_pos.trans_le hH1) (by simp) le_rfl
      rw [← hL] at h1
      rw [← b.dist_eq]
      exact (congrArg (dist (b (g x))) (b.apply_symm_apply _)).trans_lt h1
    rcases hcover x with ⟨δ, hδ, hδx⟩ | ⟨i, δ, hδ, hδx⟩
    · have h1 : δ⁻¹ * g * δ ≠ 1 := fun h1 => hg1 (by
        rw [show g = δ * (δ⁻¹ * g * δ) * δ⁻¹ by group, h1, mul_one, mul_inv_cancel])
      have h2 := hlt _ (mul_mem (mul_mem (inv_mem hδ) hg) hδ) h1 (δ⁻¹ x) (by
        rwa [mem_closedBall, ← δ.dist_eq, show δ (δ⁻¹ x) = x from δ.apply_symm_apply x])
      rw [← δ.dist_eq, show δ (δ⁻¹ x) = x from δ.apply_symm_apply x,
        show δ ((δ⁻¹ * g * δ) (δ⁻¹ x)) = g x by simp [IsometryEquiv.mul_apply]] at h2
      exact absurd (h2.trans hgx) (not_lt.2 (min_le_left _ _))
    · refine ⟨i, δ⁻¹, inv_mem hδ, ?_⟩
      have h1 : (δ * g * δ⁻¹) (δ x) = δ (g x) := congrArg (fun z => δ (g z)) (δ.symm_apply_apply x)
      have h2 := height_mul_exp_neg_dist_le (a i (δ x)) (a i (δ (g x)))
      rw [(a i).dist_eq, δ.dist_eq, dist_comm] at h2
      have h3 : Real.exp (-3) ≤ Real.exp (-dist (g x) x) :=
        Real.exp_le_exp.2 (by linarith [hgx.trans_le (min_le_right _ _)])
      have h4 := (hsep i i (δ * g * δ⁻¹) (mul_mem (mul_mem hδ hg) (inv_mem hδ)) (δ x)
        ((Real.exp_le_one_iff.2 (by norm_num)).trans hδx) (by
          rw [h1]
          exact h3.trans ((le_mul_of_one_le_left (Real.exp_pos _).le hδx).trans h2))).2.2
      have h5 := boundaryMap_mem_fixedBoundary_conj (a := δ⁻¹) h4
      rwa [show δ⁻¹ * (δ * g * δ⁻¹) * δ⁻¹⁻¹ = g by group] at h5

/-- Every horoball consists of the points that a suitable isometry takes above a given height. -/
theorem exists_horoball_eq (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o : HalfSpaceModel n) {s : ℝ}
    (hs : 0 < s) : ∃ a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, cuspPoint a = p ∧
      Published.Hyperbolic.horoball p (a.symm (mk' 0 s hs)) = Published.Hyperbolic.horoball p o ∧
      Published.Hyperbolic.horosphere p (a.symm (mk' 0 s hs)) =
        Published.Hyperbolic.horosphere p o := by
  obtain ⟨b, rfl⟩ := exists_cuspPoint_eq p
  have hb : 0 < (b o).height := height_pos' _
  have hr : 0 < s / (b o).height := div_pos hs hb
  obtain ⟨a, ha, hh⟩ : ∃ a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, cuspPoint a = cuspPoint b ∧
      ∀ x, (a x).height = s / (b o).height * (b x).height := by
    refine ⟨b.trans (similarity _ hr (.refl ℝ _) 0), cuspPoint_eq_of_boundaryMap ?_, fun x => ?_⟩
    · rw [boundaryMap_trans, boundaryMap_cuspPoint, boundaryMap_similarity_infty]
    · rw [IsometryEquiv.trans_apply, height_similarity]
  have ho : (a o).height = s := by rw [hh, div_mul_cancel₀ _ hb.ne']
  have hi := boundaryMap_eq_infty a
  refine ⟨a, ha, Set.ext fun x => ?_, Set.ext fun x => ?_⟩ <;> rw [← ha]
  · rw [mem_horoball, ← a.injective.mem_set_image, Published.Hyperbolic.image_horoball, hi,
      Published.Hyperbolic.mem_horoball_infty, ho]
  · rw [mem_horosphere, ← a.injective.mem_set_image, Published.Hyperbolic.image_horosphere, hi,
      Published.Hyperbolic.mem_horosphere_infty, ho]

/-! ### The two notions -/

/-- **Cusp systems.** Let `Γ` be a group of isometries of the upper half-space such that only the
identity has a fixed point. For isometries `a i`, the group `Γ` is discrete and has the cusp system
`Hyperbolic.HalfSpaceModel.IsCuspSystem` that is given by them, for some radius, if and only if the
horoballs of the points that they take above some height `s < exp (-3)` form a cusp system
`Published.Hyperbolic.IsCuspSystem`. -/
theorem exists_isCuspSystem_iff (hΓ : ∀ g ∈ Γ, ∀ x, g x = x → g = 1) (p0 : HalfSpaceModel n) :
    (ProperlyDiscontinuousSMul Γ (HalfSpaceModel n) ∧ ∃ R, IsCuspSystem Γ a p0 R) ↔
      ∃ (s : ℝ) (hs : 0 < s), s < Real.exp (-3) ∧
        Published.Hyperbolic.IsCuspSystem Γ (fun i => cuspPoint (a i))
          fun i => (a i).symm (mk' 0 s hs) :=
  ⟨fun ⟨_, _, hc⟩ => exists_isCuspSystem hc, fun ⟨_, hs, hse, h⟩ =>
    ⟨h.properlyDiscontinuous, exists_radius hΓ p0 hs hse h⟩⟩

/-- For every cusp system `Published.Hyperbolic.IsCuspSystem` there are isometries that take its
points to `∞` and that give a cusp system `Hyperbolic.HalfSpaceModel.IsCuspSystem`. -/
theorem exists_of_isCuspSystem (hΓ : ∀ g ∈ Γ, ∀ x, g x = x → g = 1) (p0 : HalfSpaceModel n)
    {p : Fin k → OnePoint (EuclideanSpace ℝ (Fin n))} {o : Fin k → HalfSpaceModel n}
    (h : Published.Hyperbolic.IsCuspSystem Γ p o) :
    ∃ (a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (R : ℝ),
      (∀ i, cuspPoint (a i) = p i) ∧ IsCuspSystem Γ a p0 R := by
  choose a ha hball hsphere using fun i => exists_horoball_eq (p i) (o i) (Real.exp_pos (-4))
  have h' : Published.Hyperbolic.IsCuspSystem Γ (fun i => cuspPoint (a i))
      fun i => (a i).symm (mk' 0 _ (Real.exp_pos (-4))) := by
    refine ⟨h.properlyDiscontinuous, ?_, ?_, ?_⟩ <;> simp only [ha, hball, hsphere]
    exacts [h.eq_of_nonempty_inter, h.exists_isCompact_horosphere, h.exists_isCompact_cover]
  obtain ⟨R, hR⟩ := exists_radius hΓ p0 _ (Real.exp_lt_exp.2 (by norm_num)) h'
  exact ⟨a, R, ha, hR⟩

/-! ### A group with fixed points -/

/-- In the hyperbolic line the inversion takes the height to its inverse. -/
theorem height_inversion_line (x : HalfSpaceModel 0) : (inversion x).height = x.height⁻¹ := by
  have h : 0 < x.height := height_pos' _
  have h1 : ‖x.1‖ ^ 2 = x.height ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    rfl
  rw [height_inversion, h1, pow_two, div_mul_cancel_left₀ h.ne']

/-- Points of the hyperbolic line with the same height are equal. -/
theorem eq_of_height_eq {x y : HalfSpaceModel 0} (h : x.height = y.height) : x = y :=
  Subtype.ext (PiLp.ext fun i => by rwa [show i = Fin.last 0 from Fin.fin_one_eq_zero i])

/-- The reflection of the hyperbolic line generates a group of order two. -/
theorem mem_zpowers_inversion {g : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0}
    (hg : g ∈ Subgroup.zpowers inversion) : g = 1 ∨ g = inversion := by
  have h : (inversion : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0) ^ (2 : ℤ) = 1 :=
    IsometryEquiv.ext fun x => eq_of_height_eq (by
      rw [zpow_two, IsometryEquiv.mul_apply, height_inversion_line, height_inversion_line, inv_inv]
      rfl)
  obtain ⟨k, rfl⟩ := hg
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact .inl ((zpow_mul _ _ _).trans (by rw [h, one_zpow]))
  · exact .inr ((zpow_add_one _ _).trans (by rw [zpow_mul, h, one_zpow, one_mul]))

/-- The two notions differ for groups whose elements have fixed points: the reflection of the
hyperbolic line generates a group with a cusp system `Published.Hyperbolic.IsCuspSystem`, but with
none in the sense of `Hyperbolic.HalfSpaceModel.IsCuspSystem`, because the reflection has no fixed
point at infinity. -/
theorem exists_isCuspSystem_forall_not :
    ∃ Γ : Subgroup (HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0),
      (∃ (p : Fin 1 → OnePoint (EuclideanSpace ℝ (Fin 0))) (o : Fin 1 → HalfSpaceModel 0),
        Published.Hyperbolic.IsCuspSystem Γ p o) ∧
      ∀ (k : ℕ) (a : Fin k → (HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0)) (p0 : HalfSpaceModel 0)
        (R : ℝ), ¬ IsCuspSystem Γ a p0 R := by
  have hfin : Finite (Subgroup.zpowers (inversion : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0)) :=
    ((Set.toFinite {1, inversion}).subset fun g hg => mem_zpowers_inversion hg).to_subtype
  have hh : ∀ x : HalfSpaceModel 0, x ∈ Published.Hyperbolic.horoball ∞ (mk' 0 2 two_pos) ↔
      2 < x.height := fun x => by
    rw [Published.Hyperbolic.mem_horoball_infty, height_mk']
  have hfix : ∀ ξ, ξ ∉ fixedBoundary (inversion : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0) := by
    intro ξ hξ
    rw [mem_fixedBoundary] at hξ
    induction ξ using OnePoint.rec with
    | infty => exact coe_ne_infty _ (boundaryMap_inversion_infty.symm.trans hξ)
    | coe v =>
      obtain rfl := Subsingleton.elim v 0
      exact infty_ne_coe _ (boundaryMap_inversion_zero.symm.trans hξ)
  refine ⟨Subgroup.zpowers inversion, ⟨fun _ => ∞, fun _ => mk' 0 2 two_pos, inferInstance,
    fun i j γ hγ => ?_, fun i => ⟨{mk' 0 2 two_pos}, isCompact_singleton, fun x hx => ?_⟩,
    closedBall (mk' 0 1 one_pos) (Real.log 2), isCompact_closedBall _ _, fun x => ?_⟩,
    fun k a p0 R h => ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    obtain rfl | rfl := mem_zpowers_inversion hγ
    · exact ⟨Subsingleton.elim _ _, image_id _⟩
    · rw [hh] at hx hy
      rw [height_inversion_line] at hy
      exact absurd (hy.trans (inv_lt_one_of_one_lt₀ (one_lt_two.trans hx))) (by norm_num)
  · exact ⟨1, one_mem _, eq_of_height_eq (Published.Hyperbolic.mem_horosphere_infty.1 hx)⟩
  · have hx0 : 0 < x.height := height_pos' _
    rcases lt_or_ge 2 x.height with h2 | h2
    · exact ⟨1, one_mem _, .inr (mem_iUnion.2 ⟨0, (hh _).2 h2⟩)⟩
    rcases lt_or_ge 2 x.height⁻¹ with h3 | h3
    · exact ⟨inversion, Subgroup.mem_zpowers _, .inr (mem_iUnion.2 ⟨0, (hh _).2 (by
        rwa [height_inversion_line])⟩)⟩
    obtain ⟨y, hy, hxy⟩ := exists_dist_eq_log 1 x one_pos
    obtain rfl : y = mk' 0 1 one_pos := eq_of_height_eq (hy.trans (height_mk' _ _ _).symm)
    refine ⟨1, one_mem _, .inl (hxy.trans_le ?_)⟩
    rw [one_div, Real.log_inv, abs_neg, abs_le, neg_le, ← Real.log_inv]
    exact ⟨Real.log_le_log (inv_pos.2 hx0) h3, Real.log_le_log hx0 h2⟩
  · obtain ⟨i, g, -, hg⟩ := h.exists_cusp inversion (Subgroup.mem_zpowers _)
      (fun h1 => hfix ∞ (by rw [h1]; exact boundaryMap_one _)) fun ξ hξ => (hfix ξ hξ).elim
    exact hfix _ hg

end Published.Links.CuspSystem
