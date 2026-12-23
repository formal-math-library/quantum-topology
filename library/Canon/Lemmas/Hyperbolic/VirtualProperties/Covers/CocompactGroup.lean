/-
Free cocompact discrete groups of isometries of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary

/-!
# Free cocompact discrete groups of isometries of hyperbolic space

Let `Γ` be a free group of isometries of the upper half-space in which only finitely many
elements move a point a bounded amount, and one of whose orbits is cobounded.

## Main results

* `Hyperbolic.HalfSpaceModel.exists_pos_le_dist_of_cobounded`: the displacements of the
  non-trivial elements are bounded below.
* `Hyperbolic.HalfSpaceModel.exists_axis_of_cobounded`: there are no parabolics, that is, every
  non-trivial element is conjugate to a similarity with factor other than one.
* `Hyperbolic.HalfSpaceModel.exists_forall_commute_mem_zpowers_of_cobounded`: centralisers are
  cyclic.
* `Hyperbolic.HalfSpaceModel.not_cobounded_zpowers`: cyclic subgroups have no cobounded orbit.
-/

open Real Filter Topology OnePoint Metric

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  (hfree : ∀ g ∈ Γ, ∀ x, g x = x → g = 1)
  (hfin : ∀ (x : HalfSpaceModel n) (R : ℝ), {g | g ∈ Γ ∧ dist (g x) x ≤ R}.Finite)
  (hco : ∃ (x₀ : HalfSpaceModel n) (R : ℝ), ∀ x, ∃ g ∈ Γ, dist x (g x₀) ≤ R)

include hfree hfin hco

/-- The non-trivial elements of a free discrete group with a cobounded orbit move every point by
at least a fixed positive amount. -/
theorem exists_pos_le_dist_of_cobounded :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ Γ, g ≠ 1 → ∀ x, δ ≤ dist (g x) x := by
  obtain ⟨x₀, R, hR⟩ := hco
  have hR0 : 0 ≤ R := by
    obtain ⟨g, -, h⟩ := hR x₀
    exact dist_nonneg.trans h
  set F : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
    {k | (k ∈ Γ ∧ dist (k x₀) x₀ ≤ 2 * R + 1) ∧ k ≠ 1} with hF
  have hFfin : F.Finite := (hfin x₀ (2 * R + 1)).subset fun k hk => hk.1
  -- on the ball about `x₀` each of these moves points by a positive amount
  have hk : ∀ k, ∃ c : ℝ, 0 < c ∧ (k ∈ F → ∀ y ∈ closedBall x₀ R, c ≤ dist (k y) y) := by
    intro k
    by_cases hkF : k ∈ F
    · obtain ⟨y₀, -, hy₀⟩ := (isCompact_closedBall x₀ R).exists_isMinOn
        ⟨x₀, mem_closedBall_self hR0⟩ (k.continuous.dist continuous_id).continuousOn
      exact ⟨dist (k y₀) y₀, dist_pos.2 fun h => hkF.2 (hfree k hkF.1.1 y₀ h),
        fun _ y hy => hy₀ hy⟩
    · exact ⟨1, one_pos, fun h => absurd h hkF⟩
  choose c hc hcd using hk
  obtain ⟨k₀, hk₀⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k ∈ F, δ ≤ c k := by
    classical
    refine ⟨(insert 1 (hFfin.toFinset.image c)).min' (Finset.insert_nonempty _ _), ?_, ?_,
      fun k hk => ?_⟩
    · refine (Finset.lt_min'_iff _ (Finset.insert_nonempty _ _)).2 fun y hy => ?_
      obtain rfl | hy := Finset.mem_insert.1 hy
      · exact one_pos
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
        exact hc k
    · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    · exact Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hFfin.mem_toFinset.2 hk)))
  refine ⟨k₀, hk₀.1, fun g hg hg1 x => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨a, ha, hax⟩ := hR x
  have hka : a⁻¹ * g * a ∈ F := by
    refine ⟨⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem ha) hg) ha, ?_⟩, fun h => hg1 ?_⟩
    · rw [← a.dist_eq, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        IsometryEquiv.apply_inv_self]
      have h1 := dist_triangle4 (g (a x₀)) (g x) x (a x₀)
      rw [g.dist_eq, dist_comm (a x₀) x] at h1
      linarith [hk₀.2.1]
    · rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h
  have hy : a⁻¹ x ∈ closedBall x₀ R := by
    rw [mem_closedBall, ← a.dist_eq, IsometryEquiv.apply_inv_self]
    exact hax
  have := (hk₀.2.2 _ hka).trans (hcd _ hka _ hy)
  rw [← a.dist_eq] at this
  simp only [IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self] at this
  linarith

/-- **No parabolic elements.** A non-trivial element of a free discrete group with a cobounded
orbit is conjugate to a similarity centred at `0` with factor other than one; it fixes exactly
two boundary points. -/
theorem exists_axis_of_cobounded {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hg : g ∈ Γ)
    (hg1 : g ≠ 1) :
    ∃ (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (s : ℝ) (hs : 0 < s)
      (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      s ≠ 1 ∧ (∀ x, a (g x) = similarity s hs L 0 (a x)) ∧
      ∃ ξ η, ξ ≠ η ∧ fixedBoundary g = {ξ, η} := by
  obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hfree hfin hg hg1
  obtain ⟨b, rfl⟩ := exists_cuspPoint_eq ξ
  rcases exists_normal_form hfree (g := g) (a := b) ⟨hg, hξ⟩ hg1 with
    ⟨⟨L, v, hT⟩, -⟩ | ⟨a, s, hs, L, hs1, ha, hT, hfix⟩
  · obtain ⟨δ, hδ, hle⟩ := exists_pos_le_dist_of_cobounded hfree hfin hco
    have hc : 0 < cosh δ - 1 := by linarith [one_lt_cosh.2 hδ.ne']
    set t : ℝ := (‖v‖ + 1) / √(cosh δ - 1) with ht
    have htpos : 0 < t := div_pos (by positivity) (sqrt_pos.2 hc)
    have h2 := hle g hg hg1 (b.symm (mk' 0 t htpos))
    rw [← b.dist_eq, hT, IsometryEquiv.apply_symm_apply] at h2
    have h3 : cosh δ ≤ cosh (dist (similarity 1 one_pos L v (mk' 0 t htpos)) (mk' 0 t htpos)) := by
      rw [cosh_le_cosh, abs_of_pos hδ, abs_of_nonneg dist_nonneg]
      exact h2
    rw [cosh_dist_horiz] at h3
    simp only [horiz_similarity, height_similarity, horiz_mk', height_mk', map_zero, smul_zero,
      zero_add, sub_zero, one_mul, sub_self] at h3
    have h4 : t ^ 2 * (cosh δ - 1) = (‖v‖ + 1) ^ 2 := by
      rw [ht, div_pow, sq_sqrt hc.le, div_mul_cancel₀ _ hc.ne']
    have h5 : cosh δ - 1 ≤ (‖v‖ ^ 2) / (2 * t * t) := by
      have : (‖v‖ ^ 2 + (0 : ℝ) ^ 2) = ‖v‖ ^ 2 := by ring
      rw [this] at h3
      linarith
    rw [le_div_iff₀ (by positivity)] at h5
    nlinarith [norm_nonneg v]
  · refine ⟨a, s, hs, L, hs1, hT, _, _, fun he => ?_, hfix⟩
    have h3 := congrArg (boundaryMap a) he
    rw [← ha, boundaryMap_cuspPoint] at h3
    exact OnePoint.infty_ne_coe _ (h3.trans (boundaryMap_symm_apply a.symm _))

/-- **Centralisers are cyclic** in a free discrete group with a cobounded orbit. -/
theorem exists_forall_commute_mem_zpowers_of_cobounded
    {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hg : g ∈ Γ) (hg1 : g ≠ 1) :
    ∃ p ∈ Γ, ∀ h ∈ Γ, Commute g h → h ∈ Subgroup.zpowers p := by
  obtain ⟨-, -, -, -, -, -, ξ, η, hne, hfix⟩ := exists_axis_of_cobounded hfree hfin hco hg hg1
  obtain ⟨p, hp, hmem⟩ := exists_forall_mem_zpowers hfree hfin hne
  refine ⟨p, hp, fun h hh hcomm => ?_⟩
  by_cases hh1 : h = 1
  · exact hh1 ▸ one_mem _
  have he := (fixedBoundary_eq_of_commute hfree hfin hg hh hg1 hh1 hcomm).symm.trans hfix
  exact hmem h hh (by rw [he]; exact Set.mem_insert _ _)
    (by rw [he]; exact Set.mem_insert_of_mem _ rfl)

omit hfree hfin hco in
/-- A set of points whose horizontal coordinate is bounded by a multiple of the height, after an
isometry, is not cobounded. -/
theorem exists_lt_dist_of_norm_horiz_le (hn : n ≠ 0)
    (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) {C : ℝ} (hC : 0 ≤ C) (R : ℝ) :
    ∃ x, ∀ y, ‖horiz (a y)‖ ≤ C * (a y).height → R < dist x y := by
  set c := cosh |R| with hcdef
  have hc : 0 < c := cosh_pos _
  set T := 2 + 2 * c with hT
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i ((C + 1) * T + 1)
  have hv : ‖v‖ = (C + 1) * T + 1 := by
    simp [v, abs_of_pos (show (0 : ℝ) < (C + 1) * T + 1 by positivity)]
  refine ⟨a.symm (mk' v 1 one_pos), fun y hy => lt_of_not_ge fun hle => ?_⟩
  rw [← a.dist_eq, IsometryEquiv.apply_symm_apply] at hle
  have h : cosh (dist (mk' v 1 one_pos) (a y)) ≤ c := by
    rw [hcdef, cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_abs]
    exact hle.trans (le_abs_self R)
  rw [cosh_dist_horiz, horiz_mk', height_mk'] at h
  set t := (a y).height
  have ht : 0 < t := height_pos' _
  set d := ‖v - horiz (a y)‖ with hd
  have h1 : d ^ 2 + (1 - t) ^ 2 ≤ (c - 1) * (2 * 1 * t) := by
    rw [← div_le_iff₀ (by positivity)]
    linarith
  have htT : t ≤ T := by nlinarith [sq_nonneg d]
  have hdT : d ≤ T := by nlinarith [sq_nonneg (1 - t), norm_nonneg (v - horiz (a y))]
  have := norm_le_norm_sub_add v (horiz (a y))
  nlinarith [norm_nonneg (horiz (a y))]

/-- **Cyclic subgroups are not cocompact.** No orbit of a cyclic subgroup of a free discrete
group with a cobounded orbit is cobounded, in dimension at least two. -/
theorem not_cobounded_zpowers (hn : n ≠ 0) {p : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hp : p ∈ Γ)
    (x₀ : HalfSpaceModel n) (R : ℝ) :
    ¬ ∀ x, ∃ g ∈ Subgroup.zpowers p, dist x (g x₀) ≤ R := by
  intro hall
  obtain ⟨a, C, hC, hcone⟩ : ∃ (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (C : ℝ), 0 ≤ C ∧
      ∀ g ∈ Subgroup.zpowers p, ‖horiz (a (g x₀))‖ ≤ C * (a (g x₀)).height := by
    by_cases hp1 : p = 1
    · refine ⟨.refl _, ‖horiz x₀‖ / x₀.height, div_nonneg (norm_nonneg _) (height_pos' x₀).le,
        fun g hg => ?_⟩
      rw [hp1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hg
      subst hg
      show ‖horiz x₀‖ ≤ _ / x₀.height * x₀.height
      rw [div_mul_cancel₀ _ (height_pos' x₀).ne']
    obtain ⟨a, s, hs, L, -, hT, -⟩ := exists_axis_of_cobounded hfree hfin hco hp hp1
    refine ⟨a, ‖horiz (a x₀)‖ / (a x₀).height,
      div_nonneg (norm_nonneg _) (height_pos' _).le, ?_⟩
    have hstep : ∀ x, ‖horiz (a (p x))‖ = s * ‖horiz (a x)‖ ∧
        (a (p x)).height = s * (a x).height := fun x => by
      rw [hT, horiz_similarity, height_similarity, add_zero, norm_smul, L.norm_map,
        norm_of_nonneg hs.le]
      exact ⟨rfl, rfl⟩
    rintro g ⟨k, rfl⟩
    suffices h : ‖horiz (a ((p ^ k) x₀))‖ * (a x₀).height =
        ‖horiz (a x₀)‖ * (a ((p ^ k) x₀)).height by
      show ‖horiz (a ((p ^ k) x₀))‖ ≤ _
      rw [div_mul_eq_mul_div, le_div_iff₀ (height_pos' _), h]
    induction k using Int.induction_on with
    | zero => rw [zpow_zero]; rfl
    | succ i ih =>
      rw [add_comm, zpow_add, zpow_one, IsometryEquiv.mul_apply,
        (hstep _).1, (hstep _).2, mul_assoc, ih]
      ring
    | pred i ih =>
      have hpp : p ((p ^ (-(i : ℤ) - 1)) x₀) = (p ^ (-(i : ℤ))) x₀ := by
        rw [← IsometryEquiv.mul_apply, ← zpow_one_add]
        congr 2
        ring
      rw [← hpp, (hstep _).1, (hstep _).2] at ih
      refine mul_left_cancel₀ hs.ne' ?_
      linarith
  obtain ⟨x, hx⟩ := exists_lt_dist_of_norm_horiz_le hn a hC R
  obtain ⟨g, hg, hd⟩ := hall x
  exact (hx _ (hcone g hg)).not_ge hd

end Hyperbolic.HalfSpaceModel
