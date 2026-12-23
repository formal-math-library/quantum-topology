/-
The thick part of a lattice of the upper half-space and the points below a short displacement.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Charts

/-!
# The thick part

The thick part of a lattice lies at bounded distance from an orbit. Below a point that is moved
less than `ε` by an element fixing `∞` lies, on the same vertical line, a point that is moved
exactly `ε` by such an element and less by none; it is thick. So the fixed sets of all short
elements are translates of those of finitely many elements.

## Main results

* `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice.exists_radius`: the thick part is near an orbit.
* `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice.exists_lower_thick`: the point below.
* `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice.exists_finite_fixedBoundary`: finitely many
  fixed sets of short elements up to translation.
-/

open OnePoint Real Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}

/-- Composition of an isometry with the inverse of another, evaluated. -/
theorem conj_apply_apply (a g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (x : HalfSpaceModel n) :
    (a * g * a⁻¹) (a x) = a (g x) := by
  change a (g (a.symm (a x))) = _
  rw [a.symm_apply_apply]

theorem dist_conj_apply (a g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (x : HalfSpaceModel n) :
    dist ((a * g * a⁻¹) (a x)) (a x) = dist (g x) x := by
  rw [conj_apply_apply, IsometryEquiv.dist_eq]

/-- A point of the upper half-space from its coordinates. -/
theorem mk'_horiz_height (x : HalfSpaceModel n) : mk' (horiz x) x.height (height_pos' x) = x :=
  ext_horiz (horiz_mk' _ _ _) (height_mk' _ _ _)

/-- For every `δ` the `δ`-thick part lies at bounded distance from an orbit. -/
theorem IsTorsionFreeLattice.exists_radius (hΓ : IsTorsionFreeLattice Γ) (p0 : HalfSpaceModel n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, (∀ g ∈ Γ, g ≠ 1 → δ ≤ dist (g x) x) →
      ∃ g ∈ Γ, dist x (g p0) ≤ R := by
  classical
  obtain ⟨N, hN⟩ := hΓ.exists_card_le δ hδ
  let P : ℕ → Prop := fun k => ∃ s : Finset (HalfSpaceModel n),
    (∀ x ∈ s, ∀ g ∈ Γ, g ≠ 1 → δ ≤ dist (g x) x) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g ∈ Γ, δ ≤ dist (g x) y) ∧ s.card = k
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨s, hs1, hs2, hs3⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨B, hB⟩ := (s.finite_toSet.image fun y => dist y p0).bddAbove
  refine ⟨δ + |B|, by positivity, fun x hx => ?_⟩
  have key : ∃ y ∈ s, ∃ g ∈ Γ, dist (g x) y ≤ δ := by
    by_contra! hne
    have hxs : x ∉ s := fun h => by
      have := hne x h 1 Γ.one_mem
      rw [IsometryEquiv.coe_one, id, dist_self] at this
      linarith
    have h1 : ∀ y ∈ insert x s, ∀ g ∈ Γ, g ≠ 1 → δ ≤ dist (g y) y := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      exacts [hx, hs1 y hy]
    have h2 : ∀ y ∈ insert x s, ∀ z ∈ insert x s, y ≠ z → ∀ g ∈ Γ, δ ≤ dist (g y) z := by
      intro y hy z hz hyz g hg
      rcases Finset.mem_insert.1 hy with hyx | hy' <;>
        rcases Finset.mem_insert.1 hz with hzx | hz'
      · exact absurd (hyx.trans hzx.symm) hyz
      · rw [hyx]
        exact (hne z hz' g hg).le
      · have h3 := (hne y hy' g⁻¹ (Γ.inv_mem hg)).le
        rw [← g.dist_eq, show g (g⁻¹ x) = x from g.apply_symm_apply x, dist_comm] at h3
        rwa [hzx]
      · exact hs2 y hy' z hz' hyz g hg
    have hle := hN _ h1 h2
    rw [Finset.card_insert_of_notMem hxs, hs3] at hle
    have := Nat.le_findGreatest (P := P) hle ⟨insert x s, h1, h2, by
      rw [Finset.card_insert_of_notMem hxs, hs3]⟩
    omega
  obtain ⟨y, hy, g, hg, hgy⟩ := key
  refine ⟨g⁻¹, Γ.inv_mem hg, ?_⟩
  rw [← g.dist_eq, show g (g⁻¹ p0) = p0 from g.apply_symm_apply p0]
  linarith [dist_triangle (g x) y p0, hB (Set.mem_image_of_mem _ hy), le_abs_self B]

/-- Near a point that is moved less than `ε` by an isometry fixing `∞` in the chart `a` there is
such a point whose foot is not fixed. -/
theorem exists_foot_notMem_fixedBoundary (hn : n ≠ 0)
    {a g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hg1 : g ≠ 1)
    (hinf : boundaryMap (a * g * a⁻¹) ∞ = ∞) {x : HalfSpaceModel n} {ε : ℝ}
    (hgx : dist (g x) x < ε) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : 0 < t),
      boundaryMap a⁻¹ (v : OnePoint _) ∉ fixedBoundary g ∧
      dist (g (a.symm (mk' v t ht))) (a.symm (mk' v t ht)) < ε := by
  by_contra! hall
  have hU : IsOpen {y | dist (g (a.symm y)) (a.symm y) < ε} :=
    isOpen_lt ((g.continuous.comp a.symm.continuous).dist a.symm.continuous) continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU (a x)
    (show dist (g (a.symm (a x))) (a.symm (a x)) < ε by rwa [a.symm_apply_apply])
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin n) =>
      mk' v (a x).height (height_pos' (a x)) :=
    Continuous.subtype_mk (continuous_joinCoord.comp (continuous_id.prodMk continuous_const)) _
  obtain ⟨δ', hδ', hδball⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := horiz (a x))) δ hδ
  have hfixed : ∀ u ∈ Metric.ball (horiz (a x)) δ',
      boundaryMap (a * g * a⁻¹) (u : OnePoint _) = (u : OnePoint _) := fun u hu => by
    have h := hall u (a x).height (height_pos' (a x))
    by_contra hne'
    refine not_le.2 (hball (a := mk' u _ (height_pos' (a x))) ?_) (h fun hmem => hne' ?_)
    · have := hδball hu
      rwa [mk'_horiz_height] at this
    · have := boundaryMap_mem_fixedBoundary_conj (a := a) hmem
      rwa [boundaryMap_apply_inv] at this
  obtain ⟨s, hs, L, b, hsim⟩ := exists_eq_similarity_of_boundaryMap_infty hinf
  have hlin : ∀ u ∈ Metric.ball (horiz (a x)) δ', s • L u + b = u := fun u hu => by
    have := hfixed u hu
    rw [hsim, boundaryMap_similarity_coe] at this
    exact OnePoint.coe_injective this
  have hall' : ∀ w : EuclideanSpace ℝ (Fin n), s • L w = w := fun w => by
    obtain ⟨c, hc0, hc1⟩ : ∃ c : ℝ, c ≠ 0 ∧ horiz (a x) + c • w ∈
        Metric.ball (horiz (a x)) δ' := by
      refine ⟨δ' / (2 * (‖w‖ + 1)), by positivity, ?_⟩
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    have h1 := hlin _ hc1
    have h2 := hlin _ (Metric.mem_ball_self hδ')
    rw [map_add, map_smul, smul_add, add_right_comm, h2, add_right_inj, smul_comm] at h1
    exact smul_right_injective _ hc0 h1
  have hb : b = 0 := by
    have h2 := hlin _ (Metric.mem_ball_self hδ')
    rw [hall'] at h2
    simpa using h2
  refine hg1 (conj_eq_one_iff.1 (eq_one_of_boundaryMap_eq_self hn (g := a * g * a⁻¹) fun η => ?_))
  induction η using OnePoint.rec with
  | infty => exact hinf
  | coe w => rw [hsim, boundaryMap_similarity_coe, hall', hb, add_zero]

variable {ε : ℝ}

/-- Below a point that is moved at most `ε` by an element fixing `∞` in the chart `a`, but not
the foot of the point, lies a thick point that is moved exactly `ε` by an element with the same
fixed boundary points. -/
theorem IsTorsionFreeLattice.exists_lower_thick (hΓ : IsTorsionFreeLattice Γ) (hε : 0 < ε)
    (hshort : ∀ x, ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → dist (g x) x ≤ ε → dist (h x) x ≤ ε →
      fixedBoundary g = fixedBoundary h)
    {a g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hg : g ∈ Γ) (hg1 : g ≠ 1)
    (hinf : boundaryMap (a * g * a⁻¹) ∞ = ∞) {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t)
    (hv : boundaryMap a⁻¹ (v : OnePoint _) ∉ fixedBoundary g)
    (hd : dist (g (a.symm (mk' v t ht))) (a.symm (mk' v t ht)) ≤ ε) :
    ∃ r, ∃ hr : 0 < r, r ≤ t ∧
      (∀ h ∈ Γ, h ≠ 1 → ε ≤ dist (h (a.symm (mk' v r hr))) (a.symm (mk' v r hr))) ∧
      ∃ h ∈ Γ, h ≠ 1 ∧ fixedBoundary h = fixedBoundary g ∧
        dist (h (a.symm (mk' v r hr))) (a.symm (mk' v r hr)) = ε := by
  have hconj : ∀ h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ y,
      dist (h (a.symm y)) (a.symm y) = dist ((a * h * a⁻¹) y) y := fun h y => by
    rw [← dist_conj_apply a h (a.symm y), a.apply_symm_apply]
  have hback : boundaryMap a⁻¹ ∞ ∈ fixedBoundary g := by
    have h := boundaryMap_mem_fixedBoundary_conj (a := a⁻¹) (mem_fixedBoundary.2 hinf)
    rwa [show a⁻¹ * (a * g * a⁻¹) * a⁻¹⁻¹ = g by group] at h
  -- in the chart the elements with the fixed set of `g` fix `∞` and not the foot
  have hfix : ∀ h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, fixedBoundary h = fixedBoundary g →
      boundaryMap (a * h * a⁻¹) ∞ = ∞ ∧
        boundaryMap (a * h * a⁻¹) (v : OnePoint _) ≠ (v : OnePoint _) := by
    intro h hh
    refine ⟨?_, fun hvh => hv (hh ▸ ?_)⟩
    · have := boundaryMap_mem_fixedBoundary_conj (a := a) (hh.symm ▸ hback)
      rwa [boundaryMap_apply_inv] at this
    · have := boundaryMap_mem_fixedBoundary_conj (a := a⁻¹) (mem_fixedBoundary.2 hvh)
      rwa [show a⁻¹ * (a * h * a⁻¹) * a⁻¹⁻¹ = h by group] at this
  set A := {h | h ∈ Γ ∧ h ≠ 1 ∧ fixedBoundary h = fixedBoundary g ∧
    dist (h (a.symm (mk' v t ht))) (a.symm (mk' v t ht)) ≤ ε}
  have hA : A.Finite :=
    (hΓ.finite_le (a.symm (mk' v t ht)) ε).subset fun h hh => ⟨hh.1, hh.2.2.2⟩
  have hlev : ∀ h ∈ A, ∃ r, ∃ hr : 0 < r, r ≤ t ∧
      dist ((a * h * a⁻¹) (mk' v r hr)) (mk' v r hr) = ε := fun h hh =>
    exists_height_dist_eq (hfix h hh.2.2.1).1 (hfix h hh.2.2.1).2 ht hε.le
      ((hconj h _).symm.trans_le hh.2.2.2)
  choose! r hr hrt hre using hlev
  obtain ⟨h₀, hh₀, hmin⟩ := Set.exists_min_image A r hA ⟨g, hg, hg1, rfl, hd⟩
  refine ⟨r h₀, hr h₀ hh₀, hrt h₀ hh₀, fun h hh h1 => ?_, h₀, hh₀.1, hh₀.2.1, hh₀.2.2.1,
    (hconj h₀ _).trans (hre h₀ hh₀)⟩
  by_contra! hlt
  have heq : fixedBoundary h = fixedBoundary g := by
    rw [← hh₀.2.2.1]
    exact hshort _ h hh h₀ hh₀.1 h1 hh₀.2.1 hlt.le ((hconj h₀ _).trans (hre h₀ hh₀)).le
  rw [hconj] at hlt
  by_cases hmem : h ∈ A
  · have h2 := dist_le_dist_of_height_le (hfix h heq).1 v (hr h₀ hh₀) (hr h hmem) (hmin h hmem)
    rw [hre h hmem] at h2
    linarith
  · refine hmem ⟨hh, h1, heq, ?_⟩
    rw [hconj]
    exact (dist_le_dist_of_height_le (hfix h heq).1 v (hr h₀ hh₀) ht (hrt h₀ hh₀)).trans hlt.le

/-- Up to translation by the group, finitely many fixed sets of boundary points belong to the
elements that move some point less than `ε`. -/
theorem IsTorsionFreeLattice.exists_finite_fixedBoundary (hn : n ≠ 0)
    (hΓ : IsTorsionFreeLattice Γ) (hε : 0 < ε)
    (hshort : ∀ x, ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ 1 → h ≠ 1 → dist (g x) x ≤ ε → dist (h x) x ≤ ε →
      fixedBoundary g = fixedBoundary h)
    (hne : ∀ g ∈ Γ, g ≠ 1 → (fixedBoundary g).Nonempty) :
    ∃ F : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n), F.Finite ∧ F ⊆ {g | g ∈ Γ ∧ g ≠ 1} ∧
      ∀ g ∈ Γ, g ≠ 1 → ∀ x, dist (g x) x < ε → ∃ k ∈ Γ, ∃ f ∈ F,
        fixedBoundary g = fixedBoundary (k * f * k⁻¹) := by
  set p0 : HalfSpaceModel n := mk' 0 1 one_pos
  obtain ⟨R, -, hR⟩ := hΓ.exists_radius p0 hε
  refine ⟨{f | f ∈ Γ ∧ f ≠ 1 ∧ dist (f p0) p0 ≤ ε + 2 * R},
    (hΓ.finite_le p0 (ε + 2 * R)).subset fun f hf => ⟨hf.1, hf.2.2⟩,
    fun f hf => ⟨hf.1, hf.2.1⟩, fun g hg hg1 x hgx => ?_⟩
  obtain ⟨ξ, hξ⟩ := hne g hg hg1
  obtain ⟨a, ha⟩ := exists_boundaryMap_eq_infty ξ
  have hinf : boundaryMap (a * g * a⁻¹) ∞ = ∞ :=
    ha ▸ boundaryMap_mem_fixedBoundary_conj (a := a) hξ
  obtain ⟨v, t, ht, hv, hd⟩ := exists_foot_notMem_fixedBoundary hn hg1 hinf hgx
  obtain ⟨r, hr, -, hthick, h, hh, hh1, hfix, he⟩ :=
    hΓ.exists_lower_thick hε hshort hg hg1 hinf ht hv hd.le
  obtain ⟨k, hk, hkx⟩ := hR _ hthick
  refine ⟨k, hk, k⁻¹ * h * k, ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hk) hh) hk, ?_, ?_⟩,
    by rw [← hfix, show k * (k⁻¹ * h * k) * k⁻¹ = h by group]⟩
  · rw [← inv_inv k, inv_inv k⁻¹]
    exact fun h' => hh1 (conj_eq_one_iff.1 h')
  · rw [← k.dist_eq, show k ((k⁻¹ * h * k) p0) = h (k p0) from k.apply_symm_apply _]
    set y := a.symm (mk' v r hr)
    linarith [dist_triangle4 (h (k p0)) (h y) y (k p0), h.dist_eq (k p0) y, dist_comm (k p0) y]

end Hyperbolic.HalfSpaceModel
