/-
A group that acts geometrically on a CAT(0) space of any universe is a CAT(0) group.
-/
import Canon.Lemmas.Geometry.CATZero.Ball
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# CAT(0) groups and universes

In the definition of a CAT(0) group the space lies in the lowest universe. This loses nothing: a
group that acts geometrically on a connected space is finitely generated, so it is countable, the
space is separable and has at most as many points as the real line.

## Main results

* `EMetric.IsGeometricAction.countable`: a group that acts geometrically on a connected space is
  countable.
* `EMetric.IsGeometricAction.separableSpace`: the space is separable.
* `EMetric.IsGeometricAction.isCATZeroGroup`: a group that acts geometrically on a complete CAT(0)
  space of any universe is a CAT(0) group.
-/

open Set TopologicalSpace
open scoped ENNReal

namespace EMetric

variable {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X]

/-- A CAT(0) space is connected. -/
theorem IsCATZero.preconnectedSpace {X : Type*} [PseudoEMetricSpace X] (h : IsCATZero X) :
    PreconnectedSpace X := by
  refine ⟨isPreconnected_of_forall_pair fun x _ y _ => ?_⟩
  obtain ⟨γ, L, hL, h0, h1, hγ⟩ := h.2.1 x y
  refine ⟨γ '' Icc 0 L, subset_univ _, ⟨0, left_mem_Icc.2 hL, h0⟩, ⟨L, right_mem_Icc.2 hL, h1⟩,
    isPreconnected_Icc.image γ ?_⟩
  have h : LipschitzOnWith 1 γ (Icc 0 L) := fun s hs t ht => by
    rw [hγ s hs t ht, edist_dist, Real.dist_eq, ENNReal.coe_one, one_mul]
  exact h.continuousOn

/-- Near two points only finitely many elements move one of them to the other. -/
theorem IsGeometricAction.exists_radius (h : IsGeometricAction G X) :
    ∃ ρ : X → ℝ≥0∞, (∀ x, 0 < ρ x) ∧ ∀ x y, {g : G | edist x (g • y) < ρ x + ρ y}.Finite := by
  have : IsIsometricSMul G X := ⟨h.1⟩
  choose r hr hfin using h.2.1
  have hsum (x : X) : ENNReal.ofReal (r x / 2) + ENNReal.ofReal (r x / 2) = ENNReal.ofReal (r x) :=
    by rw [← ENNReal.ofReal_add (by linarith [hr x]) (by linarith [hr x]), add_halves]
  -- the elements that move some point of the ball to another one
  have hmove (x y z : X) (g : G) (hy : edist y x < ENNReal.ofReal (r x))
      (hz : edist z x < ENNReal.ofReal (r x)) (hg : g • y = z) :
      g ∈ {g : G | ((fun y : X => g • y) '' Metric.eball x (ENNReal.ofReal (r x)) ∩
        Metric.eball x (ENNReal.ofReal (r x))).Nonempty} :=
    ⟨z, ⟨y, hy, hg⟩, hz⟩
  refine ⟨fun x => ENNReal.ofReal (r x / 2), fun x => ENNReal.ofReal_pos.2 (by linarith [hr x]),
    fun x y => ?_⟩
  rcases eq_empty_or_nonempty {g : G | edist x (g • y) < ENNReal.ofReal (r x / 2) +
    ENNReal.ofReal (r y / 2)} with h0 | ⟨g₀, hg₀⟩
  · rw [h0]
    exact finite_empty
  rcases le_total (r y) (r x) with hxy | hxy
  · have hle : ENNReal.ofReal (r x / 2) + ENNReal.ofReal (r y / 2) ≤ ENNReal.ofReal (r x) :=
      (add_le_add_right (ENNReal.ofReal_le_ofReal (by linarith)) _).trans_eq (hsum x)
    refine ((hfin x).image fun g => g * g₀).subset fun g hg => ⟨g * g₀⁻¹, ?_, by simp⟩
    exact hmove x (g₀ • y) (g • y) _ (by rw [edist_comm]; exact hg₀.trans_le hle)
      (by rw [edist_comm]; exact lt_of_lt_of_le hg hle) (by simp [smul_smul])
  · have hle : ENNReal.ofReal (r x / 2) + ENNReal.ofReal (r y / 2) ≤ ENNReal.ofReal (r y) :=
      (add_le_add_left (ENNReal.ofReal_le_ofReal (by linarith)) _).trans_eq (hsum y)
    have hinv (g : G) (hg : edist x (g • y) < ENNReal.ofReal (r x / 2) + ENNReal.ofReal (r y / 2)) :
        edist (g⁻¹ • x) y < ENNReal.ofReal (r y) := by
      rw [← edist_smul_left g, smul_inv_smul]
      exact hg.trans_le hle
    refine ((hfin y).image fun g => g₀ * g⁻¹).subset fun g hg => ⟨g⁻¹ * g₀, ?_, by simp⟩
    exact hmove y (g₀⁻¹ • x) (g⁻¹ • x) _ (hinv g₀ hg₀) (hinv g hg) (by simp [smul_smul])

/-- A group that acts geometrically on a connected space is countable. -/
theorem IsGeometricAction.countable [Nonempty X] [PreconnectedSpace X]
    (h : IsGeometricAction G X) : Countable G := by
  have : IsIsometricSMul G X := ⟨h.1⟩
  obtain ⟨ρ, hρ, hfin⟩ := h.exists_radius
  obtain ⟨K, hK, hcov⟩ := h.2.2
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => Metric.eball x (ρ x))
    fun x _ => Metric.eball_mem_nhds x (hρ x)
  let S : Set G := ⋃ x ∈ t, ⋃ y ∈ t, {g : G | edist x (g • y) < ρ x + ρ y}
  have hS : S.Finite := t.finite_toSet.biUnion fun x _ => t.finite_toSet.biUnion fun y _ => hfin x y
  let V (A : Set G) : Set X := ⋃ g ∈ A, ⋃ x ∈ t, Metric.eball (g • x) (ρ x)
  have hV (A : Set G) : IsOpen (V A) :=
    isOpen_biUnion fun g _ => isOpen_biUnion fun x _ => Metric.isOpen_eball
  have hcover (y : X) : ∃ g : G, ∃ x ∈ t, y ∈ Metric.eball (g • x) (ρ x) := by
    obtain ⟨g, k, hk, rfl⟩ := mem_iUnion.1 (hcov ▸ mem_univ y : y ∈ ⋃ g : G, _)
    obtain ⟨x, hx, hkx⟩ := mem_iUnion₂.1 (ht hk)
    exact ⟨g, x, hx, by simpa [Metric.mem_eball] using hkx⟩
  let H : Subgroup G := Subgroup.closure S
  have hH : (H : Set G) = univ := by
    by_contra hne
    obtain ⟨g, hg⟩ := (ne_univ_iff_exists_notMem _).1 hne
    have hne' (A : Set G) {g : G} (hg : g ∈ A) : (univ ∩ V A).Nonempty := by
      obtain ⟨y⟩ := ‹Nonempty X›
      obtain ⟨g', x, hx, -⟩ := hcover y
      exact ⟨g • x, mem_univ _, mem_biUnion hg (mem_biUnion hx (Metric.mem_eball_self (hρ x)))⟩
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_univ (V H) (V (H : Set G)ᶜ) (hV _) (hV _)
      (fun y _ => by
        obtain ⟨g, x, hx, hy⟩ := hcover y
        by_cases hg : g ∈ H
        · exact .inl (mem_biUnion hg (mem_biUnion hx hy))
        · exact .inr (mem_biUnion hg (mem_biUnion hx hy)))
      (hne' _ H.one_mem) (hne' _ hg)
    obtain ⟨a, ha, hy1⟩ := mem_iUnion₂.1 hy1
    obtain ⟨x, hx, hy1⟩ := mem_iUnion₂.1 hy1
    obtain ⟨b, hb, hy2⟩ := mem_iUnion₂.1 hy2
    obtain ⟨z, hz, hy2⟩ := mem_iUnion₂.1 hy2
    refine hb ?_
    have hab : a⁻¹ * b ∈ S := by
      refine mem_biUnion hx (mem_biUnion hz ?_)
      change edist x ((a⁻¹ * b) • z) < _
      rw [← edist_smul_left a, smul_smul, mul_inv_cancel_left]
      exact (edist_triangle_left _ _ y).trans_lt (ENNReal.add_lt_add hy1 hy2)
    simpa using H.mul_mem ha (Subgroup.subset_closure hab)
  have := hS.countable.to_subtype
  have : Countable (FreeGroup S) := inferInstanceAs (Countable (Quot _))
  have hsurj : Function.Surjective (FreeGroup.lift (Subtype.val : S → G)) := fun g => by
    have hg : g ∈ (FreeGroup.lift (Subtype.val : S → G)).range := by
      rw [← FreeGroup.closure_eq_range]
      exact hH.ge (mem_univ g)
    exact hg
  exact hsurj.countable

/-- A connected space with a geometric action is separable. -/
theorem IsGeometricAction.separableSpace [Nonempty X] [PreconnectedSpace X]
    (h : IsGeometricAction G X) : SeparableSpace X := by
  have := h.countable
  obtain ⟨K, hK, hcov⟩ := h.2.2
  rw [← isSeparable_univ_iff, ← hcov]
  exact .iUnion fun g => (hK.image (h.1 g).continuous).isSeparable

/-- The action on an isometric space is geometric. -/
theorem IsGeometricAction.of_isometryEquiv {Y : Type*} [PseudoEMetricSpace Y] [MulAction G Y]
    (h : IsGeometricAction G X) (e : X ≃ᵢ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    IsGeometricAction G Y := by
  obtain ⟨h1, h2, K, hK, h3⟩ := h
  have he' (g : G) (y : Y) : e.symm (g • y) = g • e.symm y := by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  refine ⟨fun g x y => ?_, fun y => ?_, e '' K, hK.image e.continuous,
    eq_univ_of_forall fun y => ?_⟩
  · rw [← e.symm.edist_eq, he', he', h1 g, e.symm.edist_eq]
  · obtain ⟨r, hr, hfin⟩ := h2 (e.symm y)
    refine ⟨r, hr, hfin.subset ?_⟩
    rintro g ⟨_, ⟨z, hz, rfl⟩, hgz⟩
    refine ⟨e.symm (g • z), ⟨e.symm z, ?_, (he' g z).symm⟩, ?_⟩
    · exact (e.symm.edist_eq z y).trans_lt hz
    · exact (e.symm.edist_eq (g • z) y).trans_lt hgz
  · obtain ⟨g, k, hk, hy⟩ := mem_iUnion.1 (h3 ▸ mem_univ (e.symm y) : e.symm y ∈ ⋃ g : G, _)
    exact mem_iUnion.2 ⟨g, e k, mem_image_of_mem e hk, by
      change g • e k = y
      rw [← he, ← e.apply_symm_apply y, ← hy]⟩

/-- **CAT(0) groups and universes.** A group that acts geometrically on a non-empty complete CAT(0)
space, in whatever universe, is a CAT(0) group. -/
theorem IsGeometricAction.isCATZeroGroup [Nonempty X] [CompleteSpace X]
    (h : IsGeometricAction G X) (hX : IsCATZero X) : IsCATZeroGroup G := by
  have := hX.preconnectedSpace
  have := h.separableSpace
  have hinj : Function.Injective fun (x : X) (n : ℕ) => edist x (denseSeq X n) := fun x y hxy => by
    refine hX.1 x y (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le)
    obtain ⟨n, hn⟩ := (denseRange_denseSeq X).exists_mem_open Metric.isOpen_eball
      ⟨x, Metric.mem_eball_self (ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne'))⟩
    have hx : edist x (denseSeq X n) < ε / 2 := by rw [edist_comm]; exact hn
    calc edist x y ≤ edist x (denseSeq X n) + edist y (denseSeq X n) := edist_triangle_right _ _ _
      _ = edist x (denseSeq X n) + edist x (denseSeq X n) := congrArg _ (congrFun hxy n).symm
      _ ≤ ε / 2 + ε / 2 := add_le_add hx.le hx.le
      _ = 0 + ε := by rw [ENNReal.add_halves, zero_add]
  have : Small.{0} X := small_of_injective hinj
  let e := (equivShrink.{0} X).symm
  let : PseudoEMetricSpace (Shrink.{0} X) := .induced e inferInstance
  let : MulAction G (Shrink.{0} X) := e.mulAction G
  let f : X ≃ᵢ Shrink.{0} X := IsometryEquiv.symm ⟨e, fun _ _ => rfl⟩
  exact ⟨Shrink.{0} X, inferInstance, inferInstance, ⟨f (Classical.arbitrary X)⟩,
    f.completeSpace_iff.1 inferInstance, hX.of_isometryEquiv f,
    h.of_isometryEquiv f fun g x => by
      change _ = e.symm (g • e (e.symm x))
      rw [e.apply_symm_apply]
      rfl⟩

end EMetric
