/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FareySet.LiftedArc
import Canon.Lemmas.FurtherTheory.MarkedSurface.BoundaryPush
import Canon.Lemmas.Manifold.ModelTopology
import Mathlib.Topology.Subpath

/-!
# Paths between marked points and cusps of the universal cover

On a compact surface whose marked points lie on the boundary, every path between marked points is
homotopic, with fixed ends, to one that is off them in between. Such a path lifts to the universal
cover of the complement of the marked points and runs there from one cusp to another. Two of them
are homotopic exactly when their lifts run, up to a deck transformation, between the same cusps.

## Main results

* `FurtherTheory.exists_homotopic_isLiftedArc`: the homotopic path with a lift.
* `FurtherTheory.exists_smul_eq_of_homotopic`: homotopic paths run between the same cusps.
* `FurtherTheory.homotopic_of_isLiftedArc`: paths between the same cusps are homotopic.
* `FurtherTheory.exists_homotopic_const_of_isLiftedArc`: a path from a cusp to itself contracts.
-/

open Set Filter Topology FareySet
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Finset S} {G C E ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}

/-- A homotopy of paths between marked points that stay off them in between lifts, and all its
paths run between the same cusps. -/
theorem exists_forall_isLiftedArc (L : IdealTriangulation G p cusp ι) {a b : S}
    (ha : a ∈ M) (hb : b ∈ M) (Φ : C(I × I, S)) (h0 : ∀ s, Φ (s, 0) = a) (h1 : ∀ s, Φ (s, 1) = b)
    (hoff : ∀ s, ∀ t ∈ Ioo (0 : I) 1, Φ (s, t) ∉ (↑M : Set S)) :
    ∃ v w : C, ∀ s, ∃ u, IsLiftedArc p cusp (fun t => Φ (s, t)) u v w := by
  -- the strip
  let D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo 0 1
  have hD : Convex ℝ D := (convex_Icc 0 1).prod (convex_Ioo 0 1)
  have hDne : D.Nonempty := ⟨(0, 1 / 2), ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have : ContractibleSpace D := hD.contractibleSpace hDne
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let ψ : D → I × I := fun q => (⟨q.1.1, q.2.1⟩, toUnitInterval ⟨q.1.2, q.2.2⟩)
  have hψ : Continuous ψ := by
    refine Continuous.prodMk (by fun_prop) (continuous_toUnitInterval.comp (by fun_prop))
  let f : D → {x : S // x ∉ (↑M : Set S)} := fun q => ⟨Φ (ψ q), hoff _ _ q.2.2⟩
  have hf : Continuous f := (Φ.continuous.comp hψ).subtype_mk _
  obtain ⟨Λ, hΛ, hΛp⟩ := L.exists_lift hf
  -- the cusp at an end of the strip
  have key : ∀ (t₀ : I) (c : S), c ∈ M → (∀ s, Φ (s, t₀) = c) →
      ∃ v, Tendsto Λ (comap (fun q : D => q.1.2) (𝓝 (t₀ : ℝ))) (cusp v) := by
    intro t₀ c hc hΦ
    have hbasis : (comap (fun q : D => q.1.2) (𝓝 (t₀ : ℝ))).HasBasis (fun ε : ℝ => 0 < ε)
        fun ε => (fun q : D => q.1.2) ⁻¹' Metric.ball (t₀ : ℝ) ε := Metric.nhds_basis_ball.comap _
    have hconv : ∀ ε, IsPreconnected ((fun q : D => q.1.2) ⁻¹' Metric.ball (t₀ : ℝ) ε) := by
      intro ε
      have h := (hD.inter
        ((convex_ball (t₀ : ℝ) ε).linear_preimage (LinearMap.snd ℝ ℝ ℝ))).isPreconnected
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      convert h using 1
      ext x
      simp [and_comm]
    have hne : (comap (fun q : D => q.1.2) (𝓝 (t₀ : ℝ))).NeBot := by
      refine hbasis.neBot_iff.2 fun {ε} hε => ?_
      have hcl : (t₀ : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]
        exact t₀.2
      obtain ⟨t, ht, hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
      exact ⟨⟨(0, t), ⟨by norm_num, by norm_num⟩, ht⟩, by simpa [dist_comm] using hdist⟩
    refine (L.existsUnique_tendsto_cusp (l := comap (fun q : D => q.1.2) (𝓝 (t₀ : ℝ)))
      (fun s hs => ?_) hΛ (tendsto_cocompact_of_tendsto hc ?_)).exists
    · obtain ⟨ε, hε, hs⟩ := hbasis.mem_iff.1 hs
      exact ⟨_, hbasis.mem_of_mem hε, hs, hconv ε⟩
    · refine tendsto_nhds.2 fun V hV hcV => ?_
      have hmem : Φ ⁻¹' V ∈ 𝓝ˢ ((univ : Set I) ×ˢ {t₀}) :=
        (hV.preimage Φ.continuous).mem_nhdsSet.2 fun q hq => by
          rw [mem_preimage, show q = (q.1, t₀) from Prod.ext rfl hq.2, hΦ]
          exact hcV
      rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_univ, nhdsSet_singleton,
        mem_prod_iff] at hmem
      obtain ⟨U, hU, V', hV', hUV⟩ := hmem
      obtain rfl : U = univ := by simpa using hU
      rw [nhds_subtype_eq_comap, mem_comap] at hV'
      obtain ⟨W, hW, hWV⟩ := hV'
      refine mem_comap.2 ⟨W, hW, fun q hq => ?_⟩
      rw [mem_preimage, hΛp]
      exact hUV (mk_mem_prod (mem_univ (ψ q).1) (hWV hq))
  obtain ⟨v, hv⟩ := key 0 a ha h0
  obtain ⟨w, hw⟩ := key 1 b hb h1
  refine ⟨v, w, fun s => ?_⟩
  let j : Ioo (0 : ℝ) 1 → D := fun t => ⟨(s, t), s.2, t.2⟩
  have hj : ∀ t₀ : ℝ, Tendsto j (comap Subtype.val (𝓝 t₀)) (comap (fun q : D => q.1.2) (𝓝 t₀)) :=
    fun t₀ => tendsto_comap_iff.2 tendsto_comap
  exact ⟨Λ ∘ j, hΛ.comp (by fun_prop), fun t => congrArg Subtype.val (hΛp (j t)), hv.comp (hj 0),
    hw.comp (hj 1)⟩

section Boundary

variable [ChartedSpace (EuclideanHalfSpace 2) S] (hbd : ∀ q ∈ M, q ∈ (𝓡∂ 2).boundary S)

include hbd in
/-- **Every path between marked points is homotopic to one that lifts to a path between cusps.** -/
theorem exists_homotopic_isLiftedArc (L : IdealTriangulation G p cusp ι) {a b : S}
    (ha : a ∈ M) (hb : b ∈ M) (γ : Path a b) :
    ∃ (η : Path a b) (u : Ioo (0 : ℝ) 1 → E) (v w : C), γ.Homotopic η ∧
      IsLiftedArc p cusp η u v w := by
  obtain ⟨H, h0, h1⟩ := exists_push hbd
  let r : C(I × I, I) := ⟨fun q => q.1 * (q.2 * unitInterval.symm q.2), by fun_prop⟩
  let Φ : C(I × I, S) := ⟨fun q => H (r q, γ q.2), by fun_prop⟩
  have hr : ∀ s, r (s, 0) = 0 ∧ r (s, 1) = 0 := fun s => by simp [r]
  let η : Path a b := ⟨⟨fun t => Φ (1, t), by fun_prop⟩, by simp [Φ, hr, h0], by simp [Φ, hr, h0]⟩
  have hpos : ∀ t ∈ Ioo (0 : I) 1, 0 < r (1, t) := fun t ht => by
    have h : (0 : ℝ) < t := ht.1
    have h' : (t : ℝ) < 1 := ht.2
    show (0 : ℝ) < 1 * (t * (1 - t))
    nlinarith
  obtain ⟨v, w, hvw⟩ := exists_forall_isLiftedArc L ha hb ⟨fun q => η q.2, by fun_prop⟩
    (fun s => η.source) (fun s => η.target) fun s t ht h => (hpos t ht).ne' (h1 _ _ h).1
  obtain ⟨u, hu⟩ := hvw 0
  refine ⟨η, u, v, w, ⟨⟨⟨Φ, fun t => ?_, fun t => rfl⟩, ?_⟩⟩, hu⟩
  · simp [Φ, r, h0]
  · rintro s t (rfl | rfl)
    · simp [Φ, hr, h0]
    · simp [Φ, hr, h0]

include hbd in
/-- **Homotopic paths run between the same cusps**, up to a deck transformation. -/
theorem exists_smul_eq_of_homotopic (L : IdealTriangulation G p cusp ι) {a b : S}
    (ha : a ∈ M) (hb : b ∈ M) {γ η : Path a b} (h : γ.Homotopic η) {u u' : Ioo (0 : ℝ) 1 → E}
    {v w v' w' : C} (hγ : IsLiftedArc p cusp γ u v w) (hη : IsLiftedArc p cusp η u' v' w') :
    ∃ g : G, g • v = v' ∧ g • w = w' := by
  obtain ⟨H, h0, h1⟩ := exists_push hbd
  obtain ⟨F⟩ := h
  have hoff : ∀ {δ : Path a b} {y : Ioo (0 : ℝ) 1 → E} {x z : C}, IsLiftedArc p cusp δ y x z →
      ∀ t ∈ Ioo (0 : I) 1, δ t ∉ (↑M : Set S) := fun {δ y x z} h t ht => by
    have := h.proj_eq ⟨t, ht.1, ht.2⟩
    exact this ▸ (p (y _)).2
  let r : C(I × I, I) :=
    ⟨fun q => q.1 * unitInterval.symm q.1 * (q.2 * unitInterval.symm q.2), by fun_prop⟩
  let Φ : C(I × I, S) := ⟨fun q => H (r q, F q), by fun_prop⟩
  have hr : ∀ s, r (s, 0) = 0 ∧ r (s, 1) = 0 ∧ r (0, s) = 0 ∧ r (1, s) = 0 := fun s => by simp [r]
  obtain ⟨x, y, hxy⟩ := exists_forall_isLiftedArc L ha hb Φ (fun s => by simp [Φ, hr, h0])
    (fun s => by simp [Φ, hr, h0]) fun s t ht => by
      rcases eq_or_lt_of_le s.2.1 with e | e
      · obtain rfl : s = 0 := Subtype.ext e.symm
        simpa [Φ, hr, h0] using hoff hγ t ht
      rcases eq_or_lt_of_le s.2.2 with e' | e'
      · obtain rfl : s = 1 := Subtype.ext e'
        simpa [Φ, hr, h0] using hoff hη t ht
      refine fun h => ne_of_gt ?_ (h1 _ _ h).1
      have h : (0 : ℝ) < t := ht.1
      have h' : (t : ℝ) < 1 := ht.2
      show (0 : ℝ) < s * (1 - s) * (t * (1 - t))
      exact mul_pos (mul_pos e (by linarith)) (mul_pos h (by linarith))
  obtain ⟨u₀, hu₀⟩ := hxy 0
  obtain ⟨u₁, hu₁⟩ := hxy 1
  have e₀ : (fun t => Φ (0, t)) = γ := funext fun t => by simp [Φ, hr, h0]
  have e₁ : (fun t => Φ (1, t)) = η := funext fun t => by simp [Φ, hr, h0]
  obtain ⟨g, -, hg, hg'⟩ := L.exists_smul_eq_of_isLiftedArc hγ (e₀ ▸ hu₀)
  obtain ⟨k, -, hk, hk'⟩ := L.exists_smul_eq_of_isLiftedArc hη (e₁ ▸ hu₁)
  exact ⟨k⁻¹ * g, by rw [mul_smul, hg, ← hk, inv_smul_smul], by
    rw [mul_smul, hg', ← hk', inv_smul_smul]⟩

end Boundary

/-! ### Paths between the same cusps -/

omit [T2Space S] in
/-- A path is homotopic to the product of its pieces up to, between and from two times. -/
theorem exists_homotopic_pieces {a b : S} (γ : Path a b) (t₀ t₁ : I) {x₀ x₁ : S} (m : Path x₀ x₁)
    (hm : ∀ s, m s = γ (Icc.convexComb t₀ t₁ s)) :
    ∃ (α : Path a x₀) (β : Path x₁ b), (∀ s, ∃ t ≤ t₀, α s = γ t) ∧ (∀ s, ∃ t ≥ t₁, β s = γ t) ∧
      γ.Homotopic (α.trans (m.trans β)) := by
  obtain rfl : γ t₀ = x₀ := by simpa using (hm 0).symm
  obtain rfl : γ t₁ = x₁ := by simpa using (hm 1).symm
  obtain rfl : m = γ.subpath t₀ t₁ := Path.ext (funext hm)
  obtain ⟨f, rfl, rfl⟩ := γ
  let γ' : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  refine ⟨γ'.subpath 0 t₀, γ'.subpath t₁ 1,
    fun s => ⟨_, Icc.convexComb_le unitInterval.nonneg' s, rfl⟩,
    fun s => ⟨_, Icc.le_convexComb unitInterval.le_one' s, rfl⟩, ?_⟩
  have h := (Path.Homotopic.hcomp (Path.Homotopic.refl _)
    ⟨Path.Homotopy.subpathTransSubpath γ' t₀ t₁ 1⟩).trans
      ⟨Path.Homotopy.subpathTransSubpath γ' 0 t₀ 1⟩
  rw [Path.subpath_zero_one] at h
  exact h.symm

omit [T2Space S] in
/-- Near a cusp the universal cover has a path-connected set over a given neighbourhood of the
marked point. -/
theorem exists_isPathConnected_mem_cusp [LocallyPathConnectedSpace E] (L : IdealTriangulation G p cusp ι) {c : C}
    {m : S} (hm : Tendsto (fun e => (p e).1) (cusp c) (𝓝 m)) {U : Set S} (hU : U ∈ 𝓝 m) :
    ∃ O ∈ cusp c, IsPathConnected O ∧ ∀ e ∈ O, (p e).1 ∈ U := by
  have := L.cusp_neBot c
  obtain ⟨W, hWU, hW, hmW⟩ := mem_nhds_iff.1 hU
  have hpc : Continuous fun e => (p e).1 :=
    continuous_subtype_val.comp L.isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨B, hB, hBW, hBc⟩ := L.exists_isPreconnected_cusp c _ (hm (hW.mem_nhds hmW))
  obtain ⟨e₀, he₀⟩ := Filter.nonempty_of_mem hB
  have hO : IsOpen (connectedComponentIn ((fun e => (p e).1) ⁻¹' W) e₀) :=
    (hW.preimage hpc).connectedComponentIn
  refine ⟨_, mem_of_superset hB (hBc.subset_connectedComponentIn he₀ hBW),
    hO.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 (hBW he₀)),
    fun e he => hWU ?_⟩
  exact connectedComponentIn_subset ((fun e => (p e).1) ⁻¹' W) e₀ he

omit [T2Space S] in
/-- A path with a lift is homotopic to the product of a piece at its start, the image of any path
between two points of the lift, and a piece at its end. -/
theorem exists_pieces (L : IdealTriangulation G p cusp ι) {a b : S} {γ : Path a b}
    {u : Ioo (0 : ℝ) 1 → E} {v w : C} (h : IsLiftedArc p cusp γ u v w) (t₀ t₁ : Ioo (0 : ℝ) 1)
    (ρ : Path (u t₀) (u t₁)) :
    ∃ (α : Path a (p (u t₀)).1) (β : Path (p (u t₁)).1 b),
      (∀ s, ∃ t ≤ toUnitInterval t₀, α s = γ t) ∧ (∀ s, ∃ t ≥ toUnitInterval t₁, β s = γ t) ∧
      γ.Homotopic (α.trans ((ρ.map (continuous_subtype_val.comp
        L.isQuotientCoveringMap.isCoveringMap.continuous)).trans β)) := by
  have hpc : Continuous fun e => (p e).1 :=
    continuous_subtype_val.comp L.isQuotientCoveringMap.isCoveringMap.continuous
  let κ : Path t₀ t₁ :=
    { toFun := fun s => ⟨Icc.convexComb (toUnitInterval t₀) (toUnitInterval t₁) s,
        (convex_Ioo (0 : ℝ) 1) t₀.2 t₁.2 (a := 1 - (s : ℝ)) (b := s) (by unit_interval)
          (by unit_interval) (by ring)⟩
      continuous_toFun := by
        exact (continuous_subtype_val.comp (Icc.continuous_convexComb _ _)).subtype_mk _
      source' := Subtype.ext (by simp [toUnitInterval])
      target' := Subtype.ext (by simp [toUnitInterval]) }
  obtain ⟨α, β, hα, hβ, hom⟩ := exists_homotopic_pieces γ (toUnitInterval t₀) (toUnitInterval t₁)
    ((κ.map h.continuous).map hpc) fun s => h.proj_eq (κ s)
  refine ⟨α, β, hα, hβ, hom.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _)
    (Path.Homotopic.hcomp ?_ (Path.Homotopic.refl _)))⟩
  exact (SimplyConnectedSpace.paths_homotopic (κ.map h.continuous) ρ).map ⟨_, hpc⟩

omit [T2Space S] in
/-- Near its start a path stays in a given neighbourhood of its first point. -/
theorem eventually_forall_le_mem {a b : S} (δ : Path a b) {U : Set S} (hU : U ∈ 𝓝 a) :
    ∀ᶠ t : Ioo (0 : ℝ) 1 in comap Subtype.val (𝓝 0), ∀ s ≤ toUnitInterval t, δ s ∈ U := by
  have h0 : δ ⁻¹' U ∈ 𝓝 (0 : I) := δ.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 h0
  refine mem_comap.2 ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, fun t ht s hs => h ?_⟩
  have h1 : (s : ℝ) ≤ t := hs
  rw [mem_preimage, Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos t.2.1] at ht
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show (((0 : I) : ℝ)) = 0 from rfl, sub_zero,
    abs_of_nonneg s.2.1]
  exact h1.trans_lt ht

omit [T2Space S] in
/-- Near its end a path stays in a given neighbourhood of its last point. -/
theorem eventually_forall_ge_mem {a b : S} (δ : Path a b) {V : Set S} (hV : V ∈ 𝓝 b) :
    ∀ᶠ t : Ioo (0 : ℝ) 1 in comap Subtype.val (𝓝 1), ∀ s ≥ toUnitInterval t, δ s ∈ V := by
  have h0 : δ ⁻¹' V ∈ 𝓝 (1 : I) := δ.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 h0
  refine mem_comap.2 ⟨Metric.ball 1 ε, Metric.ball_mem_nhds _ hε, fun t ht s hs => h ?_⟩
  have h1 : (t : ℝ) ≤ s := hs
  rw [mem_preimage, Metric.mem_ball, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.2 t.2.2)] at ht
  rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, Real.dist_eq, show (((1 : I) : ℝ)) = 1 from rfl,
    abs_of_nonneg (sub_nonneg.2 s.2.2)]
  linarith

omit [T2Space S] in
/-- A product of two paths in a set is in that set. -/
theorem forall_trans_mem {W : Set S} {q r s : S} {δ : Path q r} {δ' : Path r s}
    (h : ∀ t, δ t ∈ W) (h' : ∀ t, δ' t ∈ W) : ∀ t, (δ.trans δ') t ∈ W :=
  range_subset_iff.1 ((Path.trans_range δ δ').subset.trans
    (union_subset (range_subset_iff.2 h) (range_subset_iff.2 h')))

section Homotopic

variable [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S]

omit [T2Space S] [CompactSpace S] in
/-- The universal cover of the complement of the marked points is locally path-connected. -/
theorem locallyPathConnectedSpace_cover [T1Space S] (L : IdealTriangulation G p cusp ι) :
    LocallyPathConnectedSpace E := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) S
  have : LocallyPathConnectedSpace {x : S // x ∉ (↑M : Set S)} :=
    M.finite_toSet.isClosed.isOpen_compl.locallyPathConnectedSpace
  exact L.isQuotientCoveringMap.isCoveringMap.locallyPathConnectedSpace

/-- **Paths between the same cusps are homotopic.** -/
theorem homotopic_of_isLiftedArc (L : IdealTriangulation G p cusp ι) {a b : S} {γ η : Path a b}
    {u u' : Ioo (0 : ℝ) 1 → E} {v w : C} (hγ : IsLiftedArc p cusp γ u v w)
    (hη : IsLiftedArc p cusp η u' v w) : γ.Homotopic η := by
  have hM : (↑M : Set S).Finite := M.finite_toSet
  have := locallyPathConnectedSpace_cover L
  have hsl := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) S
  have hpc : Continuous fun e => (p e).1 :=
    continuous_subtype_val.comp L.isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨ha, hb⟩ := L.cuspPoint_eq_of_isLiftedArc hM γ.continuous hγ
  rw [γ.source] at ha
  rw [γ.target] at hb
  obtain ⟨U, hU, hUs⟩ := hsl a
  obtain ⟨V, hV, hVs⟩ := hsl b
  obtain ⟨O, hO, hOc, hOU⟩ := exists_isPathConnected_mem_cusp L (ha ▸ L.tendsto_cuspPoint hM v) hU
  obtain ⟨Q, hQ, hQc, hQV⟩ := exists_isPathConnected_mem_cusp L (hb ▸ L.tendsto_cuspPoint hM w) hV
  -- a time near each end
  have := neBot_comap_zero
  have := neBot_comap_one
  obtain ⟨t₀, h1, h2, h3, h4⟩ := ((eventually_forall_le_mem γ hU).and
    ((eventually_forall_le_mem η hU).and
      ((hγ.tendsto_zero.eventually hO).and (hη.tendsto_zero.eventually hO)))).exists
  obtain ⟨t₁, k1, k2, k3, k4⟩ := ((eventually_forall_ge_mem γ hV).and
    ((eventually_forall_ge_mem η hV).and
      ((hγ.tendsto_one.eventually hQ).and (hη.tendsto_one.eventually hQ)))).exists
  -- the pieces
  obtain ⟨x, hx⟩ := hOc.joinedIn _ h3 _ h4
  obtain ⟨y, hy⟩ := hQc.joinedIn _ k3 _ k4
  let ρ : Path (u' t₀) (u' t₁) := PathConnectedSpace.somePath _ _
  obtain ⟨α, β, hα, hβ, hom⟩ := exists_pieces L hγ t₀ t₁ (x.trans (ρ.trans y.symm))
  obtain ⟨α', β', hα', hβ', hom'⟩ := exists_pieces L hη t₀ t₁ ρ
  have e1 : (α.trans (x.map hpc)).Homotopic α' :=
    hUs _ _ (forall_trans_mem (fun t => (hα t).elim fun s hs => hs.2 ▸ h1 s hs.1)
      fun t => hOU _ (hx t)) fun t => (hα' t).elim fun s hs => hs.2 ▸ h2 s hs.1
  have e2 : ((y.map hpc).symm.trans β).Homotopic β' :=
    hVs _ _ (forall_trans_mem (fun t => hQV _ (hy _))
      fun t => (hβ t).elim fun s hs => hs.2 ▸ k1 s hs.1)
      fun t => (hβ' t).elim fun s hs => hs.2 ▸ k2 s hs.1
  refine hom.trans (Path.Homotopic.trans ?_ hom'.symm)
  rw [← Path.Homotopic.Quotient.eq] at e1 e2 ⊢
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.map_symm] at e1 e2 ⊢
  rw [← e1, ← e2]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- **A path from a cusp to the same cusp contracts**: it is homotopic to a constant path. -/
theorem exists_homotopic_const_of_isLiftedArc (L : IdealTriangulation G p cusp ι) {a b : S}
    {γ : Path a b} {u : Ioo (0 : ℝ) 1 → E} {v : C} (hγ : IsLiftedArc p cusp γ u v v) :
    ∃ η : Path a b, γ.Homotopic η ∧ ∀ t, η t = a := by
  have hM : (↑M : Set S).Finite := M.finite_toSet
  have := locallyPathConnectedSpace_cover L
  have hpc : Continuous fun e => (p e).1 :=
    continuous_subtype_val.comp L.isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨ha, hb⟩ := L.cuspPoint_eq_of_isLiftedArc hM γ.continuous hγ
  rw [γ.source] at ha
  rw [γ.target] at hb
  obtain rfl : a = b := ha.symm.trans hb
  obtain ⟨U, hU, hUs⟩ := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) S a
  obtain ⟨O, hO, hOc, hOU⟩ := exists_isPathConnected_mem_cusp L (ha ▸ L.tendsto_cuspPoint hM v) hU
  have := neBot_comap_zero
  have := neBot_comap_one
  obtain ⟨t₀, h1, h2⟩ := ((eventually_forall_le_mem γ hU).and
    (hγ.tendsto_zero.eventually hO)).exists
  obtain ⟨t₁, k1, k2⟩ := ((eventually_forall_ge_mem γ hU).and
    (hγ.tendsto_one.eventually hO)).exists
  obtain ⟨x, hx⟩ := hOc.joinedIn _ h2 _ k2
  obtain ⟨α, β, hα, hβ, hom⟩ := exists_pieces L hγ t₀ t₁ x
  refine ⟨Path.refl a, hom.trans (hUs _ _ (forall_trans_mem
    (fun t => (hα t).elim fun s hs => hs.2 ▸ h1 s hs.1) (forall_trans_mem (fun t => hOU _ (hx t))
      fun t => (hβ t).elim fun s hs => hs.2 ▸ k1 s hs.1)) fun t => mem_of_mem_nhds hU), fun t => rfl⟩

end Homotopic

end FurtherTheory
