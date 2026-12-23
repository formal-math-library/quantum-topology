/-
Continuous families of submanifolds with structure that need not be closed in an open set.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Family

/-!
# Families of submanifolds that are local families

Officially a continuous family of submanifolds with a tangential structure is closed in an open set,
the same one for all parameters.  The parts of bordisms in a box that moves with the parameter are
such families only near each of their points.  Over a convex set of parameters this means that the
points form a fibrewise submanifold in the sense of the proofs and that the structure depends
continuously on the point and the parameter.

## Main definitions

* `Published3.Links.LocalFamilies.IsLocalFamily d ξ W`: near each of their points the sets `W p` are
  officially a continuous family of `d`-dimensional submanifolds with a `ξ`-structure.

## Main results

* `Published3.Links.LocalFamilies.isLocalFamily_iff`: local families and fibrewise submanifolds.
* `Published3.Links.LocalFamilies.isStructuredFamily_iff`: the official families are the local ones
  that are closed in the open set.
-/

open Canon.Bordism Filter HigherBord Published2.ManifoldSpace Set
open Published2.Links.ManifoldSpace
open scoped ContDiff Topology

namespace Published3.Links.LocalFamilies

/-- A convex set is retracted to a neighbourhood of each of its points, by a map that fixes all
points close by. -/
theorem exists_retraction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set F}
    (hC : Convex ℝ C) (p : C) {N : Set C} (hN : N ∈ 𝓝 p) :
    ∃ ρ : C → C, Continuous ρ ∧ (∀ q, ρ q ∈ N) ∧ ∀ᶠ q in 𝓝 p, ρ q = q := by
  obtain ⟨ε, hε, hεN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  let c (q : C) : ℝ := ε / max (dist q p) ε
  have hm (q : C) : 0 < max (dist q p) ε := hε.trans_le (le_max_right _ _)
  have hc : Continuous c := continuous_const.div (by fun_prop) fun q => (hm q).ne'
  have hc1 (q : C) : c q ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hε (hm q)).le, (div_le_one (hm q)).2 (le_max_right _ _)⟩
  refine ⟨fun q => ⟨AffineMap.lineMap p.1 q.1 (c q), hC.lineMap_mem p.2 q.2 (hc1 q)⟩, ?_,
    fun q => hεN ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  · rw [Metric.mem_closedBall, Subtype.dist_eq, dist_lineMap_left, Real.norm_eq_abs,
      abs_of_nonneg (hc1 q).1, dist_comm, ← Subtype.dist_eq]
    calc c q * dist q p ≤ c q * max (dist q p) ε :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hc1 q).1
      _ = ε := div_mul_cancel₀ _ (hm q).ne'
  · filter_upwards [Metric.closedBall_mem_nhds p hε] with q hq
    have h1 : c q = 1 := by
      change ε / max (dist q p) ε = 1
      rw [max_eq_right (Metric.mem_closedBall.1 hq), div_self hε.ne']
    exact Subtype.ext ((congrArg (AffineMap.lineMap p.1 q.1) h1).trans
      (AffineMap.lineMap_apply_one _ _))

variable {E Y P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [TopologicalSpace P] {d : ℕ} {ξ : Y → Submodule ℝ E} {W : P → Set (E × Y)}

/-- The sets `W p`, for `p` in the space `P`, are **near each of their points** officially a
continuous family of `d`-dimensional submanifolds of an open set `U` with a `ξ`-structure.  Nothing
is asked near other points, so a point may vanish in a limit; the official families are the closed
ones (`isStructuredFamily_iff`). -/
def IsLocalFamily (d : ℕ) (ξ : Y → Submodule ℝ E) (W : P → Set (E × Y)) : Prop :=
  ∀ p, ∀ z ∈ W p, ∃ (U : Set E) (W' : P → Set (E × Y)), IsOpen U ∧ z.1 ∈ U ∧
    IsStructuredFamily ⊤ d U ξ W' ∧ ∀ᶠ q in 𝓝 p, W' q = {w ∈ W q | w.1 ∈ U}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Y] [NormedAddCommGroup E] in
private theorem fst_image_sep (A : Set (E × Y)) (U : Set E) :
    Prod.fst '' {w ∈ A | w.1 ∈ U} = Prod.fst '' A ∩ U := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw.1, rfl⟩, hw.2⟩
  · rintro ⟨⟨w, hw, rfl⟩, hU⟩
    exact ⟨w, ⟨hw, hU⟩, rfl⟩

namespace IsLocalFamily

variable (h : IsLocalFamily d ξ W)

include h

omit [FiniteDimensional ℝ E] in
/-- There is one value of the structure at each point. -/
theorem eq_of_mem {p : P} {x : E} {y y' : Y} (hy : (x, y) ∈ W p) (hy' : (x, y') ∈ W p) :
    y = y' := by
  obtain ⟨U, W', -, hxU, hW', he⟩ := h p _ hy
  exact hW'.eq_of_mem (p := p) (he.self_of_nhds.superset ⟨hy, hxU⟩)
    (he.self_of_nhds.superset ⟨hy', hxU⟩)

/-- The points are a fibrewise submanifold in the sense of the proofs. -/
theorem isFibrewiseSubmanifold :
    IsFibrewiseSubmanifold d {q : E × P | q.1 ∈ Prod.fst '' W q.2} := by
  refine .of_local fun ⟨x, p⟩ hx => ?_
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨U, W', hU, hxU, hW', he⟩ := h p z hz
  obtain ⟨N, hN, hNo, hpN⟩ := mem_nhds_iff.1 he
  have key {q : P} (hq : q ∈ N) {x : E} (hx : x ∈ U) :
      x ∈ Prod.fst '' W q ↔ x ∈ Prod.fst '' W' q := by
    rw [show W' q = _ from hN hq, fst_image_sep]
    exact (and_iff_left hx).symm
  exact ⟨_, U ×ˢ N, (isContinuousFamily_iff.1 hW'.isContinuousFamily).2.1,
    (key hpN hxU).1 ⟨z, hz, rfl⟩, hU.prod hNo, ⟨hxU, hpN⟩, fun q hq => key hq.2 hq.1⟩

omit [FiniteDimensional ℝ E] in
/-- The structure is continuous in the parameter and the point. -/
theorem eventually_mem {p : P} {x : E} {y : Y} (hy : (x, y) ∈ W p) {O : Set Y} (hO : O ∈ 𝓝 y) :
    ∀ᶠ z : P × E in 𝓝 (p, x), ∀ y', (z.2, y') ∈ W z.1 → y' ∈ O := by
  obtain ⟨U, W', hU, hxU, hW', he⟩ := h p _ hy
  filter_upwards [hW'.eventually_mem (he.self_of_nhds.superset ⟨hy, hxU⟩) O hO,
    (continuous_fst.tendsto (p, x)).eventually he,
    (continuous_snd.tendsto (p, x)).eventually (hU.mem_nhds hxU)] with z h1 h2 h3 y' hy'
  exact h1 y' (h2.superset ⟨hy', h3⟩)

omit [FiniteDimensional ℝ E] in
/-- The structure lifts the Gauss map. -/
theorem tangentSpace_eq {p : P} {x : E} {y : Y} (hy : (x, y) ∈ W p) :
    tangentSpace (Prod.fst '' W p) x = ξ y := by
  obtain ⟨U, W', hU, hxU, hW', he⟩ := h p _ hy
  have h1 := hW'.tangentSpace_eq (p := p) (he.self_of_nhds.superset ⟨hy, hxU⟩)
  rwa [he.self_of_nhds, fst_image_sep, tangentSpace_inter_of_isOpen hU hxU] at h1

end IsLocalFamily

/-- **Local families.**  Over a convex set of parameters the sets `W p` are near each of their
points officially a continuous family of submanifolds with structure exactly when there is one value
of the structure at each point, the points are a fibrewise submanifold in the sense of the proofs,
and the structure is continuous and lifts the Gauss map. -/
theorem isLocalFamily_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set F}
    (hC : Convex ℝ C) {W : C → Set (E × Y)} : IsLocalFamily d ξ W ↔
      (∀ {p : C} {x : E} {y y' : Y}, (x, y) ∈ W p → (x, y') ∈ W p → y = y') ∧
      IsFibrewiseSubmanifold d {q : E × C | q.1 ∈ Prod.fst '' W q.2} ∧
      (∀ {p : C} {x : E} {y : Y}, (x, y) ∈ W p → ∀ O ∈ 𝓝 y,
        ∀ᶠ z : C × E in 𝓝 (p, x), ∀ y', (z.2, y') ∈ W z.1 → y' ∈ O) ∧
      ∀ {p : C} {x : E} {y : Y}, (x, y) ∈ W p → tangentSpace (Prod.fst '' W p) x = ξ y := by
  refine ⟨fun h => ⟨h.eq_of_mem, h.isFibrewiseSubmanifold, fun hy _ hO => h.eventually_mem hy hO,
    h.tangentSpace_eq⟩, fun ⟨h1, h2, h3, h4⟩ p z hz => ?_⟩
  obtain ⟨Φ, L, hΦ, -, -, hs, -, hmem⟩ := h2 (z.1, p) ⟨z, hz, rfl⟩
  obtain ⟨O, N, hO, hN, hzO, hpN, hON⟩ := isOpen_prod_iff.1 Φ.open_source z.1 p hΦ
  obtain ⟨ρ, hρ, hρN, he⟩ := exists_retraction hC p (hN.mem_nhds hpN)
  have hρc : Continuous fun q : E × C => (q.1, ρ q.2) := by fun_prop
  have hON' {x : E} (hx : x ∈ O) (q : C) : (x, ρ q) ∈ Φ.source := hON ⟨hx, hρN q⟩
  refine ⟨O, fun q => {w ∈ W (ρ q) | w.1 ∈ O}, hO, hzO, ⟨fun hy hy' => h1 hy.1 hy'.1,
    isContinuousFamily_iff.2 ⟨fun q => ?_, ?_, fun q hq hqO => ?_⟩, fun {q x y} hy O' hO' => ?_,
      fun {q x y} hy => ?_⟩, by filter_upwards [he] with q hq; rw [hq]⟩
  · rw [fst_image_sep]
    exact inter_subset_right
  · refine .of_local fun q hq => ⟨_, O ×ˢ univ, h2.preimage hρ, ?_, hO.prod isOpen_univ, ?_,
      fun q' hq' => ?_⟩
    · exact ((fst_image_sep _ _).subset hq).1
    · exact ⟨((fst_image_sep _ _).subset hq).2, mem_univ _⟩
    · exact (Set.ext_iff.1 (fst_image_sep (W (ρ q'.2)) O) q'.1).trans (and_iff_left hq'.1)
  · have hc : ContinuousAt (fun q : E × C => (Φ (q.1, ρ q.2)).1) q :=
      continuous_fst.continuousAt.comp ((Φ.continuousAt (hON' hqO q.2)).comp
        (f := fun q : E × C => (q.1, ρ q.2)) (by fun_prop))
    have hL : (Φ (q.1, ρ q.2)).1 ∈ L := by
      refine L.closed_of_finiteDimensional.mem_of_frequently_of_tendsto ?_ hc
      refine (mem_closure_iff_frequently.1 hq).mono fun q' hq' => ?_
      have h5 := (fst_image_sep _ _).subset hq'
      exact (hmem _ (hON' h5.2 _)).1 h5.1
    rw [fst_image_sep]
    exact ⟨(hmem (q.1, ρ q.2) (hON' hqO _)).2 hL, hqO⟩
  · have hc : Continuous fun z : C × E => (ρ z.1, z.2) := by fun_prop
    filter_upwards [(hc.tendsto (q, x)).eventually (h3 hy.1 O' hO')] with z hz y' hy'
    exact hz y' hy'.1
  · rw [fst_image_sep, tangentSpace_inter_of_isOpen hO hy.2]
    exact h4 hy.1

/-- **Closed families.**  The official families of submanifolds of an open set `U` are the local
ones that lie in `U` and are closed in it, for all parameters together. -/
theorem isStructuredFamily_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set F}
    (hC : Convex ℝ C) {W : C → Set (E × Y)} {U : Set E} : IsStructuredFamily ⊤ d U ξ W ↔
      IsLocalFamily d ξ W ∧ (∀ p, Prod.fst '' W p ⊆ U) ∧
        ∀ q ∈ closure {q : E × C | q.1 ∈ Prod.fst '' W q.2}, q.1 ∈ U → q.1 ∈ Prod.fst '' W q.2 := by
  refine ⟨fun h => ?_, fun ⟨h, h5, h6⟩ => ?_⟩
  · obtain ⟨h5, h2, h6⟩ := isContinuousFamily_iff.1 h.isContinuousFamily
    exact ⟨(isLocalFamily_iff hC).2 ⟨h.eq_of_mem, h2, h.eventually_mem, h.tangentSpace_eq⟩, h5, h6⟩
  · exact ⟨h.eq_of_mem, isContinuousFamily_iff.2 ⟨h5, h.isFibrewiseSubmanifold, h6⟩,
      fun hy _ hO => h.eventually_mem hy hO, h.tangentSpace_eq⟩

end Published3.Links.LocalFamilies
