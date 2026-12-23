/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hyperbolic.TeichmullerSpace
import Canon.Lemmas.Hyperbolic.GeometricNearness.Isometry
import Canon.Lemmas.Hyperbolic.PlaneMarking
import Canon.Lemmas.Hyperbolic.QuotientLoops

/-!
# Complete hyperbolic structures on the bases of isometric coverings

Let `p : Hᵈ → M` be a covering map onto `M` such that any two points with one image differ by an
isometry of hyperbolic space that `p` does not see. The local sections of `p` are then the charts
of a hyperbolic structure on `M`. The distance of this structure is the distance of orbits, so it
is complete. An isometry between two such structures lifts to an isometry of hyperbolic space.

## Main definitions and results

* `Hyperbolic.IsIsometricCovering p`: `p` is a covering map with such isometries.
* `Hyperbolic.ManifoldStructure.ofCovering hp`: the structure on the base.
* `Hyperbolic.ManifoldStructure.completeSpace_ofCovering`: it is complete.
* `Hyperbolic.ManifoldStructure.exists_lift_of_isIsometry_ofCovering`: isometries lift.
* `Hyperbolic.ManifoldStructure.IsIsometry.completeSpace_iff`: isometries keep completeness.
-/

open Set Topology Filter unitInterval
open scoped ENNReal

noncomputable section

namespace Hyperbolic

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- A covering map of hyperbolic space onto `M` in which any two points with one image differ by
an isometry of hyperbolic space that commutes with the map. -/
structure IsIsometricCovering (p : Space d → M) : Prop where
  /-- The map is a covering map. -/
  isCoveringMap : IsCoveringMap p
  /-- The map is onto. -/
  surjective : Function.Surjective p
  /-- Two points with one image differ by an isometry that the map does not see. -/
  exists_deck : ∀ a b, p a = p b → ∃ g : Space d ≃ᵢ Space d, g a = b ∧ ∀ c, p (g c) = p c

/-- Two maps to hyperbolic space that are continuous at a point, agree there and have the same
image under a local homeomorphism agree near the point. -/
theorem eventually_eq_of_comp_eventually_eq {Y : Type*} [TopologicalSpace Y] {p : Space d → M}
    (hp : IsLocalHomeomorph p) {f f' : Y → Space d} {y : Y} (hf : ContinuousAt f y)
    (hf' : ContinuousAt f' y) (h0 : f y = f' y) (h : ∀ᶠ z in 𝓝 y, p (f z) = p (f' z)) :
    ∀ᶠ z in 𝓝 y, f z = f' z := by
  obtain ⟨e, he, rfl⟩ := hp (f y)
  filter_upwards [h, hf.eventually (e.open_source.mem_nhds he),
    hf'.eventually (e.open_source.mem_nhds (h0 ▸ he))] with z h1 h2 h3
  exact e.injOn h2 h3 h1

/-- The local sections of an isometric covering form an atlas. -/
theorem IsIsometricCovering.isAtlas {p : Space d → M} (hp : IsIsometricCovering p) :
    GX.IsAtlas (Space d ≃ᵢ Space d)
      {φ : OpenPartialHomeomorph M (Space d) | ∀ y ∈ φ.source, p (φ y) = y} := by
  refine ⟨fun x => ?_, fun φ hφ ψ hψ x hx => ?_⟩
  · obtain ⟨a, rfl⟩ := hp.surjective x
    obtain ⟨e, ha, rfl⟩ := hp.isCoveringMap.isLocalHomeomorph a
    exact ⟨e.symm, fun y hy => e.right_inv hy, e.map_source ha⟩
  · obtain ⟨g, hg, hpg⟩ := hp.exists_deck (φ x) (ψ x) ((hφ x hx.1).trans (hψ x hx.2).symm)
    refine ⟨g, eventually_eq_of_comp_eventually_eq hp.isCoveringMap.isLocalHomeomorph
      (ψ.continuousAt hx.2) (g.continuous.continuousAt.comp (φ.continuousAt hx.1)) hg.symm ?_⟩
    filter_upwards [φ.open_source.mem_nhds hx.1, ψ.open_source.mem_nhds hx.2] with y h1 h2
    exact (hψ y h2).trans ((hpg _).trans (hφ y h1)).symm

/-- An isometric covering followed by a homeomorphism is an isometric covering. -/
theorem IsIsometricCovering.homeomorph_comp {N : Type*} [TopologicalSpace N] {p : Space d → M}
    (hp : IsIsometricCovering p) (h : M ≃ₜ N) : IsIsometricCovering (h ∘ p) where
  isCoveringMap := hp.isCoveringMap.homeomorph_comp h
  surjective := h.surjective.comp hp.surjective
  exists_deck a b hab := by
    obtain ⟨g, hg, hpg⟩ := hp.exists_deck a b (h.injective hab)
    exact ⟨g, hg, fun c => congrArg h (hpg c)⟩

namespace ManifoldStructure

variable [T2Space M] [SecondCountableTopology M] {p : Space d → M}

/-- The hyperbolic structure on the base of an isometric covering, whose charts are the charts
compatible with its local sections. -/
def ofCovering (hp : IsIsometricCovering p) : ManifoldStructure d M :=
  ofStructure (GX.Structure.ofAtlas hp.isAtlas)

/-- A local section of the covering is a chart. -/
theorem mem_atlas_ofCovering (hp : IsIsometricCovering p)
    {φ : OpenPartialHomeomorph M (Space d)} (hφ : ∀ y ∈ φ.source, p (φ y) = y) :
    φ ∈ (ofCovering hp).atlas :=
  GX.Structure.subset_atlas_ofAtlas_self hp.isAtlas hφ

/-- Around each point of hyperbolic space the covering has an inverse that is a chart. -/
theorem exists_chart_ofCovering (hp : IsIsometricCovering p) (a : Space d) :
    ∃ φ ∈ (ofCovering hp).atlas, p a ∈ φ.source ∧ ∀ᶠ b in 𝓝 a, φ (p b) = b := by
  obtain ⟨e, ha, rfl⟩ := hp.isCoveringMap.isLocalHomeomorph a
  exact ⟨e.symm, mem_atlas_ofCovering hp fun y hy => e.right_inv hy, e.map_source ha,
    Filter.mem_of_superset (e.open_source.mem_nhds ha) fun b hb => e.left_inv hb⟩

/-- The infimum of the distances between the points over two points of the base. -/
def orbitEDist (p : Space d → M) (x y : M) : ℝ≥0∞ :=
  ⨅ (a : Space d) (_ : p a = x) (b : Space d) (_ : p b = y), edist a b

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] in
/-- The distance of orbits is at most the distance of any two points over the two points. -/
theorem orbitEDist_le (a b : Space d) : orbitEDist p (p a) (p b) ≤ edist a b :=
  iInf_le_of_le a (iInf_le_of_le rfl (iInf_le_of_le b (iInf_le_of_le rfl le_rfl)))

omit [T2Space M] [SecondCountableTopology M] in
/-- The distance of orbits satisfies the triangle inequality. -/
theorem orbitEDist_triangle (hp : IsIsometricCovering p) (x y z : M) :
    orbitEDist p x z ≤ orbitEDist p x y + orbitEDist p y z := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨s, hs, s', hs', hlt⟩ : ∃ s, orbitEDist p x y < s ∧ ∃ s', orbitEDist p y z < s' ∧
      s + s' < r := ENNReal.exists_add_lt_of_add_lt hr
  simp only [orbitEDist, iInf_lt_iff] at hs hs'
  obtain ⟨a, ha, b, hb, h⟩ := hs
  obtain ⟨b', hb', c, hc, h'⟩ := hs'
  obtain ⟨g, hg, hpg⟩ := hp.exists_deck b' b (hb'.trans hb.symm)
  refine lt_of_le_of_lt ?_ ((ENNReal.add_lt_add h h').trans hlt)
  calc orbitEDist p x z ≤ edist a (g c) := by
        rw [← ha, ← hc, ← hpg c]
        exact orbitEDist_le a (g c)
    _ ≤ edist a b + edist b (g c) := edist_triangle _ _ _
    _ = edist a b + edist b' c := by rw [← hg, g.edist_eq]

/-- The distance of the structure is at least the distance of orbits. -/
theorem orbitEDist_le_pathEDist (hp : IsIsometricCovering p) (x y : M) :
    orbitEDist p x y ≤ (ofCovering hp).pathEDist x y := by
  refine ENNReal.le_iInf_sum_zipWith_of_triangle (orbitEDist_triangle hp)
    (fun x y => le_iInf fun φ => le_iInf fun hφ => le_iInf fun γ => le_iInf fun hγ => ?_) x y
  obtain ⟨a₀, ha₀⟩ := hp.surjective x
  let a := hp.isCoveringMap.liftPath γ.toContinuousMap a₀ (γ.source.trans ha₀.symm)
  have ha : ∀ t, p (a t) = γ t := congrFun (hp.isCoveringMap.liftPath_lifts _ _ _)
  have hlen : eVariationOn (fun t => φ (γ t)) univ = eVariationOn a univ := by
    refine eVariationOn_univ_eq_of_eventually_eq_isometry fun t => ?_
    obtain ⟨ψ, hψ, hs, hev⟩ := exists_chart_ofCovering hp (a t)
    obtain ⟨g, hg⟩ := (ofCovering hp).compatible ψ hψ φ hφ (γ t)
      ⟨(ha t) ▸ hs, hγ ⟨t, rfl⟩⟩
    refine ⟨g, g.isometry, ?_⟩
    filter_upwards [(γ.continuous.tendsto t).eventually hg,
      a.continuous.continuousAt.eventually hev] with s h1 h2
    rw [h1, ← ha s, h2]
    rfl
  rw [hlen]
  calc orbitEDist p x y = orbitEDist p (p (a 0)) (p (a 1)) := by
        rw [ha, ha, γ.source, γ.target]
    _ ≤ edist (a 0) (a 1) := orbitEDist_le _ _
    _ ≤ eVariationOn a univ := eVariationOn.edist_le a (mem_univ _) (mem_univ _)

variable {n : ℕ} {q : Space (n + 1) → M}

/-- The covering does not increase distances. -/
theorem pathEDist_ofCovering_le (hp : IsIsometricCovering q) (a b : Space (n + 1)) :
    (ofCovering hp).pathEDist (q a) (q b) ≤ edist a b := by
  obtain ⟨c, hc⟩ := HalfSpaceModel.exists_path_eVariationOn_eq (n := n) a b
  let c' : Path a b := c
  let γ : Path (q a) (q b) := c'.map hp.isCoveringMap.continuous
  have hlen : eVariationOn (fun t => show (ofCovering hp).Metrized from γ t) univ =
      eVariationOn c' univ := by
    refine eVariationOn_metrized_eq_of_chart _ γ (fun t => c' t) fun t => ?_
    obtain ⟨φ, hφ, hs, hev⟩ := exists_chart_ofCovering hp (c' t)
    exact ⟨φ, hφ, hs, c'.continuous.continuousAt.eventually hev⟩
  have h := eVariationOn.edist_le (fun t => show (ofCovering hp).Metrized from γ t)
    (mem_univ (0 : I)) (mem_univ (1 : I))
  rw [hlen] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq hc)
  change _ = (ofCovering hp).pathEDist (γ 0) (γ 1)
  rw [γ.source, γ.target]

/-- The structure on the base of an isometric covering is complete: a Cauchy sequence lifts to a
Cauchy sequence of hyperbolic space. -/
theorem completeSpace_ofCovering (hp : IsIsometricCovering q) :
    CompleteSpace (ofCovering hp).Metrized := by
  have hB : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k => ENNReal.pow_pos (by simp) k
  refine EMetric.complete_of_convergent_controlled_sequences _ hB fun u hu => ?_
  let w : ℕ → M := u
  have hlift : ∀ (k : ℕ) (a : Space (n + 1)), q a = w k →
      ∃ b, q b = w (k + 1) ∧ edist a b < 2⁻¹ ^ k := by
    intro k a ha
    have h : orbitEDist q (w k) (w (k + 1)) < 2⁻¹ ^ k :=
      (orbitEDist_le_pathEDist hp _ _).trans_lt (hu k k (k + 1) le_rfl k.le_succ)
    simp only [orbitEDist, iInf_lt_iff] at h
    obtain ⟨a', ha', b', hb', h⟩ := h
    obtain ⟨g, hg, hpg⟩ := hp.exists_deck a' a (ha'.trans ha.symm)
    exact ⟨g b', (hpg b').trans hb', by rwa [← hg, g.edist_eq]⟩
  choose! next hnext using hlift
  obtain ⟨a₀, ha₀⟩ := hp.surjective (w 0)
  let v : ℕ → Space (n + 1) := fun k => Nat.rec a₀ next k
  have hv : ∀ k, q (v k) = w k := fun k => by
    induction k with
    | zero => exact ha₀
    | succ k ih => exact (hnext k (v k) ih).1
  have hc : CauchySeq v := cauchySeq_of_edist_le_geometric 2⁻¹ 1 (by simp) ENNReal.one_ne_top
    fun k => by rw [one_mul]; exact (hnext k (v k) (hv k)).2.le
  have : CompleteSpace (Space (n + 1)) := inferInstanceAs (CompleteSpace (HalfSpaceModel n))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨show (ofCovering hp).Metrized from q a, tendsto_iff_edist_tendsto_0.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.1 ha) (fun _ => zero_le) fun k => ?_
  change (ofCovering hp).pathEDist (w k) (q a) ≤ edist (v k) a
  rw [← hv k]
  exact pathEDist_ofCovering_le hp _ _

/-- A homeomorphism that commutes with two isometric coverings is an isometry of their
structures. -/
theorem isIsometry_ofCovering {N : Type*} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] {p' : Space d → N} (hp : IsIsometricCovering p)
    (hp' : IsIsometricCovering p') {h : M ≃ₜ N} (hh : ∀ a, h (p a) = p' a) :
    (ofCovering hp).IsIsometry (ofCovering hp') h := by
  intro φ hφ ψ hψ x hx hx'
  obtain ⟨a, rfl⟩ := hp.surjective x
  obtain ⟨φ₀, hφ₀, ha, hev⟩ := exists_chart_ofCovering hp a
  obtain ⟨ψ₀, hψ₀, ha', hev'⟩ := exists_chart_ofCovering hp' a
  rw [← hh a] at ha'
  obtain ⟨g, hg⟩ := (ofCovering hp).compatible φ₀ hφ₀ φ hφ (p a) ⟨ha, hx⟩
  obtain ⟨g', hg'⟩ := (ofCovering hp').compatible ψ₀ hψ₀ ψ hψ (h (p a)) ⟨ha', hx'⟩
  refine ⟨g.symm.trans g', ?_⟩
  obtain ⟨e, hae, hpe⟩ := hp.isCoveringMap.isLocalHomeomorph a
  have hmap : Filter.map p (𝓝 a) = 𝓝 (p a) :=
    hp.isCoveringMap.isLocalHomeomorph.map_nhds_eq a
  rw [← hmap, eventually_map]
  filter_upwards [hev, hev', hp.isCoveringMap.continuous.continuousAt.eventually hg,
    hp.isCoveringMap.continuous.continuousAt.eventually
      (h.continuous.continuousAt.eventually hg')] with b h1 h2 h3 h4
  rw [h4, hh, h2, h3, h1]
  change g' b = g' (g.symm (g b))
  rw [g.symm_apply_apply]

/-- An isometry of the structures of two isometric coverings lifts to an isometry of hyperbolic
space. -/
theorem exists_lift_of_isIsometry_ofCovering {N : Type*} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] {p' : Space (n + 1) → N} (hp : IsIsometricCovering q)
    (hp' : IsIsometricCovering p') {h : M ≃ₜ N}
    (hh : (ofCovering hp).IsIsometry (ofCovering hp') h) :
    ∃ g : Space (n + 1) ≃ᵢ Space (n + 1), ∀ a, h (q a) = p' (g a) := by
  have : SimplyConnectedSpace (Space (n + 1)) :=
    inferInstanceAs (SimplyConnectedSpace (HalfSpaceModel n))
  have : LocallyPathConnectedSpace (Space (n + 1)) :=
    inferInstanceAs (LocallyPathConnectedSpace (HalfSpaceModel n))
  obtain ⟨a₀⟩ : Nonempty (Space (n + 1)) := inferInstance
  obtain ⟨e₀, he₀⟩ := hp'.surjective (h (q a₀))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hp'.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun a => h (q a), h.continuous.comp hp.isCoveringMap.continuous⟩ a₀ e₀ he₀
  have hF : ∀ a, p' (F a) = h (q a) := congrFun hF
  obtain ⟨g, hg⟩ := Space.exists_isometry_of_forall_eventually_eq (F := F) fun a => by
    obtain ⟨φ, hφ, ha, hev⟩ := exists_chart_ofCovering hp a
    obtain ⟨ψ, hψ, hb, hev'⟩ := exists_chart_ofCovering hp' (F a)
    rw [hF] at hb
    obtain ⟨k, hk⟩ := hh φ hφ ψ hψ (q a) ha hb
    refine ⟨k, ?_⟩
    filter_upwards [hev, F.continuous.continuousAt.eventually hev',
      hp.isCoveringMap.continuous.continuousAt.eventually hk] with b h1 h2 h3
    rw [← h2, hF, h3, h1]
  exact ⟨g, fun a => by rw [← hg, hF]⟩

end ManifoldStructure

namespace ManifoldStructure

variable {n : ℕ} {N : Type*} [TopologicalSpace N] {s : ManifoldStructure (n + 1) M}
  {t : ManifoldStructure (n + 1) N} {h : M ≃ₜ N}

/-- An isometry pulls the charts of the target back to charts of the source. -/
theorem IsIsometry.transOpenPartialHomeomorph_mem_atlas (hh : s.IsIsometry t h) :
    ∀ ψ ∈ t.atlas, h.transOpenPartialHomeomorph ψ ∈ s.atlas :=
  fun ψ hψ => s.maximal _ fun φ hφ x hx => hh φ hφ ψ hψ x hx.2 hx.1

/-- An isometry keeps completeness. -/
theorem IsIsometry.completeSpace_iff (hh : s.IsIsometry t h) :
    CompleteSpace s.Metrized ↔ CompleteSpace t.Metrized := by
  let e : s.Metrized ≃ᵢ t.Metrized :=
    ⟨h.toEquiv, fun x y => pathEDist_map hh.transOpenPartialHomeomorph_mem_atlas x y⟩
  exact e.completeSpace_iff

end ManifoldStructure

end Hyperbolic

end
