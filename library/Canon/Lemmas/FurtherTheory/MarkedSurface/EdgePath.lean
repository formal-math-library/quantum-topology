/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.PathEnds
import Canon.Lemmas.MarkedSurface.ArcCurve.EdgeClosure

/-!
# Paths along the edges of a triangulation

A path that runs once along an edge of an ideal triangulation lifts to a path between the two cusps
of a lifted edge with the same label, and every path between two such cusps is homotopic to one
that runs once along the edge.
-/

open Set Filter Topology FareySet
open scoped Manifold unitInterval

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] {M : Finset S} {C E : Type*} [TopologicalSpace E]
  {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}

/-- The reversed path has the reversed lift. -/
theorem exists_isLiftedArc_symm {a b : S} {γ : Path a b} {u : Ioo (0 : ℝ) 1 → E} {v w : C}
    (h : IsLiftedArc p cusp γ u v w) : ∃ u', IsLiftedArc p cusp γ.symm u' w v := by
  let r : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 := fun t => ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩
  have hr : ∀ x : ℝ, Tendsto r (comap Subtype.val (𝓝 x)) (comap Subtype.val (𝓝 (1 - x))) :=
    fun x => tendsto_comap_iff.2 ((continuous_sub_left (1 : ℝ)).tendsto x |>.comp tendsto_comap)
  refine ⟨u ∘ r, h.continuous.comp (by fun_prop), fun t => h.proj_eq (r t), ?_, ?_⟩
  · exact h.tendsto_one.comp (by simpa using hr 0)
  · exact h.tendsto_zero.comp (by simpa using hr 1)

variable [T2Space S] [CompactSpace S] {G ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [MulAction G E] [SimplyConnectedSpace E] {L : IdealTriangulation G p cusp ι} {n : ℕ}
  {T : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3}

/-- Along every edge runs a path with a lift between the cusps of a lifted edge. -/
theorem exists_path_edge (hπ : IdealTriangulation.IsCornerMap G L.label T.side π)
    (hL : HasFaceLifts p cusp L.label T π) (e : ι) :
    ∃ (a b : S) (γ : Path a b) (u : Ioo (0 : ℝ) 1 → E) (v w : C), a ∈ M ∧ b ∈ M ∧
      IsLiftedArc p cusp γ u v w ∧ L.label s(v, w) = some e ∧
      BijOn γ (Ioo 0 1) (Subtype.val '' T.edgeSet e) := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨v, x, y, hc, hvx⟩ := hπ.surj (f, k)
  obtain ⟨γ, hγ, -, h0, h1, hinj, hγu⟩ := T.exists_path_closure_edgeArc M.finite_toSet f k
  obtain ⟨u, hu, hup, hu0, hu1⟩ := L.exists_lift_edgeArc hL hc
  rw [hvx] at hup
  have hne : ∀ {t : I}, t ∈ Ioo (0 : I) 1 → t ≠ 0 ∧ t ≠ 1 := fun h => ⟨h.1.ne', h.2.ne⟩
  refine ⟨γ 0, γ 1, ⟨⟨γ, hγ⟩, rfl, rfl⟩, u, v, x, h0, h1, ⟨hu, fun t => ?_, hu0, hu1⟩,
    by rw [hπ.label_eq v x y hc, hvx], fun t ht => ?_, fun s hs t ht h => ?_, ?_⟩
  · rw [hup]
    exact (hγu _ (toUnitInterval_ne_zero t) (toUnitInterval_ne_one t)).symm
  · show γ t ∈ _
    rw [hγu t (hne ht).1 (hne ht).2, ← range_edgeArc]
    exact mem_image_of_mem _ (mem_range_self _)
  · rcases hinj s t h with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h, absurd h (hne hs).1, absurd h (hne hs).2]
  · rw [← range_edgeArc]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨toUnitInterval t, ⟨t.2.1, t.2.2⟩,
      hγu _ (toUnitInterval_ne_zero t) (toUnitInterval_ne_one t)⟩

/-- **A path along an edge** runs between the cusps of a lifted edge with the label of the edge. -/
theorem label_eq_of_bijOn (hπ : IdealTriangulation.IsCornerMap G L.label T.side π)
    (hL : HasFaceLifts p cusp L.label T π) {a b : S} (ha : a ∈ M) (hb : b ∈ M) {η : Path a b} {e : ι}
    (hη : BijOn η (Ioo 0 1) (Subtype.val '' T.edgeSet e)) {u : Ioo (0 : ℝ) 1 → E} {v w : C}
    (hu : IsLiftedArc p cusp η u v w) : L.label s(v, w) = some e := by
  obtain ⟨a', b', γ, u', v', w', ha', hb', hu', he, hγ⟩ := exists_path_edge hπ hL e
  have hcl : ∀ {a b : S} {δ : Path a b}, BijOn δ (Ioo 0 1) (Subtype.val '' T.edgeSet e) →
      range δ = closure (Subtype.val '' T.edgeSet e) := fun {a b δ} hδ => by
    have hd : closure (Ioo (0 : I) 1) = univ := by
      rw [closure_Ioo zero_ne_one, ← unitInterval.univ_eq_Icc]
    rw [← hδ.image_eq, ← image_univ, ← hd]
    exact (δ.continuous.continuousOn.image_closure).antisymm
      (closure_minimal (image_mono subset_closure)
        (hd ▸ isCompact_univ.image δ.continuous).isClosed)
  have hinj : ∀ {a b : S} {δ : Path a b}, InjOn δ (Ioo 0 1) →
      ∀ s t, δ (toUnitInterval s) = δ (toUnitInterval t) → s = t := fun hδ s t h =>
    Subtype.ext (congrArg (Subtype.val : I → ℝ) (hδ ⟨s.2.1, s.2.2⟩ ⟨t.2.1, t.2.2⟩ h))
  obtain ⟨g, hg⟩ := L.exists_smul_eq_of_range_eq M.finite_toSet η.continuous γ.continuous
    (by rwa [η.source]) (by rwa [η.target]) (by rwa [γ.source]) (by rwa [γ.target])
    (hinj hη.injOn) (hinj hγ.injOn) ((hcl hη).trans (hcl hγ).symm) hu hu'
  rw [← he, ← hg, ← Sym2.map_mk, L.label_smul]

/-- **A path between the cusps of a lifted edge** is homotopic to one along the edge below. -/
theorem exists_homotopic_bijOn [ChartedSpace (EuclideanHalfSpace 2) S]
    (hπ : IdealTriangulation.IsCornerMap G L.label T.side π)
    (hL : HasFaceLifts p cusp L.label T π) {a b : S} {γ : Path a b} {e : ι}
    {u : Ioo (0 : ℝ) 1 → E} {v w : C} (hu : IsLiftedArc p cusp γ u v w)
    (he : L.label s(v, w) = some e) :
    ∃ η : Path a b, γ.Homotopic η ∧ BijOn η (Ioo 0 1) (Subtype.val '' T.edgeSet e) := by
  have key : ∀ {a' b' : S} {δ : Path a' b'} {u' : Ioo (0 : ℝ) 1 → E},
      IsLiftedArc p cusp δ u' v w → BijOn δ (Ioo 0 1) (Subtype.val '' T.edgeSet e) →
        ∃ η : Path a b, γ.Homotopic η ∧ BijOn η (Ioo 0 1) (Subtype.val '' T.edgeSet e) := by
    intro a' b' δ u' hu' hδ
    obtain ⟨ha, hb⟩ := L.cuspPoint_eq_of_isLiftedArc M.finite_toSet γ.continuous hu
    obtain ⟨ha', hb'⟩ := L.cuspPoint_eq_of_isLiftedArc M.finite_toSet δ.continuous hu'
    rw [γ.source] at ha
    rw [γ.target] at hb
    rw [δ.source, ha] at ha'
    rw [δ.target, hb] at hb'
    subst ha' hb'
    exact ⟨δ, homotopic_of_isLiftedArc L hu hu', hδ⟩
  obtain ⟨a', b', δ, u', v', w', -, -, hu', he', hδ⟩ := exists_path_edge hπ hL e
  obtain ⟨g, hg⟩ := L.exists_smul_eq _ _ _ he' he
  rw [Sym2.map_mk, Sym2.eq_iff] at hg
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key (L.isLiftedArc_smul hu' g) hδ
  · obtain ⟨u'', hu''⟩ := exists_isLiftedArc_symm (L.isLiftedArc_smul hu' g)
    have hσ : MapsTo σ (Ioo 0 1) (Ioo 0 1) := fun t ht =>
      ⟨unitInterval.symm_one ▸ unitInterval.symm_lt_symm.2 ht.2,
        unitInterval.symm_zero ▸ unitInterval.symm_lt_symm.2 ht.1⟩
    exact key hu'' (hδ.comp ⟨hσ, unitInterval.symm_bijective.injective.injOn,
      fun t ht => ⟨σ t, hσ ht, unitInterval.symm_symm t⟩⟩)

end FurtherTheory
