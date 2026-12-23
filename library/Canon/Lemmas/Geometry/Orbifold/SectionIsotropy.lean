import Canon.Lemmas.Geometry.Manifold.Slice.OrbifoldChart

/-!
# The isotropy groups of the charts of an orbit space

In the chart of a section of the orbits of `K`, the isotropy group of a parameter is the stabilizer
in `K` of the point of the section. So the isotropy groups of a point of the orbit space are
isomorphic in any two such charts.

## Main statements

* `AdditionalLemmas.Orbifold.nonempty_stabilizer_chart_mulEquiv`: the isotropy group of a parameter.
* `AdditionalLemmas.Orbifold.nonempty_stabilizer_chart_mulEquiv_chart`: two charts.
-/

open scoped Manifold

namespace AdditionalLemmas.Orbifold

open Manifold Manifold.OrbifoldSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] {n : ℕ} {K : Subgroup G} {S : Set M} {Q : Type*} [TopologicalSpace Q]
  {q : S → Q} (hq : IsOrbitMap J K S q)

/-- The isotropy group of a parameter of a section, in the chart of the section, is isomorphic to
the stabilizer in `K` of the point of the section. -/
theorem nonempty_stabilizer_chart_mulEquiv
    (c : OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) K S) (v : (c.chart hq).cover) :
    Nonempty (MulAction.stabilizer (c.chart hq).Γ v ≃* MulAction.stabilizer K (c.param v.1)) := by
  let f : MulAction.stabilizer (c.chart hq).Γ v →* MulAction.stabilizer K (c.param v.1) :=
    { toFun := fun γ => ⟨⟨c.groupEquiv γ.1, c.group_le (c.groupEquiv γ.1).2⟩,
        (c.rep_mem _ v.1 v.2).2.trans (congrArg c.param (congrArg Subtype.val γ.2))⟩
      map_one' := Subtype.ext (Subtype.ext
        (congrArg (fun g : c.group => (g : G)) (map_one c.groupEquiv)))
      map_mul' := fun γ γ' => Subtype.ext (Subtype.ext
        (congrArg (fun g : c.group => (g : G)) (map_mul c.groupEquiv γ.1 γ'.1))) }
  refine ⟨MulEquiv.ofBijective f ⟨fun γ γ' h => Subtype.ext (c.groupEquiv.injective
    (Subtype.ext (congrArg (fun k => (k.1.1 : G)) h))), fun k => ?_⟩⟩
  obtain ⟨g, hg, hgv⟩ := c.eq_of_smul v.1 v.2 v.1 v.2 k.1.1 k.1.2 k.2
  refine ⟨⟨c.groupEquiv.symm g, Subtype.ext ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
  · show c.rep (c.groupEquiv (c.groupEquiv.symm g)) v.1 = v.1
    rwa [MulEquiv.apply_symm_apply]
  · show ((c.groupEquiv (c.groupEquiv.symm g) : c.group) : G) = k.1.1
    rw [MulEquiv.apply_symm_apply, hg]

/-- Parameters of two sections over one point of the orbit space have isomorphic isotropy groups in
the charts of the sections. -/
theorem nonempty_stabilizer_chart_mulEquiv_chart
    (c d : OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) K S) (v : (c.chart hq).cover)
    (w : (d.chart hq).cover) (h : (c.chart hq).proj v = (d.chart hq).proj w) :
    Nonempty (MulAction.stabilizer (c.chart hq).Γ v ≃* MulAction.stabilizer (d.chart hq).Γ w) := by
  obtain ⟨k, hk, hkv⟩ := (hq.apply_eq_iff _ _).1 h
  obtain ⟨a⟩ := nonempty_stabilizer_chart_mulEquiv hq c v
  obtain ⟨b⟩ := nonempty_stabilizer_chart_mulEquiv hq d w
  exact ⟨a.trans ((MulAction.stabilizerEquivStabilizer (G := K) (g := ⟨k, hk⟩)
    (a := c.param v.1) (b := d.param w.1) hkv.symm).trans b.symm)⟩

end AdditionalLemmas.Orbifold
