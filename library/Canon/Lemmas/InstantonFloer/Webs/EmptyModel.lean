/-
The bifold with no points and the instanton data on it.
-/
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# The bifold with no points

A space with no points is a bifold with no chart.  It carries one marked connection, which is
critical, non-degenerate and fixed by the flow, so that its complex has one generator and
vanishing differential.  It serves the tests of cobordism maps.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff Quaternion
open Set

namespace EmptyModel

/-- The space with no points, an open subset of space. -/
abbrev NoPoints : Type := ↥(⊥ : TopologicalSpace.Opens (Coord 3))

/-- The space with no points has none. -/
theorem no_point (p : NoPoints) : False := p.2.elim

/-- The bifold with no chart over a space with no points. -/
def emptyAtlas (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] (h : M → False) : BifoldAtlas n I M ∅ where
  Index := Empty
  axes := nofun
  card_axes := nofun
  domain := nofun
  isOpen_domain := nofun
  stable_domain := nofun
  chart := nofun
  continuousOn_chart := nofun
  isOpen_image := nofun
  chart_eq_iff := nofun
  chart_mem_iff := nofun
  exists_chart p := (h p).elim
  contMDiffAt_chart := nofun
  bijective_mfderiv := nofun
  exists_lift := nofun

/-- The model of the space with no points. -/
abbrev baseModel : ModelWithCorners ℝ (Coord 3) (Coord 3) := 𝓘(ℝ, Coord 3)

/-- Its atlas. -/
abbrev baseAtlas : BifoldAtlas 3 baseModel NoPoints ∅ := emptyAtlas 3 baseModel NoPoints no_point

/-- The line times it. -/
abbrev lineAtlas : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod baseModel) (ℝ × NoPoints) ∅ :=
  emptyAtlas 4 (𝓘(ℝ, ℝ).prod baseModel) (ℝ × NoPoints) fun p => no_point p.2

/-- Its metric. -/
def baseMetric : BifoldMetric baseAtlas := ⟨nofun, nofun, nofun, nofun⟩

/-- The metric of the line times it. -/
def lineMetric : BifoldMetric lineAtlas := ⟨nofun, nofun, nofun, nofun⟩

/-- Pairs of forms on a bifold with no chart agree. -/
theorem pair_eq (u v : FramePair baseAtlas) : u = v :=
  Prod.ext (funext nofun) (funext nofun)

/-- The data of the bifold with no points. -/
def baseData : FloerData baseModel (∅ : Set NoPoints) univ ∅ where
  atlas := baseAtlas
  isOriented := nofun
  convex_domain := nofun
  metric := baseMetric
  perturbation := []
  isGood _ f _ _ _ _ _ :=
    ⟨fun _ _ _ _ => Prod.ext (funext fun i => (f i).elim) (funext fun i => (f i).elim),
      fun _ _ _ _ _ _ _ v hv => ⟨v, hv, fun _ i => (f i).elim⟩⟩

/-- The marked connection on a bifold with no chart. -/
def marked (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] (h : M → False) :
    MarkedConnection (emptyAtlas n I M h) (univ : Set M) ∅ where
  bundle :=
    { transition := nofun, isRotation := nofun, transition_self := nofun, transition_comp := nofun
      exists_extension := nofun, nontrivial_action := nofun }
  form := nofun
  isConnection := ⟨nofun, nofun, nofun, nofun⟩
  spin :=
    { pieces := ∅, isOpen_piece := fun _ p => p.elim, exists_piece := fun m _ => (h m).elim
      lift := fun _ _ _ _ => 1, liftsRotation := fun _ p => p.elim
      lift_comp := fun _ p => p.elim, continuousOn_lift := fun _ p => p.elim }
  isMarking := ⟨rfl, fun m _ => (h m).elim⟩

/-- All marked connections on a bifold with no chart are isomorphic. -/
theorem exists_isIso {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {h : M → False}
    (c c' : MarkedConnection (emptyAtlas n I M h) (univ : Set M) ∅) : ∃ τ, c.IsIso c' τ :=
  ⟨nofun, ⟨nofun, nofun, nofun⟩, nofun,
    ⟨fun _ _ _ _ => 1, fun p _ => p.1.elim, fun p _ => p.1.elim, fun p _ => p.1.elim⟩⟩

/-- The marked connection is a critical point. -/
def critical : baseData.CriticalPoint :=
  ⟨marked 3 baseModel NoPoints no_point,
    ⟨(marked 3 baseModel NoPoints no_point).isConnection, nofun⟩⟩

/-- There is one class of critical points. -/
theorem class_eq (x : baseData.CriticalClass) : x = Quot.mk _ critical :=
  Quot.inductionOn x fun c => Quot.sound (exists_isIso (h := no_point) c.1 critical.1)

/-- The differential vanishes: there is no trajectory of index one. -/
theorem differential_eq_zero : baseData.differential = 0 := by
  have hT : ∀ x y, IsEmpty (baseData.UnparametrisedTrajectory x y) := fun x y =>
    ⟨fun q => Quot.inductionOn q fun T => by
      obtain ⟨-, -, -, -, ⟨k, m, v, z, hd, hv, -, -, hz, hu⟩, -, -⟩ := T.2
      have hk : k = 0 := by
        by_contra h
        exact hv.ne_zero (⟨0, Nat.pos_of_ne_zero h⟩ : Fin k) (funext fun t => pair_eq _ _)
      subst hk
      omega⟩
  refine Finsupp.lhom_ext fun x c => ?_
  simp [FloerData.differential]

/-- The generator is a cycle that is no boundary. -/
theorem exists_cycle : ∃ z : baseData.cycles, z ∉ baseData.boundaries := by
  refine ⟨⟨Finsupp.single (Quot.mk _ critical) 1, by simp [FloerData.cycles, differential_eq_zero]⟩,
    fun h => ?_⟩
  obtain ⟨y, hy⟩ := h
  have h' : Finsupp.single (Quot.mk _ critical : baseData.CriticalClass) (1 : ZMod 2) = 0 :=
    hy.symm.trans (by rw [differential_eq_zero]; rfl)
  exact one_ne_zero (Finsupp.single_eq_zero.1 h')

end EmptyModel

end InstantonWeb

end
