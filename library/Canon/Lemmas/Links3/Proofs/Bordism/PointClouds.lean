import Canon.CobordismGeneral.DimensionZero.Proofs.Stages
import Canon.Lemmas.ConfigurationSpace.Covering
import Canon.Lemmas.ConfigurationSpace.GeometricBraidLoops
import Canon.Published3.ConfigurationSpace.StrandLoop

/-!
# Framed bordisms of dimension zero and configurations of points

The continuous model of the framed bordisms of dimension zero receives a weak equivalence from the
smooth one.  A set of `r` continuous maps of a simplex into `ℝ^∞` with disjoint graphs is a
continuous family of unordered configurations of `r` points over the simplex, because the simplex
is simply connected and the ordered configurations cover the unordered ones.

## Main definitions

* `Published3.Links.PointClouds.toBordDiagram`: restriction of smooth families.
* `Published3.Links.PointClouds.configurationsEquiv`: sets of maps as families of configurations.

## Main results

* `Published3.Links.PointClouds.isWeakEquivalence_toBordDiagram_app`
* `Published3.Links.PointClouds.mem_configurationPoints_configurationsEquiv`
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord CobordismLow
  CobordismGeneral.DimensionZero

noncomputable section

namespace Published3.Links.PointClouds

/-- Restriction of smooth families of framed bordisms of dimension zero to continuous ones. -/
def toBordDiagram : Functor.uncurry.obj (PBordFrGamma 0 0) ⟶ bordDiagram :=
  toContinuousBord 0

/-- **The continuous framed bordisms of dimension zero are weakly equivalent to the smooth ones**,
at every index. -/
theorem isWeakEquivalence_toBordDiagram_app (d : SegalGamma × (Fin 0 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toBordDiagram.app d) :=
  isWeakEquivalence_toContinuousBord_app 0 d

variable {q : SimplexCategoryᵒᵖ} {r : ℕ}

/-- The continuous family of configurations of the values of `r` maps with disjoint graphs. -/
def toConfigurations (T : Cloud q r) :
    C(Canon.TopologicalSimplex q.unop.len, UnorderedConfigurationSpace (Fin r) (ℕ → ℝ)) where
  toFun t := UnorderedConfigurationSpace.mk ⟨fun i => (T.enum i).toFun t, fun _ _ h =>
    T.enum_injective (T.2.2 _ (Subtype.prop _) _ (Subtype.prop _) t h)⟩
  continuous_toFun := UnorderedConfigurationSpace.continuous_mk.comp
    (UnorderedConfigurationSpace.continuous_tuple fun i => (T.enum i).toFun.continuous)

/-- The points of the family are the values of the maps. -/
theorem mem_configurationPoints_toConfigurations (T : Cloud q r)
    (t : Canon.TopologicalSimplex q.unop.len) (e : ℕ → ℝ) :
    e ∈ configurationPoints (toConfigurations T t) ↔ ∃ s ∈ T.1, s.toFun t = e :=
  ⟨fun ⟨i, hi⟩ => ⟨T.enum i, Subtype.prop _, hi⟩, fun ⟨_, hs, h⟩ =>
    (T.exists_enum.2 hs).imp fun _ hi => (congrArg (fun s : Sect _ => s.toFun t) hi).trans h⟩

/-- A map with values in the points of the family is one of the maps. -/
theorem mem_of_forall_mem (T : Cloud q r) {s : Sect q.unop.len}
    (hs : ∀ t, s.toFun t ∈ configurationPoints (toConfigurations T t)) : s ∈ T.1 := by
  have hM := (family (d := tupleIndex r) T.element).family.isBordismFamily_total
  have hlies : ∀ {u : Sect q.unop.len},
      (∀ t, u.toFun t ∈ configurationPoints (toConfigurations T t)) →
        u.LiesIn (family (d := tupleIndex r) T.element).family.total := fun hu t => by
    obtain ⟨i, hi⟩ := hu t
    exact mem_iUnion.2 ⟨i, Sect.mem_graph.2 hi⟩
  obtain ⟨s', hs', h⟩ := (mem_configurationPoints_toConfigurations T _ _).1
    (hs (stdSimplex.vertex 0))
  exact liesIn_eq hM (hlies fun t => (mem_configurationPoints_toConfigurations T t _).2
    ⟨s', hs', rfl⟩) (hlies hs) h ▸ hs'

/-- Different sets of maps give different families. -/
theorem toConfigurations_injective :
    Function.Injective (toConfigurations : Cloud q r → _) := fun T T' h =>
  Subtype.ext (Finset.ext fun s =>
    ⟨fun hs => mem_of_forall_mem T' fun t =>
        h ▸ (mem_configurationPoints_toConfigurations T t _).2 ⟨s, hs, rfl⟩,
      fun hs => mem_of_forall_mem T fun t =>
        h ▸ (mem_configurationPoints_toConfigurations T' t _).2 ⟨s, hs, rfl⟩⟩)

/-- **The families of configurations with points in finitely many coordinates** are those of sets
of maps. -/
theorem exists_toConfigurations_eq
    (f : C(Canon.TopologicalSimplex q.unop.len, UnorderedConfigurationSpace (Fin r) (ℕ → ℝ)))
    (hf : ∃ N, ∀ t, ∀ e ∈ configurationPoints (f t), ∀ j, N ≤ j → e j = 0) :
    ∃ T : Cloud q r, toConfigurations T = f := by
  classical
  let t₀ : Canon.TopologicalSimplex q.unop.len := stdSimplex.vertex 0
  have : ContractibleSpace (Canon.TopologicalSimplex q.unop.len) :=
    (convex_stdSimplex ℝ (Fin (q.unop.len + 1))).contractibleSpace ⟨_, t₀.2⟩
  have : LocallyPathConnectedSpace (Canon.TopologicalSimplex q.unop.len) :=
    (convex_stdSimplex ℝ (Fin (q.unop.len + 1))).locallyPathConnectedSpace
  obtain ⟨w, hw⟩ := UnorderedConfigurationSpace.mk_surjective (f t₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    UnorderedConfigurationSpace.isCoveringMap_mk.existsUnique_continuousMap_lifts f t₀ w hw
  have hF' : ∀ t, UnorderedConfigurationSpace.mk (F t) = f t := congrFun hF
  let s : Fin r → Sect q.unop.len := fun i =>
    { toFun := ⟨fun t => (F t).1 i,
        (UnorderedConfigurationSpace.continuous_entry i).comp F.continuous⟩
      exists_bound := hf.imp fun N h t => h t _ (hF' t ▸ ⟨i, rfl⟩) }
  have hs : ∀ {i j : Fin r} (t), (s i).toFun t = (s j).toFun t → i = j := fun t h => (F t).2 h
  refine ⟨⟨Finset.univ.map ⟨s, fun i j h => hs t₀ (by rw [h])⟩, by simp, ?_⟩, ?_⟩
  · simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ t h
    rw [hs t h]
  · refine ContinuousMap.ext fun t => UnorderedConfigurationSpace.points_injective (Set.ext fun e =>
      (mem_configurationPoints_toConfigurations _ t e).trans ?_)
    rw [← hF' t]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and]
    exact Iff.rfl

/-- **Sets of `r` maps with disjoint graphs are families of unordered configurations** of `r`
points of `ℝ^∞` over the simplex, in finitely many coordinates. -/
def configurationsEquiv (q : SimplexCategoryᵒᵖ) (r : ℕ) : Cloud q r ≃
    {f : C(Canon.TopologicalSimplex q.unop.len, UnorderedConfigurationSpace (Fin r) (ℕ → ℝ)) //
      ∃ N, ∀ t, ∀ e ∈ configurationPoints (f t), ∀ j, N ≤ j → e j = 0} :=
  .ofBijective (fun T => ⟨toConfigurations T, by
      choose N hN using fun i => (T.enum i).exists_bound
      exact ⟨Finset.univ.sup N, fun t _ ⟨i, hi⟩ j hj =>
        hi ▸ hN i t j ((Finset.le_sup (Finset.mem_univ i)).trans hj)⟩⟩)
    ⟨fun _ _ h => toConfigurations_injective (congrArg Subtype.val h), fun f =>
      (exists_toConfigurations_eq f.1 f.2).imp fun _ h => Subtype.ext h⟩

/-- The points of the family of a set of maps are the values of the maps. -/
theorem mem_configurationPoints_configurationsEquiv (T : Cloud q r)
    (t : Canon.TopologicalSimplex q.unop.len) (e : ℕ → ℝ) :
    e ∈ configurationPoints ((configurationsEquiv q r T).1 t) ↔ ∃ s ∈ T.1, s.toFun t = e :=
  mem_configurationPoints_toConfigurations T t e

end Published3.Links.PointClouds
