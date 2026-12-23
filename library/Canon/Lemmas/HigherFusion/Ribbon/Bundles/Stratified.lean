import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Field
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Total
import Canon.Topology.Stratified.CZero

/-!
# The total space of a constructible bundle is a stratified space

The strata of the total space of a constructible bundle over the simplex are the walls and their
complement, over every stratum of the simplex.  The projection is a stratified map to the simplex
with its standard strata, and over every stratum it is a fibre bundle.

## Main definitions

* `HigherFusion.WalledBundle.toStratifiedSpace`: the total space with its strata.
* `HigherFusion.WalledBundle.projection`: the projection.
* `Topology.StratifiedHom.IsWeaklyConstructible`: weakly constructible bundles.

## Main results

* `HigherFusion.WalledBundle.isWeaklyConstructible_projection`: the projection is a weakly
  constructible bundle.
-/

open Set Filter Topology

noncomputable section

/-- A stratified map is a weakly constructible bundle if it is a fibre bundle over every stratum:
near every point `b`, the part over the stratum of `b` is the product with the fibre over `b`. -/
def Topology.StratifiedHom.IsWeaklyConstructible {X Y P Q : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PartialOrder P] [PartialOrder Q] {s : C(X, WithUpper P)}
    {t : C(Y, WithUpper Q)} (f : StratifiedHom s t) : Prop :=
  ∀ b, ∃ O ∈ 𝓝 b, ∃ e : {x // f.toContinuousMap x ∈ {y ∈ O | t y = t b}} ≃ₜ
    {y ∈ O | t y = t b} × {x // f.toContinuousMap x = b},
      ∀ x, (e x).1 = f.toContinuousMap x ∧ s (e x).2 = s x

namespace HigherFusion

open ParameterSpace (cube)

namespace WalledFamily

variable {Q : ParameterSpace} {W : WalledFamily Q} {B : Set Q.Point}

/-- The coordinates embed a family of manifolds. -/
theorem isEmbedding_toVec : IsEmbedding fun w : W.space => Q.toVec w.1 :=
  (Function.LeftInverse.isEmbedding Q.ofVec_toVec ParameterSpace.continuous_ofVec
    ParameterSpace.continuous_toVec).comp IsEmbedding.subtypeVal

/-- The walls are closed. -/
theorem IsManifold.isClosed_wall (hW : W.IsManifold B) (hB : IsClosed B) :
    IsClosed {w : W.space | w.1 ∈ W.wall} := by
  obtain ⟨O, Z, Z', -, -, hZ', hs, hw⟩ :=
    (W.withFrame 0).exists_isOpen hW.exists_isChartAt hW.subset hB
  refine Eq.mpr (congrArg IsClosed (Set.ext fun w => ⟨fun h => ?_, fun h => ?_⟩))
    (hZ'.preimage (isEmbedding_toVec (W := W)).continuous)
  · exact (hw.le ⟨_, h, rfl⟩).2
  · obtain ⟨z, hz, e⟩ := hw.ge ⟨(hs.le ⟨_, w.2, rfl⟩).1, h⟩
    exact (congrArg (· ∈ W.wall) (Function.LeftInverse.injective Q.ofVec_toVec e)).mp hz

variable [FiniteDimensional ℝ Q.Vec]

/-- Families of manifolds over a closed set of parameters are locally compact. -/
theorem IsManifold.locallyCompactSpace (hW : W.IsManifold B) (hB : IsClosed B) :
    LocallyCompactSpace W.space := by
  obtain ⟨O, Z, Z', hO, hZ, -, hs, -⟩ :=
    (W.withFrame 0).exists_isOpen hW.exists_isChartAt hW.subset hB
  have := FiniteDimensional.proper_real ((Fin W.dim → ℝ) × Q.Vec)
  refine (isEmbedding_toVec (W := W)).isInducing.locallyCompactSpace ⟨O, Z, hO, hZ, ?_⟩
  rw [← hs, image_eq_range]

/-- Families of manifolds are second countable. -/
theorem secondCountableTopology : SecondCountableTopology W.space := by
  have := FiniteDimensional.proper_real ((Fin W.dim → ℝ) × Q.Vec)
  exact (isEmbedding_toVec (W := W)).isInducing.secondCountableTopology

end WalledFamily

namespace WalledBundle

variable {P : ParameterSpace} {n : ℕ} {X : WalledBundle P n} {i j : Fin (n + 1)}

variable (X) in
/-- The walls in the total space. -/
def walls : Set X.TotalSpace := {z | z.2.1 ∈ (X.unzip z.1).wall}

/-- The walls of the unzips lie over the walls of the total space. -/
theorem toTotal_mem_walls {x : (X.unzip j).space} (hx : x.1 ∈ (X.unzip j).wall) :
    toTotal x ∈ X.walls := by
  obtain ⟨i, h, hg⟩ := exists_toUnzip x
  rw [toTotal_eq h hg]
  exact (X.isLinkMap i j h.1).mapsTo_wall x.1 hx h.2

variable (X) in
/-- The walls are closed in the total space. -/
theorem isClosed_walls : IsClosed X.walls := by
  have h : X.walls = ⋃ j, toTotal '' {x : (X.unzip j).space | x.1 ∈ (X.unzip j).wall} := by
    refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · exact mem_iUnion.2 ⟨z.1, ⟨z.2, z.2.2.1⟩, hz, toTotal_eq_totalPoint z.2.2.2⟩
    · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hz
      exact toTotal_mem_walls hx
  rw [h]
  exact isClosed_iUnion_of_finite fun j => (X.isProperMap_toTotal j).isClosedMap _
    ((X.isManifold j).isClosed_wall (isClosed_overCube P j))

/-- Near a point over the stratum `i` there are only points over the strata from `i` on. -/
theorem eventually_le (z : X.TotalSpace) : ∀ᶠ y in 𝓝 z, z.1 ≤ y.1 := by
  have hz : (base z).2 ∈ Region.stratum z.1 := (Region.cubeStratum z.1 ⟨z.2.1.2.2, z.2.2.2⟩).2
  have hc : Continuous fun y : X.TotalSpace => (base y).2.1 z.1 :=
    (continuous_apply _).comp' (continuous_subtype_val.comp' (continuous_snd.comp' continuous_base))
  filter_upwards [hc.continuousAt.eventually_const_lt hz.1] with y hy
  by_contra hlt
  exact hy.ne' ((Region.cubeStratum y.1 ⟨y.2.1.2.2, y.2.2.2⟩).2.2 z.1 (not_le.1 hlt))

/-- The total space is locally compact. -/
instance [FiniteDimensional ℝ P.Vec] : LocallyCompactSpace X.TotalSpace := by
  have := fun j => (X.isManifold j).locallyCompactSpace (isClosed_overCube P j)
  exact locallyCompactSpace_of_isProperMap X.isProperMap_toTotal exists_toTotal_eq

/-- The total space is a countable union of compact sets. -/
instance [FiniteDimensional ℝ P.Vec] : SigmaCompactSpace X.TotalSpace := by
  have := fun j => (X.isManifold j).locallyCompactSpace (isClosed_overCube P j)
  have := fun j => (X.unzip j).secondCountableTopology
  refine isSigmaCompact_univ_iff.1 ?_
  have h : (univ : Set X.TotalSpace) = ⋃ j, range (toTotal : (X.unzip j).space → X.TotalSpace) :=
    (eq_univ_of_forall fun z => mem_iUnion.2 (exists_toTotal_eq z)).symm
  rw [h]
  exact isSigmaCompact_iUnion _ fun j => isSigmaCompact_range (X.isProperMap_toTotal j).continuous

/-- Near a point there are only points of strata that are not lower. -/
theorem continuous_strata :
    Continuous fun z : X.TotalSpace => WithUpperSet.toUpperSet (z.1, z ∉ X.walls) := by
  refine WithUpperSet.continuous_toUpperSet_iff.2 fun z => ?_
  by_cases hz : z ∈ X.walls
  · exact (eventually_le z).mono fun y hy => ⟨hy, fun h => absurd hz h⟩
  · exact ((eventually_le z).and (X.isClosed_walls.isOpen_compl.mem_nhds hz)).mono
      fun y hy => ⟨hy.1, fun _ => hy.2⟩

variable (X) in
/-- **The total space is a stratified space.**  Its strata are, over every stratum of the simplex,
the walls and their complement. -/
def toStratifiedSpace [FiniteDimensional ℝ P.Vec] : StratifiedSpace where
  carrier := X.TotalSpace
  poset := Fin (n + 1) × Prop
  strat := ⟨_, WithUpperSet.continuous_toUpper continuous_strata⟩
  continuous_toUpperSet := continuous_strata

/-- A point of the simplex lies in the stratum of its last coordinate that is not zero. -/
theorem last_eq_iff {s : stdSimplex ℝ (Fin (n + 1))} :
    sSup {i | s.1 i ≠ 0} = j ↔ s ∈ Region.stratum j := by
  refine ⟨?_, fun h => IsGreatest.csSup_eq ⟨h.1.ne', fun k hk => not_lt.1 fun h' => hk (h.2 k h')⟩⟩
  rintro rfl
  have hs : {i | s.1 i ≠ 0}.Nonempty := by
    by_contra! h
    have h0 := s.2.2
    rw [Finset.sum_eq_zero fun i _ => not_not.1 (Set.eq_empty_iff_forall_notMem.1 h i)] at h0
    exact zero_ne_one h0
  exact ⟨lt_of_le_of_ne (s.2.1 _) (hs.csSup_mem (toFinite _)).symm,
    fun k hk => not_not.1 fun h => hk.not_ge (le_sSup h)⟩

/-- Near a point of a stratum of the simplex there are only points of strata that are not lower. -/
theorem continuous_last (n : ℕ) : Continuous fun s : stdSimplex ℝ (Fin (n + 1)) =>
    WithUpperSet.toUpperSet (sSup {i | s.1 i ≠ 0}) := by
  refine WithUpperSet.continuous_toUpperSet_iff.2 fun s => ?_
  have hc : Continuous fun y : stdSimplex ℝ (Fin (n + 1)) => y.1 (sSup {i | s.1 i ≠ 0}) :=
    (continuous_apply _).comp' continuous_subtype_val
  filter_upwards [hc.continuousAt.eventually_ne (last_eq_iff.1 rfl).1.ne'] with y hy
  exact le_sSup hy

/-- The parameters times the simplex, with the standard strata of the simplex. -/
def stratifiedSimplex (P : ParameterSpace) (n : ℕ) : StratifiedSpace where
  carrier := P.Point × stdSimplex ℝ (Fin (n + 1))
  poset := Fin (n + 1)
  t2Space := have := P.t2Space; inferInstance
  paracompactSpace := by
    have := (Function.LeftInverse.isEmbedding P.retract_vec P.continuous_retract
      P.continuous_vec).metrizableSpace
    let := TopologicalSpace.metrizableSpaceMetric P.Point
    infer_instance
  strat := ⟨fun s => WithUpper.toUpper (sSup {i | s.2.1 i ≠ 0}),
    WithUpperSet.continuous_toUpper ((continuous_last n).comp' continuous_snd)⟩
  continuous_toUpperSet := (continuous_last n).comp' continuous_snd

/-- The last coordinate of the image of a point of the total space. -/
theorem last_base (z : X.TotalSpace) : sSup {i | (base z).2.1 i ≠ 0} = z.1 :=
  last_eq_iff.2 (Region.cubeStratum z.1 ⟨z.2.1.2.2, z.2.2.2⟩).2

variable [FiniteDimensional ℝ P.Vec]

variable (X) in
/-- **The projection of the total space is a stratified map to the simplex.** -/
def projection : StratifiedHom X.toStratifiedSpace.strat (stratifiedSimplex P n).strat where
  toContinuousMap := ⟨base, continuous_base⟩
  base := ⟨fun p => WithUpper.toUpper (WithUpper.ofUpper p).1, by
    refine IsUpper.continuous_iff_Iic.2 fun i => ?_
    exact Eq.mpr (congrArg IsClosed (Set.ext fun p => (and_iff_left fun _ => trivial).symm))
      (isClosed_Iic (a := (WithUpper.toUpper (WithUpper.ofUpper i, True) :
        WithUpper X.toStratifiedSpace.poset)))⟩
  comm z := congrArg WithUpper.toUpper (last_base z)

/-- **The projection of the total space is a weakly constructible bundle.** -/
theorem isWeaklyConstructible_projection : X.projection.IsWeaklyConstructible := by
  intro s
  obtain ⟨j, hj⟩ : ∃ j, s.2 ∈ Region.stratum j := ⟨_, last_eq_iff.1 rfl⟩
  let S : Set (P.Point × stdSimplex ℝ (Fin (n + 1))) := {b | b.2 ∈ Region.stratum j}
  have hS {b : P.Point × stdSimplex ℝ (Fin (n + 1))} :
      (stratifiedSimplex P n).strat b = (stratifiedSimplex P n).strat s ↔ b ∈ S := by
    refine Iff.trans ?_ last_eq_iff
    rw [← last_eq_iff.2 hj]
    exact WithUpper.toUpper.injective.eq_iff
  let E : {w // w ∈ (X.unzip j).space ∧ w.2 ∈ overStratum P j} ≃ₜ {z // base z ∈ S} :=
    isEmbedding_ofStratum.toHomeomorph.trans (Homeomorph.setCongr range_ofStratum)
  let c (b : S) : (P.prod (cube j)).Point := (b.1.1, (Region.cubeStratum j).symm ⟨b.1.2, b.2⟩)
  have hc : Continuous c := by
    refine Continuous.prodMk (by fun_prop) (continuous_subtype_val.comp' ?_)
    exact (Region.cubeStratum j).symm.continuous.comp' (by fun_prop)
  have hcS (b : S) : c b ∈ overStratum P j := ((Region.cubeStratum j).symm ⟨b.1.2, b.2⟩).2
  have hcE (w) (b : S) : base (E w).1 = b.1 ↔ w.1.2 = c b := by
    have h : (⟨w.1.2.2, w.2.2⟩ : {u : Fin j → ℝ // ∀ i, u i ∈ Ioc 0 1}) =
        (Region.cubeStratum j).symm ⟨b.1.2, b.2⟩ ↔ _ := Homeomorph.eq_symm_apply _
    rw [Subtype.ext_iff, Subtype.ext_iff] at h
    exact ⟨fun e => Prod.ext (congrArg Prod.fst e :) (h.2 (congrArg Prod.snd e)),
      fun e => Prod.ext (congrArg Prod.fst e :) (h.1 (congrArg Prod.snd e))⟩
  let s' : S := ⟨s, hj⟩
  obtain ⟨O, hO, τ, σ, hτ, hσ, hW, hB⟩ := X.isFibreBundle j (c s') (hcS s')
  obtain ⟨O', hO', hOO⟩ := (mem_nhds_subtype _ _ _).1 (hc.continuousAt.preimage_mem_nhds hO)
  let T : Set (P.Point × stdSimplex ℝ (Fin (n + 1))) :=
    {b ∈ O' | (stratifiedSimplex P n).strat b = (stratifiedSimplex P n).strat s}
  let r (b : T) : S := ⟨b, hS.1 b.2.2⟩
  let w (z : {z : X.TotalSpace // base z ∈ T}) := E.symm ⟨z, hS.1 z.2.2⟩
  let y (z : {z : X.TotalSpace // base z = s}) := E.symm ⟨z, (congrArg (· ∈ S) z.2).mpr hj⟩
  have hEw (z) : (E (w z)).1 = z.1 := congrArg Subtype.val (E.apply_symm_apply _)
  have hEy (z) : (E (y z)).1 = z.1 := congrArg Subtype.val (E.apply_symm_apply _)
  have hw (z) : (w z).1.2 = c (r ⟨base z.1, z.2⟩) := (hcE _ _).1 (congrArg base (hEw z))
  have hy (z) : (y z).1.2 = c s' := (hcE _ _).1 ((congrArg base (hEy z)).trans z.2)
  have hy' (z) : ((y z).1.1, c s') ∈ (X.unzip j).space := (hy z) ▸ (y z).2.1
  have hwO (z) : (w z).1.2 ∈ O := (congrArg (· ∈ O) (hw z)).mpr (hOO z.2.1)
  have h1 (z) := hW (w z).1 (w z).2.1 ⟨hwO z, (w z).2.2⟩
  have h2 (b : T) (z) := hB ((y z).1.1, c (r b)) (hy' z) ⟨hOO b.2.1, hcS _⟩
  let f (z : {z : X.TotalSpace // base z ∈ T}) : {z : X.TotalSpace // base z = s} :=
    ⟨(E ⟨(τ (w z).1, c s'), (h1 z).1, hcS s'⟩).1, (hcE _ s').2 rfl⟩
  let g (p : T × {z : X.TotalSpace // base z = s}) : {z : X.TotalSpace // base z ∈ T} :=
    ⟨(E ⟨(σ ((y p.2).1.1, c (r p.1)), c (r p.1)), (h2 p.1 p.2).1, hcS _⟩).1,
      (congrArg (· ∈ T) ((hcE _ (r p.1)).2 rfl)).mpr p.1.2⟩
  refine ⟨O', hO', ⟨⟨fun z => (⟨base z.1, z.2⟩, f z), g, fun z => ?_, fun p => ?_⟩, ?_, ?_⟩,
    fun z => ⟨rfl, ?_⟩⟩
  · have h : (y (f z)).1.1 = τ (w z).1 := congrArg (fun v => v.1.1) (E.symm_apply_apply _)
    refine Subtype.ext (Eq.trans (congrArg (fun v => (E v).1) (Subtype.ext ?_)) (hEw z))
    refine Prod.ext ?_ (hw z).symm
    simp only [h]
    exact (congrArg (fun q => σ (τ (w z).1, q)) (hw z)).symm.trans (h1 z).2.1
  · have h : (w (g p)).1 = (σ ((y p.2).1.1, c (r p.1)), c (r p.1)) :=
      congrArg Subtype.val (E.symm_apply_apply _)
    refine Prod.ext (Subtype.ext ((hcE _ (r p.1)).2 rfl)) (Subtype.ext ?_)
    refine Eq.trans (congrArg (fun v => (E v).1) (Subtype.ext ?_)) (hEy p.2)
    refine Prod.ext ?_ (hy p.2).symm
    simp only [h]
    exact (h2 p.1 p.2).2
  · refine Continuous.prodMk ((continuous_base.comp' continuous_subtype_val).subtype_mk _) ?_
    refine Continuous.subtype_mk (continuous_subtype_val.comp' (E.continuous.comp' ?_)) _
    refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
    refine hτ.continuousOn.comp_continuous ?_ fun z => ⟨(w z).2.1, hwO z, (w z).2.2⟩
    exact continuous_subtype_val.comp' (E.symm.continuous.comp' (by fun_prop))
  · have hr : Continuous fun p : T × {z : X.TotalSpace // base z = s} => c (r p.1) :=
      hc.comp' ((continuous_subtype_val.comp' continuous_fst).subtype_mk _)
    refine Continuous.subtype_mk (continuous_subtype_val.comp' (E.continuous.comp' ?_)) _
    refine Continuous.subtype_mk (Continuous.prodMk ?_ hr) _
    refine hσ.continuousOn.comp_continuous (Continuous.prodMk ?_ hr)
      fun p => ⟨hy' p.2, hOO p.1.2.1, hcS _⟩
    exact continuous_fst.comp' (continuous_subtype_val.comp' (E.symm.continuous.comp'
      (by fun_prop)))
  · refine Eq.trans ?_ (congrArg X.toStratifiedSpace.strat (hEw z))
    exact congrArg (fun q => WithUpper.toUpper (j, ¬q)) (propext (h1 z).2.2)

end WalledBundle

end HigherFusion

end
