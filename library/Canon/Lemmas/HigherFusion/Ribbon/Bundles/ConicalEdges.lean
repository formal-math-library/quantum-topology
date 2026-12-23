import Canon.Lemmas.HigherFusion.Ribbon.Bundles.EdgeFolds
import Canon.Lemmas.Topology.Conical.Folds.Embeddings
import Canon.Lemmas.Topology.Conical.Folds.Structures

/-!
# Constructible bundles over the edge are conically smooth

Let `X` be a constructible bundle over the 1-simplex, of manifolds with walls, without parameters.
Without the fibre over the end its total space is a conically smooth stratified space, with a
conically smooth projection to the half-line.  Over the open edge it is a product with the fibre
over the end.

## Main definitions

* `HigherFusion.WalledBundle.edgeHeight`: the height of the points over the edge.
* `HigherFusion.WalledBundle.belowEndSpace`: the stratified space without the fibre over the end.
* `HigherFusion.WalledBundle.toHalfLine`: its projection to the half-line.

## Main results

* `HigherFusion.WalledBundle.HasConstructibleLinks.exists_conicallySmoothStructure`.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace HigherFusion.WalledBundle

open ParameterSpace (cube simplex)
open Topology.Conical

variable {P : ParameterSpace} {X : WalledBundle P 1}

/-- The points over the start of the edge are those of the first stratum. -/
theorem base_eq_zero_iff (z : X.TotalSpace) : (base z).2.1 1 = 0 ↔ z.1 = 0 := by
  have h := last_eq_iff.1 (last_base z)
  refine ⟨fun h' => ?_, fun h' => h.2 1 (h' ▸ Fin.zero_lt_one)⟩
  by_contra h₀
  exact h.1.ne' (Fin.eq_one_of_ne_zero _ h₀ ▸ h')

section Strata

variable {U : Set ((P.prod (cube (1 : Fin 2))).Points (X.unzip 1).dim)}
  {f g : (P.prod (cube (1 : Fin 2))).Points (X.unzip 1).dim → Fin (X.unzip 1).dim → ℝ}

theorem ofStart_eq (x : (X.unzip 0).points (start P)) : (ofStart x).1 =
    totalPoint (⟨(x.1, start P), x.2⟩ : (X.unzip 0).space) fun k => Fin.elim0 k :=
  toTotal_eq_totalPoint _

theorem ofEdge_eq (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) (z) : (ofEdge h z).1 =
    totalPoint (h.homeomorph.symm ⟨(z.1.1, edge P z.1.2),
      (mem_part_iff h z.2.2.1).2 ⟨z.2.1, z.2.2.2.le⟩⟩) fun _ => ⟨z.2.2.1, z.2.2.2.le⟩ :=
  toTotal_eq_totalPoint _

theorem ofEdge_mem_walls (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) (z) :
    (ofEdge h z).1 ∈ X.walls ↔ (z.1.1, edge P 1) ∈ (X.unzip 1).wall := by
  have hz := (mem_part_iff h z.2.2.1).2 ⟨z.2.1, z.2.2.2.le⟩
  have h1 := h.snd _ hz
  rw [ofEdge_eq]
  refine ⟨fun hw => ?_, h1.2.2⟩
  exact (congrArg (fun y => (y, edge P 1) ∈ (X.unzip 1).wall) h1.2.1).mp ((h.fst _ h1.1).2.2 hw)

end Strata

variable [FiniteDimensional ℝ P.Vec]

variable (X) in
/-- The height of the points over the edge. -/
def edgeHeight : C(X.TotalSpace, ℝ) where
  toFun z := (base z).2.1 1
  continuous_toFun := (continuous_apply _).comp'
    (continuous_subtype_val.comp' (continuous_snd.comp' continuous_base))

variable (X) in
/-- The total space over the edge without the fibre over its end, as a stratified space. -/
def belowEndSpace : StratifiedSpace.{0} where
  carrier := X.belowEnd
  poset := Fin 2 × Prop
  t2Space := inferInstanceAs (T2Space X.belowEnd)
  paracompactSpace := Topology.paracompactSpace_preimage X.edgeHeight isOpen_Iio
  strat := X.toStratifiedSpace.strat.comp ⟨Subtype.val, continuous_subtype_val⟩
  continuous_toUpperSet := continuous_strata.comp' continuous_subtype_val

/-- The strata over the edge go to those of the half-line. -/
theorem monotone_halfLine : Monotone fun q : Fin 2 × Prop =>
    if q.1 = 0 then (⊥ : WithBot PUnit.{1}) else PUnit.unit := by
  intro q q' h
  by_cases hq : q.1 = 0
  · simp [hq]
  · have hq' : q'.1 ≠ 0 := fun h' => hq (le_antisymm (h.1.trans h'.le) (Fin.zero_le _))
    simp [hq, hq']

variable (X) in
/-- The projection to the half-line. -/
def toHalfLine : StratifiedHom X.belowEndSpace.strat
    (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1))).strat where
  toContinuousMap := ⟨fun z => (0, OpenCone.mk ⟨X.edgeHeight z.1, (base z.1).2.2.1 1⟩ 0),
    continuous_const.prodMk (OpenCone.continuous_mk.comp (Continuous.prodMk
      ((X.edgeHeight.continuous.comp continuous_subtype_val).subtype_mk _) continuous_const))⟩
  base := ⟨fun q => WithUpper.toUpper (if (WithUpper.ofUpper q : Fin 2 × Prop).1 = 0 then
      (⊥ : WithBot PUnit.{1}) else PUnit.unit), by
    have : Finite X.belowEndSpace.poset := inferInstanceAs (Finite (Fin 2 × Prop))
    exact Topology.continuous_of_monotone_of_finite monotone_halfLine⟩
  comm z := by
    by_cases hz : z.1.1 = 0
    · refine Eq.trans ?_ (congrArg WithUpper.toUpper (if_pos hz)).symm
      have h : (⟨X.edgeHeight z.1, (base z.1).2.2.1 1⟩ : ℝ≥0) = 0 :=
        NNReal.eq ((base_eq_zero_iff _).2 hz)
      exact congrArg (StratifiedSpace.openConeStrat _)
        ((congrArg (OpenCone.mk · 0) h).trans (OpenCone.mk_zero _))
    · refine Eq.trans ?_ (congrArg WithUpper.toUpper (if_neg hz)).symm
      have h : (⟨X.edgeHeight z.1, (base z.1).2.2.1 1⟩ : ℝ≥0) ≠ 0 := fun h =>
        hz ((base_eq_zero_iff _).1 (congrArg NNReal.toReal h))
      exact StratifiedSpace.openConeStrat_mk _ h _

/-- **Constructible bundles over the edge are conically smooth.**  Without the fibre over the end
the total space has a conically smooth structure for which the projection to the half-line is
conically smooth, and the inclusion of the fibre over the start is a conically smooth embedding.
Over the open edge it is the product of this edge and of the fibre over the end. -/
theorem HasConstructibleLinks.exists_conicallySmoothStructure {X : WalledBundle (simplex 0) 1}
    (hX : X.HasConstructibleLinks)
    {a : ConicallySmoothStructure (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1)))}
    (ha : (⟨0, finiteStratifiedSpace (Fin 1), (finiteSet (Fin 1)).str, id⟩ :
      BasicChart ConicallySmoothStructure
        (StratifiedSpace.basic 0 (finiteStratifiedSpace (Fin 1)))) ∈ a.charts)
    {t : ConicallySmoothStructure (StratifiedSpace.withWalls ((X.isManifold 1).isClosed_prodWalls
      (b := edge (simplex 0) 1) (I := Ioo (0 : ℝ) 1)))} (ht : wallCharts _ ⊆ t.charts) :
    ∃ s : ConicallySmoothStructure X.belowEndSpace,
      @IsConicallySmoothMap ⟨_, s⟩ ⟨_, a⟩ X.toHalfLine.toContinuousMap ∧
        @IsConicallySmoothEmbedding ((X.isManifold 0).member (start (simplex 0))) ⟨_, s⟩
          (ofStart (X := X)) ∧
          ∃ i₁ : _ → X.belowEnd, @IsConicallySmoothOpenEmbedding ⟨_, t⟩ ⟨_, s⟩ i₁ ∧
            range i₁ = {z | X.edgeHeight z.1 ≠ 0} ∧ ∀ z, X.edgeHeight (i₁ z).1 = z.1.2 := by
  have hm := X.isManifold 1
  have hm₀ := X.isManifold 0
  obtain ⟨U, f, g, h⟩ := ((X.unzip 1).withFrame 0).exists_isOpenProduct hm.exists_isChartAt
    hm.subset (X.isFibreBundle 1)
  have h₀ (x : (X.unzip 0).points (start _)) :
      WithUpper.ofUpper (X.belowEndSpace.strat (ofStart x)) =
        ((0, (x.1, start _) ∉ (X.unzip 0).wall) : Fin 2 × Prop) :=
    (congrArg (fun z : X.TotalSpace => ((z.1, z ∉ X.walls) : Fin 2 × Prop)) (ofStart_eq x)).trans
      rfl
  have h₁ (z) : WithUpper.ofUpper (X.belowEndSpace.strat (ofEdge h z)) =
      ((1, (z.1.1, edge _ 1) ∉ (X.unzip 1).wall) : Fin 2 × Prop) :=
    Prod.ext (congrArg Sigma.fst (ofEdge_eq h z)) (propext (ofEdge_mem_walls h z).not)
  have hX₁ := fun y O hO => hm.exists_mem_wallCharts_prod (b := edge (simplex 0) 1)
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) y (O := O) hO
  obtain ⟨s, hs₁, hs₀⟩ := (hX.isFoldMap h).exists_structure (S := X.belowEndSpace)
    (OrderIso.refl _) (isOpenCylinder h) h₀ h₁ hm.isClosed_prodWalls rfl hX₁
  refine ⟨s, ?_, ?_, ofEdge h, ?_, ?_, base_ofEdge h⟩
  · exact Topology.Fold.isConicallySmoothMap_height (S := ⟨_, s⟩) (range_ofStart h) hX₁ hs₁ hs₀ ha
      (τ := fun z => ⟨X.edgeHeight z.1, (base z.1).2.2.1 1⟩) (fun x => NNReal.eq (base_ofStart x))
        (base_ofEdge h) X.toHalfLine fun _ => rfl
  · let F : StratifiedHom (StratifiedSpace.withWalls (hm₀.isClosed_walls (start _))).strat
        X.belowEndSpace.strat :=
      { toContinuousMap := ⟨ofStart, Continuous.subtype_mk
          (continuous_toTotal.comp' (startHomeomorph X).continuous) _⟩
        base := ⟨fun Q => WithUpper.toUpper (α := Fin 2 × Prop) (0, WithUpper.ofUpper Q),
          Topology.continuous_of_monotone_of_finite (P := Prop) fun Q Q' h => ⟨le_rfl, h⟩⟩
        comm := fun x => congrArg WithUpper.toUpper (h₀ x) }
    refine Topology.Fold.isConicallySmoothEmbedding_closed (S := ⟨_, s⟩) (isOpenCylinder h)
      (hm₀.existsUnique_conicallySmoothStructure (start _)).choose_spec.1
      (fun y O hO => hm₀.exists_mem_wallCharts y hO) hs₀ F rfl (fun x x' hx => ?_) ?_
    · exact (((h₀ x).symm.trans_le hx).trans_eq (h₀ x')).2
    · rintro _ ⟨x, rfl⟩ y hy
      refine (range_ofStart h).ge ?_
      rintro ⟨z, rfl⟩
      exact one_ne_zero (congrArg Prod.fst
        ((h₁ z).symm.trans ((congrArg WithUpper.ofUpper hy).trans (h₀ x))))
  · let F : StratifiedHom (StratifiedSpace.withWalls hm.isClosed_prodWalls).strat
        X.belowEndSpace.strat :=
      { toContinuousMap := ⟨ofEdge h, continuous_ofEdge h⟩
        base := ⟨fun Q => WithUpper.toUpper (α := Fin 2 × Prop) (1, WithUpper.ofUpper Q),
          Topology.continuous_of_monotone_of_finite (P := Prop) fun Q Q' h => ⟨le_rfl, h⟩⟩
        comm := fun z => congrArg WithUpper.toUpper (h₁ z) }
    refine isConicallySmoothOpenEmbedding_of_charts (X := ⟨_, t⟩) (Y := ⟨_, s⟩)
      (isOpenEmbedding_ofEdge h) F rfl (fun z z' hz => ?_) fun z => ?_
    · exact (((h₁ z).symm.trans_le hz).trans_eq (h₁ z')).2
    · obtain ⟨φ, hφ, hz, -⟩ := hX₁ z univ univ_mem
      exact ⟨φ, ht hφ, hz, hs₁ φ hφ⟩
  · ext z
    refine ⟨?_, fun hz => not_not.1 fun hz' => hz ?_⟩
    · rintro ⟨z, rfl⟩
      exact ((base_ofEdge h z).trans_ne z.2.2.1.ne' :)
    · obtain ⟨x, rfl⟩ := (range_ofStart h).ge hz'
      exact base_ofStart x

end HigherFusion.WalledBundle
