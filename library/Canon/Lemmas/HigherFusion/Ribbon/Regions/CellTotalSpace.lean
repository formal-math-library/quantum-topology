import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Cells
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Simplices
import Canon.Lemmas.HigherFusion.Ribbon.Regions.TotalSpace
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# The total spaces of the bundles of cells

A bundle over the half-line from the stratified space of a standard cell to that of a cell, in a
family over a simplex of parameters, has exactly one total space.

## Main results

* `HigherFusion.Region.MapSimplex.existsUnique_isTotalTopology`
-/

open Set Topology HigherBord

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex halfLine)

namespace Cell

variable (J : Cell)

/-- The stratified space of a cell is locally compact. -/
theorem locallyCompactSpace_region : LocallyCompactSpace J.region.space := by
  have := ExtSimplex.isLocallyCompactSpace J.dim
  have h j : Continuous fun x : SpacePoint J.dim => J.middle j x.2 :=
    ((((J.I 2).continuous_a j).add ((J.I 2).continuous_b j)).div_const 2).comp' continuous_snd
  have h₂ : Continuous fun x : SpacePoint J.dim => x.1 2 :=
    (continuous_apply 2).comp' continuous_fst
  exact IsLocallyClosed.locallyCompactSpace ⟨_, _, J.isOpen_tubeSpace,
    (isClosed_le (h 0) h₂).inter (isClosed_le h₂ (h _)), rfl⟩

/-- The stratified space of a cell is bounded near each parameter. -/
theorem exists_isCompact_region (s : ExtSimplex J.dim) : ∃ N ∈ 𝓝 s, ∃ B : Set (Fin 3 → ℝ),
    IsCompact B ∧ ∀ x ∈ J.region.space, x.2 ∈ N → x.1 ∈ B := by
  refine ⟨{s' | ∀ i, (J.I i).a 0 s - 1 < (J.I i).a 0 s' ∧
    (J.I i).b (Fin.last _) s' < (J.I i).b (Fin.last _) s + 1}, ?_,
    univ.pi fun i => Icc ((J.I i).a 0 s - 1) ((J.I i).b (Fin.last _) s + 1),
    isCompact_univ_pi fun _ => isCompact_Icc, fun x hx hs i _ => ?_⟩
  · simp only [ofPred_forall]
    exact Filter.iInter_mem.2 fun i => ((isOpen_lt continuous_const ((J.I i).continuous_a 0)).inter
      (isOpen_lt ((J.I i).continuous_b _) continuous_const)).mem_nhds
        ⟨sub_one_lt ((J.I i).a 0 s), lt_add_one ((J.I i).b (Fin.last _) s)⟩
  · exact ⟨((hs i).1.trans (hx.1.1 i).1).le, ((hx.1.1 i).2.trans (hs i).2).le⟩

end Cell

variable {J : Cell} {len : Fin 3 → ℕ} {p : ℕ}

/-- **Every bundle from a standard cell to a cell has exactly one total space.** -/
theorem Region.MapSimplex.existsUnique_isTotalTopology
    (a : MapSimplex J.region (Cell.standard len).region halfLine p) :
    ∃! τ, Map.IsTotalTopology (P := simplex p) (D := J.region.pull (ExtSimplex.map a.param))
      (M := (Cell.standard len).region.pull (ExtSimplex.map (OrderHom.const _ 0))) a.toMap τ :=
  @Map.existsUnique_isTotalTopology_of_isCompact (simplex p)
    (J.region.pull (ExtSimplex.map a.param))
    ((Cell.standard len).region.pull (ExtSimplex.map (OrderHom.const _ 0))) a.toMap
    ((Cell.standard len).restrictParam (OrderHom.const _ 0)).locallyCompactSpace_region
    (J.restrictParam a.param).exists_isCompact_region rfl

end HigherFusion

end
