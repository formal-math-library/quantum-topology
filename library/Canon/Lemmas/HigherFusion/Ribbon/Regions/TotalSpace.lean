import Canon.Lemmas.HigherFusion.Ribbon.Regions.Proper
import Canon.Lemmas.Topology.ClosedEndExtension

/-!
# The total space of a bundle over the half-line

A framed map from a region `D` to a region `M` over the parameters and the times `t > 0` is a bundle
over the half-line `[0, ∞)` with special fibre `M` and generic fibre `D`: its total space consists
of `M`, at time `0`, and `D × (0, ∞)`, and near `M` it is the reversed cylinder of the framed map.

## Main definitions

* `HigherFusion.Region.TotalSpace D M`: the points of the total space.
* `HigherFusion.Region.Map.IsTotalTopology f τ`: `τ` makes them a bundle with retraction `f`.

## Main results

* `HigherFusion.Region.Map.existsUnique_isTotalTopology_of_isCompact`: there is exactly one such
  topology.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (halfLine)

variable {P : ParameterSpace}

/-- The region `D × (0, ∞)`, as a family over the parameters and the times `t > 0`. -/
abbrev cylinder (D : Region P) : Region (P.prod halfLine) := D.pull Prod.fst

/-- The points of the total space of a bundle over the half-line with special fibre `M` and generic
fibre `D`: those of `M` and those of `D × (0, ∞)`. -/
def TotalSpace (D M : Region P) : Type := M.space ⊕ D.cylinder.space

namespace TotalSpace

variable {D M : Region P}

/-- The points of the special fibre. -/
def special (m : M.space) : TotalSpace D M := Sum.inl m

/-- The points over times `t > 0`. -/
def generic (x : D.cylinder.space) : TotalSpace D M := Sum.inr x

/-- The projection to the parameters and the half-line. -/
def base : TotalSpace D M → P.Point × ℝ :=
  Sum.elim (fun m => (m.1.2, 0)) fun x => (x.1.2.1, x.1.2.2)

end TotalSpace

open TotalSpace

namespace Map

variable {D M : Region P} (f : Map D.cylinder M.cylinder)

/-- The neighbourhood of the special fibre on which the retraction is defined. -/
def neighbourhood : Set (TotalSpace D M) := range special ∪ generic '' {x | x.1 ∈ f.U}

/-- The retraction of the neighbourhood to the special fibre. -/
def retraction : TotalSpace D M → P.Space :=
  Sum.elim (fun m => m.1) fun x => (f.ψ x.1, x.1.2.1)

/-- The points of the neighbourhood over times `t > 0` are those of the open part of `f`. -/
theorem generic_mem_neighbourhood {x : D.cylinder.space} :
    generic x ∈ f.neighbourhood ↔ x.1 ∈ f.U := by
  refine ⟨?_, fun hx => Or.inr ⟨x, hx, rfl⟩⟩
  rintro (⟨m, hm⟩ | ⟨x', hx', hx⟩)
  · exact absurd hm Sum.inl_ne_inr
  · exact Sum.inr_injective hx ▸ hx'

/-- The retraction maps the neighbourhood to the special fibre. -/
theorem retraction_mem (z : f.neighbourhood) : f.retraction z ∈ M.space := by
  obtain ⟨_, ⟨m, rfl⟩ | ⟨x, hx, rfl⟩⟩ := z
  · exact m.2
  · exact f.isFramedMap.mapsTo x.1 hx

/-- The topology `τ` makes the points of `M` and of `D × (0, ∞)` the total space of a bundle over
the half-line that is near `M` the reversed cylinder of `f`: `M` is a closed subspace, `D × (0, ∞)`
an open one, the projection to the parameters and the half-line is continuous, and the neighbourhood
of `M` is open and maps properly to `M × [0, ∞)` by the retraction and the time. -/
structure IsTotalTopology (τ : TopologicalSpace (TotalSpace D M)) : Prop where
  isClosedEmbedding : IsClosedEmbedding (special : M.space → TotalSpace D M)
  isOpenEmbedding : IsOpenEmbedding (generic : D.cylinder.space → TotalSpace D M)
  continuous_base : Continuous (base : TotalSpace D M → P.Point × ℝ)
  isOpen_neighbourhood : IsOpen f.neighbourhood
  isProperMap : IsProperMap fun z : f.neighbourhood =>
    ((⟨f.retraction z, f.retraction_mem z⟩ : M.space), (base z.1).2)

/-- The retraction and the time of the points of the neighbourhood. -/
def neighbourhoodMap (z : f.neighbourhood) : M.space × ℝ :=
  (⟨f.retraction z, f.retraction_mem z⟩, (base z.1).2)

/-- The total space is `D × (0, ∞)` with `M` as a closed end. -/
theorem isTotalTopology_iff {τ : TopologicalSpace (TotalSpace D M)} :
    f.IsTotalTopology τ ↔ IsClosedEnd special generic f.neighbourhood f.neighbourhoodMap τ := by
  refine ⟨fun h => ⟨h.1, h.2, h.4, h.5⟩, fun h => ⟨h.1, h.2, ?_, h.3, h.4⟩⟩
  refine continuous_iff_continuousAt.2 ?_
  rintro (m | x)
  · refine ContinuousOn.continuousAt ?_ (h.isOpen.mem_nhds (Or.inl ⟨m, rfl⟩))
    refine continuousOn_iff_continuous_domRestrict.2 (Eq.mpr (congrArg Continuous (funext ?_))
      ((continuous_snd.comp' (continuous_subtype_val.comp' (continuous_fst.comp'
        h.isProperMap.continuous))).prodMk (continuous_snd.comp' h.isProperMap.continuous)))
    rintro ⟨m | x, hz⟩
    exacts [rfl, rfl]
  · refine (h.isOpenEmbedding.continuousAt_iff (x := x)).1 (Continuous.continuousAt
      (f := fun x : D.cylinder.space => (x.1.2.1, (x.1.2.2 : ℝ))) ?_)
    exact (continuous_fst.comp' (continuous_snd.comp' continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp' (continuous_snd.comp' (continuous_snd.comp'
        continuous_subtype_val)))

/-- **The total space of a bundle.** -/
theorem existsUnique_isTotalTopology_of_isCompact [LocallyCompactSpace M.space]
    (hD : ∀ s : P.Point, ∃ N ∈ 𝓝 s, ∃ B : Set (Fin 3 → ℝ), IsCompact B ∧
      ∀ x ∈ D.space, x.2 ∈ N → x.1 ∈ B) (hbox : D.box = univ) :
    ∃! τ, f.IsTotalTopology τ := by
  have := P.t2Space
  let c : M.cylinder.space ≃ₜ M.space × Ioi (0 : ℝ) :=
    { toFun := fun x => (⟨(x.1.1, x.1.2.1), x.2⟩, x.1.2.2)
      invFun := fun x => ⟨(x.1.1.1, x.1.1.2, x.2), x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  have := c.isClosedEmbedding.locallyCompactSpace
  have hf := f.isProperMap_toTarget (fun s => by
    obtain ⟨N, hN, B, hB, h⟩ := hD s.1
    exact ⟨Prod.fst ⁻¹' N, continuous_fst.continuousAt.preimage_mem_nhds hN, B, hB,
      fun x hx => h _ hx⟩)
    (eq_univ_of_forall fun x => hbox.ge (mem_univ (x.1, x.2.1)))
  let e : (generic ⁻¹' f.neighbourhood : Set D.cylinder.space) → f.U := fun x =>
    ⟨x.1, f.generic_mem_neighbourhood.1 x.2⟩
  have he : Continuous e := by fun_prop
  refine (existsUnique_congr fun τ => f.isTotalTopology_iff).2 (existsUnique_isClosedEnd
    Sum.inr_injective isCompl_range_inl_range_inr subset_union_left ?_ ?_ ?_ ?_ ?_)
  · exact Eq.mpr (congrArg IsOpen (Set.ext fun x => f.generic_mem_neighbourhood))
      f.isOpen_setOf_mem
  · exact Function.LeftInverse.isClosedEmbedding (f := fun z : M.space × ℝ => z.1)
      (fun _ => rfl) continuous_fst (by exact continuous_id.prodMk continuous_const)
  · exact (((continuous_fst.prodMk (continuous_fst.comp' continuous_snd)).comp'
      (continuous_subtype_val.comp' (hf.continuous.comp' he))).subtype_mk _).prodMk
        (continuous_subtype_val.comp' (continuous_snd.comp' (continuous_snd.comp'
          (continuous_subtype_val.comp' continuous_subtype_val))))
  · exact fun m x h => ne_of_gt x.1.1.2.2.2 (congrArg Prod.snd h)
  · rintro 𝒰 ⟨m, t⟩ hm h𝒰
    have ht𝒰 := (continuous_snd.tendsto _).comp h𝒰
    have ht : 0 < t := lt_of_le_of_ne (ge_of_tendsto' ht𝒰 fun x => le_of_lt x.1.1.2.2.2)
      fun h => hm m (by subst h; rfl)
    obtain ⟨x, hx, hx𝒰⟩ := (isProperMap_iff_ultrafilter.1 hf).2 (𝒰 := 𝒰.map e)
      (y := c.symm (m, ⟨t, ht⟩)) (tendsto_map'_iff.2 ((c.symm.continuous.tendsto _).comp
        (((continuous_fst.tendsto _).comp h𝒰).prodMk_nhds (tendsto_subtype_rng.2 ht𝒰))))
    have hx𝒰' : Tendsto e 𝒰 (𝓝 x) := hx𝒰
    refine ⟨⟨⟨x, f.subset x.2⟩, f.generic_mem_neighbourhood.2 x.2⟩,
      congrArg (fun y => ((c y).1, ((c y).2 : ℝ))) hx, ?_⟩
    exact tendsto_id'.1 (tendsto_subtype_rng.2 (tendsto_subtype_rng.2
      ((continuous_subtype_val.tendsto x).comp hx𝒰')))

end Map

end HigherFusion.Region

end
