/-
The tautological orbibundle over the space of subspaces up to a finite group.
-/
import Canon.Lemmas.GromovWitten.FrameBundle.Chart

/-!
# The tautological orbibundle

The subspaces of dimension `v` of a representation of a finite group form an orbifold, up to the
group, and with a vector they form an orbibundle over it.

## Main definitions

* `GromovWitten.frameBundle`: the orbibundle.
-/

open Set Topology Filter StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {W Γ : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Group Γ]
  {ρ : Γ →* (W ≃L[ℂ] W)} {v : ℕ}

namespace FrameSpace

variable {κ κ' : Type} [Fintype κ]

/-- Linear combinations of the vectors. -/
def combine (M : κ' → κ → ℂ) : C(FrameSpace ρ v κ, FrameSpace ρ v κ') where
  toFun := Quotient.map (fun p => (p.1, fun k => ∑ i, M k i • p.2 i)) fun p p' ⟨γ, A, h, hA⟩ =>
    ⟨γ, A, h, fun k => by simp only [map_sum, map_smul, hA]⟩
  continuous_toFun := Continuous.quotient_map' (by fun_prop) _

end FrameSpace

variable {F : InjectiveMap W v} [Finite Γ] (S : FrameSlice ρ F)

omit [Finite Γ] in
/-- The centre of a slice. -/
theorem FrameSlice.slicePoint_coord_zero {κ : Type} (y : κ → Fin v → ℂ) :
    slicePoint ρ S.leftInverse_apply (S.coord 0, y) = .mk ρ F y := by
  refine congrArg (fun F => FrameSpace.mk ρ F y) (Subtype.ext ?_)
  change F.1 + sliceVal _ (S.coord 0) = F.1
  rw [map_zero, map_zero, add_zero]

/-- A slice as a chart of the orbifold. -/
def FrameSlice.orbifoldChart :
    OrbifoldChart (v * (Module.finrank ℂ W - v)) (FrameSpace ρ v Empty) where
  G := rangeStabilizer ρ F
  act := S.act
  source := S.coord ⁻¹' S.source
  isOpen_source := S.isOpen_source.preimage S.coord.continuous
  convex_source := S.convex_source.linear_preimage
    (S.coord.toContinuousLinearMap.restrictScalars ℝ).toLinearMap
  zero_mem := by
    rw [mem_preimage, map_zero]
    exact S.zero_mem
  act_mem γ u hu := by
    rw [mem_preimage, S.coord_act]
    exact S.rep_mem γ _ hu
  toFun u := slicePoint ρ S.leftInverse_apply (S.coord u, default)
  continuousOn := ((continuous_slicePoint ρ S.leftInverse_apply).comp
    (S.coord.continuous.prodMk continuous_const)).continuousOn
  isOpen_image O _ hO := by
    convert (isOpenMap_slicePoint ρ S.leftInverse_apply).comp
      ((Homeomorph.prodUnique _ (Empty → Fin v → ℂ)).symm.isOpenMap.comp S.coord.isOpenMap) O hO
      using 2
    exact congrArg (fun y : Empty → Fin v → ℂ => slicePoint ρ _ (S.coord _, y))
      (Subsingleton.elim _ _)
  eq_iff u hu u' hu' := (S.slicePoint_eq_iff hu hu').trans <| exists_congr fun γ => by
    rw [← S.coord_act, S.coord.injective.eq_iff]
    exact and_iff_left fun k => k.elim

/-- A slice with vectors as a chart of the orbibundle. -/
def FrameSlice.orbibundleChart : OrbibundleChart (FrameSpace.combine (ρ := ρ) (v := v)
    fun (k : Empty) (_ : Unit) => k.elim) S.orbifoldChart v where
  source := S.orbifoldChart.source
  isOpen_source := S.orbifoldChart.isOpen_source
  convex_source := S.orbifoldChart.convex_source
  zero_mem := S.orbifoldChart.zero_mem
  source_subset := Subset.rfl
  act_mem := S.orbifoldChart.act_mem
  rep := rangeRep ρ F
  toFun p := slicePoint ρ S.leftInverse_apply (S.coord p.1, fun _ => p.2)
  continuousOn := ((continuous_slicePoint ρ S.leftInverse_apply).comp (by fun_prop)).continuousOn
  isOpen_image O _ hO := (isOpenMap_slicePoint ρ S.leftInverse_apply).comp
    (S.coord.isOpenMap.prodMap (Homeomorph.funUnique Unit (Fin v → ℂ)).symm.isOpenMap) O hO
  eq_iff u hu u' hu' y y' := (S.slicePoint_eq_iff hu hu').trans <| exists_congr fun γ => by
    rw [← S.coord_act, S.coord.injective.eq_iff]
    exact and_congr_right fun _ => forall_const Unit
  proj_apply u _ y := congrArg (FrameSpace.mk ρ _) (Subsingleton.elim _ _)

variable (ρ v)

/-- An injective map with a given image, up to the group. -/
def frameAt (b : FrameSpace ρ v Empty) : InjectiveMap W v :=
  (FrameSpace.exists_mk b).choose

omit [Finite Γ] in
theorem mk_frameAt (b : FrameSpace ρ v Empty) (y : Empty → Fin v → ℂ) :
    FrameSpace.mk ρ (frameAt ρ v b) y = b := by
  obtain ⟨y', h⟩ := (FrameSpace.exists_mk b).choose_spec
  rwa [Subsingleton.elim y y']

variable [FiniteDimensional ℂ W]

/-- A slice at each point. -/
def sliceAt (b : FrameSpace ρ v Empty) : FrameSlice ρ (frameAt ρ v b) :=
  Classical.choice (FrameSlice.nonempty ρ _)

/-- **The tautological orbibundle** over the subspaces of dimension `v`, up to the group. -/
def frameBundle : Orbibundle (fun b => (sliceAt ρ v b).orbifoldChart) fun _ : Fin v => 1 where
  Total := FrameSpace ρ v Unit
  proj := FrameSpace.combine fun k _ => k.elim
  zero := FrameSpace.combine fun _ k => k.elim
  scale t := FrameSpace.combine fun _ _ => t
  chartAt b := (sliceAt ρ v b).orbibundleChart
  apply_zero b := ((sliceAt ρ v b).slicePoint_coord_zero default).trans (mk_frameAt ρ v b default)
  exists_eq x := by
    obtain ⟨F, y, rfl⟩ := FrameSpace.exists_mk x
    obtain ⟨γ, A, h, -⟩ := FrameSpace.mk_eq_mk_iff.1 (mk_frameAt ρ v
      (FrameSpace.combine (fun (k : Empty) (_ : Unit) => k.elim) (.mk ρ F y)) default)
    refine ⟨A.symm (y ()), ((sliceAt ρ v _).slicePoint_coord_zero _).trans
      (FrameSpace.mk_eq_mk_iff.2 ⟨γ, A, h, fun _ => A.apply_symm_apply _⟩)⟩
  zero_apply b u _ := congrArg (FrameSpace.mk ρ _) (funext fun _ => Finset.sum_empty)
  scale_apply b u _ t y := congrArg (FrameSpace.mk ρ _) (funext fun _ => by
    refine (Fintype.sum_unique _).trans (funext fun i => ?_)
    exact congrArg (· * y i) (pow_one t).symm)
  exists_linear b b' u hu u' hu' h := by
    obtain ⟨γ, A, h, -⟩ := FrameSpace.mk_eq_mk_iff.1 h
    exact ⟨A, fun y => FrameSpace.mk_eq_mk_iff.2 ⟨γ, A, h, fun _ => rfl⟩⟩
  weight_pos _ := one_pos

end GromovWitten
