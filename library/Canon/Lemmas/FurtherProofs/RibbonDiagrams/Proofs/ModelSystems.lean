/-
Systems of circles on the connected sum of a surface with a torus.
-/
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# Systems on the model of a stabilised surface

A system of circles off a coordinate disc and a circle of the torus which does not cut it form a
system on the connected sum.

## Main definitions

* `FurtherProofs.RibbonDiagrams.IsTorusCircle`: a circle of the torus which does not cut it.

## Main results

* `FurtherProofs.RibbonDiagrams.isSystem_modelCircles`: the system on the connected sum.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Stab
open HeegaardFloer (AngleTorus velocity)

/-- A smoothly embedded circle of the torus off the coordinate disc which does not cut the
torus. -/
structure IsTorusCircle (δ : Circle → AngleTorus) : Prop where
  notMem : ∀ t, δ t ∉ (torusCoordinates.coord 0).source
  injective : Injective δ
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => δ (Circle.exp θ)
  velocity_ne_zero : ∀ s, velocity δ s ≠ 0
  isPreconnected_compl : IsPreconnected (range δ)ᶜ

/-- The circle `Im = 0` of the torus does not cut it. -/
theorem isTorusCircle_torusLower : IsTorusCircle torusLower where
  notMem t := (mk_notMem_torusCoord_source t).1
  injective _ _ h := congrArg Prod.fst h
  contMDiff := AngleTorus.contMDiff_fst 1
  velocity_ne_zero s := by
    rw [show velocity torusLower s = 1 from AngleTorus.deriv_chartAt_fst 1 s]
    exact one_ne_zero
  isPreconnected_compl := isPreconnected_compl_torusLower.1

/-- The circle `Re = 0` of the torus does not cut it. -/
theorem isTorusCircle_torusUpper : IsTorusCircle torusUpper where
  notMem t := (mk_notMem_torusCoord_source t).2
  injective _ _ h := congrArg Prod.snd h
  contMDiff := AngleTorus.contMDiff_snd 1
  velocity_ne_zero s := by
    rw [show velocity torusUpper s = Complex.I from AngleTorus.deriv_chartAt_snd 1 s]
    exact Complex.I_ne_zero
  isPreconnected_compl := isPreconnected_compl_torusLower.2

section Systems

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {S T : Set X} {n : ℕ}
  {a : Fin n → Circle → X}

/-- The circles of a system cover a closed set. -/
theorem isClosed_iUnion_range [T2Space X] (h : IsSystem S a) : IsClosed (⋃ i, range (a i)) :=
  isClosed_iUnion_of_finite fun i =>
    (isCompact_range (h.isSmoothEmbedding i).isEmbedding.continuous).isClosed

/-- A system which avoids a second set as well. -/
theorem isSystem_union (h : IsSystem S a) (hT : Disjoint T (⋃ i, range (a i))) :
    IsSystem (S ∪ T) a :=
  ⟨h.isSmoothEmbedding, h.disjoint, fun i => disjoint_union_right.2 ⟨h.disjoint_avoid i,
    (hT.mono_right (subset_iUnion (fun i => range (a i)) i)).symm⟩, h.isPreconnected_compl⟩

end Systems

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1} {δ : Circle → AngleTorus}
  {γ γ' : Fin D.d → Circle → D.Surface}

/-- **A system off the disc with a circle of the torus** is a system on the connected sum. -/
theorem isSystem_modelCircles (hk : D.k = 1) (hc : (c.coord 0).target = ball 0 4)
    (hδ : IsTorusCircle δ) (hw : Disjoint (range D.w) (c.coord 0).source)
    (h : IsSystem (range D.w ∪ (c.coord 0).source) γ) :
    IsSystem (oldMap c '' range D.w) (modelCircles D c γ δ) := by
  have hoff : ∀ i t, γ i t ∉ (c.coord 0).source := fun i t ht =>
    disjoint_left.1 (h.disjoint_avoid i) ⟨t, rfl⟩ (.inr ht)
  have hsrc : ∀ i t, γ i t ∈ (oldMap c).source := fun i t => by
    rw [oldMap_source]
    exact notMem_small_disc c (hoff i t)
  have hws : ∀ m, D.w m ∉ (c.coord 0).source := fun m => disjoint_left.1 hw ⟨m, rfl⟩
  have hδT : Disjoint (torusCoordinates.coord 0).source (range δ) :=
    disjoint_right.2 (forall_mem_range.2 hδ.notMem)
  have hA : Disjoint (c.coord 0).source (⋃ i, range (γ i)) := disjoint_right.2 fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact hoff i t
  refine ⟨isSmoothEmbedding_modelCircles hc hsrc h.isSmoothEmbedding hδ.notMem hδ.injective
    hδ.contMDiff hδ.velocity_ne_zero, disjoint_modelCircles hc hsrc h.disjoint hδ.notMem,
    fun i => disjoint_left.2 ?_, isPreconnected_of_component (w := oldMap c ∘ D.w) hk ?_⟩
  · rintro y hy ⟨_, ⟨m, rfl⟩, rfl⟩
    have hm : D.w m ∈ (oldMap c).source := by
      rw [oldMap_source]
      exact notMem_small_disc c (hws m)
    have hy' := iUnion_range_modelCircles D c γ δ ▸ mem_iUnion.2 ⟨i, hy⟩
    rcases hy' with ⟨x, hx, he⟩ | hy'
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 (h.disjoint_avoid i) ⟨t, rfl⟩
        (.inl ⟨m, ((oldMap c).injOn (hsrc i t) hm he).symm⟩)
    · exact oldMap_notMem_newMap_image c hm hδT hc hy'
  · intro p hp
    rw [iUnion_range_modelCircles] at hp ⊢
    have hδc : Continuous δ := by
      have := (isSmoothEmbedding_modelCircles hc hsrc h.isSmoothEmbedding hδ.notMem hδ.injective
        hδ.contMDiff hδ.velocity_ne_zero (Fin.last _)).isEmbedding.continuous
      simp only [modelCircles, Fin.snoc_last] at this
      refine continuous_iff_continuousAt.2 fun t => ?_
      have ht : δ t ∈ (newMap c).source := by
        rw [newMap_source c hc]
        exact notMem_small_disc torusCoordinates (hδ.notMem t)
      have h1 := ((newMap c).continuousAt_symm ((newMap c).map_source ht)).comp
        (f := newMap c ∘ δ) this.continuousAt
      refine h1.congr (Filter.Eventually.of_forall fun s => (newMap c).left_inv ?_)
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (hδ.notMem s)
    refine existsUnique_mem_component c hc (isClosed_iUnion_range h) hA hws
      (isCompact_range hδc).isClosed hδT hδ.isPreconnected_compl (fun x hx => ?_) hp
    obtain ⟨m⟩ : Nonempty (Fin D.k) := ⟨⟨0, by omega⟩⟩
    refine ⟨m, h.isPreconnected_compl.subset_connectedComponentIn hx subset_rfl fun hm => ?_,
      fun m' _ => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (h.disjoint_avoid i) hi (.inl ⟨m, rfl⟩)
    · have : Subsingleton (Fin D.k) := by
        rw [hk]
        infer_instance
      exact Subsingleton.elim _ _

end FurtherProofs.RibbonDiagrams

end
