/-
The leaf topology of a foliated three-manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSpace
import Canon.Lemmas.Topology.Pseudogroup.Transversal
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The leaf topology

Let `F` be a foliation of codimension one of a space `Y` by surfaces.  In the *leaf topology* of `Y`
the plaques of `F` are open, so the leaves are its components, and it is a surface.  Maps into the
leaves of `F` are the continuous maps for this topology.

## Main definitions

* `Leafwise F`: the space `Y` with the leaf topology.
* `Leafwise.of F`: the identity from `Y` to `Leafwise F`.
* `Leafwise.chart`: the plaques as charts.
* `Leafwise.path`: a path in a leaf, as a path for the leaf topology.

## Main results

* `Leafwise.continuous_of_comp_iff`: maps into the leaves are the continuous maps.
* `Leafwise.t2Space`, `Leafwise.chartedSpace`: the leaf topology is that of a surface.
* `Leafwise.isLeafHomotopic_iff`: homotopies in the leaves are the homotopies for this topology.
* `LeafSpace.mk_eq_mk_iff`: two points of the universal cover lie in one leaf exactly when they
  differ by a path in a leaf.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}

/-- Two charts of a foliation have the same plaques near a common point. -/
theorem eventually_snd_eq_iff {φ ψ : HeightChart Y} (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) {z : Y}
    (hzφ : z ∈ φ.source) (hzψ : z ∈ ψ.source) :
    ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 ↔ (ψ w).2 = (ψ z).2 := by
  obtain ⟨g, hg, he⟩ := eventually_snd_transition hφ hψ hzφ hzψ
  have hc : ContinuousAt (fun w => (φ w).2) z := (φ.continuousAt hzφ).snd
  filter_upwards [he, hc.eventually (g.open_source.mem_nhds hg)] with w hw hwg
  rw [hw, he.self_of_nhds]
  exact ⟨congrArg g, fun h => g.injOn hwg hg h⟩

/-- The space `Y` with the *leaf topology* of the foliation `F`: a set is open if with each point it
contains the plaques near this point. -/
def Leafwise {Y : Type u} [TopologicalSpace Y] (_F : CodimensionFoliation 3 1 Y) : Type u :=
  Y

namespace Leafwise

variable (F) in
/-- The identity, to the space with the leaf topology. -/
def of : Y ≃ Leafwise F :=
  Equiv.refl Y

instance : TopologicalSpace (Leafwise F) where
  IsOpen U := ∀ z, of F z ∈ U → ∀ φ ∈ F.charts, z ∈ φ.source →
    ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 → of F w ∈ U
  isOpen_univ := fun _ _ _ _ _ => Eventually.of_forall fun _ _ => mem_univ _
  isOpen_inter := fun _ _ hU hV z hz φ hφ hzφ => by
    filter_upwards [hU z hz.1 φ hφ hzφ, hV z hz.2 φ hφ hzφ] with w h1 h2 h
    exact ⟨h1 h, h2 h⟩
  isOpen_sUnion := fun _ hs z ⟨U, hU, hz⟩ φ hφ hzφ => by
    filter_upwards [hs U hU z hz φ hφ hzφ] with w h h'
    exact ⟨U, hU, h h'⟩

theorem isOpen_iff {U : Set (Leafwise F)} :
    IsOpen U ↔ ∀ z, of F z ∈ U → ∀ φ ∈ F.charts, z ∈ φ.source →
      ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 → of F w ∈ U :=
  Iff.rfl

/-- The leaf topology is finer than the topology of the space. -/
theorem continuous_of_symm : Continuous (of F).symm :=
  continuous_def.2 fun _ hU _ hz _ _ _ => mem_of_superset (hU.mem_nhds hz) fun _ hw _ => hw

/-- The part of an open set in one plaque of a chart is open in the leaf topology. -/
theorem isOpen_plaque {φ : HeightChart Y} (hφ : φ ∈ F.charts) {W : Set Y} (hW : IsOpen W)
    (hWφ : W ⊆ φ.source) (c : EuclideanSpace ℝ (Fin 1)) :
    IsOpen ((of F).symm ⁻¹' {w | w ∈ W ∧ (φ w).2 = c}) := by
  rintro z ⟨hz, rfl⟩ ψ hψ hzψ
  filter_upwards [hW.mem_nhds hz, eventually_snd_eq_iff hφ hψ (hWφ hz) hzψ] with w hw he h
  exact ⟨hw, he.2 h⟩

/-- Maps into the leaves of a foliation are the continuous maps for the leaf topology. -/
theorem continuous_of_comp_iff {Z : Type*} [TopologicalSpace Z] {f : Z → Y} :
    Continuous (of F ∘ f) ↔ Continuous f ∧ IsLeafMap F f := by
  refine ⟨fun h => ⟨continuous_of_symm.comp h, fun z φ hφ hz => ?_⟩, fun ⟨hc, hl⟩ =>
    continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
  · have := h.continuousAt.preimage_mem_nhds
      ((isOpen_plaque hφ φ.open_source Subset.rfl (φ (f z)).2).mem_nhds ⟨hz, rfl⟩)
    exact mem_of_superset this fun w hw => hw.2
  · obtain ⟨φ, hφ, hzφ⟩ := F.exists_mem_charts (f z)
    filter_upwards [hl z φ hφ hzφ, hc.continuousAt.eventually (hU (f z) hz φ hφ hzφ)] with w h1 h2
    exact h2 h1

instance t2Space [T2Space Y] : T2Space (Leafwise F) :=
  T2Space.of_injective_continuous (of F).symm.injective continuous_of_symm

/-- The plaque of the chart `φ` at the height `c`, as a chart of the leaf topology. -/
def chart {φ : HeightChart Y} (hφ : φ ∈ F.charts) (c : EuclideanSpace ℝ (Fin 1)) :
    OpenPartialHomeomorph (Leafwise F) (EuclideanSpace ℝ (Fin 2)) where
  toFun z := (φ ((of F).symm z)).1
  invFun v := of F (φ.symm (v, c))
  source := (of F).symm ⁻¹' {w | w ∈ φ.source ∧ (φ w).2 = c}
  target := {v | (v, c) ∈ φ.target}
  map_source' := by
    rintro z ⟨hz, rfl⟩
    exact φ.map_source hz
  map_target' v hv := ⟨φ.map_target hv, by
    rw [Equiv.symm_apply_apply, φ.right_inv hv]⟩
  left_inv' := by
    rintro z ⟨hz, rfl⟩
    exact (of F).symm.injective (φ.left_inv hz)
  right_inv' v hv := by
    rw [Equiv.symm_apply_apply, φ.right_inv hv]
  open_source := isOpen_plaque hφ φ.open_source Subset.rfl c
  open_target := φ.open_target.preimage (by fun_prop)
  continuousOn_toFun := by
    refine (φ.continuousOn.comp continuous_of_symm.continuousOn fun z hz => hz.1).fst
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.2
      (continuous_of_comp_iff.2 ⟨?_, fun v ψ hψ hv => ?_⟩)
    · exact φ.continuousOn_symm.comp_continuous (by fun_prop) fun v => v.2
    · have hc : Continuous fun v : {v : EuclideanSpace ℝ (Fin 2) | (v, c) ∈ φ.target} =>
          φ.symm (v.1, c) := φ.continuousOn_symm.comp_continuous (by fun_prop) fun v => v.2
      filter_upwards [hc.continuousAt.eventually
        (eventually_snd_eq_iff hφ hψ (φ.map_target v.2) hv)] with w hw
      refine hw.1 ?_
      rw [φ.right_inv w.2, φ.right_inv v.2]

instance chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Leafwise F) where
  atlas := {e | ∃ (φ : HeightChart Y) (hφ : φ ∈ F.charts) (c : _), e = chart hφ c}
  chartAt z := chart (F.exists_mem_charts ((of F).symm z)).choose_spec.1
    ((F.exists_mem_charts ((of F).symm z)).choose ((of F).symm z)).2
  mem_chart_source z := ⟨(F.exists_mem_charts ((of F).symm z)).choose_spec.2, rfl⟩
  chart_mem_atlas _ := ⟨_, _, _, rfl⟩

instance : LocallyPathConnectedSpace (Leafwise F) :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _

/-! ### Paths in the leaves -/

variable {a b : Y}

/-- A path in a leaf, as a path for the leaf topology. -/
def path (d : Path a b) (hd : IsLeafMap F d) : Path (of F a) (of F b) where
  toFun t := of F (d t)
  continuous_toFun := continuous_of_comp_iff.2 ⟨d.continuous, hd⟩
  source' := congrArg _ d.source
  target' := congrArg _ d.target

/-- The paths for the leaf topology run in leaves. -/
theorem isLeafMap_map (d : Path (of F a) (of F b)) :
    IsLeafMap F (d.map continuous_of_symm : Path a b) :=
  ((continuous_of_comp_iff (F := F) (f := (of F).symm ∘ d)).1 d.continuous).2

/-- Paths in a leaf are homotopic in the leaf exactly when they are so in the leaf topology. -/
theorem isLeafHomotopic_iff {p q : Path a b} (hp : IsLeafMap F p) (hq : IsLeafMap F q) :
    IsLeafHomotopic F p q ↔ (path p hp).Homotopic (path q hq) := by
  refine ⟨fun ⟨H, hH⟩ => ⟨⟨⟨⟨of F ∘ H, continuous_of_comp_iff.2 ⟨H.continuous, hH⟩⟩, fun t => ?_,
    fun t => ?_⟩, fun s t ht => ?_⟩⟩, fun ⟨H⟩ => ⟨⟨⟨⟨(of F).symm ∘ H,
    continuous_of_symm.comp H.continuous⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩, ?_⟩⟩
  · exact congrArg (of F) (H.apply_zero t)
  · exact congrArg (of F) (H.apply_one t)
  · exact congrArg (of F) (H.eq_fst s ht)
  · exact congrArg (of F).symm (H.apply_zero t)
  · exact congrArg (of F).symm (H.apply_one t)
  · exact congrArg (of F).symm (H.eq_fst s ht)
  · exact ((continuous_of_comp_iff (F := F) (f := (of F).symm ∘ H)).1 H.continuous).2

end Leafwise

/-! ### The leaf space -/

variable {a b c : Y}

/-- A constant map runs in a leaf. -/
theorem IsLeafMap.refl (F : CodimensionFoliation 3 1 Y) (a : Y) : IsLeafMap F (Path.refl a) :=
  Leafwise.isLeafMap_map (Path.refl (Leafwise.of F a))

/-- A path in a leaf, run backwards, is a path in a leaf. -/
theorem IsLeafMap.symm {d : Path a b} (hd : IsLeafMap F d) : IsLeafMap F d.symm :=
  Leafwise.isLeafMap_map (Leafwise.path d hd).symm

/-- Two paths in a leaf, one after the other, are a path in this leaf. -/
theorem IsLeafMap.trans {d : Path a b} {e : Path b c} (hd : IsLeafMap F d) (he : IsLeafMap F e) :
    IsLeafMap F (d.trans e) := by
  have h := Leafwise.isLeafMap_map ((Leafwise.path d hd).trans (Leafwise.path e he))
  rwa [Path.map_trans] at h

/-- Two points of the universal cover lie in one leaf exactly when they differ by a path in a
leaf. -/
theorem LeafSpace.mk_eq_mk_iff {x y z : Y} {g : Path.Homotopic.Quotient x y}
    {h : Path.Homotopic.Quotient x z} :
    mk F g = mk F h ↔ ∃ δ : Path y z, IsLeafMap F δ ∧ h = g.trans (.mk δ) := by
  refine ⟨fun e => ?_, fun e => Quot.sound e⟩
  refine (Equivalence.eqvGen_iff ⟨fun g => ?_, fun {g h} => ?_, fun {g h k} => ?_⟩).1
    (Quot.eqvGen_exact e)
  · exact ⟨Path.refl _, .refl F _, (Path.Homotopic.Quotient.trans_refl _).symm⟩
  · rintro ⟨δ, hδ, e⟩
    refine ⟨δ.symm, hδ.symm, ?_⟩
    rw [e, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  · rintro ⟨δ, hδ, e⟩ ⟨ε, hε, e'⟩
    exact ⟨δ.trans ε, hδ.trans hε, by
      rw [e', e, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_trans]⟩

end FurtherProofs.GraphManifold
