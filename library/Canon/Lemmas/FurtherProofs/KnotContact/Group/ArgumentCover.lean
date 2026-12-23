/-
The covering space that belongs to a map of a space without first cohomology.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.ClopenPiece
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.SubgroupCover
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FurtherProofs.KnotContact.Group.BallLift

/-!
# The cover of a map

A map `f : K → W` lifts to the covering space of `W` that belongs to the image of the fundamental
group of `K`.  If maps from `K` to the circle have arguments, so do maps from this covering space.

## Main results

* `Manifold3.exists_cover_hasArguments`
-/

open Set Topology

universe u

namespace Manifold3

open FundamentalGroup

/-- A covering map is injective on fundamental groups. -/
theorem injective_mapOfEq {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) {e : E} {x : X} (h : p e = x) :
    Function.Injective (mapOfEq ⟨p, hp.continuous⟩ h) := by
  intro α β hαβ
  rw [mapOfEq_apply, mapOfEq_apply] at hαβ
  exact hp.injective_path_homotopic_map e e (eq_of_heq
    (((Path.Homotopic.Quotient.cast_heq _ _).symm.trans (heq_of_eq hαβ)).trans
      (Path.Homotopic.Quotient.cast_heq _ _)))

/-- Let `K` be a space whose maps to the circle have arguments.  Every map of `K` to a space `W`
lifts to a covering space of `W` whose maps to the circle have arguments. -/
theorem exists_cover_hasArguments {K : Type*} [TopologicalSpace K] [PathConnectedSpace K]
    [LocallyPathConnectedSpace K] (hK : HasArguments K) {W : Type u} [TopologicalSpace W]
    [PathConnectedSpace W] [LocallyPathConnectedSpace W] (hW : SemilocallySimplyConnected W)
    (f : C(K, W)) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (p : Y → W) (F : C(K, Y)), PathConnectedSpace Y ∧
      IsCoveringMap p ∧ (∀ k, p (F k) = f k) ∧ HasArguments Y := by
  obtain ⟨k₀⟩ : Nonempty K := inferInstance
  obtain ⟨E, _, q, hq, e, he⟩ := FloerTheory.BorderedUniqueness.exists_isCoveringMap_monodromy_eq_iff
    hW (f k₀) (map f k₀).range
  have := hq.locallyPathConnectedSpace
  have hY : IsClopen (pathComponent (e : E)) := .pathComponent _
  have hp : IsCoveringMap fun y : pathComponent (e : E) => q y := hq.comp_subtypeVal_of_isClopen hY
  have : PathConnectedSpace (pathComponent (e : E)) :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  have : LocallyPathConnectedSpace (pathComponent (e : E)) := hY.isOpen.locallyPathConnectedSpace
  let y : pathComponent (e : E) := ⟨e, mem_pathComponent_self _⟩
  have hy : q y = f k₀ := e.2
  have hr : (mapOfEq ⟨_, hp.continuous⟩ hy).range = (map f k₀).range := by
    ext γ
    rw [hp.mem_range_mapOfEq_iff ⟨y, hy⟩ γ, ← he, ← Subtype.val_inj, ← Subtype.val_inj,
      ← Subtype.val_inj]
    rw [hp.map_monodromy hq continuous_subtype_val (fun _ => rfl) γ ⟨y, hy⟩]
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le hy hr.ge
  refine ⟨pathComponent (e : E), inferInstance, fun y => q y, F, inferInstance, hp,
    fun k => congrFun hF k, fun u => ?_⟩
  obtain ⟨g, hg⟩ := hK (u.comp F)
  refine Circle.exists_lift_of_forall_map_eq_one u y fun α => ?_
  obtain ⟨κ, hκ⟩ := hr.le ⟨α, rfl⟩
  let p : C(pathComponent (e : E), W) := ⟨fun y => q y, hp.continuous⟩
  have hpF : p.comp F = f := ContinuousMap.ext fun k => congrFun hF k
  have hα : mapOfEq F hF0 κ = α := injective_mapOfEq hp hy (by
    rw [← hκ, ← MonoidHom.comp_apply, mapOfEq_comp F p hF0 hy (congrFun hF k₀)]
    simp only [hpF]
    exact mapOfEq_rfl_apply f κ)
  have h1 : mapOfEq (u.comp F) (congrArg u hF0) κ = 1 := by
    rw [mapOfEq, MonoidHom.comp_apply, Circle.map_eq_one_of_lift (u.comp F) g hg k₀ κ, map_one]
  rw [← hα, ← mapOfEq_rfl_apply, ← MonoidHom.comp_apply, mapOfEq_comp F u hF0 rfl (congrArg u hF0),
    h1]

end Manifold3
