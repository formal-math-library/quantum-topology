import Canon.Lemmas.Links2.Graph.Realization
import Canon.Published2.GraphRealization.Thickening

/-!
# Points and maps of the surface of a fat graph

## Main results

* `Published2.FatGraph.Thickening.lift`: a map out of the surface.
* `Published2.FatGraph.retraction`: the retraction of the surface onto its spine.
-/

open Set unitInterval NNReal

noncomputable section

namespace Published2.FatGraph

open Graph Realization

variable {V L : Type*} {Γ : FatGraph V L}

namespace Thickening

/-- The point of the strip of an oriented edge. -/
def strip (Γ : FatGraph V L) (e : L) (t : I) (y : ℝ≥0) : Thickening Γ :=
  Quot.mk _ (.inr (.inl ⟨e, t, y⟩))

/-- The point of the plane of a vertex without edges. -/
def plane (Γ : FatGraph V L) (v : {v : V // ∀ e, Γ.target e ≠ v}) (z : ℂ) : Thickening Γ :=
  Quot.mk _ (.inr (.inr ⟨v, z⟩))

theorem strip_zero (e : L) (t : I) :
    strip Γ e t 0 = spine Γ (edgePoint Γ.toLinkGraph e t) :=
  Quot.sound (.inl ⟨e, t, rfl, rfl⟩)

theorem strip_one (e : L) (y : ℝ≥0) : strip Γ e 1 y = strip Γ (Γ.facePerm e) 0 y :=
  Quot.sound (.inr (.inl ⟨e, y, rfl, rfl⟩))

theorem plane_zero (v : {v : V // ∀ e, Γ.target e ≠ v}) :
    plane Γ v 0 = spine Γ (vertex Γ.toLinkGraph v) :=
  Quot.sound (.inr (.inr ⟨v, rfl, rfl⟩))

/-- Every point lies on the spine, on a strip or on a plane. -/
theorem exists_eq (x : Thickening Γ) : (∃ p, spine Γ p = x) ∨ (∃ e t y, strip Γ e t y = x) ∨
    ∃ v z, plane Γ v z = x := by
  obtain ⟨p | ⟨e, t, y⟩ | ⟨v, z⟩, rfl⟩ := Quot.exists_rep x
  · exact .inl ⟨p, rfl⟩
  · exact .inr (.inl ⟨e, t, y, rfl⟩)
  · exact .inr (.inr ⟨v, z, rfl⟩)

/-- A map is continuous if and only if it is continuous on the spine, the strips and the planes. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : Thickening Γ → X} :
    Continuous f ↔ Continuous (f ∘ spine Γ) ∧
      (∀ e, Continuous fun p : I × ℝ≥0 => f (strip Γ e p.1 p.2)) ∧
      ∀ v, Continuous fun z => f (plane Γ v z) := by
  refine (isQuotientMap_quot_mk (r := ThickeningGlue Γ)).continuous_iff.trans ?_
  rw [continuous_sum_dom, continuous_sum_dom, continuous_sigma_iff, continuous_sigma_iff]
  rfl

theorem continuous_strip (e : L) : Continuous fun p : I × ℝ≥0 => strip Γ e p.1 p.2 :=
  (continuous_iff.1 continuous_id).2.1 e

theorem continuous_plane (v : {v : V // ∀ e, Γ.target e ≠ v}) : Continuous (plane Γ v) :=
  (continuous_iff.1 continuous_id).2.2 v

/-- The map out of the surface of a fat graph that is given by `f` on the spine, by `g` on the
strips and by `h` on the planes. -/
def lift {X : Type*} [TopologicalSpace X] (f : C(Realization Γ.toLinkGraph, X))
    (g : L → C(I × ℝ≥0, X)) (h : {v : V // ∀ e, Γ.target e ≠ v} → C(ℂ, X))
    (hf : ∀ e t, g e (t, 0) = f (edgePoint Γ.toLinkGraph e t))
    (hg : ∀ e y, g e (1, y) = g (Γ.facePerm e) (0, y))
    (hh : ∀ v, h v 0 = f (vertex Γ.toLinkGraph v)) : C(Thickening Γ, X) where
  toFun := Quot.lift (Sum.elim f (Sum.elim (fun p => g p.1 p.2) fun p => h p.1 p.2)) fun _ _ h => by
    rcases h with ⟨e, t, rfl, rfl⟩ | ⟨e, y, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · exact hf e t
    · exact hg e y
    · exact hh v
  continuous_toFun := continuous_iff.2 ⟨f.continuous, fun e => (g e).continuous, fun v => (h v).continuous⟩

section Lift

variable {X : Type*} [TopologicalSpace X] {f : C(Realization Γ.toLinkGraph, X)}
    {g : L → C(I × ℝ≥0, X)} {h : {v : V // ∀ e, Γ.target e ≠ v} → C(ℂ, X)}
    {hf : ∀ e t, g e (t, 0) = f (edgePoint Γ.toLinkGraph e t)}
    {hg : ∀ e y, g e (1, y) = g (Γ.facePerm e) (0, y)}
    {hh : ∀ v, h v 0 = f (vertex Γ.toLinkGraph v)}

@[simp]
theorem lift_spine (p : Realization Γ.toLinkGraph) : lift f g h hf hg hh (spine Γ p) = f p := rfl

@[simp]
theorem lift_strip (e : L) (t : I) (y : ℝ≥0) : lift f g h hf hg hh (strip Γ e t y) = g e (t, y) := rfl

@[simp]
theorem lift_plane (v : {v : V // ∀ e, Γ.target e ≠ v}) (z : ℂ) :
    lift f g h hf hg hh (plane Γ v z) = h v z := rfl

end Lift

end Thickening

open Thickening

/-- The source of the edge that follows on the boundary of a face is the target of the edge
before. -/
theorem source_facePerm (e : L) : Γ.source (Γ.facePerm e) = Γ.target e :=
  (congrArg Γ.target (Γ.reverse_reverse (Γ.next e))).trans (Γ.target_next e)

/-- The retraction of the surface of a fat graph onto its spine: the strips are projected to the
edges, and the planes to their centres. -/
def retraction (Γ : FatGraph V L) : C(Thickening Γ, Realization Γ.toLinkGraph) :=
  Thickening.lift (ContinuousMap.id _)
    (fun e => ⟨fun p => edgePoint Γ.toLinkGraph e p.1, (continuous_edgePoint e).comp continuous_fst⟩)
    (fun v => ContinuousMap.const ℂ (vertex Γ.toLinkGraph v)) (fun _ _ => rfl)
    (fun e _ => (edgePoint_one e).trans ((congrArg _ (source_facePerm e).symm).trans
      (edgePoint_zero _).symm))
    fun _ => rfl

@[simp]
theorem retraction_spine (p : Realization Γ.toLinkGraph) : retraction Γ (spine Γ p) = p := rfl

end Published2.FatGraph

end
