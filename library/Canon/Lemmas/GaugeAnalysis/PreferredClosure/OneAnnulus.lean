/-
One meridional annulus decides whether a closure is preferred.
-/
import Canon.InstantonFloer.Admissible.KnotHomology
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner

/-!
# One annulus is enough

In a closure of a knot exterior by an annulus the two top edges are homotopic in the surface of the
closure across the top of the thickened annulus, and the two bottom edges across its bottom, by
one map of circles.  So if the edges of one meridional annulus are freely homotopic in the surface,
those of the other are too.

## Main results

* `GaugeAnalysis.PreferredClosure.exists_edge_homotopy`: the homotopy in the auxiliary annulus.
* `GaugeAnalysis.PreferredClosure.isPreferredClosure_iff_exists`: one annulus is enough.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.PreferredClosure

/-- In an annulus each boundary circle moves onto the other one by a homotopy. -/
theorem exists_edge_homotopy {T : Type*} [TopologicalSpace T] (hT : Surface.IsOfType T 0 2 0)
    {a b : C(Circle, T)} (ha : Topology.IsEmbedding a)
    (hd : TopManifold.boundary 2 T = range a ∪ range b) :
    ∃ φ : C(Circle, Circle), b.Homotopic (a.comp φ) := by
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType hT Surface.isOfType_cylinder
  have hbd : ∀ x, x ∈ TopManifold.boundary 2 T ↔ (e x).2 = 0 ∨ (e x).2 = 1 := fun x => by
    rw [← TopManifold.preimage_boundary e, mem_preimage,
      TopManifold.boundary_circle_prod_unitInterval]
    rfl
  have h01 : ∀ z, (e (b z)).2 = 0 ∨ (e (b z)).2 = 1 := fun z =>
    (hbd _).1 (hd ▸ Or.inr ⟨z, rfl⟩)
  have hc : Continuous fun z => ((e (b z)).2 : ℝ) := by fun_prop
  have hconst : ∀ z, (e (b z)).2 = (e (b 1)).2 := by
    have key : ∀ z w, (e (b z)).2 = 0 → (e (b w)).2 = 1 → False := fun z w hz hw => by
      obtain ⟨v, hv⟩ := intermediate_value_univ z w hc
        (show (1 / 2 : ℝ) ∈ Icc ((e (b z)).2 : ℝ) ((e (b w)).2 : ℝ) by
          rw [hz, hw]; norm_num)
      change ((e (b v)).2 : ℝ) = 1 / 2 at hv
      rcases h01 v with h | h <;> · rw [h] at hv; norm_num at hv
    intro z
    rcases h01 z with hz | hz <;> rcases h01 1 with h1 | h1
    exacts [hz.trans h1.symm, (key z 1 hz h1).elim, (key 1 z h1 hz).elim, hz.trans h1.symm]
  obtain ⟨t, h0, hne, hend⟩ : ∃ t : C(unitInterval, unitInterval),
      t 0 = (e (b 1)).2 ∧ t 1 ≠ (e (b 1)).2 ∧ (t 1 = 0 ∨ t 1 = 1) := by
    rcases h01 1 with h | h <;> rw [h]
    · exact ⟨ContinuousMap.id _, rfl, one_ne_zero, Or.inr rfl⟩
    · exact ⟨⟨unitInterval.symm, unitInterval.continuous_symm⟩, unitInterval.symm_zero,
        by simp, Or.inl unitInterval.symm_one⟩
  let F : C(unitInterval × Circle, T) :=
    ⟨fun p => e.symm ((e (b p.2)).1, t p.1), by fun_prop⟩
  have hF : ∀ z, F (1, z) ∈ range a := fun z => by
    rcases (hd ▸ (hbd _).2 (by simp [F, hend]) : F (1, z) ∈ range a ∪ range b) with h | ⟨w, hw⟩
    · exact h
    · refine absurd ?_ hne
      have := congrArg (fun x => (e x).2) hw
      simp only [F, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at this
      rw [← this, hconst]
  let φ : C(Circle, Circle) := ⟨fun z => ha.toHomeomorph.symm ⟨F (1, z), hF z⟩, by fun_prop⟩
  refine ⟨φ, ⟨⟨F, fun z => ?_, fun z => ?_⟩⟩⟩
  · show e.symm ((e (b z)).1, t 0) = b z
    rw [h0, ← hconst z, Prod.mk.eta, Homeomorph.symm_apply_apply]
  · exact congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply ⟨F (1, z), hF z⟩).symm

/-- Free homotopy inside a set is homotopy of loops in it. -/
theorem loopsHomotopicIn_iff_homotopic {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    {f g : C(Circle, S)} :
    LoopsHomotopicIn S (fun z => (f z : Y)) (fun z => (g z : Y)) ↔ f.Homotopic g := by
  constructor
  · rintro ⟨H, hr, h0, h1⟩
    exact ⟨⟨⟨fun p => ⟨H p, hr ⟨p, rfl⟩⟩, by fun_prop⟩, fun z => Subtype.ext (h0 z),
      fun z => Subtype.ext (h1 z)⟩⟩
  · rintro ⟨H⟩
    refine ⟨⟨fun p => (H p : Y), by fun_prop⟩, ?_, fun z => congrArg Subtype.val (H.map_zero_left z),
      fun z => congrArg Subtype.val (H.map_one_left z)⟩
    rintro _ ⟨p, rfl⟩
    exact (H p).2

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}

/-- **One annulus is enough.**  A closure is preferred as soon as the auxiliary surface is an
annulus, the edges of one meridional annulus are freely homotopic in the surface and the Seifert
surface is capped off. -/
theorem isPreferredClosure_iff_exists (G : Sutured.KnotClosure K oZ) :
    IsPreferredClosure G ↔ G.closure.genusT = 0 ∧ (∃ i,
      LoopsHomotopicIn G.closure.surface
        (fun z => G.closure.inclM (G.sutures.collar i (z, 1)))
        fun z => G.closure.inclM (G.sutures.collar i (z, -1))) ∧
      G.closure.IsSeifertCapping K G.inclusion G.seifertSurface G.cappedDual oZ := by
  obtain ⟨-, -, -, -, -, hn, -⟩ := G.isKnotExterior
  refine ⟨fun h => ⟨h.1, ⟨⟨0, hn ▸ two_pos⟩, h.2.1 _⟩, h.2.2.1⟩, ?_⟩
  rintro ⟨h0, ⟨i, hi⟩, hc⟩
  refine ⟨h0, fun k => ?_, hc, G.isKnotExterior⟩
  rcases eq_or_ne k i with rfl | hki
  · exact hi
  set C := G.closure
  have hT : Surface.IsOfType C.T 0 2 0 :=
    (congrArg₂ (fun g n => Surface.IsOfType C.T g n 0) h0 hn).mp C.isOfType
  have hd : TopManifold.boundary 2 C.T = range (C.edge i) ∪ range (C.edge k) := by
    rw [C.boundary_eq]
    refine Subset.antisymm (iUnion_subset fun j => ?_)
      (union_subset (subset_iUnion (fun j => range (C.edge j)) i)
        (subset_iUnion (fun j => range (C.edge j)) k))
    rcases (show j = i ∨ j = k by omega) with rfl | rfl
    exacts [subset_union_left, subset_union_right]
  obtain ⟨φ, hφ⟩ := exists_edge_homotopy hT (C.edge_isEmbedding i) hd
  have htop : ∀ y, C.inclT (⟨1, by norm_num⟩, y) ∈ C.surface := fun y =>
    Or.inr ⟨_, rfl, rfl⟩
  have hbot : ∀ y, C.inclT (⟨-1, by norm_num⟩, y) ∈ C.surface := fun y => by
    rw [Sutured.SuturedManifold.Closure.surface, C.top_eq_bottom]
    exact Or.inr ⟨_, rfl, rfl⟩
  let P : C(C.T, C.surface) := ⟨fun y => ⟨_, htop y⟩, by fun_prop⟩
  let N : C(C.T, C.surface) := ⟨fun y => ⟨_, hbot y⟩, by fun_prop⟩
  have hedge : ∀ j, LoopsHomotopicIn C.surface
      (fun z => C.inclM (G.sutures.collar j (z, 1))) (fun z => C.inclM (G.sutures.collar j (z, -1)))
      ↔ (P.comp (C.edge j)).Homotopic (N.comp (C.edge j)) := fun j => by
    rw [← loopsHomotopicIn_iff_homotopic]
    simp only [P, N, ContinuousMap.comp_apply, ContinuousMap.coe_mk, C.glue]
  refine (hedge k).2 ?_
  have h1 := ((hedge i).1 hi).comp (ContinuousMap.Homotopic.refl φ)
  exact ((ContinuousMap.Homotopic.refl P).comp hφ).trans
    (h1.trans ((ContinuousMap.Homotopic.refl N).comp hφ).symm)

end GaugeAnalysis.PreferredClosure

end
