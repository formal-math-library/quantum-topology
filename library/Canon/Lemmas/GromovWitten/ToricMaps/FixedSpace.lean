/-
The space of the stable maps to a toric threefold that the torus fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GluedTopology
import Canon.Lemmas.GromovWitten.ToricMaps.Decomposition
import Canon.Lemmas.GromovWitten.ToricMaps.FiniteGraphs
import Canon.Lemmas.GromovWitten.ToricMaps.GluingMap

/-!
# The space of fixed maps to a toric threefold

The stable maps to a toric threefold that the torus fixes form a space.  It is covered by the
products of the moduli spaces of the curves at the vertices of their graphs, and has the finest
topology for which the gluing maps are continuous.  These maps are open, and the space is compact
and Hausdorff.

## Main definitions

* `GromovWitten.ToricMaps.FixedSpace`: the space of fixed maps.
* `GromovWitten.ToricMaps.NumberedGraph.glue`: the gluing maps.

## Main results

* `GromovWitten.ToricMaps.exists_glue_eq`: every fixed map is glued from curves.
* `GromovWitten.ToricMaps.NumberedGraph.glue_eq_glue_iff`: when two families of curves give the same
  map.
* `GromovWitten.ToricMaps.NumberedGraph.isOpenMap_glue`
-/

open GromovWitten.FixedMaps Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.ToricMaps

open ToricTriangulation.MapGraph (IsRenumbering)

attribute [local instance] StableMappingClass.Moduli.t2Space
  StableMappingClass.Moduli.compactSpace_moduli

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

variable (X g n β) in
/-- The **space of fixed maps**: the isomorphism classes of the stable maps of genus `g` and class
`β` with `n` marked points to `X` that the torus fixes. -/
def FixedSpace : Type 1 :=
  X.fixedLocus g n β

/-- The space of fixed maps has the finest topology for which the gluing maps are continuous; no
other Hausdorff topology has this property (`FixedSpace.isHomeomorph_of_continuous_glue`). -/
instance : TopologicalSpace (FixedSpace X g n β) :=
  ⨆ Γ : NumberedGraph X g n β, .coinduced Γ.glueMap inferInstance

theorem isOpen_fixedSpace_iff {U : Set (FixedSpace X g n β)} :
    IsOpen U ↔ ∀ Γ : NumberedGraph X g n β, IsOpen (Γ.glueMap ⁻¹' U) :=
  isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)

namespace NumberedGraph

/-- The **gluing map** of a numbered graph. -/
def glue (Γ : NumberedGraph X g n β) : C(Γ.Space, FixedSpace X g n β) :=
  ⟨Γ.glueMap, continuous_def.2 fun _ hU => isOpen_fixedSpace_iff.1 hU Γ⟩

variable {Γ Γ' : NumberedGraph X g n β}

/-- Two families of curves are glued to the same map exactly when a renumbering carries one to the
other. -/
theorem glue_eq_glue_iff {x : Γ.Space} {x' : Γ'.Space} : Γ.glue x = Γ'.glue x' ↔
    ∃ ρ, ∃ h : IsRenumbering ρ Γ.graph Γ'.graph, h.homeomorph x = x' :=
  glueMap_eq_glueMap_iff

/-- Families of curves that differ by a renumbering are glued to the same map. -/
theorem glue_homeomorph {ρ} (h : IsRenumbering ρ Γ.graph Γ'.graph) (x : Γ.Space) :
    Γ'.glue (h.homeomorph x) = Γ.glue x :=
  (glue_eq_glue_iff.2 ⟨ρ, h, rfl⟩).symm

variable (Γ Γ') in
/-- The homeomorphisms of the renumberings of a graph. -/
def homeomorphs : Set (Γ.Space ≃ₜ Γ'.Space) :=
  range fun ρ : {ρ // IsRenumbering ρ Γ.graph Γ'.graph} => ρ.2.homeomorph

theorem glue_eq_glue_iff_homeomorphs {x : Γ.Space} {x' : Γ'.Space} :
    Γ.glue x = Γ'.glue x' ↔ ∃ e ∈ homeomorphs Γ Γ', e x = x' := by
  simp [glue_eq_glue_iff, homeomorphs]

/-- The gluing maps are open. -/
theorem isOpenMap_glue (Γ : NumberedGraph X g n β) : IsOpenMap Γ.glue :=
  isOpenMap_of_exists_homeomorph (fun _ => isOpen_fixedSpace_iff)
    (fun _ _ _ _ => glue_eq_glue_iff_homeomorphs) Γ

end NumberedGraph

/-- **Every fixed map is glued** from the curves at the vertices of a numbered graph. -/
theorem exists_glue_eq (x : FixedSpace X g n β) :
    ∃ (Γ : NumberedGraph X g n β) (y : Γ.Space), Γ.glue y = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨f, rfl⟩ := Quotient.exists_rep x
  obtain ⟨Γ, C, i, j, hA⟩ := ToricTriangulation.exists_numberedGraph f hx
  exact ⟨Γ, fun v => .mk (C v), Subtype.ext (NumberedGraph.glueMap_mk hA)⟩

instance : T2Space (FixedSpace X g n β) :=
  t2Space_of_finite_homeomorph (fun _ => isOpen_fixedSpace_iff) exists_glue_eq
    (fun _ _ _ _ => NumberedGraph.glue_eq_glue_iff_homeomorphs) fun _ _ => finite_range _

instance : CompactSpace (FixedSpace X g n β) := by
  refine ⟨?_⟩
  rw [← iUnion_eq_univ_iff.2 exists_glue_eq]
  exact isCompact_iUnion fun Γ => isCompact_range Γ.glue.continuous

end GromovWitten.ToricMaps
