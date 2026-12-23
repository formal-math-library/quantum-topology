/-
Discs with holes as regular neighbourhoods of planar graphs.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BallVertex
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedHandlebody
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SubGraph
import Canon.Lemmas.Surface.InteriorType

/-!
# Regular neighbourhoods of planar graphs

* `FurtherTheorems.GraphLikeBasis.isOfType_interior_discWithHoles`: the topological type of an open
  disc with holes.
* `FurtherTheorems.GraphLikeBasis.exists_planarDisc`: if an open disc with holes is a compact surface
  with an open collar and retracts by deformation onto a banded graph in this surface, then the
  surface is a disc with holes and retracts onto the graph too.
* `FurtherTheorems.GraphLikeBasis.Ball.exists_planarDisc_dot`: the ball over a disc round a single
  vertex.
-/

open scoped Manifold ContDiff
open Set

/-- If a space retracts by deformation onto a subset, then so does each retract of the space that
contains the subset. -/
theorem Topology.IsDeformationRetract.preimage_val {X : Type*} [TopologicalSpace X] {A P : Set X}
    (hA : IsDeformationRetract A) (hAP : A ⊆ P) {f : X → X} (hf : Continuous f)
    (hfP : ∀ x, f x ∈ P) (hP : ∀ x ∈ P, f x = x) :
    IsDeformationRetract (Subtype.val ⁻¹' A : Set P) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := hA
  exact ⟨⟨fun x => ⟨r x, hAP (hr x)⟩, by fun_prop⟩, fun x => hr x, ⟨
    { toFun := fun p => ⟨f (H (p.1, p.2)), hfP _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (by simp [hP x x.2])
      map_one_left := fun x => Subtype.ext (by simp [hP _ (hAP (hr x))])
      prop' := fun t x hx => Subtype.ext ((congrArg f (H.prop t x hx)).trans (hP x x.2)) }⟩⟩

namespace FurtherTheorems.GraphLikeBasis

/-- The open disc with `g` holes is a sphere without `g + 1` points. -/
theorem isOfType_interior_discWithHoles (g : ℕ) :
    Surface.IsOfType (interior (Manifold3.discWithHoles g)) 0 0 (g + 1) := by
  have h := (Checks.Handlebody.isOfType_discWithHoles g).setOf_isPlanarAt
  rw [Nat.add_zero] at h
  exact h.of_homeomorph
    { toFun := fun x => ⟨x.1.1,
        (BordismPresentation.Markings.isPlanarAt_iff_mem_interior x.1.2).1 x.2⟩
      invFun := fun z => ⟨⟨z.1, interior_subset z.2⟩,
        (BordismPresentation.Markings.isPlanarAt_iff_mem_interior _).2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

section Graph

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {s : Set (F × ℝ)}

/-- **The disc round a planar graph.**  Let an open disc `F` with `g` holes retract by deformation
onto a banded graph, and let it be the surface `ρ ≥ 0` with an open collar.  If the surface contains
the graph, cut off at its univalent vertices, then it is a disc with `g` holes and retracts by
deformation onto the graph. -/
theorem exists_planarDisc (o : Manifold.Orientation (𝓡 2) F)
    (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support)
    (h : ∃ ρ : F → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧ s = {q | q.2 ^ 2 ≤ ρ q.1} ∧
      (∀ c, IsCompact {x | c ≤ ρ x}) ∧ ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    (hs : ∀ x ∈ G.pointSurface, (x, 0) ∈ s) :
    ∃ ρ : F → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧ s = {q | q.2 ^ 2 ≤ ρ q.1} ∧
      Nonempty ({x | 0 ≤ ρ x} ≃ₜ Manifold3.discWithHoles g) ∧
      Topology.IsDeformationRetract ((↑) ⁻¹' G.pointSurface : Set {x | 0 ≤ ρ x}) ∧
      (∀ c, IsCompact {x | c ≤ ρ x}) ∧ ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0 := by
  obtain ⟨e⟩ := hF
  obtain ⟨ρ, hρ, rfl, hc, hd⟩ := h
  obtain ⟨f, -, hf, hf', -⟩ := Manifold.exists_homotopy_onto_nonneg hρ hc hd
  exact ⟨ρ, hρ, rfl, nonempty_homeomorph_discWithHoles o
    ((isOfType_interior_discWithHoles g).of_homeomorph e.symm) hρ hc hd,
    (isDeformationRetract_pointSurface hG).preimage_val (fun x hx => by simpa using hs x hx)
      (f := fun x => f (1, x)) (by fun_prop) hf (hf' 1), hc, hd⟩

end Graph

namespace Ball

/-- The ball is a product over a disc which retracts by deformation onto the disc of a single
vertex. -/
theorem exists_planarDisc_dot (B : CGP.UnitBall.Model) {r : ℝ} (hr : 0 < r)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : ‖c‖ + 1 / 2 ≤ r) :
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧
      range (present B r) = {q | q.2 ^ 2 ≤ ρ q.1} ∧
      Nonempty ({x | 0 ≤ ρ x} ≃ₜ Manifold3.discWithHoles 0) ∧
      Topology.IsDeformationRetract ((↑) ⁻¹' (dot c).pointSurface : Set {x | 0 ≤ ρ x}) ∧
      (∀ c, IsCompact {x | c ≤ ρ x}) ∧ ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0 :=
  exists_planarDisc (Manifold.Orientation.euclidean 2) nonempty_homeomorph_plane
    (isDeformationRetract_dot c) (range_present B hr) fun x hx => by
      rw [pointSurface_dot, mem_closedBall_iff_norm] at hx
      have h1 : ‖x‖ ≤ r := by linarith [norm_le_norm_sub_add x c]
      exact exists_present_eq B hr (by simpa using pow_le_pow_left₀ (norm_nonneg x) h1 2)

end Ball

end FurtherTheorems.GraphLikeBasis
