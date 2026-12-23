/-
Arcs around a boundary puncture which can be moved into the boundary.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Lemmas.Links2.Proofs.StatedTangle.CornerNontrivial
import Canon.Lemmas.Topology.SquarePath

/-!
# Moving the arcs around a puncture into the boundary

An arc with its ends on the boundary is trivial when it is homotopic, the ends staying fixed, to a
path in the boundary.  All arcs around one boundary puncture are trivial at the same time, whatever
their size, and on a punctured bordered surface a corner arc is not trivial.

## Main definitions and results

* `Published2.Links.StatedTangle.MovesInto B γ`: the path `γ` can be moved into the set `B`.
* `Published2.Links.StatedTangle.MovesInto.of_corner`: arcs around one puncture.
* `Published2.Links.StatedTangle.not_movesInto_of_isOrientedCorner`: corner arcs are not trivial.
-/

noncomputable section

open Set Skein Skein.HalfPlaneBoundary
open scoped Manifold ContDiff unitInterval

namespace Published2.Links.StatedTangle

section Path

variable {X : Type*} [TopologicalSpace X] {B : Set X} {x y x' y' : X}

/-- The path `γ` is homotopic, its ends staying fixed, to a path in the set `B`. -/
def MovesInto (B : Set X) (γ : Path x y) : Prop :=
  ∃ ρ : Path x y, (∀ t, ρ t ∈ B) ∧ γ.Homotopic ρ

/-- Whether a path can be moved into a set depends only on its points. -/
theorem MovesInto.congr {γ : Path x y} {γ' : Path x' y'} (h : MovesInto B γ)
    (e : ∀ t, γ t = γ' t) : MovesInto B γ' := by
  obtain rfl : x = x' := by rw [← γ.source, e, γ'.source]
  obtain rfl : y = y' := by rw [← γ.target, e, γ'.target]
  obtain rfl : γ = γ' := Path.ext (funext e)
  exact h

/-- A path which differs from one that moves into `B` by paths in `B` moves into `B`. -/
theorem MovesInto.of_trans {γ : Path x y} {γ' : Path x' y'} {δ : Path x x'} {δ' : Path y' y}
    (h : MovesInto B γ') (hδ : ∀ t, δ t ∈ B) (hδ' : ∀ t, δ' t ∈ B)
    (e : γ.Homotopic ((δ.trans γ').trans δ')) : MovesInto B γ := by
  obtain ⟨ρ, hρ, hh⟩ := h
  refine ⟨(δ.trans ρ).trans δ', fun t => ?_,
    e.trans (((Path.Homotopic.refl δ).hcomp hh).hcomp (.refl δ'))⟩
  have := mem_range_self (f := (δ.trans ρ).trans δ') t
  rw [Path.trans_range, Path.trans_range] at this
  rcases this with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
  exacts [hs ▸ hδ s, hs ▸ hρ s, hs ▸ hδ' s]

/-- The reverse of a path which moves into `B` does so. -/
theorem MovesInto.symm {γ : Path x y} (h : MovesInto B γ) : MovesInto B γ.symm := by
  obtain ⟨ρ, hρ, e⟩ := h
  exact ⟨ρ.symm, fun t => hρ _, e.symm₂⟩

/-- **Moving ends.**  A path homotopic to one which moves into `B`, the ends staying in `B`, moves
into `B`. -/
theorem MovesInto.of_square {γ : Path x y} {γ' : Path x' y'} (h : MovesInto B γ') (K : C(I × I, X))
    (h0 : ∀ t, K (0, t) = γ t) (h1 : ∀ t, K (1, t) = γ' t) (hl : ∀ s, K (s, 0) ∈ B)
    (hr : ∀ s, K (s, 1) ∈ B) : MovesInto B γ := by
  let δ : Path x x' := ⟨⟨fun s => K (s, 0), by fun_prop⟩, (h0 0).trans γ.source,
    (h1 0).trans γ'.source⟩
  let δ' : Path y y' := ⟨⟨fun s => K (s, 1), by fun_prop⟩, (h0 1).trans γ.target,
    (h1 1).trans γ'.target⟩
  refine h.of_trans (δ := δ) (δ' := δ'.symm) hl (fun t => hr _) ?_
  refine (Path.Homotopic.trans_refl γ).symm.trans ?_
  refine ((Path.Homotopic.refl γ).hcomp (Path.Homotopic.trans_symm δ').symm).trans ?_
  refine (Path.Homotopic.trans_assoc γ δ' δ'.symm).symm.trans ?_
  exact (Path.Homotopic.of_square_edges K h0 (fun _ => rfl) (fun _ => rfl) h1).hcomp (.refl _)

/-- Two boundary points of the half-plane on one side of the origin are joined in the boundary. -/
theorem exists_path_side {x y : puncturedHalfPlane} (hx : x.1.1 0 = 0) (hy : y.1.1 0 = 0)
    (h : 0 < x.1.1 1 * y.1.1 1) : ∃ δ : Path x y, ∀ t, (δ t).1.1 0 = 0 := by
  have hne (t : I) : bpt ((1 - t) * x.1.1 1 + t * y.1.1 1) ≠ 0 := by
    refine PuncturedHalfPlane.ne_zero_of_val (.inr ?_)
    rw [bpt_val_one]
    intro h0
    have h1 : 0 < x.1.1 1 * x.1.1 1 := mul_self_pos.2 (left_ne_zero_of_mul h.ne')
    have h2 : (1 - t : ℝ) * (x.1.1 1 * x.1.1 1) + t * (x.1.1 1 * y.1.1 1) = 0 := by
      linear_combination x.1.1 1 * h0
    rcases t.2.1.eq_or_lt with ht | ht
    · rw [← ht] at h2
      linarith
    · linarith [mul_pos ht h, mul_nonneg (sub_nonneg.2 t.2.2) h1.le]
  refine ⟨⟨⟨fun t => ⟨bpt ((1 - t) * x.1.1 1 + t * y.1.1 1), hne t⟩, ?_⟩, Subtype.ext ?_,
    Subtype.ext ?_⟩, fun t => bpt_val_zero _⟩
  · exact (BoundaryDirection.continuous_bpt.comp (by fun_prop)).subtype_mk _
  · simp [← eq_bpt hx]
  · simp [← eq_bpt hy]

/-- **Arcs around one puncture.**  Let the half-plane without the origin be mapped to a space, the
boundary points going into `B`.  If an arc around the origin moves into `B`, so does every other
one whose ends lie on the same sides. -/
theorem MovesInto.of_corner {g : puncturedHalfPlane → X} (hg : Continuous g)
    (hgB : ∀ x, x.1.1 0 = 0 → g x ∈ B) {x y x' y' : puncturedHalfPlane} {γ : Path x y}
    {γ' : Path x' y'} (h : MovesInto B (γ'.map hg)) (hx : x.1.1 0 = 0) (hy : y.1.1 0 = 0)
    (hx' : x'.1.1 0 = 0) (hy' : y'.1.1 0 = 0) (hxx' : 0 < x.1.1 1 * x'.1.1 1)
    (hyy' : 0 < y'.1.1 1 * y.1.1 1) : MovesInto B (γ.map hg) := by
  have := MullerBigon.contractibleSpace_puncturedHalfPlane
  obtain ⟨δ, hδ⟩ := exists_path_side hx hx' hxx'
  obtain ⟨δ', hδ'⟩ := exists_path_side hy' hy hyy'
  refine h.of_trans (δ := δ.map hg) (δ' := δ'.map hg) (fun t => hgB _ (hδ t))
    (fun t => hgB _ (hδ' t)) ?_
  rw [← Path.map_trans, ← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic _ _).map ⟨g, hg⟩

end Path

/-- A path along the image of the standard curve. -/
theorem range_eq_image_cornerCurve {X : Type*} [TopologicalSpace X] {ψ : EuclideanHalfSpace 2 → X}
    {x y : X} {γ : Path x y} (hγ : ∀ t : I, γ t = ψ (arch (fun t => 2 * t - 1) t)) :
    range γ = ψ '' cornerCurve := by
  rw [TwoPunctures.cornerCurve_eq_image_arch, image_image]
  ext z
  exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, (hγ t).symm.trans ht⟩,
    fun ⟨t, ht, e⟩ => ⟨⟨t, ht⟩, (hγ _).trans e⟩⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [SecondCountableTopology F]
  {o : Manifold.Orientation (𝓡∂ 2) F}

/-- **Corner arcs are not trivial.**  On a punctured bordered surface the standard curve around a
boundary puncture cannot be moved into the boundary. -/
theorem not_movesInto_of_isOrientedCorner (hS : Surface.IsPuncturedBordered o)
    (hnc : ∀ x ∈ (𝓡∂ 2).boundary F, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x))
    {ψ : EuclideanHalfSpace 2 → F} (hψ : IsOrientedCorner o ψ) {x y : F} {γ : Path x y}
    (hγ : ∀ t : I, γ t = ψ (arch (fun t => 2 * t - 1) t)) :
    ¬ MovesInto ((𝓡∂ 2).boundary F) γ := by
  rintro ⟨ρ, hρ, h⟩
  have hx : x ∈ (𝓡∂ 2).boundary F := ρ.source ▸ hρ 0
  obtain ⟨β, hβ, hβb, hβr⟩ := Export.exists_boundaryLine o hx (hnc x hx)
  refine not_isTrivialArc_of_isOrientedCorner hS hψ ?_
  rw [← range_eq_image_cornerCurve hγ]
  refine isTrivialArc_of_homotopic_boundary (fun s t e => Subtype.ext ?_) (fun t => ?_) hβ hβb ?_ h
  · rw [hγ, hγ] at e
    exact hψ.injOn_arch s.2 t.2 e
  · have h0 : 0 ≤ (t * (1 - t) : ℝ) := mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)
    rw [hγ, hψ.2.2.2.1 _ (PuncturedHalfPlane.arch_ne_zero t), arch_val_zero, max_eq_left h0,
      mul_eq_zero, sub_eq_zero]
    exact or_congr ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
      ⟨fun h => Subtype.ext h.symm, fun h => h ▸ rfl⟩
  · rw [hβr]
    exact (isPreconnected_range ρ.continuous).subset_connectedComponentIn ⟨0, ρ.source⟩
      (range_subset_iff.2 hρ)

end Published2.Links.StatedTangle
